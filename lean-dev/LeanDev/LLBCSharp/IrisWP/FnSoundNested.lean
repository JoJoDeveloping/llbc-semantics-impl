import LeanDev.LLBCSharp.IrisWP.StmtSoundNested
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift
import LeanDev.LLBCSharp.IrisWP.FnSoundBase
import LeanDev.LLBCSharp.IrisWP.FnSoundStatic

/-!
# Stage 1b Entry Soundness & Parameterized Body Contracts (`FnSoundNested`)

Implements:
1. Stage 1b body-level contracts: `funSpecPreBodyNested`, `BranchNestedPost`, `StmtNestedGoal`,
   `StateRelNestedBaseSoundProp`, and `StmtNestedSoundProp` over `OwnStateNestedBaseFrameAt` and
   `NestedReorgBaseWF`.
2. Countable `ShrList` snapshot + `GhostMap` agreement helpers (`encodeQnn`, `encodeShrList`,
   `ShrListSnapEq`, `ProjResShr_congr_shrListSnapEq`, `allocSyncGhostMaps`) requiring zero
   extra functors in `GF` and supporting mask-polymorphic `LUpd`.
3. `initSym_mk_entry_nested_sound`: Stage 1a `InitSym.mk` entry lifted to Stage 1b
   `OwnStateNestedBaseFrameAt` + `NestedReorgBaseWF`.
4. `initSym_mkNested_entry_sound`: Stage 1b `InitSym.mkNested` entry soundness constructing
   `(main_{ρ'}, pipe_ρ, main_ρ)` `OwnAbsListNested`, `InitSym.nestedReorgBaseWF_of_mkNested`,
   and `InitSym.extSymCtxPin_of_mkNested` under `wellShapedNested2Sig`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Stage 1b Body Contracts, `ReorgWF.to_nested`, & `ShrList` Snapshot Sync -/

section Stage1bContracts

/-- Body-level Stage 1a/1b/2b function precondition matching `StmtSoundNested.funSpecPreNested`
    without the outer `▷` on the semantic `wpMWithFail` (stripped by `lwp_call_invoke`). -/
def funSpecPreBodyNested {hlc : HasLC} (γt : LLBC.ThreadId) (E : CoPset) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} (fnEnv : FnEnv Eff)
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog) : IProp GF :=
  let paramTys := i.fd.params.map Prod.snd
  let leavesFn :=
    if i.fd.isStage1aFlatSig then llbcShrLeaves
    else if i.fd.isStage1bNested2Sig then llbcShrLeavesNested
    else llbcShrLeavesDag
  let wfCond : Prop :=
    if i.fd.isStage1aFlatSig then True
    else if i.fd.isStage1bNested2Sig then
      wellShapedNested2Sig i.fd.regions paramTys i.fd.retTy = Bool.true
    else
      wellShapedDagSig i.fd.regions paramTys i.fd.retTy i.fd.outlives = Bool.true
  let tmFn : LLBCSharp.Ty → LLBC.Val → DataVal → Prop :=
    if i.fd.isStage1aFlatSig then TyMatchesLLBC
    else if i.fd.isStage1bNested2Sig then TyMatchesLLBC
    else TyMatchesLLBCDag
  iprop(∃ (f_sem : FnSem Eff),
    ⌜fnEnv i.fnName = some f_sem ∧
      i.arg_llbcs.length = i.fd.params.length ∧ i.arg_hvs.length = i.fd.params.length ∧
      wfCond ∧
      List.Forall₂ (fun p v_hv => tmFn p.2 v_hv.1 v_hv.2)
        i.fd.params (i.arg_llbcs.zip i.arg_hvs) ∧
      ShrTokMatch i.shrArgs ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => leavesFn q.1.2 q.2.1 q.2.2)⌝ ∗
    ([∗list] p ∈ i.arg_pls.zip i.arg_llbcs,
      ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) ∗
    rawShrTokBag γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
    LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (f_sem i.arg_hvs) i.Ψ_itree)

/-- Stage 1b postcondition over `SymEvalStmtITree` branches `(S, K)`, threading existential
    `ctx' : NestedResCtx GF` alongside `NestedReorgBaseWF` and `OwnStateNestedBaseFrameAt`. -/
def BranchNestedPost {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} (γt : LLBC.ThreadId) (E : CoPset) (bMap : LLBCSharp.Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (S_sym_ext : SymCtx)
    (S : List (Outcome × LLBCSharp.State)) (K : List (ContITree Eff R))
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : R → IProp GF) (w : PL.Iris.RtVal) : IProp GF :=
  iprop((⌜w = .eff .abort⌝ ∗ Φ_fail.onAbort) ∨
    ∃ (i : Nat) (hi : i < S.length) (hk : i < K.length)
      (ρ' : SemEnv Eff) (ctx' : NestedResCtx GF),
      ⌜w = outcomeToRtVal (S[i]'hi).1 ∧
        NestedReorgBaseWF (S[i]'hi).2 ρ'⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' (S[i]'hi).2 ρ' S_sym_ext ∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail ((K[i]'hk) ρ') Ψ)

/-- Stage 1b symbolic statement goal over `ProgFnSpecsNested`, `NestedReorgBaseWF`, and
    `OwnStateNestedBaseFrameAt`. -/
def StmtNestedGoal {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} (prog : Prog) (fnEnv : FnEnv Eff)
    (env : PL.Iris.VarEnv) (bMap : LLBCSharp.Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (S_sym_ext : SymCtx) (ctx : NestedResCtx GF)
    (Ω : LLBCSharp.State) (s : Stmt) (S : List (Outcome × LLBCSharp.State))
    (K : List (ContITree Eff R)) (e : ContITree Eff R) : IProp GF :=
  iprop(□ ProgFnSpecsNested γt st E prog fnEnv -∗
    ∀ (ρ : SemEnv Eff) (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : R → IProp GF),
      ⌜NestedReorgBaseWF Ω ρ⌝ -∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (e ρ) Ψ -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (ofSymbolicStmt s)) st E
        (fun w => BranchNestedPost γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ w))

/-- Soundness contract for all `StateRelITree` steps over `OwnStateNestedBaseFrameAt` and
    `NestedReorgBaseWF`, returning existential `(ρ', ctx')`. -/
def StateRelNestedBaseSoundProp {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF}
    (_hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Ω_l Ω_r : LLBCSharp.State} {k_r k_l : ContITree Eff R} {ρ : SemEnv Eff}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF},
    StateRelITree Ω_l Ω_r k_r k_l → NestedReorgBaseWF Ω_l ρ →
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_l ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ)

/-- Soundness contract for `SymEvalStmtITree` over `OwnStateNestedBaseFrameAt` and
    `NestedReorgBaseWF`. -/
def StmtNestedSoundProp {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] : Prop :=
  ∀ {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S_sym_ext : SymCtx} {ctx : NestedResCtx GF},
    ↑LLBC.Iris.syncN ⊆ E →
    (∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup) →
    (∀ fn fd, prog.findFun? fn = some fd →
      wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true) →
    EnvMatchesBMap bMap env →
    ∀ {Ω : LLBCSharp.State} {s : Stmt}
      {S : List (Outcome × LLBCSharp.State)} {K : List (ContITree Eff R)} {e : ContITree Eff R},
      SymEvalStmtITree prog fnEnv Ω s S K e →
      ⊢ StmtNestedGoal (γt := γt) (st := st) (E := E) (GF := GF)
          prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext ctx Ω s S K e

theorem outerRegionsOfInnerTys_eq (params : List (Var × Ty)) (retTy : Ty) (ρ : RegionVar) :
    outerRegionsOfInnerTys (params.map Prod.snd) retTy ρ = outerRegionsOfInner params retTy ρ := by
  dsimp only [outerRegionsOfInnerTys, outerRegionsOfInner]
  rw [List.flatMap_map, List.flatMap_map]

theorem nestedInnerRegionsOf_eq (regions : List RegionVar) (params : List (Var × Ty)) (retTy : Ty) :
    nestedInnerRegionsOf regions (params.map Prod.snd) retTy =
      regions.filter (fun ρ => isNestedInnerRegion params retTy ρ) := by
  dsimp only [nestedInnerRegionsOf]
  congr 1; funext ρ; dsimp only [isNestedInnerRegion]
  rw [← outerRegionsOfInnerTys_eq params retTy ρ]; rfl

end Stage1bContracts

section SyncSnapshots

/-- Injectively encode a non-negative rational `q : Qnn` as an `LLBC.Val` pair of integer literals. -/
def encodeQnnNested (q : Qnn) : LLBC.Val :=
  .pair (.lit (.int q.val.num)) (.lit (.int (Int.ofNat q.val.den)))

theorem encodeQnnNested_inj {q₁ q₂ : Qnn} (h : encodeQnnNested q₁ = encodeQnnNested q₂) : q₁ = q₂ := by
  dsimp only [encodeQnnNested] at h
  injection h with hnum hden
  injection hnum with hnum'; injection hnum' with hn
  injection hden with hden'; injection hden' with hd
  apply Subtype.ext
  exact Rat.ext hn (Int.ofNat.inj hd)

/-- Snapshot of all `Qnn` weights of `F : NFrac` queried by `shrValCellsN` / `valActive` along `v`. -/
def nfracSnapshotNested (F : NFrac) : LLBC.Val → LLBC.Val
  | .pair v₀ v₁ => .pair (nfracSnapshotNested (F.step .fst) v₀) (nfracSnapshotNested (F.step .snd) v₁)
  | .left v _ => .pair (encodeQnnNested F.here) (nfracSnapshotNested (F.step .left) v)
  | .right v _ => .pair (encodeQnnNested F.here) (nfracSnapshotNested (F.step .right) v)
  | .borrowMut _ v => .pair (encodeQnnNested F.here) (nfracSnapshotNested (F.step .borrowMut) v)
  | .loc _ v => .pair (encodeQnnNested F.here) (nfracSnapshotNested (F.step .loc) v)
  | _ => encodeQnnNested F.here

theorem valActive_eq_of_nfracSnapshotNested_eq {F₁ F₂ : NFrac} :
    ∀ {v : LLBC.Val}, nfracSnapshotNested F₁ v = nfracSnapshotNested F₂ v → valActive F₁ v = valActive F₂ v
  | .lit _, h | .rawPtr _ _, h | .bot _, h | .borrowShr _, h | .borrowRes _, h
  | .loanMut _ _, h | .loanShr _ _, h | .ptr _, h
  | .unsafeCell _ _ _, h | .adt _ _ _ _, h | .unsafeCellShr _ _ _, h | .adtShr _ _ _, h => by
    dsimp only [nfracSnapshotNested] at h
    simp [valActive, encodeQnnNested_inj h]
  | .pair v₀ v₁, h => by
    dsimp only [nfracSnapshotNested] at h; injection h with h₀ h₁
    dsimp only [valActive]
    rw [valActive_eq_of_nfracSnapshotNested_eq h₀, valActive_eq_of_nfracSnapshotNested_eq h₁]
  | .left v _, h => by
    dsimp only [nfracSnapshotNested] at h; injection h with hq h₀
    dsimp only [valActive]; rw [encodeQnnNested_inj hq, valActive_eq_of_nfracSnapshotNested_eq h₀]
  | .right v _, h => by
    dsimp only [nfracSnapshotNested] at h; injection h with hq h₀
    dsimp only [valActive]; rw [encodeQnnNested_inj hq, valActive_eq_of_nfracSnapshotNested_eq h₀]
  | .borrowMut _ v, h => by
    dsimp only [nfracSnapshotNested] at h; injection h with hq h₀
    dsimp only [valActive]; rw [encodeQnnNested_inj hq, valActive_eq_of_nfracSnapshotNested_eq h₀]
  | .loc _ v, h => by
    dsimp only [nfracSnapshotNested] at h; injection h with hq h₀
    dsimp only [valActive]; rw [encodeQnnNested_inj hq, valActive_eq_of_nfracSnapshotNested_eq h₀]

theorem shrValCellsN_eq_of_nfracSnapshotNested_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {F₁ F₂ : NFrac} :
    ∀ {v : LLBC.Val} {a : PL.Addr},
      nfracSnapshotNested F₁ v = nfracSnapshotNested F₂ v →
      shrValCellsN (GF := GF) γt F₁ a v = shrValCellsN γt F₂ a v
  | .lit _, _, h | .rawPtr _ _, _, h | .bot _, _, h | .loanMut _ _, _, h | .loanShr _ _, _, h
  | .unsafeCellShr _ _ _, _, h | .adtShr _ _ _, _, h
  | .borrowShr _, _, h | .borrowRes _, _, h
  | .unsafeCell _ _ _, _, h | .adt _ _ _ _, _, h | .ptr _, _, h => by
    dsimp only [nfracSnapshotNested] at h; dsimp only [shrValCellsN]; rw [encodeQnnNested_inj h]
  | .pair _ _, _, h => by
    dsimp only [nfracSnapshotNested] at h; injection h with h₀ h₁
    dsimp only [shrValCellsN]
    rw [shrValCellsN_eq_of_nfracSnapshotNested_eq h₀, shrValCellsN_eq_of_nfracSnapshotNested_eq h₁]
  | .left _ _, _, h => by
    dsimp only [nfracSnapshotNested] at h; injection h with hq h₀
    dsimp only [shrValCellsN]; rw [encodeQnnNested_inj hq, shrValCellsN_eq_of_nfracSnapshotNested_eq h₀]
  | .right _ _, _, h => by
    dsimp only [nfracSnapshotNested] at h; injection h with hq h₀
    dsimp only [shrValCellsN]; rw [encodeQnnNested_inj hq, shrValCellsN_eq_of_nfracSnapshotNested_eq h₀]
  | .borrowMut _ _, _, h => by
    have hact := valActive_eq_of_nfracSnapshotNested_eq h
    dsimp only [nfracSnapshotNested] at h; injection h with hq h₀
    dsimp only [shrValCellsN]; simp only [hact, encodeQnnNested_inj hq, shrValCellsN_eq_of_nfracSnapshotNested_eq h₀]
  | .loc _ _, _, h => by
    have hact := valActive_eq_of_nfracSnapshotNested_eq h
    dsimp only [shrValCellsN]; rw [hact]

/-- Encode `ShrList` as a finite `LLBC.Val` capturing `(ℓ_pl, nfracSnapshotNested q.val u_pl, u_pl)`. -/
def encodeShrListNested : ShrList → LLBC.Val
  | [] => .lit .unit
  | (ℓ, q, u) :: rest =>
      .pair (.pair (.lit (.int (Int.ofNat ℓ))) (.pair (nfracSnapshotNested q.val u) u))
        (encodeShrListNested rest)

/-- Snapshot-equivalence of two `ShrList`s induced by `encodeShrListNested` equality. -/
def ShrListSnapEqNested : ShrList → ShrList → Prop :=
  List.Forall₂ fun x y =>
    x.1 = y.1 ∧ x.2.2 = y.2.2 ∧ nfracSnapshotNested x.2.1.val x.2.2 = nfracSnapshotNested y.2.1.val y.2.2

theorem shrListSnapEqNested_of_encodeShrListNested_eq :
    ∀ {xs ys : ShrList}, encodeShrListNested xs = encodeShrListNested ys → ShrListSnapEqNested xs ys
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (ℓ₁, q₁, u₁) :: _, (ℓ₂, q₂, u₂) :: _, h => by
    dsimp only [encodeShrListNested] at h
    injection h with hhd htl
    injection hhd with hℓ hu
    injection hℓ with hℓ'; injection hℓ' with hℓ''
    injection hu with hsnap hu'
    exact .cons ⟨Int.ofNat.inj hℓ'', hu', hsnap⟩ (shrListSnapEqNested_of_encodeShrListNested_eq htl)

private abbrev ShrSnapPairNested :=
  { p : (LLBC.Loan × PosFrac × LLBC.Val) × (LLBC.Loan × PosFrac × LLBC.Val) //
    p.1.1 = p.2.1 ∧ p.1.2.2 = p.2.2.2 ∧
      nfracSnapshotNested p.1.2.1.val p.1.2.2 = nfracSnapshotNested p.2.2.1.val p.2.2.2 }

private def zipShrSnapEqNested : ∀ (xs ys : ShrList), ShrListSnapEqNested xs ys → List ShrSnapPairNested
  | [], [], _ => []
  | _ :: xs, _ :: ys, h =>
    have hh := List.forall₂_cons.mp h
    ⟨(_, _), hh.1⟩ :: zipShrSnapEqNested xs ys hh.2
  | [], _ :: _, h | _ :: _, [], h => False.elim (by cases h)

private theorem zipShrSnapEqNested_map_fst : ∀ {xs ys : ShrList} (h : ShrListSnapEqNested xs ys),
    (zipShrSnapEqNested xs ys h).map (fun a => a.1.1) = xs
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h =>
    congrArg (_ :: ·) (zipShrSnapEqNested_map_fst (List.forall₂_cons.mp h).2)
  | [], _ :: _, h | _ :: _, [], h => False.elim (by cases h)

private theorem zipShrSnapEqNested_map_snd : ∀ {xs ys : ShrList} (h : ShrListSnapEqNested xs ys),
    (zipShrSnapEqNested xs ys h).map (fun a => a.1.2) = ys
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h =>
    congrArg (_ :: ·) (zipShrSnapEqNested_map_snd (List.forall₂_cons.mp h).2)
  | [], _ :: _, h | _ :: _, [], h => False.elim (by cases h)

private theorem shrListSnapEqNested_of_map : ∀ (zs : List ShrSnapPairNested),
    ShrListSnapEqNested (zs.map (fun a => a.1.1)) (zs.map (fun a => a.1.2))
  | [] => .nil
  | z :: zs => .cons z.2 (shrListSnapEqNested_of_map zs)

private theorem splitShrFor_congr_shrListSnapEqNested {shr₁ shr₂ : ShrList}
    (h : ShrListSnapEqNested shr₁ shr₂) (τ : LLBCSharp.Ty) (v : LLBC.Val) :
    match splitShrFor τ v shr₁, splitShrFor τ v shr₂ with
    | none, none => True
    | some (s₁, r₁), some (s₂, r₂) => ShrListSnapEqNested s₁ s₂ ∧ ShrListSnapEqNested r₁ r₂
    | _, _ => False := by
  let ps := zipShrSnapEqNested shr₁ shr₂ h
  have hf : ps.map (fun a => a.1.1) = shr₁ := zipShrSnapEqNested_map_fst h
  have hs : ps.map (fun a => a.1.2) = shr₂ := zipShrSnapEqNested_map_snd h
  rw [← hf, ← hs]
  dsimp only [splitShrFor]
  rw [splitShrListFor_map (fun a => a.1.1.2.2) (fun x => x.2.2) (fun a => a.1.1) (fun _ => rfl) τ v ps,
      splitShrListFor_map (fun a => a.1.1.2.2) (fun x => x.2.2) (fun a => a.1.2) (fun a => a.2.2.1.symm) τ v ps]
  cases splitShrListFor (fun a => a.1.1.2.2) τ v ps with
  | none => trivial
  | some p => exact ⟨shrListSnapEqNested_of_map p.1, shrListSnapEqNested_of_map p.2⟩

theorem ProjResShrCore_congr_shrListSnapEqNested {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar} :
    ∀ {allowAdt : Bool} {τ : LLBCSharp.Ty} {shr₁ shr₂ : ShrList} {v : LLBC.Val},
      ShrListSnapEqNested shr₁ shr₂ →
      ProjResShrCore (GF := GF) allowAdt γt R shr₁ τ v = ProjResShrCore allowAdt γt R shr₂ τ v
  | allowAdt, τ, shr₁, shr₂, v, h => by
    match τ, v with
    | .ref ρ τ', v =>
      simp only [ProjResShrCore_ref]
      split
      · cases h with
        | nil => cases v <;> rfl
        | @cons x y xs ys hhd htl =>
          rcases x with ⟨ℓ₁, q₁, u₁⟩
          rcases y with ⟨ℓ₂, q₂, u₂⟩
          rcases hhd with ⟨h1, h2, hsnap⟩
          dsimp only at h1 h2 hsnap
          subst h1 h2
          cases v with
          | borrowShr ℓ' =>
            dsimp only [symRawShrTok, shrLoanTokFrac, PosFrac.toShrFrac]
            simp only [shrValCellsN_eq_of_nfracSnapshotNested_eq hsnap]
            rw [ProjResShrCore_congr_shrListSnapEqNested (allowAdt := Bool.false) htl]
          | _ => rfl
      · cases h with
        | nil => cases v <;> simp
        | @cons x y xs ys hhd htl =>
          rcases x with ⟨ℓ₁, q₁, u₁⟩
          rcases y with ⟨ℓ₂, q₂, u₂⟩
          rcases hhd with ⟨h1, h2, hsnap⟩
          dsimp only at h1 h2 hsnap
          subst h1 h2
          cases htl with
          | nil =>
            cases v with
            | borrowShr ℓ' =>
              dsimp only [symRawShrTok, shrLoanTokFrac, PosFrac.toShrFrac]
              simp only [shrValCellsN_eq_of_nfracSnapshotNested_eq hsnap]
            | _ => simp
          | cons _ _ => simp
    | .pair τ₀ τ₁, .pair v₀ v₁ =>
      simp only [ProjResShrCore_pair]
      have hsp := splitShrFor_congr_shrListSnapEqNested h τ₀ v₀
      cases h1 : splitShrFor τ₀ v₀ shr₁ with
      | none =>
        cases h2 : splitShrFor τ₀ v₀ shr₂ with
        | none => rfl
        | some _ => simp [h1, h2] at hsp
      | some p₁ =>
        cases h2 : splitShrFor τ₀ v₀ shr₂ with
        | none => simp [h1, h2] at hsp
        | some p₂ =>
          simp only [h1, h2] at hsp
          rcases p₁ with ⟨s₁, r₁⟩
          rcases p₂ with ⟨s₂, r₂⟩
          dsimp only at h1 hsp ⊢
          have hlen₁ := splitShrListFor_eq_some_append (fun x : LLBC.Loan × PosFrac × LLBC.Val => x.2.2) h1
          have hl₁ : s₁.length ≤ shr₁.length := by rw [← hlen₁.1]; simp
          have hl₂ : r₁.length ≤ shr₁.length := hlen₁.2
          have hih₁ : ProjResShrCore (GF := GF) allowAdt γt R s₁ τ₀ v₀ =
              ProjResShrCore allowAdt γt R s₂ τ₀ v₀ := by
            rcases Nat.lt_or_eq_of_le hl₁ with hlt₁ | heq₁
            · exact ProjResShrCore_congr_shrListSnapEqNested hsp.1
            · exact ProjResShrCore_congr_shrListSnapEqNested hsp.1
          have hih₂ : ProjResShrCore (GF := GF) allowAdt γt R r₁ τ₁ v₁ =
              ProjResShrCore allowAdt γt R r₂ τ₁ v₁ := by
            rcases Nat.lt_or_eq_of_le hl₂ with hlt₂ | heq₂
            · exact ProjResShrCore_congr_shrListSnapEqNested hsp.2
            · exact ProjResShrCore_congr_shrListSnapEqNested hsp.2
          rw [hih₁, hih₂]
    | .pair _ _, .lit _ | .pair _ _, .rawPtr _ _ | .pair _ _, .bot _
    | .pair _ _, .left _ _ | .pair _ _, .right _ _ | .pair _ _, .ptr _
    | .pair _ _, .borrowShr _ | .pair _ _, .borrowRes _ | .pair _ _, .loanMut _ _
    | .pair _ _, .loanShr _ _ | .pair _ _, .borrowMut _ _ | .pair _ _, .loc _ _
    | .pair _ _, .unsafeCell _ _ _ | .pair _ _, .adt _ _ _ _
    | .pair _ _, .unsafeCellShr _ _ _ | .pair _ _, .adtShr _ _ _ =>
      rw [ProjResShrCore, ProjResShrCore] <;> (intros; contradiction)
    | .sum τ₀ _, .left v₀ _ =>
      simp only [ProjResShrCore_sum_left]
      exact ProjResShrCore_congr_shrListSnapEqNested h
    | .sum _ τ₁, .right v₁ _ =>
      simp only [ProjResShrCore_sum_right]
      exact ProjResShrCore_congr_shrListSnapEqNested h
    | .sum _ _, .lit _ | .sum _ _, .rawPtr _ _ | .sum _ _, .bot _
    | .sum _ _, .pair _ _ | .sum _ _, .ptr _
    | .sum _ _, .borrowShr _ | .sum _ _, .borrowRes _ | .sum _ _, .loanMut _ _
    | .sum _ _, .loanShr _ _ | .sum _ _, .borrowMut _ _ | .sum _ _, .loc _ _
    | .sum _ _, .unsafeCell _ _ _ | .sum _ _, .adt _ _ _ _
    | .sum _ _, .unsafeCellShr _ _ _ | .sum _ _, .adtShr _ _ _ =>
      rw [ProjResShrCore, ProjResShrCore] <;> (intros; contradiction)
    | .refMut ρ τ_in, v =>
      simp only [ProjResShrCore_refMut]
      split
      · cases v with
        | borrowMut _ v_in => exact ProjResShrCore_congr_shrListSnapEqNested (allowAdt := Bool.false) h
        | _ => rfl
      · rfl
    | .adt _, _ => simp only [ProjResShrCore_adt]
    | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ =>
      simp
termination_by _ τ shr₁ _ _ _ => (shr₁.length, sizeOf τ)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by simp [sizeOf]; omega)
    | (simp only [*]; exact Prod.Lex.right _ (by simp [sizeOf]; omega))

theorem ProjResShr_congr_shrListSnapEqNested {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ : LLBCSharp.Ty} {shr₁ shr₂ : ShrList} {v : LLBC.Val}
    (h : ShrListSnapEqNested shr₁ shr₂) :
    ProjResShr (GF := GF) γt R shr₁ τ v = ProjResShr γt R shr₂ τ v :=
  ProjResShrCore_congr_shrListSnapEqNested (allowAdt := Bool.true) h

/-- Allocate one empty `GhostMap` (`RtLoc ↦ LLBC.Val`) per distinct key in `keys`, returning a total
    lookup map `γOf : Loan → GName` and the `[∗list]` of initial `ghost_map_auth` tokens. -/
theorem allocSyncGhostMaps {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {keys : List Loan} (hnd : keys.Nodup) :
    ⊢@{IProp GF} |==>
      ∃ γOf : Loan → GName,
        [∗list] ℓ ∈ keys,
          Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
            (γOf ℓ) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val) := by
  induction keys with
  | nil =>
    iintro
    imodintro
    iexists (fun _ => default)
    iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons ℓ rest ih =>
    obtain ⟨hnot, hnd_r⟩ := List.nodup_cons.mp hnd
    iintro
    imod (Iris.ghost_map_alloc_empty
      (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)) with ⟨%γ₀, Hauth₀⟩
    imod (ih hnd_r) with ⟨%γOf, Hrest⟩
    imodintro
    iexists (fun ℓ' => if ℓ' == ℓ then γ₀ else γOf ℓ')
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hauth₀]
    · simp only [beq_self_eq_true, ↓reduceIte]; iexact Hauth₀
    · iapply (BI.BigSepL.bigSepL_mono (l := rest) fun {_ ℓ'} hlk => by
        have hm : ℓ' ∈ rest := List.mem_of_getElem? hlk
        have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne (fun heq => hnot (heq ▸ hm))
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact .rfl) $$ Hrest

end SyncSnapshots

/-! ## Section 2: Shared Entry Helpers & `OwnStateNested.register_block_bot` -/

section SharedEntryHelpers

theorem shrOutFullFold_apply_ns {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) (ℓ : Loan) :
    shrOutFullFold es ℓ = ((es.find? (fun e => e.ℓ_out == ℓ)).map fun e => e.q.toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    simp only [shrOutFullFold, FracMap.add_apply, FracMap.single_apply, List.find?_cons]
    by_cases h : e.ℓ_out == ℓ
    · have heq := beq_iff_eq.mp h; subst heq
      have hnone : es.find? (fun e' => e'.ℓ_out == e.ℓ_out) = none :=
        List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
      rw [ih hnd_es, hnone]; simp [optQpAdd]
    · have hne : ℓ ≠ e.ℓ_out := fun he => h (he ▸ beq_self_eq_true _)
      simp [hne, h, ih hnd_es, optQpAdd]

theorem shrExtFullFold_apply_ns {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_ext).Nodup) (ℓ : Loan) :
    shrExtFullFold es ℓ =
      ((es.find? (fun e => e.ρ != staticRegion && e.ℓ_ext == ℓ)).map fun e => e.q.toShrFrac) :=
  shrExtFullFold_apply_static hnd ℓ

theorem shrOutHalfFold_apply_ns {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) (ℓ : Loan) :
    shrOutHalfFold es ℓ = ((es.find? (fun e => e.ℓ_out == ℓ)).map fun e => e.q.half.toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    have hcons : shrOutHalfFold (e :: es) ℓ =
        optQpAdd (FracMap.single e.ℓ_out e.q.half.toShrFrac ℓ) (shrOutHalfFold es ℓ) := rfl
    rw [hcons, List.find?_cons, FracMap.single_apply]
    by_cases h : e.ℓ_out == ℓ
    · have heq := beq_iff_eq.mp h; subst heq
      have hnone : es.find? (fun e' => e'.ℓ_out == e.ℓ_out) = none :=
        List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
      rw [ih hnd_es, hnone]; simp [optQpAdd]
    · have hne : ℓ ≠ e.ℓ_out := fun he => h (he ▸ beq_self_eq_true _)
      rw [ih hnd_es]; simp [hne, h, optQpAdd]

theorem register_param_blocks_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {paramBlocks : List PL.BlockId} {arg_pls : List PL.PLVal} {arg_llbcs : List LLBC.Val}
    (hb_len : paramBlocks.length = arg_pls.length)
    (hl_len : arg_llbcs.length = arg_pls.length) :
    ⊢@{IProp GF}
      PL.Iris.ownBlocks (paramBlocks.zip arg_pls) -∗
      ([∗list] p ∈ arg_pls.zip arg_llbcs,
        ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) -∗
      LLBC.Iris.LUpd γt E ([∗list] q ∈ paramBlocks.zip arg_llbcs, (q.1 ↦var[γt] q.2)) := by
  induction arg_pls generalizing paramBlocks arg_llbcs with
  | nil =>
    cases paramBlocks <;> simp at hb_len
    cases arg_llbcs <;> simp at hl_len
    iintro _ _; iapply LLBC.Iris.LUpd_intro
    simp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons vs pls ih =>
    cases paramBlocks with | nil => simp at hb_len | cons bi bs =>
    cases arg_llbcs with | nil => simp at hl_len | cons v ls =>
    simp only [List.zip_cons_cons, PL.Iris.ownBlocks_cons]
    iintro ⟨Hsz, Hsl, Hbs⟩ ⟨⟨%hisLLBC, Hown⟩, Hrest⟩
    imod (LLBC.Iris.llbcThread_register_block_from_ownVal hisLLBC) $$ Hown Hsz Hsl with Hvar
    imod (ih (Nat.succ.inj hb_len) (Nat.succ.inj hl_len)) $$ Hbs Hrest with Hvars
    iapply LLBC.Iris.LUpd_intro
    iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hvar Hvars

theorem toLLBCTy_toSymbolicTy_eq_ns (t : LLBC.Ty) :
    toLLBCTy (toSymbolicTy t) = t := by
  induction t <;> simp_all [toSymbolicTy, toLLBCTy]

theorem register_bot_blocks_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {localBlocks' : List PL.BlockId} {locals : List (LLBC.Var × LLBC.Ty)}
    (hlen : localBlocks'.length = locals.length) :
    ⊢@{IProp GF}
      PL.Iris.ownBlocks (localBlocks'.zip (locals.map fun p => List.replicate p.2.sizeof .bot)) -∗
      LLBC.Iris.LUpd γt E
        ([∗list] q ∈ locals.zip localBlocks', (q.2 ↦var[γt] .bot (toLLBCTy (toSymbolicTy q.1.2)))) := by
  induction locals generalizing localBlocks' with
  | nil =>
    cases localBlocks' <;> simp at hlen
    iintro _; iapply LLBC.Iris.LUpd_intro
    simp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons p ls ih =>
    cases localBlocks' with | nil => simp at hlen | cons bi bs =>
    simp only [List.map_cons, List.zip_cons_cons, PL.Iris.ownBlocks_cons, List.length_replicate]
    rw [← toLLBCTy_toSymbolicTy_eq_ns p.2]
    iintro ⟨Hsz, Hsl, Hbs⟩
    imod (LLBC.Iris.llbcThread_register_block_bot (τ := toLLBCTy (toSymbolicTy p.2))) $$
      Hsz Hsl with Hvar
    imod (ih (Nat.succ.inj hlen)) $$ Hbs with Hvars
    iapply LLBC.Iris.LUpd_intro
    iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hvar Hvars

theorem shrPool_from_list_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {es : List InitShrLeaf} (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) :
    ([∗list] e ∈ es, optShrTok (GF := GF) γt L S e.ℓ_out
        (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ⊢
      shrTokBag γt L S (shrPoolFracFold es) (es.map InitShrLeaf.ℓ_out) :=
  (list_optShrTok_iff_shrTokBag (GF := GF) (γt := γt) (L := L) (S := S)
    (fun e => (if e.isInParam then e.q.half else e.q).toShrFrac) hnd).1

private theorem foldEnvFrac_set_of_none_aux_ns {Ω : State} (fracs : Ident → FracMap)
    {id : Ident} {v : Val} (f_new : FracMap) (hnone : Ω id = none) :
    foldEnvFrac (Ω.set id v).env (fun id' => if id' == id then f_new else fracs id') =
      FracMap.add f_new (foldEnvFrac Ω.env fracs) := by
  have hnone' : Iris.Std.PartialMap.get? (M := StateF) Ω.env id = none := hnone
  dsimp only [State.set]
  rw [foldEnvFrac_insert _ hnone']
  simp only [beq_self_eq_true, ↓reduceIte]
  congr 1
  refine foldEnvFrac_congr fun id' u' hg => ?_
  have hne : id' ≠ id := fun heq => by rw [heq, hnone'] at hg; cases hg
  simp [hne]

private theorem bindVars_ownIdEntries_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv : Ident → FracMap} {Ω : State}
    {xs : List Var} {bs : List PL.BlockId} {paramShrs : List (List InitShrLeaf)}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    (hnd : xs.Nodup) (hb_len : bs.length = xs.length) (hs_len : paramShrs.length = xs.length)
    (hv_len : paramVals.length = xs.length) (hl_len : arg_llbcs.length = xs.length)
    (hh_len : arg_hvs.length = xs.length)
    (hnone : ∀ x ∈ xs, Ω (.var x) = none)
    (hρ : List.Forall₂ (fun x hv => ρ.lookup? (.prog x) = some hv) xs arg_hvs) :
    ∃ fracsEnv',
      foldEnvFrac (Ω.bindVars (xs.zip paramVals)).env fracsEnv' =
        FracMap.add (shrParamFracFold paramShrs.flatten) (foldEnvFrac Ω.env fracsEnv) ∧
      foldEnvFrac (Ω.bindVars (xs.zip paramVals)).env (fun _ => FracMap.empty) =
        foldEnvFrac Ω.env (fun _ => FracMap.empty) ∧
      (⊢@{IProp GF}
        ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry γt L S S_sym ρ uMap bMap fracsEnv (fun _ => FracMap.empty) id v) -∗
        ([∗list] q ∈ bs.zip arg_llbcs, (q.1 ↦var[γt] q.2)) -∗
        ([∗list] q ∈ paramShrs.zip (paramVals.zip (arg_llbcs.zip arg_hvs)),
          OwnValLoanFrac γt L S ρ (shrParamFracFold q.1) FracMap.empty q.2.1 q.2.2.1 q.2.2.2 S_sym) -∗
        ([∗map] id ↦ v ∈ (Ω.bindVars (xs.zip paramVals)).env,
          OwnIdEntry γt L S S_sym ρ uMap (bindBMap bMap (xs.zip bs)) fracsEnv' (fun _ => FracMap.empty) id v)) := by
  induction xs generalizing bMap fracsEnv Ω bs paramShrs paramVals arg_llbcs arg_hvs with
  | nil =>
    cases paramShrs <;> simp at hs_len
    refine ⟨fracsEnv, ?_, rfl, ?_⟩
    · simp only [List.zip_nil_left, State.bindVars, List.flatten_nil]
      change _ = FracMap.add FracMap.empty _; rw [FracMap.empty_add]
    · simp only [List.zip_nil_left, State.bindVars, bindBMap]
      iintro Henv _ _; iexact Henv
  | cons x xs ih =>
    cases bs with | nil => simp at hb_len | cons bi bs =>
    cases paramShrs with | nil => simp at hs_len | cons sh₀ shs =>
    cases paramVals with | nil => simp at hv_len | cons v₀ vs =>
    cases arg_llbcs with | nil => simp at hl_len | cons vl₀ vls =>
    cases arg_hvs with | nil => simp at hh_len | cons hv₀ hvs =>
    cases hρ with | cons hρ₀ hρ_tl =>
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    let bMap₁ := fun x' => if x' == x then some bi else bMap x'
    let fe₁ := fun id' => if id' == Ident.var x then shrParamFracFold sh₀ else fracsEnv id'
    have hx_none := hnone x (.head _)
    have hnone_xs : ∀ y ∈ xs, (Ω.set (.var x) v₀) (.var y) = none := fun y hy => by
      have hne : Ident.var y ≠ Ident.var x := fun h => hx_not ((by injection h : y = x) ▸ hy)
      rw [State.set_ne _ _ hne]; exact hnone y (.tail _ hy)
    obtain ⟨fe', hfe', hfle', Hstep⟩ := ih (bMap := bMap₁) (fracsEnv := fe₁) (Ω := Ω.set (.var x) v₀)
      hnd_xs (Nat.succ.inj hb_len) (Nat.succ.inj hs_len) (Nat.succ.inj hv_len)
      (Nat.succ.inj hl_len) (Nat.succ.inj hh_len) hnone_xs hρ_tl
    refine ⟨fe', ?_, ?_, ?_⟩
    · simp only [List.zip_cons_cons, State.bindVars, List.flatten_cons]
      rw [hfe', foldEnvFrac_set_of_none_aux_ns fracsEnv (shrParamFracFold sh₀) hx_none,
        shrParamFracFold_append]
      rw [← FracMap.add_assoc, FracMap.add_comm (shrParamFracFold shs.flatten) (shrParamFracFold sh₀),
        FracMap.add_assoc]
    · simp only [List.zip_cons_cons, State.bindVars]
      rw [hfle']
      have := foldEnvFrac_set_of_none_aux_ns (v := v₀) (fun _ => FracMap.empty) FracMap.empty hx_none
      simp only [ite_self] at this
      rw [this, FracMap.empty_add]
    · simp only [List.zip_cons_cons, State.bindVars, bindBMap]
      iintro Henv Hbvs Hlfs
      icases BI.BigSepL.bigSepL_cons.mp $$ Hbvs with ⟨Hbi, Hbvs_tl⟩
      icases BI.BigSepL.bigSepL_cons.mp $$ Hlfs with ⟨Hlf₀, Hlfs_tl⟩
      ihave Henv₁ : ([∗map] id ↦ v ∈ (Ω.set (.var x) v₀).env,
          OwnIdEntry γt L S S_sym ρ uMap bMap₁ fe₁ (fun _ => FracMap.empty) id v) $$ [Henv Hbi Hlf₀]
      · dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert (M := StateF) hx_none).2
        isplitl [Hbi Hlf₀]
        · dsimp only [OwnIdEntry]; unfold OwnVarEntry
          simp only [bMap₁, fe₁, beq_self_eq_true, ↓reduceIte]
          iexists bi, vl₀, hv₀
          isplitl []; · ipureintro; exact ⟨rfl, fun _ => hρ₀⟩
          iframe Hbi Hlf₀
        · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id' u'} hg' => by
            have hg'_s : Ω id' = some u' := hg'
            have hne : id' ≠ .var x := fun heq => by rw [heq, hx_none] at hg'_s; cases hg'_s
            exact (OwnIdEntry.congr_bMap fun x' heq => by
              subst heq; have hne_x : x' ≠ x := fun h => hne (congrArg _ h); simp [bMap₁, hne_x]).trans
              (OwnIdEntry.congr_frac (by simp [fe₁, hne]) rfl)) $$ Henv
      iapply Hstep $$ Henv₁ Hbvs_tl Hlfs_tl

private theorem bindBMap_append_ns (bMap : Var → Option PL.BlockId) (ps₁ ps₂ : List (Var × PL.BlockId)) :
    bindBMap bMap (ps₁ ++ ps₂) = bindBMap (bindBMap bMap ps₁) ps₂ := by
  induction ps₁ generalizing bMap with
  | nil => rfl
  | cons p ps₁ ih => rcases p with ⟨_, _⟩; exact ih _

private theorem bindBMap_not_mem_ns (bMap : Var → Option PL.BlockId) {ps : List (Var × PL.BlockId)}
    {x : Var} (hx : x ∉ ps.map Prod.fst) :
    bindBMap bMap ps x = bMap x := by
  induction ps generalizing bMap with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨y, bi⟩
    have hne : (x == y) = Bool.false := beq_false_of_ne fun h => hx (h ▸ .head _)
    rw [bindBMap, ih _ (fun hm => hx (.tail _ hm))]
    simp [hne]

private theorem bindBMap_eq_lookupVarBlock_ns {ps : List (Var × PL.BlockId)}
    (hnd : (ps.map Prod.fst).Nodup) (x : Var) :
    bindBMap (fun _ => none) ps x = PL.lookupVarBlock ps x := by
  have go : ∀ (bMap : Var → Option PL.BlockId) (qs : List (Var × PL.BlockId)),
      (qs.map Prod.fst).Nodup →
      bindBMap bMap qs x = match PL.lookupVarBlock qs x with
        | some bi => some bi
        | none => bMap x := by
    intro bMap qs hnd_q; induction qs generalizing bMap with
    | nil => rfl
    | cons q qs ih =>
      rcases q with ⟨y, bi⟩
      obtain ⟨hy_not, hnd_qs⟩ := List.nodup_cons.mp hnd_q
      dsimp only [bindBMap, PL.lookupVarBlock]
      by_cases hx : x == y
      · have heq := beq_iff_eq.mp hx; subst heq
        rw [bindBMap_not_mem_ns _ hy_not]; simp
      · rw [ih _ hnd_qs]; simp [hx]
  rw [go _ ps hnd]
  cases PL.lookupVarBlock ps x <;> rfl

theorem bMap_entry_matches_calleeEnv_ns {fd : LLBC.FunDecl}
    {calleeEnv : PL.Iris.VarEnv} {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hnd : ((PL.compileFunDecl fd).params ++
      (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup)
    (hb_len : paramBlocks.length = fd.params.length)
    (hl_len : localBlocks'.length = fd.locals.length)
    (henv : ∀ x, calleeEnv x = PL.lookupVarBlock
      ((PL.compileFunDecl fd).params.zip paramBlocks ++
        ((PL.compileFunDecl fd).retVar, retBlock) ::
          ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x) :
    EnvMatchesBMap (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock) calleeEnv := by
  let fd_sym := toSymbolicFunDecl fd
  intro x bi hbx
  have hcomp_p : (PL.compileFunDecl fd).params = fd_sym.params.map Prod.fst := by
    simp [PL.compileFunDecl, fd_sym, toSymbolicFunDecl, toSymbolicVarTy, List.map_map, Function.comp_def]
  have hcomp_r : (PL.compileFunDecl fd).retVar = fd_sym.retVar := rfl
  have hcomp_l : (PL.compileFunDecl fd).locals.map Prod.fst = fd_sym.locals.map Prod.fst := by
    simp [PL.compileFunDecl, PL.compileVarDecl, fd_sym, toSymbolicFunDecl, toSymbolicVarTy, List.map_map, Function.comp_def]
  have hfst_zip : ∀ {xs : List Var} {bs : List PL.BlockId}, bs.length = xs.length →
      (xs.zip bs).map Prod.fst = xs := by
    intro xs bs hl; induction xs generalizing bs with
    | nil => simp
    | cons y ys ih =>
      cases bs with | nil => simp at hl | cons b bs =>
        simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (y :: ·) (ih (Nat.succ.inj hl))
  have hb_len' : paramBlocks.length = (fd_sym.params.map Prod.fst).length := by simp [fd_sym, toSymbolicFunDecl, hb_len]
  have hl_len' : localBlocks'.length = (fd_sym.locals.map Prod.fst).length := by simp [fd_sym, toSymbolicFunDecl, hl_len]
  rw [hcomp_p, hcomp_r, hcomp_l] at hnd henv
  have hnd_list : (((fd_sym.params.map Prod.fst).zip paramBlocks ++
      (fd_sym.retVar, retBlock) :: (fd_sym.locals.map Prod.fst).zip localBlocks').map Prod.fst).Nodup := by
    simpa [List.map_append, hfst_zip hb_len', hfst_zip hl_len'] using hnd
  rw [henv x, ← bindBMap_eq_lookupVarBlock_ns hnd_list x, bindBMap_append_ns, bindBMap]
  dsimp only [entryBMap] at hbx
  have hret_not_l : fd_sym.retVar ∉ ((fd_sym.locals.map Prod.fst).zip localBlocks').map Prod.fst := by
    rw [hfst_zip hl_len']; simp only [List.nodup_append, List.nodup_cons] at hnd; exact hnd.2.1.1
  have hcomm : ∀ (bm : Var → Option PL.BlockId) (qs : List (Var × PL.BlockId)),
      fd_sym.retVar ∉ qs.map Prod.fst →
      bindBMap (fun y => if y == fd_sym.retVar then some retBlock else bm y) qs x =
        if x == fd_sym.retVar then some retBlock else bindBMap bm qs x := by
    intro bm qs hnot; induction qs generalizing bm with
    | nil => rfl
    | cons q qs ih =>
      rcases q with ⟨y, b⟩
      have hy_ne : y ≠ fd_sym.retVar := fun h => hnot (h ▸ .head _)
      simp only [bindBMap]
      have hfn : (fun x' => if x' == y then some b else if x' == fd_sym.retVar then some retBlock else bm x') =
          (fun x' => if x' == fd_sym.retVar then some retBlock else if x' == y then some b else bm x') := by
        funext x'
        by_cases hr : x' == fd_sym.retVar
        · have heq := beq_iff_eq.mp hr; subst heq
          have hny : (fd_sym.retVar == y) = Bool.false := beq_false_of_ne hy_ne.symm
          simp [hny]
        · simp [hr]
      rw [hfn, ih _ (fun hm => hnot (.tail _ hm))]
  rw [hcomm _ _ hret_not_l, hbx]

/-- Register a fresh `.bot τ` variable block into `OwnStateNested`. -/
theorem OwnStateNested.register_block_bot {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF} {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap}
    {ls_pool : List LLBCSharp.Loan} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {x : LLBCSharp.Var} {bi : PL.BlockId} (τ : LLBCSharp.Ty)
    (hx : Ω (.var x) = none) (hu : Ω.UniqueLoanShr) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
    (bi ↦var[γt] .bot (toLLBCTy τ)) -∗
    OwnStateNested γt M L S S_sym uMap
      (fun x' => if x' == x then some bi else bMap x') ctx
      (fun id' => if id' == .var x then FracMap.empty else fracsEnv id')
      (fun id' => if id' == .var x then FracMap.empty else loanFracsEnv id')
      fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext (Ω.set (.var x) (.bot τ)) ρ := by
  let bMap' := fun x' => if x' == x then some bi else bMap x'
  let fracsEnv' := fun id' => if id' == LLBCSharp.Ident.var x then FracMap.empty else fracsEnv id'
  let loanFracsEnv' := fun id' => if id' == LLBCSharp.Ident.var x then FracMap.empty else loanFracsEnv id'
  let Ω' := Ω.set (.var x) (.bot τ)
  have hfe : foldEnvFrac Ω'.env fracsEnv' = foldEnvFrac Ω.env fracsEnv := by
    rw [foldEnvFrac_set_of_none_aux_ns fracsEnv FracMap.empty hx, FracMap.empty_add]
  have hfle : foldEnvFrac Ω'.env loanFracsEnv' = foldEnvFrac Ω.env loanFracsEnv := by
    rw [foldEnvFrac_set_of_none_aux_ns loanFracsEnv FracMap.empty hx, FracMap.empty_add]
  have hfind : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := fun ℓ =>
    LLBCSharp.State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ)
      (fun _ hw => by rw [hx] at hw; cases hw) rfl
  have hcls : ∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := fun ℓ => by
    refine ⟨?_, ?_⟩
    · rintro (⟨id', u', hg, hc⟩ | hA)
      · rw [LLBCSharp.State.set_apply] at hg; split at hg
        · cases hg; simp [LLBCSharp.Val.containsLoanShr] at hc
        · exact Or.inl ⟨id', u', hg, hc⟩
      · exact Or.inr hA
    · rintro (⟨id', u', hg, hc⟩ | hA)
      · have hne : id' ≠ .var x := fun heq => by rw [heq, hx] at hg; cases hg
        exact Or.inl ⟨id', u', by rw [LLBCSharp.State.set_ne _ _ hne, hg], hc⟩
      · exact Or.inr hA
  have hcl : ∀ ℓ, Ω.containsLoan ℓ → Ω'.containsLoan ℓ := by
    rintro ℓ (⟨id', u', hg, hc⟩ | hA)
    · have hne : id' ≠ .var x := fun heq => by rw [heq, hx] at hg; cases hg
      exact Or.inl ⟨id', u', by rw [LLBCSharp.State.set_ne _ _ hne, hg], hc⟩
    · exact Or.inr hA
  have hclm : ∀ ℓ, Ω'.containsLoanMut ℓ → Ω.containsLoanMut ℓ := by
    rintro ℓ (⟨id', u', hg, hc⟩ | hA)
    · rw [LLBCSharp.State.set_apply] at hg; split at hg
      · cases hg; simp [LLBCSharp.Val.containsLoanMut] at hc
      · exact Or.inl ⟨id', u', hg, hc⟩
    · exact Or.inr hA
  have hcbr : ∀ ℓ, Ω.containsBorrowShrRes ℓ → Ω'.containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id', u', hg, hc⟩ | hA)
    · have hne : id' ≠ .var x := fun heq => by rw [heq, hx] at hg; cases hg
      exact Or.inl ⟨id', u', by rw [LLBCSharp.State.set_ne _ _ hne, hg], hc⟩
    · exact Or.inr hA
  have hsb_perm : (stateValSymBs Ω').Perm (stateValSymBs Ω) := by
    dsimp only [Ω', LLBCSharp.State.set, stateValSymBs]
    have h1 := stateEnvSymBs_insert (v := LLBCSharp.Val.bot τ) hx
    simp only [valAllSymBs, List.nil_append] at h1
    exact List.Perm.append_right _ h1
  unfold OwnStateNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedge_wf⟩, Henv, Habs, Hpool, Hsb⟩ Hbi
  iexists edges
  isplitl []
  · ipureintro
    have hft : FracMap.add f_pool (FracMap.add (foldEnvFrac Ω'.env fracsEnv') (foldAbsFrac Ω'.abs fracsAbsOut)) =
        FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) := by
      rw [hfe]; rfl
    refine ⟨⟨hnd, hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_some σ (hsb_perm.subset hm), hproj_some, hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hcls ℓ).mp hc),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext, hdag⟩, hedge_wf⟩
    · rintro ℓ ⟨id', u', hg, hc⟩
      rw [hft, hfle]; apply hshr_e
      rw [LLBCSharp.State.set_apply] at hg; split at hg
      · cases hg; simp [LLBCSharp.Val.containsLoanShr] at hc
      · exact ⟨id', u', hg, hc⟩
    · intro ℓ A hA hc; rw [hft]; exact hshr_a ℓ A hA hc
    · intro ℓ q hq
      obtain ⟨h1, h2, h3⟩ := hqt ℓ q hq
      exact ⟨hcbr ℓ h1, fun hc => h2 ((hcls ℓ).mp hc), by rw [hft]; exact h3⟩
    · intro ℓ hs; apply hS ℓ; rwa [← hft]
    · intro ℓ v_shr hf; exact hval ℓ v_shr (by rw [← hfind ℓ]; exact hf)
    · exact hagree.congr_state (fun ℓ _ _ => hfind ℓ) (fun ℓ _ => hfind ℓ)
    · intro ℓ ℓ_pl hLe
      obtain ⟨h1, h2, h3, h4⟩ := hL_ext ℓ ℓ_pl hLe
      exact ⟨hcl ℓ h1, fun hc => h2 ((hcls ℓ).mp hc), fun hc => h3 (hclm ℓ hc), h4⟩
  isplitl [Henv Hbi]
  · dsimp only [Ω', LLBCSharp.State.set]
    iapply (BI.BigSepM.bigSepM_insert (M := StateF) hx).2
    isplitl [Hbi]
    · dsimp only [OwnIdEntry]; unfold OwnVarEntry
      iexists bi, .bot (toLLBCTy τ), .lit .unit
      isplitl []
      · ipureintro; exact ⟨by simp, fun hbot => by simp [LLBCSharp.Val.isBot] at hbot⟩
      · simp only [beq_self_eq_true, ↓reduceIte, OwnValLoanFrac]
        iframe Hbi; ipureintro; exact ⟨toLLBCTy τ, rfl, sizeof_toLLBCTy τ, trivial, trivial⟩
    · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id' u'} hg' => by
        have hg'_s : Ω id' = some u' := hg'
        have hne : id' ≠ .var x := fun heq => by rw [heq, hx] at hg'_s; cases hg'_s
        exact (OwnIdEntry.congr_bMap fun x' heq => by
          subst heq; have hne_x : x' ≠ x := fun h => hne (congrArg _ h); simp [hne_x]).trans
          (OwnIdEntry.congr_frac (by simp [hne]) (by simp [hne]))) $$ Henv
  isplitl [Habs]; · dsimp only [Ω', LLBCSharp.State.set]; iexact Habs
  isplitl [Hpool]; · iexact Hpool
  · iapply (symRawShrBagOf_perm hsb_perm.symm).mp; iexact Hsb

private theorem ownStateNested_register_bot_list {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {Ω : State} {ρ : SemEnv Eff}
    {locals : List (Var × Ty)} {bs : List PL.BlockId}
    (hlen : bs.length = locals.length) (hnd : (locals.map Prod.fst).Nodup)
    (hnone : ∀ p ∈ locals, Ω (.var p.1) = none) (hu : Ω.UniqueLoanShr) :
    ∃ fracsEnv' loanFracsEnv',
      ⊢@{IProp GF} OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
        ([∗list] q ∈ locals.zip bs, (q.2 ↦var[γt] .bot (toLLBCTy q.1.2))) -∗
        OwnStateNested γt M L S S_sym uMap (bindBMap bMap ((locals.map Prod.fst).zip bs)) ctx
          fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
          (Ω.bindBotVars locals) ρ := by
  induction locals generalizing bMap fracsEnv loanFracsEnv Ω bs with
  | nil =>
    cases bs <;> simp at hlen
    exact ⟨fracsEnv, loanFracsEnv, by
      simp only [List.map_nil, List.zip_nil_left, bindBMap, State.bindBotVars]
      iintro H _; iexact H⟩
  | cons p ls ih =>
    cases bs with | nil => simp at hlen | cons bi bs =>
    rcases p with ⟨x, τ⟩
    obtain ⟨hx_not, hnd_ls⟩ := List.nodup_cons.mp hnd
    have hnone_ls : ∀ q ∈ ls, (Ω.set (.var x) (.bot τ)) (.var q.1) = none := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun h =>
        hx_not ((by injection h : q.1 = x) ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [State.set_ne _ _ hne]; exact hnone q (.tail _ hq)
    have hu' : (Ω.set (.var x) (.bot τ)).UniqueLoanShr := fun ℓ => (hu ℓ).of_set_zero_general _ rfl
    obtain ⟨fe'', lfe'', Hstep⟩ := ih (bMap := fun x' => if x' == x then some bi else bMap x')
      (fracsEnv := fun id' => if id' == .var x then FracMap.empty else fracsEnv id')
      (loanFracsEnv := fun id' => if id' == .var x then FracMap.empty else loanFracsEnv id')
      (Nat.succ.inj hlen) hnd_ls hnone_ls hu'
    refine ⟨fe'', lfe'', ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, bindBMap, State.bindBotVars]
    iintro Hst Hlist
    icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hbi, Hbs⟩
    ihave Hst₁ := OwnStateNested.register_block_bot τ (hnone (x, τ) (.head _)) hu $$ Hst Hbi
    iapply Hstep $$ Hst₁ Hbs

theorem tyMatchesLLBC_dataValHasTy_ns {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch xs (llbcShrLeaves τ v_llbc hv)) :
    DataValHasTy hv (eraseTyData τ) := by
  induction htm generalizing xs with
  | plain _ hp => exact hp.valHasType
  | pair _ _ ih₀ ih₁ =>
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, _, hsm₀, hsm₁⟩ := hsm.split_append
    exact .pair (ih₀ hsm₀) (ih₁ hsm₁)
  | left _ _ ih => exact .inl (ih hsm)
  | right _ _ ih => exact .inr (ih hsm)
  | @adt s s_llbc _ _ _ _ heq hmv _ => cases heq; exact .adt rfl hmv
  | «mut» _ hp => exact hp.valHasType
  | mutProj _ _ hs => exact hs.valHasType
  | @shr ρ τ₀ ℓ hv₀ hnb =>
    dsimp only [llbcShrLeaves] at hsm
    cases xs with
    | nil => simp at hsm
    | cons x xs_rest =>
      rcases x with ⟨r_x, ℓ_pl, q, u_pl⟩
      rw [ShrTokMatch_cons_cons] at hsm
      have hxt := hsm.2.2.1
      simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hxt
      exact hxt.valHasType
  | shrProj _ _ hty => exact hty

theorem forall₂_dataValHasTy_of_tyMatchesLLBC_ns
    {ps : List (Var × Ty)} {vls : List LLBC.Val} {hvs : List DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hlen_l : vls.length = ps.length) (hlen_h : hvs.length = ps.length)
    (htm : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps (vls.zip hvs))
    (hsm : ShrTokMatch xs ((ps.zip (vls.zip hvs)).flatMap fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2)) :
    List.Forall₂ (fun τ dv => DataValHasTy dv (eraseTyData τ)) (ps.map Prod.snd) hvs := by
  induction ps generalizing vls hvs xs with
  | nil => cases hvs with | nil => exact .nil | cons _ _ => simp at hlen_h
  | cons p ps ih =>
    cases vls with | nil => simp at hlen_l | cons vl vls =>
    cases hvs with | nil => simp at hlen_h | cons hv hvs =>
    cases htm with | cons htm₀ htm₁ =>
    simp only [List.zip_cons_cons, List.flatMap_cons] at hsm
    obtain ⟨xs₀, xs₁, _, hsm₀, hsm₁⟩ := hsm.split_append
    exact .cons (tyMatchesLLBC_dataValHasTy_ns htm₀ hsm₀)
      (ih (Nat.succ.inj hlen_l) (Nat.succ.inj hlen_h) htm₁ hsm₁)

private theorem initSymState_eq_pushAbs_first_ns (fd : FunDecl) (paramVals : List Val)
    (A_in : List RegionAbs) :
    fd.initSymState paramVals A_in =
      ((((State.empty.pushAbsList A_in).bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars
        fd.locals).set (.var fd.retVar) (.bot fd.retTy)) := by
  have push_set : ∀ (Ω : State) (id : Ident) (v : Val),
      (Ω.set id v).pushAbsList A_in = (Ω.pushAbsList A_in).set id v := fun _ _ _ => rfl
  have push_bv : ∀ (Ω : State) (ps : List (Var × Val)),
      (Ω.bindVars ps).pushAbsList A_in = (Ω.pushAbsList A_in).bindVars ps := by
    intro Ω ps; induction ps generalizing Ω with
    | nil => rfl
    | cons p ps ih => rcases p with ⟨x, v⟩; exact ih (Ω.set (.var x) v)
  have push_bb : ∀ (Ω : State) (ls : List (Var × Ty)),
      (Ω.bindBotVars ls).pushAbsList A_in = (Ω.pushAbsList A_in).bindBotVars ls := by
    intro Ω ls; induction ls generalizing Ω with
    | nil => rfl
    | cons p ls ih => rcases p with ⟨x, τ⟩; exact ih (Ω.set (.var x) (.bot τ))
  dsimp only [FunDecl.initSymState]
  rw [push_set, push_bb, push_bv]

private theorem bindVars_apply_of_mem_nodup_ns (Ω : State) :
    ∀ {ps : List (Var × Val)}, (ps.map Prod.fst).Nodup →
      ∀ p ∈ ps, (Ω.bindVars ps) (.var p.1) = some p.2
  | [], _, _, hp => nomatch hp
  | (x, v) :: ps, hnd, p, hp => by
    obtain ⟨hx_not, hnd_ps⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with rfl | htl
    · rw [State.bindVars, State.bindVars_apply_of_not_mem _ _ fun r hr heq => by
        injection heq with h'; exact hx_not (h' ▸ List.mem_map_of_mem hr)]
      exact State.set_self _ _ _
    · exact bindVars_apply_of_mem_nodup_ns (Ω.set (.var x) v) hnd_ps p htl

private theorem symRawShrBagOf_of_shared_nil_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {σs : List SymId}, (∀ σ ∈ σs, ∃ u, S_sym σ = some (.shared u [])) →
      ⊢@{IProp GF} symRawShrBagOf γt S_sym σs
  | [], _ => .rfl
  | σ :: σs, h => by
    obtain ⟨u, hu⟩ := h σ (.head _)
    dsimp only [symRawShrBagOf]
    rw [hu]
    dsimp only [SymReal.shrOrig, symRawShrTokBag]
    iintro
    isplitl []
    · ipureintro; trivial
    · iapply symRawShrBagOf_of_shared_nil_ns (hlc := hlc) (GF := GF) (γt := γt) (S_sym := S_sym)
        fun s hs => h s (.tail _ hs)

private theorem valAllSymBs_count_le_ns (σ : SymId) : ∀ v : Val, (valAllSymBs v).count σ ≤ v.countSym σ
  | .symB σ' _ => by
    simp only [valAllSymBs, Val.countSym, List.count_singleton]
    by_cases h : σ == σ'
    · rw [beq_iff_eq.mp h]; simp
    · have hne : σ' ≠ σ := fun heq => h (beq_iff_eq.mpr heq.symm)
      have hne' : (σ' == σ) = Bool.false := beq_false_of_ne hne
      simp [hne', h]
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => by
    simp [valAllSymBs, Val.countSym]
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valAllSymBs_count_le_ns σ v
  | .pair v₀ v₁ => by
    simp only [valAllSymBs, Val.countSym, List.count_append]
    have h0 := valAllSymBs_count_le_ns σ v₀
    have h1 := valAllSymBs_count_le_ns σ v₁
    omega

private theorem flatMap_valAllSymBs_count_le_ns (σ : SymId) :
    ∀ vs : List Val, (vs.flatMap valAllSymBs).count σ ≤ listSumCnt (Val.countSym σ) vs
  | [] => Nat.le_refl 0
  | v :: vs => by
    simp only [List.flatMap_cons, List.count_append, listSumCnt, List.map_cons, List.sum_cons]
    have h0 := valAllSymBs_count_le_ns σ v
    have h1 := flatMap_valAllSymBs_count_le_ns σ vs
    dsimp only [listSumCnt] at h1
    omega

private theorem abs_valAllSymBs_count_le_ns (σ : SymId) :
    ∀ As : List RegionAbs, (As.flatMap fun A => A.vals.flatMap valAllSymBs).count σ ≤ absSumCnt (Val.countSym σ) As
  | [] => Nat.le_refl 0
  | A :: As => by
    simp only [List.flatMap_cons, List.count_append, absSumCnt, List.map_cons, List.sum_cons]
    have h0 := flatMap_valAllSymBs_count_le_ns σ A.vals
    have h1 := abs_valAllSymBs_count_le_ns σ As
    dsimp only [absSumCnt] at h1
    omega

private theorem stateEnvSymBs_bindVars_perm_ns (Ω : State) :
    ∀ ps : List (Var × Val), (ps.map Prod.fst).Nodup → (∀ p ∈ ps, Ω (.var p.1) = none) →
      (stateEnvSymBs (Ω.bindVars ps).env).Perm ((ps.map Prod.snd).flatMap valAllSymBs ++ stateEnvSymBs Ω.env)
  | [], _, _ => .refl _
  | (x, v) :: ps, hnd, hnone => by
    obtain ⟨hx_not, hnd_ps⟩ := List.nodup_cons.mp hnd
    have hnone_ps : ∀ q ∈ ps, (Ω.set (.var x) v) (.var q.1) = none := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun heq => by
        injection heq with h'; exact hx_not (List.mem_map.mpr ⟨q, hq, h'⟩)
      rw [State.set_ne _ _ hne]; exact hnone q (.tail _ hq)
    have h1 := stateEnvSymBs_bindVars_perm_ns (Ω.set (.var x) v) ps hnd_ps hnone_ps
    have h2 : (stateEnvSymBs (Ω.set (.var x) v).env).Perm (valAllSymBs v ++ stateEnvSymBs Ω.env) :=
      stateEnvSymBs_insert (env := Ω.env) (id := .var x) (v := v) (hnone (x, v) (.head _))
    refine h1.trans ((List.Perm.append_left _ h2).trans ?_)
    simp only [List.map_cons, List.flatMap_cons]
    rw [List.perm_iff_count]; intro σ; simp only [List.count_append]; omega

private theorem nodup_of_count_le_one_ns {α : Type _} [DecidableEq α] :
    ∀ {l : List α}, (∀ x, l.count x ≤ 1) → l.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    have hx := h x; rw [List.count_cons_self] at hx
    have h0 : xs.count x = 0 := by omega
    rw [List.nodup_cons]
    exact ⟨List.count_eq_zero.mp h0, nodup_of_count_le_one_ns fun y => by
      have hy := h y; rw [List.count_cons] at hy; split at hy <;> omega⟩

/-- Common Stage 1a/1b entry builder: given `OwnAbsListNested ... A_in` and leaf maps,
    constructs `OwnStateNested` on `Ω_p = (State.empty.pushAbsList A_in).bindVars ...`
    together with `Ω_p.UniqueLoanShr`. -/
theorem initSym_ownStateNested_from_abs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd : FunDecl} {paramVals : List Val} {A_in : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    {ctx : NestedResCtx GF} {S_sym : SymCtx} {ρ₀ : SemEnv Eff}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {paramBlocks : List PL.BlockId}
    (hall_abs : (A_in.map RegionAbs.absId).Nodup)
    (hu₀ : (fd.initSymState paramVals A_in).UniqueLoanShr)
    (hunique_sym₀ : (fd.initSymState paramVals A_in).UniqueSym)
    (hnd_vars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    (hv_len : paramVals.length = fd.params.length)
    (hb_len : paramBlocks.length = fd.params.length)
    (hs_len : paramShrs.length = fd.params.length)
    (hl_len : arg_llbcs.length = fd.params.length)
    (hh_len : arg_hvs.length = fd.params.length)
    (hsym_ρ : ∀ s ∈ syms, ρ₀.getVar (.sym s.σ) = some s.hv)
    (hpar_ρ : List.Forall₂ (fun x hv => ρ₀.getVar (.prog x) = some hv) (fd.params.map Prod.fst) arg_hvs)
    (hS_param : ∀ b ∈ symBs, S_sym b.σ = some b.real)
    (hprojs_some : ∀ A ∈ A_in, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hshrs_out_nd : (paramShrs.flatten.map InitShrLeaf.ℓ_out).Nodup)
    (hshrs_ext_nd : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_eo : ∀ e ∈ paramShrs.flatten, ∀ e' ∈ paramShrs.flatten, e.ℓ_ext ≠ e'.ℓ_out)
    (hmap_m : ∀ m ∈ muts, initLoanMap muts paramShrs.flatten m.ℓ_out = m.ℓ_pl ∧
      (m.ρ ≠ staticRegion →
        initLoanMap muts paramShrs.flatten m.ℓ_ext = m.ℓ_pl ∧
        initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl))
    (hmap_s : ∀ e ∈ paramShrs.flatten, initLoanMap muts paramShrs.flatten e.ℓ_out = e.ℓ_pl ∧
      initShrCtxStatic paramShrs.flatten e.ℓ_out = some (e.u_pl, e.hv) ∧
      (e.ρ ≠ staticRegion →
        initLoanMap muts paramShrs.flatten e.ℓ_ext = e.ℓ_pl ∧
        initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl ∧
        initShrCtxStatic paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) ∧
        initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv)))
    (hshr_match : ∀ e ∈ paramShrs.flatten,
      if e.isUnfolded then
        e.τ.hasBorrows = Bool.true ∧ e.τ.canUnfoldShared = Bool.true ∧
          TyMatchesLLBC e.τ e.u_pl e.hv ∧ e.u_pl.sizeof = e.τ.sizeof ∧
          UnfoldedValMatch syms paramShrs.flatten e.τ e.v_in e.u_pl e.hv
      else
        e.v_in = Val.mkSym e.σ e.τ ∧
          e.τ.flatMut = Bool.true ∧ e.τ.noRefInRef = Bool.true ∧ e.u_pl.sizeof = e.τ.sizeof ∧
          (e.σ, e.τ, e.hv) ∈ syms.map (fun s => (s.σ, s.τ, s.hv)) ∧
          (if e.τ.hasBorrows = Bool.true then
            SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
              ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
          else ShrPlainValTy e.τ e.u_pl e.hv))
    (hval_no_ls : ∀ v ∈ paramVals, ∀ ℓ, v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false)
    (hval_no_fsl : ∀ v ∈ paramVals, ∀ ℓ, v.findSharedLoan? ℓ = none)
    (habs_ls_mem : ∀ A ∈ A_in, ∀ ℓ, A.containsLoanShr ℓ = Bool.true → ∃ e ∈ paramShrs.flatten, e.ℓ_out = ℓ)
    (habs_fsl_inv : ∀ ℓ w, A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ e ∈ paramShrs.flatten, e.ℓ_out = ℓ ∧ w = e.v_in)
    (habs_fsl_out : ∀ e ∈ paramShrs.flatten,
      A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in)
    (habs_mut_ext : ∀ m ∈ muts, m.ρ ≠ staticRegion → ∃ A ∈ A_in, Val.borrowMut m.ℓ_ext (.ignored m.τ) ∈ A.vals ∧
      (∀ B ∈ A_in, B.containsLoanShr m.ℓ_ext = Bool.false ∧ B.containsLoanMut m.ℓ_ext = Bool.false))
    (habs_shr_ext : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → ∃ A ∈ A_in, Val.borrowShr e.ℓ_ext e.τ ∈ A.vals ∧
      (∀ B ∈ A_in, B.containsLoanShr e.ℓ_ext = Bool.false ∧ B.containsLoanMut e.ℓ_ext = Bool.false))
    (hfrac_req : ∀ ℓ A, A ∈ A_in → A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (FracMap.add (shrPoolFracFold paramShrs.flatten)
          (FracMap.add (shrParamFracFold paramShrs.flatten) (shrExtFullFold paramShrs.flatten)) ℓ))
    (hfold_out : foldAbsFrac A_in fracsAbsOut = shrExtFullFold paramShrs.flatten)
    (hvalAllSymBs_perm : (paramVals.flatMap (fun v => valAllSymBs (v.expandShrLoans A_in))).Perm
      (symBs.map InitSymBLeaf.σ))
    (hA_symB_ex : ∀ σ ∈ (A_in.flatMap fun A => A.vals.flatMap valAllSymBs),
      ∃ u, S_sym σ = some (.shared u []))
    (halloc : rawShrTokBag (GF := GF) γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
      ([∗list] q ∈ paramShrs.zip (paramVals.zip (arg_llbcs.zip arg_hvs)),
        OwnValLoanFrac γt (initLoanMap muts paramShrs.flatten) (initShrCtxStatic paramShrs.flatten)
          ρ₀.vars (shrParamFracFold q.1) FracMap.empty q.2.1 q.2.2.1 q.2.2.2 S_sym) ∗
      ([∗list] e ∈ paramShrs.flatten,
        optShrTok γt (initLoanMap muts paramShrs.flatten) (initShrCtxStatic paramShrs.flatten) e.ℓ_out
          (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
      symRawShrBagOf γt S_sym (paramVals.flatMap valAllSymBs))
    (hdag : ∀ P ∈ A_in,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ A_in, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers) :
    let shrs := paramShrs.flatten
    let Ω_p := (State.empty.pushAbsList A_in).bindVars ((fd.params.map Prod.fst).zip paramVals)
    Ω_p.UniqueLoanShr ∧
    ∃ fe_p,
      ⊢@{IProp GF}
        ([∗list] q ∈ paramBlocks.zip arg_llbcs, (q.1 ↦var[γt] q.2)) -∗
        rawShrTokBag γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
        OwnAbsListNested (GF := GF) γt E (initLoanMap muts shrs) (initShrCtxStatic shrs) S_sym ρ₀ ctx
          fracsAbsReq fracsAbsOut A_in -∗
        OwnStateNested (GF := GF) γt E (initLoanMap muts shrs) (initShrCtxStatic shrs) S_sym
          (fun _ => none) (bindBMap (fun _ => none) ((fd.params.map Prod.fst).zip paramBlocks))
          ctx fe_p (fun _ => FracMap.empty) fracsAbsReq fracsAbsOut
          (shrPoolFracFold shrs) (shrExtFullFold shrs) (shrs.map InitShrLeaf.ℓ_out)
          (initLoanExt muts shrs) (initShrExt shrs) Ω_p ρ₀ := by
  intro shrs Ω_p
  have hnd_p : (fd.params.map Prod.fst).Nodup := by
    simp only [List.nodup_cons, List.nodup_append] at hnd_vars; exact hnd_vars.2.1
  have hΩp_abs : Ω_p.abs = A_in := by simp [Ω_p, State.pushAbsList, State.empty]
  have hΩ₀_abs : (fd.initSymState paramVals A_in).abs = A_in := FunDecl.initSymState_abs fd paramVals A_in
  have hΩp_env_mem : ∀ {id v}, Ω_p id = some v → v ∈ paramVals := by
    have go : ∀ (Ω : State) (ps : List (Var × Val)),
        (∀ id v, Ω id = some v → v ∈ paramVals) → (∀ p ∈ ps, p.2 ∈ paramVals) →
        ∀ id v, (Ω.bindVars ps) id = some v → v ∈ paramVals := by
      intro Ω ps hΩ hps; induction ps generalizing Ω with
      | nil => exact hΩ
      | cons p ps ih =>
        rcases p with ⟨x, u⟩
        refine ih (Ω.set (.var x) u) (fun id' w' hg' => ?_) (fun q hq => hps q (.tail _ hq))
        by_cases hx : id' = .var x
        · subst hx; rw [State.set_self] at hg'; cases hg'; exact hps (x, u) (.head _)
        · rw [State.set_ne _ _ hx] at hg'; exact hΩ id' w' hg'
    intro id v hg
    exact go (State.empty.pushAbsList A_in) _
      (fun _ _ h => by simp [State.pushAbsList_apply, State.empty_apply] at h)
      (fun p hp => (List.of_mem_zip hp).2) id v hg
  have hu_p : Ω_p.UniqueLoanShr := fun ℓ => by
    have hcz : ∀ (w : Val), w.containsLoanShr ℓ = Bool.false → w.countLoanShr ℓ = 0 := by
      intro w hw; induction w with
      | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
      | left a _ ih | right a _ ih | borrowMut _ a ih => exact ih hw
      | pair a b iha ihb =>
        simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hw; simp [Val.countLoanShr, iha hw.1, ihb hw.2]
      | loanShr _ a ih =>
        simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hw; simp [Val.countLoanShr, hw.1, ih hw.2]
    have hu_eq : ∀ {id v}, Ω_p id = some v → v.countLoanShr ℓ = 0 :=
      fun hg => hcz _ (hval_no_ls _ (hΩp_env_mem hg) ℓ).1
    have habs_le : absSumCnt (Val.countLoanShr ℓ) Ω_p.abs ≤ 1 := by
      rw [hΩp_abs, ← hΩ₀_abs]; exact (hu₀ ℓ).2.2.1
    exact ⟨fun id v hg => by rw [hu_eq hg]; omega, fun _ id₂ _ v₂ _ _ h₂ _ => hu_eq h₂,
      habs_le, fun ⟨⟨id, v, hg, hp⟩, _⟩ => by rw [hu_eq hg] at hp; omega⟩
  refine ⟨hu_p, ?_⟩
  obtain ⟨fe_p, hfe_p, _, Henv_own⟩ := bindVars_ownIdEntries_ns (GF := GF) (γt := γt)
    (L := initLoanMap muts shrs) (S := initShrCtxStatic shrs) (S_sym := S_sym) (ρ := ρ₀.vars)
    (uMap := fun _ => none) (bMap := fun _ => none) (fracsEnv := fun _ => FracMap.empty)
    (Ω := State.empty.pushAbsList A_in) hnd_p (by simpa using hb_len)
    (by simpa using hs_len) (by simpa using hv_len) (by simpa using hl_len)
    (by simpa using hh_len) (fun _ _ => rfl) hpar_ρ
  have hfe_empty : foldEnvFrac (State.empty.pushAbsList A_in).env (fun _ => FracMap.empty) = FracMap.empty := rfl
  rw [hfe_empty, FracMap.add_empty] at hfe_p
  have hps_nd : (((fd.params.map Prod.fst).zip paramVals).map Prod.fst).Nodup := by
    have : ∀ {xs : List Var} {vs : List Val}, xs.length = vs.length → (xs.zip vs).map Prod.fst = xs := by
      intro xs vs hl; induction xs generalizing vs with
      | nil => simp
      | cons x xs ih => cases vs with | nil => simp at hl | cons v vs => simp [ih (Nat.succ.inj hl)]
    rw [this (by simp [hv_len])]; exact hnd_p
  have hps_snd : (((fd.params.map Prod.fst).zip paramVals).map Prod.snd) = paramVals := by
    simpa using zip_map_snd_eq (by simp [hv_len]) id
  have hperm_env_sb : (stateEnvSymBs Ω_p.env).Perm (paramVals.flatMap valAllSymBs) := by
    have h1 := stateEnvSymBs_bindVars_perm_ns (State.empty.pushAbsList A_in)
      ((fd.params.map Prod.fst).zip paramVals) hps_nd (fun p _ => rfl)
    have h2 : stateEnvSymBs (State.empty.pushAbsList A_in).env = [] := rfl
    rw [h2, List.append_nil, hps_snd] at h1; exact h1
  have hsb_nd : (stateValSymBs Ω_p).Nodup := by
    refine nodup_of_count_le_one_ns fun σ => ?_
    dsimp only [stateValSymBs]
    rw [List.count_append, List.perm_iff_count.mp hperm_env_sb σ, hΩp_abs, ← hΩ₀_abs]
    have hps_get : ∀ p ∈ (fd.params.map Prod.fst).zip paramVals,
        (fd.initSymState paramVals A_in) (.var p.1) = some p.2 := fun p hp => by
      have hp_mem : p.1 ∈ fd.params.map Prod.fst := (List.of_mem_zip hp).1
      obtain ⟨hnd_r, _, _, hdisj_pl⟩ := by
        simpa only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] using hnd_vars
      have hne_r : Ident.var p.1 ≠ Ident.var fd.retVar := fun h => by
        injection h with h'; exact hnd_r.1 (h'.symm ▸ hp_mem)
      have hnl : ∀ q ∈ fd.locals, Ident.var q.1 ≠ Ident.var p.1 := fun q hq h => by
        injection h with h'; exact hdisj_pl p.1 hp_mem q.1 (List.mem_map_of_mem hq) h'.symm
      rw [initSymState_eq_pushAbs_first_ns]
      rw [State.set_ne _ _ hne_r, State.bindBotVars_apply_of_not_mem _ _ fun q hq h => hnl q hq h.symm]
      exact bindVars_apply_of_mem_nodup_ns (State.empty.pushAbsList A_in) hps_nd p hp
    have hamo := atMostOneSym_iff.mp (hunique_sym₀ σ)
    rcases hamo with ⟨hcnt, hpair, _, hcross⟩
    have hmem_pos : ∀ {qs : List (Var × Val)},
        (∀ p ∈ qs, (fd.initSymState paramVals A_in) (.var p.1) = some p.2) →
        1 ≤ listSumCnt (Val.countSym σ) (qs.map Prod.snd) →
        ∃ r ∈ qs, (fd.initSymState paramVals A_in) (.var r.1) = some r.2 ∧ 1 ≤ r.2.countSym σ := by
      intro qs hget_qs hpos; induction qs with
      | nil => simp [listSumCnt] at hpos
      | cons z zs ihz =>
        simp only [List.map_cons, listSumCnt, List.sum_cons] at hpos
        by_cases hz : 1 ≤ z.2.countSym σ
        · exact ⟨z, .head _, hget_qs z (.head _), hz⟩
        · obtain ⟨r, hr, hg_r, hp_r⟩ := ihz (fun a ha => hget_qs a (.tail _ ha)) (by dsimp only [listSumCnt] at *; omega)
          exact ⟨r, .tail _ hr, hg_r, hp_r⟩
    have hsum_le : ∀ {ps : List (Var × Val)}, (ps.map Prod.fst).Nodup →
        (∀ p ∈ ps, (fd.initSymState paramVals A_in) (.var p.1) = some p.2) →
        listSumCnt (Val.countSym σ) (ps.map Prod.snd) ≤ 1 ∧
        (1 ≤ listSumCnt (Val.countSym σ) (ps.map Prod.snd) →
          ∃ id v, (fd.initSymState paramVals A_in) id = some v ∧ 1 ≤ v.countSym σ) := by
      intro ps hnd_ps hget_ps; induction ps with
      | nil => exact ⟨Nat.zero_le _, fun h => by simp [listSumCnt] at h⟩
      | cons q qs ih =>
        obtain ⟨hq_not, hnd_qs⟩ := List.nodup_cons.mp hnd_ps
        obtain ⟨ih_le, ih_ex⟩ := ih hnd_qs fun r hr => hget_ps r (.tail _ hr)
        simp only [List.map_cons, listSumCnt, List.sum_cons]
        have hq_le := hcnt _ _ (hget_ps q (.head _))
        by_cases hq_pos : 1 ≤ q.2.countSym σ
        · have hz_qs : listSumCnt (Val.countSym σ) (qs.map Prod.snd) = 0 := by
            rcases Nat.eq_zero_or_pos (listSumCnt (Val.countSym σ) (qs.map Prod.snd)) with hz0 | hpos_q
            · exact hz0
            · obtain ⟨r, hr, hg_r, hp_r⟩ := hmem_pos (fun a ha => hget_ps a (.tail _ ha)) hpos_q
              have hne_id : Ident.var q.1 ≠ Ident.var r.1 := fun h => by
                injection h with h'; exact hq_not (h' ▸ List.mem_map_of_mem hr)
              have := hpair _ _ _ _ hne_id (hget_ps q (.head _)) hg_r hq_pos; omega
          refine ⟨?_, fun _ => ⟨.var q.1, q.2, hget_ps q (.head _), hq_pos⟩⟩
          dsimp only [listSumCnt] at hz_qs ⊢; rw [hz_qs]; omega
        · refine ⟨?_, fun h => ih_ex ?_⟩ <;> (dsimp only [listSumCnt] at *; omega)
    obtain ⟨hle_p, hex_p⟩ := hsum_le hps_nd hps_get
    rw [hps_snd] at hle_p hex_p
    have hc1 := flatMap_valAllSymBs_count_le_ns σ paramVals
    have hc2 := abs_valAllSymBs_count_le_ns σ (fd.initSymState paramVals A_in).abs
    by_cases hp : 1 ≤ listSumCnt (Val.countSym σ) paramVals
    · obtain ⟨id, v, hg, hpos⟩ := hex_p hp
      have ha0 : absSumCnt (Val.countSym σ) (fd.initSymState paramVals A_in).abs = 0 :=
        Nat.eq_zero_of_not_pos fun ha => hcross ⟨⟨id, v, hg, hpos⟩, ha⟩
      omega
    · omega
  have hsb_some : ∀ σ ∈ stateValSymBs Ω_p, (S_sym σ).isSome = Bool.true := by
    have mem_valAllSymBs_expand : ∀ (v : Val) (As : List RegionAbs) {σ : SymId},
        σ ∈ valAllSymBs v → σ ∈ valAllSymBs (v.expandShrLoans As) := by
      intro v As σ hs; induction v with
      | symB _ _ => rw [Val.expandShrLoans_symB]; exact hs
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
      | sym _ _ | ignored _ => cases hs
      | left _ _ ih => rw [Val.expandShrLoans_left]; exact ih hs
      | right _ _ ih => rw [Val.expandShrLoans_right]; exact ih hs
      | borrowMut _ _ ih => rw [Val.expandShrLoans_borrowMut]; exact ih hs
      | loanShr _ _ ih => rw [Val.expandShrLoans_loanShr]; exact ih hs
      | pair _ _ ih₀ ih₁ =>
        rw [Val.expandShrLoans_pair]
        simp only [valAllSymBs, List.mem_append] at hs ⊢; exact hs.imp ih₀ ih₁
    intro σ hmem; dsimp only [stateValSymBs] at hmem; rw [List.mem_append, List.mem_flatMap] at hmem
    rcases hmem with h_env | ⟨A, hA, hσ_A⟩
    · have hσ_pv : σ ∈ paramVals.flatMap valAllSymBs := hperm_env_sb.mem_iff.mp h_env
      obtain ⟨v, hv_m, hσ_v⟩ := List.mem_flatMap.mp hσ_pv
      have hσ_exp : σ ∈ paramVals.flatMap (fun v => valAllSymBs (v.expandShrLoans A_in)) :=
        List.mem_flatMap.mpr ⟨v, hv_m, mem_valAllSymBs_expand v _ hσ_v⟩
      have hσ_m := hvalAllSymBs_perm.mem_iff.mp hσ_exp
      obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hσ_m
      simp [hS_param b hb_m]
    · obtain ⟨u, hu⟩ := hA_symB_ex σ (by rw [← hΩp_abs]; exact List.mem_flatMap.mpr ⟨A, hA, hσ_A⟩)
      simp [hu]
  have hft_eq : FracMap.add (shrPoolFracFold shrs)
      (FracMap.add (foldEnvFrac Ω_p.env fe_p) (foldAbsFrac Ω_p.abs fracsAbsOut)) =
      FracMap.add (shrPoolFracFold shrs) (FracMap.add (shrParamFracFold shrs) (shrExtFullFold shrs)) := by
    rw [hfe_p, hΩp_abs, hfold_out]
  have hcls_mem : ∀ {ℓ}, Ω_p.containsLoanShr ℓ → ∃ e ∈ shrs, e.ℓ_out = ℓ := by
    rintro ℓ (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
    · rw [(hval_no_ls v (hΩp_env_mem hg) ℓ).1] at hc; cases hc
    · exact habs_ls_mem A (hΩp_abs ▸ hA) ℓ hc
  have hft_ext : ∀ e ∈ shrs, e.ρ ≠ staticRegion →
      FracMap.add (shrPoolFracFold shrs) (FracMap.add (shrParamFracFold shrs) (shrExtFullFold shrs)) e.ℓ_ext =
        some e.q.toShrFrac := fun e he hne => by
    have hf_e := shrExtFullFold_apply_mem_nonStatic hshrs_ext_nd he hne
    have hf_o : shrs.find? (fun x => x.ℓ_out == e.ℓ_ext) = none :=
      List.find?_eq_none.mpr fun x hx hc => hdisj_eo e he x hx (beq_iff_eq.mp hc).symm
    rw [FracMap.add_apply, FracMap.add_apply, shrPoolFracFold_apply hshrs_out_nd,
      shrParamFracFold_apply hshrs_out_nd, hf_e, hf_o]; simp [optQpAdd]
  have hfind_shr_mem : ∀ {xs : List InitShrLeaf} (key : InitShrLeaf → Loan) {ℓ : Loan} {x : InitShrLeaf},
      xs.find? (fun e => key e == ℓ) = some x → x ∈ xs ∧ key x = ℓ := by
    intro xs key ℓ x hf; induction xs with
    | nil => simp at hf
    | cons y ys ih =>
      simp only [List.find?_cons] at hf
      cases hy : key y == ℓ <;> simp only [hy] at hf
      · obtain ⟨hm, heq⟩ := ih hf; exact ⟨.tail _ hm, heq⟩
      · cases hf; exact ⟨.head _, beq_iff_eq.mp hy⟩
  have hfind_mut_mem : ∀ {xs : List InitMutLeaf} (key : InitMutLeaf → Loan) {ℓ : Loan} {x : InitMutLeaf},
      xs.find? (fun m => key m == ℓ) = some x → x ∈ xs ∧ key x = ℓ := by
    intro xs key ℓ x hf; induction xs with
    | nil => simp at hf
    | cons y ys ih =>
      simp only [List.find?_cons] at hf
      cases hy : key y == ℓ <;> simp only [hy] at hf
      · obtain ⟨hm, heq⟩ := ih hf; exact ⟨.tail _ hm, heq⟩
      · cases hf; exact ⟨.head _, beq_iff_eq.mp hy⟩
  have hΩp_fsl : ∀ ℓ, Ω_p.findSharedLoanVal? ℓ = A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) := by
    intro ℓ; unfold State.findSharedLoanVal?
    have hn : (Iris.Std.FiniteMap.toList (M := StateF) Ω_p.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) = none :=
      List.findSome?_eq_none_iff.mpr fun ⟨id, v⟩ hm =>
        hval_no_fsl v (hΩp_env_mem ((Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm)) ℓ
    rw [hn, hΩp_abs]; rfl
  refine ⟨fe_p, ?_⟩
  iintro Hp_vars Hraw Habs
  icases halloc $$ Hraw with ⟨Hlfs, Htoks, Hsb_env⟩
  ihave Hpool := shrPool_from_list_ns hshrs_out_nd $$ Htoks
  ihave Henv₀ : ([∗map] id ↦ v ∈ (State.empty.pushAbsList A_in).env,
      OwnIdEntry (GF := GF) γt (initLoanMap muts shrs) (initShrCtxStatic shrs) S_sym ρ₀.vars
        (fun _ => none) (fun _ => none) (fun _ => FracMap.empty) (fun _ => FracMap.empty) id v) $$ []
  · have hemp : (State.empty.pushAbsList A_in).env = (∅ : Env) := rfl
    rw [hemp]; iapply (BI.BigSepM.bigSepM_empty (PROP := IProp GF) (M := StateF)).mpr; ipureintro; trivial
  ihave Henv := Henv_own $$ Henv₀ Hp_vars Hlfs
  unfold OwnStateNested
  iexists []
  isplitl []
  · ipureintro
    refine ⟨?_, fun _ h => by cases h⟩
    rw [hft_eq]
    refine ⟨by rw [hΩp_abs]; exact hall_abs, hsb_nd, hsb_some,
      fun A hA p hp hnp => hprojs_some A (hΩp_abs ▸ hA) p hp hnp,
      hshrs_out_nd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun P hP => by simpa [hΩp_abs] using hdag P (hΩp_abs ▸ hP)⟩
    · intro ℓ hs
      rw [shrPoolFracFold_apply hshrs_out_nd] at hs
      cases hf : shrs.find? (fun e => e.ℓ_out == ℓ) with
      | none => rw [hf] at hs; simp at hs
      | some e => obtain ⟨hm, heq⟩ := hfind_shr_mem InitShrLeaf.ℓ_out hf; exact heq ▸ List.mem_map_of_mem hm
    · intro ℓ hc; obtain ⟨e, he, rfl⟩ := hcls_mem hc
      rw [shrPoolFracFold_apply hshrs_out_nd, list_find?_unique_key InitShrLeaf.ℓ_out hshrs_out_nd he]
      cases e.isInParam <;> simp [optFracIsPos_some_toShrFrac]
    · intro ℓ ⟨id, v, hg, hc⟩; rw [(hval_no_ls v (hΩp_env_mem hg) ℓ).1] at hc; cases hc
    · intro ℓ A hA hc; exact hfrac_req ℓ A (hΩp_abs ▸ hA) hc
    · intro ℓ q hq; rw [shrExtFullFold_apply_static hshrs_ext_nd] at hq
      cases hf : shrs.find? (fun e => e.ρ != staticRegion && e.ℓ_ext == ℓ) with
      | none => rw [hf] at hq; simp at hq
      | some e =>
        rw [hf, Option.map_some, Option.some.injEq] at hq; subst hq
        obtain ⟨he, hne_b, rfl⟩ := list_find?_filter_some_inv (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hf
        have hne : e.ρ ≠ staticRegion := bne_iff_ne.mp hne_b
        obtain ⟨A, hA, hmem_b, _⟩ := habs_shr_ext e he hne
        refine ⟨.inr ⟨A, hΩp_abs ▸ hA, List.any_eq_true.mpr
            ⟨.borrowShr e.ℓ_ext e.τ, hmem_b, by simp [Val.containsBorrowShrRes]⟩⟩,
          fun hc => by obtain ⟨e', he', heq⟩ := hcls_mem hc; exact hdisj_eo e he e' he' heq.symm,
          hft_ext e he hne⟩
    · intro ℓ hs
      rw [FracMap.add_apply, FracMap.add_apply, shrPoolFracFold_apply hshrs_out_nd,
        shrParamFracFold_apply hshrs_out_nd, shrExtFullFold_apply_static hshrs_ext_nd] at hs
      cases hfo : shrs.find? (fun e => e.ℓ_out == ℓ) with
      | some e => obtain ⟨he, rfl⟩ := hfind_shr_mem InitShrLeaf.ℓ_out hfo; rw [(hmap_s e he).2.1]; rfl
      | none =>
        cases hfe : shrs.find? (fun e => e.ρ != staticRegion && e.ℓ_ext == ℓ) with
        | some e =>
          obtain ⟨he, hne_b, rfl⟩ := list_find?_filter_some_inv (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hfe
          rw [((hmap_s e he).2.2 (bne_iff_ne.mp hne_b)).2.2.1]; rfl
        | none => rw [hfo, hfe] at hs; simp [optQpAdd] at hs
    · intro ℓ v_shr hfv
      rw [hΩp_fsl] at hfv
      obtain ⟨e, he, rfl, rfl⟩ := habs_fsl_inv ℓ v_shr hfv
      have hm := hshr_match e he
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
      · obtain ⟨hv_eq, hflat_e, _, hsize, hsym_m, hmatch⟩ := hm
        obtain ⟨s, hs, hp⟩ := List.mem_map.mp hsym_m
        injection hp with h1 h2; injection h2 with _ h3
        have hρ_s : ρ₀.vars.lookup? (.sym e.σ) = some e.hv := h1.symm ▸ h3.symm ▸ hsym_ρ s hs
        rw [hv_eq]
        cases hbor : e.τ.hasBorrows
        · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hmatch
          refine ⟨e.u_pl, e.hv, (hmap_s e he).2.1, hmatch.hasNoLoanShr, ?_⟩
          rw [Val.mkSym, hbor]; exact ⟨hρ_s, hmatch, hsize⟩
        · simp only [hbor, ↓reduceIte] at hmatch
          obtain ⟨hsym_s, hnotop, b, hb_m, hb_σ, _, _, hb_real⟩ := hmatch
          refine ⟨e.u_pl, e.hv, (hmap_s e he).2.1, hsym_s.hasNoLoanShr, ?_⟩
          rw [Val.mkSym, hbor]
          refine ⟨[], hρ_s, by rw [← hb_σ, hS_param b hb_m, hb_real], hsym_s, ?_, hsize⟩
          rw [symShrLeaves_eq_nil_of_hasTopRef_false_of_flatMut hnotop hflat_e]; simp
      · obtain ⟨_, _, htm_e, _, huv⟩ := hm
        refine ⟨e.u_pl, e.hv, (hmap_s e he).2.1, htm_e.hasNoLoanShr, ?_⟩
        exact huv.to_valMatchesLLBCShr (fun s hs => hsym_ρ s hs)
          (fun e' he' => ⟨(hmap_s e' he').1, (hmap_s e' he').2.1⟩)
    · intro ℓ u_pl hv_s hqt hS
      rw [shrExtFullFold_apply_static hshrs_ext_nd] at hqt
      have hfe_none : shrs.find? (fun x => x.ρ != staticRegion && x.ℓ_ext == ℓ) = none := by
        cases h : shrs.find? (fun x => x.ρ != staticRegion && x.ℓ_ext == ℓ) with
        | none => rfl
        | some x => rw [h] at hqt; cases hqt
      dsimp only [initShrCtxStatic, initShrExt] at hS
      rw [hfe_none] at hS; dsimp only [Option.map] at hS
      cases hfo : shrs.find? (fun x => x.ℓ_out == ℓ) with
      | none => rw [hfo] at hS; simp at hS
      | some e =>
        rw [hfo] at hS; dsimp only [Option.map] at hS
        injection hS with hS'; injection hS' with hu_eq hhv_eq; subst hu_eq hhv_eq
        obtain ⟨he, rfl⟩ := hfind_shr_mem InitShrLeaf.ℓ_out hfo
        refine ⟨e.v_in, (hΩp_fsl e.ℓ_out).trans (habs_fsl_out e he),
          evalValData_of_shr_match (fun s hs => hsym_ρ s hs)
            (fun e' he' => (hΩp_fsl e'.ℓ_out).trans (habs_fsl_out e' he'))
            (fun e' he' => by
              have hm := hshr_match e' he'
              cases hu : e'.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
              · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm
                refine ⟨h1, h2, h3, h4, h5, ?_⟩
                cases hbor : e'.τ.hasBorrows <;> simp only [hbor, Bool.false_eq_true, ↓reduceIte] at h6 ⊢
                · exact h6
                · exact ⟨h6.1, h6.2.1⟩
              · exact hm) e he⟩
    · intro ℓ ℓ_pl hLe
      dsimp only [initLoanExt] at hLe
      cases hfm : muts.find? (fun x => x.ρ != staticRegion && x.ℓ_ext == ℓ) with
      | some m =>
        rw [hfm, Option.some.injEq] at hLe; subst hLe
        obtain ⟨hm, hne_b, rfl⟩ := list_find?_filter_some_inv (fun x : InitMutLeaf => x.ρ != staticRegion) InitMutLeaf.ℓ_ext hfm
        have hne : m.ρ ≠ staticRegion := bne_iff_ne.mp hne_b
        obtain ⟨A, hA, hmem_b, hno⟩ := habs_mut_ext m hm hne
        refine ⟨.inr ⟨A, hΩp_abs ▸ hA, (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr
            ⟨Val.borrowMut m.ℓ_ext (.ignored m.τ), hmem_b, by simp [Val.containsLoan]⟩))⟩,
          ?_, ?_, ((hmap_m m hm).2 hne).1⟩
        · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩)
          · rw [(hval_no_ls v (hΩp_env_mem hg) _).1] at hc; cases hc
          · rw [(hno B (hΩp_abs ▸ hB)).1] at hc; cases hc
        · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩)
          · rw [(hval_no_ls v (hΩp_env_mem hg) _).2] at hc; cases hc
          · rw [(hno B (hΩp_abs ▸ hB)).2] at hc; cases hc
      | none =>
        rw [hfm] at hLe
        cases hfs : shrs.find? (fun x => x.ρ != staticRegion && x.ℓ_ext == ℓ) with
        | none => rw [hfs] at hLe; simp at hLe
        | some e =>
          rw [hfs, Option.map_some, Option.some.injEq] at hLe; subst hLe
          obtain ⟨he, hne_b, rfl⟩ := list_find?_filter_some_inv (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hfs
          have hne : e.ρ ≠ staticRegion := bne_iff_ne.mp hne_b
          obtain ⟨A, hA, hmem_b, hno⟩ := habs_shr_ext e he hne
          refine ⟨.inr ⟨A, hΩp_abs ▸ hA, (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr
              ⟨Val.borrowShr e.ℓ_ext e.τ, hmem_b, by simp [Val.containsLoan]⟩))⟩,
            ?_, ?_, ((hmap_s e he).2.2 hne).1⟩
          · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩)
            · rw [(hval_no_ls v (hΩp_env_mem hg) _).1] at hc; cases hc
            · rw [(hno B (hΩp_abs ▸ hB)).1] at hc; cases hc
          · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩)
            · rw [(hval_no_ls v (hΩp_env_mem hg) _).2] at hc; cases hc
            · rw [(hno B (hΩp_abs ▸ hB)).2] at hc; cases hc
    · intro ℓ us hSe; dsimp only [initShrExt] at hSe
      cases hf : shrs.find? (fun x => x.ρ != staticRegion && x.ℓ_ext == ℓ) with
      | none => rw [hf] at hSe; simp at hSe
      | some e =>
        rw [hf, Option.map_some, Option.some.injEq] at hSe; subst hSe
        obtain ⟨he, hne_b, rfl⟩ := list_find?_filter_some_inv (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hf
        rw [shrExtFullFold_apply_static hshrs_ext_nd, hf]
        exact ⟨rfl, ((hmap_s e he).2.2 (bne_iff_ne.mp hne_b)).2.2.1⟩
  isplitl [Henv]; · iexact Henv
  isplitl [Habs]
  · rw [hΩp_abs, show edgesExtraOuts (GF := GF) [] = fun _ => [] from funext fun _ => rfl,
      show edgesExtraIns (GF := GF) [] = fun _ => [] from funext fun _ => rfl,
      show edgesExtraShrOuts (GF := GF) [] = fun _ => [] from funext fun _ => rfl,
      show edgesExtraShrIns (GF := GF) [] = fun _ => [] from funext fun _ => rfl]
    iexact Habs
  isplitl [Hpool]; · iexact Hpool
  · dsimp only [stateValSymBs]
    iapply (symRawShrBagOf_append _ _).mpr
    isplitl [Hsb_env]
    · iapply (symRawShrBagOf_perm hperm_env_sb).mpr; iexact Hsb_env
    · rw [hΩp_abs]; iapply symRawShrBagOf_of_shared_nil_ns hA_symB_ex

/-- Register `locals` and `retVar` into `OwnStateNested`, turning parameter-only state into
    `OwnStateNestedBaseFrameAt` on `fd_sym.initSymState paramVals A_in`. -/
theorem initSym_register_locals_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd : LLBC.FunDecl} {paramVals : List Val} {A_in : List RegionAbs}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} {fe_p : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {qTargets : FracMap}
    {shrs : List InitShrLeaf} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {ρ₀ : SemEnv Eff} {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hnd_vars : ((toSymbolicFunDecl fd).retVar ::
      ((toSymbolicFunDecl fd).params.map Prod.fst ++ (toSymbolicFunDecl fd).locals.map Prod.fst)).Nodup)
    (hl_len : localBlocks'.length = fd.locals.length)
    (hu_p : ((State.empty.pushAbsList A_in).bindVars (((toSymbolicFunDecl fd).params.map Prod.fst).zip paramVals)).UniqueLoanShr)
    (hpin : ExtSymCtxPin S_sym_ext S_sym ((toSymbolicFunDecl fd).initSymState paramVals A_in)) :
    let fd_sym := toSymbolicFunDecl fd;
    let Ω_p := (State.empty.pushAbsList A_in).bindVars ((fd_sym.params.map Prod.fst).zip paramVals);
    ⊢@{IProp GF}
      OwnStateNested (GF := GF) γt E L S S_sym (fun _ => none)
        (bindBMap (fun _ => none) ((fd_sym.params.map Prod.fst).zip paramBlocks))
        ctx fe_p (fun _ => FracMap.empty) fracsAbsReq fracsAbsOut
        (shrPoolFracFold shrs) qTargets (shrs.map InitShrLeaf.ℓ_out) L_ext S_ext Ω_p ρ₀ -∗
      ([∗list] q ∈ fd.locals.zip localBlocks', (q.2 ↦var[γt] .bot (toLLBCTy (toSymbolicTy q.1.2)))) -∗
      (retBlock ↦var[γt] .bot (toLLBCTy fd_sym.retTy)) -∗
      OwnStateNestedBaseFrameAt γt E (entryBMap fd_sym paramBlocks localBlocks' retBlock)
        qTargets L_ext S_ext ctx (fd_sym.initSymState paramVals A_in) ρ₀ S_sym_ext := by
  intro fd_sym Ω_p
  have hlen_l_sym : fd_sym.locals.length = fd.locals.length := by simp [fd_sym, toSymbolicFunDecl]
  have hnd_loc : (fd_sym.locals.map Prod.fst).Nodup := by
    have h := hnd_vars; simp only [List.nodup_cons, List.nodup_append] at h; exact h.2.2.1
  have hdisj_pl : ∀ x ∈ fd_sym.params.map Prod.fst, ∀ y ∈ fd_sym.locals.map Prod.fst, x ≠ y := by
    have h := hnd_vars; simp only [List.nodup_cons, List.nodup_append] at h; exact h.2.2.2
  have hnone_loc : ∀ q ∈ fd_sym.locals, Ω_p (.var q.1) = none := fun q hq => by
    dsimp only [Ω_p]
    rw [State.bindVars_apply_of_not_mem _ _ (fun r hr heq => by
      injection heq with heq'
      exact hdisj_pl r.1 (List.of_mem_zip hr).1 q.1 (List.mem_map_of_mem (f := Prod.fst) hq) heq'.symm)]
    rfl
  have hl_vars_sym : ∀ (ls : List (LLBC.Var × LLBC.Ty)) (bs : List PL.BlockId),
      ([∗list] q ∈ ls.zip bs, (q.2 ↦var[γt] .bot (toLLBCTy (toSymbolicTy q.1.2)))) ⊢@{IProp GF}
      ([∗list] q ∈ (ls.map toSymbolicVarTy).zip bs, (q.2 ↦var[γt] .bot (toLLBCTy q.1.2))) := by
    intro ls bs; induction ls generalizing bs with
    | nil => simp only [List.zip_nil_left, List.map_nil]; exact .rfl
    | cons l ls ih =>
      cases bs with | nil => simp | cons b bs =>
        simp only [List.map_cons, List.zip_cons_cons, toSymbolicVarTy]
        iintro H; icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨H0, Htl⟩
        iapply BI.BigSepL.bigSepL_cons.mpr; isplitl [H0]; · iexact H0
        · iapply ih bs $$ Htl
  have hnone_ret : (Ω_p.bindBotVars fd_sym.locals) (.var fd_sym.retVar) = none := by
    have hnd_r := hnd_vars; simp only [List.nodup_cons, List.mem_append, not_or] at hnd_r
    rw [State.bindBotVars_apply_of_not_mem (id := .var fd_sym.retVar) _ _ (fun q hq heq => by
      injection heq with h'; exact hnd_r.1.2 (h' ▸ List.mem_map_of_mem (f := Prod.fst) hq))]
    dsimp only [Ω_p]
    rw [State.bindVars_apply_of_not_mem (id := .var fd_sym.retVar) _ _ (fun q hq heq => by
      injection heq with h'; exact hnd_r.1.1 (h' ▸ (List.of_mem_zip hq).1))]
    rfl
  have hu_pl : (Ω_p.bindBotVars fd_sym.locals).UniqueLoanShr := by
    have go : ∀ (Ω : State) (ls : List (Var × Ty)), Ω.UniqueLoanShr → (Ω.bindBotVars ls).UniqueLoanShr := by
      intro Ω ls hu; induction ls generalizing Ω with
      | nil => exact hu
      | cons l ls ih => exact ih _ (fun ℓ => (hu ℓ).of_set_zero_general _ rfl)
    exact go Ω_p fd_sym.locals hu_p
  obtain ⟨_, _, Hreg_l⟩ := ownStateNested_register_bot_list (GF := GF) (Eff := Eff)
    (hl_len.trans hlen_l_sym.symm) hnd_loc hnone_loc hu_p
  iintro Hst_p Hl_vars Hret_var
  ihave Hl_vars_sym : ([∗list] q ∈ fd_sym.locals.zip localBlocks', (q.2 ↦var[γt] .bot (toLLBCTy q.1.2))) $$ [Hl_vars]
  · dsimp only [fd_sym, toSymbolicFunDecl]; iapply hl_vars_sym fd.locals localBlocks' $$ Hl_vars
  ihave Hst_pl := Hreg_l $$ Hst_p Hl_vars_sym
  ihave Hst_all := OwnStateNested.register_block_bot fd_sym.retTy hnone_ret hu_pl $$ Hst_pl Hret_var
  irevert Hst_all; rw [← initSymState_eq_pushAbs_first_ns fd_sym paramVals A_in]; iintro Hst_all
  unfold OwnStateNestedBaseFrameAt
  iexists L, S, S_sym, (fun _ => none), _, _, fracsAbsReq, fracsAbsOut, (shrPoolFracFold shrs), (shrs.map InitShrLeaf.ℓ_out)
  isplitl []; · ipureintro; exact hpin
  · iexact Hst_all

theorem ownStateNestedBaseFrameAt_extract_envSymWT {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      ⌜∀ id v, Ω id = some v → EnvSymWTAt ρ.vars v⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext := by
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
    %hpin, %edges, %hmeta, Henv, Habs, Hpool, Hsym⟩
  have hmono : ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ⊢
      ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
      ⌜∀ id v, Ω id = some v →
        EnvSymWTAt ρ.vars v ∧ (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ := by
    refine (BI.BigSepM.bigSepM_mono fun _ => OwnIdEntry.extract_envSymWTAt.trans BI.sep_comm.mp).trans ?_
    rw [BI.BigSepM.bigSepM_sep_eq]
    exact BI.sep_mono_right (BI.BigSepM.bigSepM_pure_intro.trans (BI.pure_mono fun h => h))
  icases hmono $$ Henv with ⟨Henv', %hall⟩
  isplitl []; · ipureintro; exact fun id v hid => (hall id v hid).1
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hpin
  iexists edges
  isplitl []; · ipureintro; exact hmeta
  iframe Henv' Habs Hpool Hsym

end SharedEntryHelpers

/-! ## Section 3: Stage 1a `InitSym.mk` Entry Soundness Lifted to `OwnStateNestedBaseFrameAt` -/

section InitSymMkEntry

private theorem projOutput_valLiveAgree_expandShrLoansGen_ns {Ω : State} {τ : Ty} {v_param : Val}
    {A_out : RegionVar → List Val × List AbsProj} (As : List RegionAbs)
    (hout : ProjOutput Ω τ v_param A_out)
    (hshr_ok : ∀ r ℓ u, Val.loanShr ℓ u ∈ (A_out r).1 →
      ∀ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w → w = u) :
    ∃ ls : List Loan, ls.Nodup ∧ (∀ ℓ ∈ ls, ∃ r u, Val.loanShr ℓ u ∈ (A_out r).1) ∧
      ∀ {hv : DataVal} {fuel : Nat}, DataValHasTy hv (eraseTyData τ) → ls.length ≤ fuel →
        ValLiveAgreeData (v_param.expandShrLoansAux As fuel) hv hv := by
  induction hout with
  | symbolic _ _ =>
    exact ⟨[], List.nodup_nil, nofun, fun {hv _} _ _ => by
      rw [Val.expandShrLoansAux_sym]; exact .sym _ _ hv⟩
  | «mut» _ _ _ =>
    refine ⟨[], List.nodup_nil, nofun, fun {hv fuel} _ _ => ?_⟩
    cases fuel with
    | zero => rw [Val.expandShrLoansAux_zero]; exact .borrowMut _ (.sym _ _ hv)
    | succ k => rw [Val.expandShrLoansAux_borrowMut, Val.expandShrLoansAux_sym]; exact .borrowMut _ (.sym _ _ hv)
  | symProj _ _ _ _ _ =>
    exact ⟨[], List.nodup_nil, nofun, fun {hv _} _ _ => by
      rw [Val.expandShrLoansAux_symB]; exact .symB _ _ hv⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨ls₀, hnd₀, hmem₀, hag₀⟩ := ih₀ fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_left _ hm)
    obtain ⟨ls₁, hnd₁, hmem₁, hag₁⟩ := ih₁ fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_right _ hm)
    refine ⟨ls₀ ++ ls₁, List.nodup_append.mpr ⟨hnd₀, hnd₁, fun ℓ h₀ ℓ' h₁ heq => ?_⟩, fun ℓ hℓ => ?_,
        fun {hv fuel} hty hfuel => ?_⟩
    · subst heq
      obtain ⟨r₀, u₀, hm₀⟩ := hmem₀ ℓ h₀
      obtain ⟨r₁, u₁, hm₁⟩ := hmem₁ ℓ h₁
      exact (hdisj.2 ℓ (.inr ⟨r₀, .inl ⟨.loanShr ℓ u₀, hm₀, by simp [Val.containsLoan]⟩⟩)).2
        ⟨r₁, .inl ⟨.loanShr ℓ u₁, hm₁, by simp [Val.containsLoan]⟩⟩
    · rcases List.mem_append.mp hℓ with h₀ | h₁
      · obtain ⟨r, u, hm⟩ := hmem₀ ℓ h₀; exact ⟨r, u, List.mem_append_left _ hm⟩
      · obtain ⟨r, u, hm⟩ := hmem₁ ℓ h₁; exact ⟨r, u, List.mem_append_right _ hm⟩
    · simp only [eraseTyData_pair] at hty
      cases hty with
      | pair hty₀ hty₁ =>
        simp only [List.length_append] at hfuel
        rw [Val.expandShrLoansAux_pair]
        exact .pair (hag₀ hty₀ (by omega)) (hag₁ hty₁ (by omega))
  | shared hflat hfsym hfloan hnrr hntr =>
    rename_i ρ₀ τ₀ σ₀ ℓ₀
    refine ⟨[ℓ₀], by simp, fun ℓ' hℓ => ?_, fun {hv fuel} _ hfuel => ?_⟩
    · simp only [List.mem_singleton] at hℓ; subst hℓ
      exact ⟨ρ₀, Val.mkSym σ₀ τ₀, by simp⟩
    · simp only [List.length_singleton] at hfuel
      cases fuel with
      | zero => omega
      | succ k =>
        rw [Val.expandShrLoansAux_borrowShr_succ]
        cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
        | none => dsimp only; exact .borrowShr ℓ₀ τ₀ hv
        | some w =>
          have hw_eq := hshr_ok ρ₀ ℓ₀ (Val.mkSym σ₀ τ₀) (by simp) w hfs
          dsimp only; rw [hw_eq, Val.expandShrLoansAux_mkSym]
          cases hbor : τ₀.hasBorrows <;> simp only [Val.mkSym, hbor]
          · exact .sym _ _ hv
          · exact .symB _ _ hv
  | sharedUnfold hbor hunf hfl hinner hdisjLoan ih =>
    rename_i ρ₀ τ₀ ℓ₀ v_in A_in
    obtain ⟨ls, hnd, hmem, hag⟩ := ih fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_right _ hm)
    refine ⟨ℓ₀ :: ls, List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun ℓ hℓ => ?_,
        fun {hv fuel} hty hfuel => ?_⟩
    · obtain ⟨r, u, hm⟩ := hmem ℓ₀ hm
      exact hdisjLoan.2 ⟨r, .inl ⟨.loanShr ℓ₀ u, hm, by simp [Val.containsLoan]⟩⟩
    · rcases List.mem_cons.mp hℓ with rfl | htl
      · exact ⟨ρ₀, v_in, by simp⟩
      · obtain ⟨r, u, hm⟩ := hmem ℓ htl
        exact ⟨r, u, List.mem_append_right _ hm⟩
    · simp only [List.length_cons] at hfuel
      cases fuel with
      | zero => omega
      | succ k =>
        rw [Val.expandShrLoansAux_borrowShr_succ]
        cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
        | none => dsimp only; exact .borrowShr ℓ₀ τ₀ hv
        | some w =>
          have hw_eq := hshr_ok ρ₀ ℓ₀ v_in (by simp) w hfs
          dsimp only; rw [hw_eq]
          exact hag hty (by omega)

theorem projOutput_valLiveAgree_expandShrLoans_ns {Ω : State} {τ : Ty} {v_param : Val}
    {A_out : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal} (As : List RegionAbs)
    (hout : ProjOutput Ω τ v_param A_out) (htm : TyMatchesLLBC τ v_llbc hv)
    (hshr_ok : ∀ r ℓ u, Val.loanShr ℓ u ∈ (A_out r).1 →
      (∃ A ∈ As, ∃ z ∈ A.vals, z.containsLoanShr ℓ = Bool.true) ∧
      (∀ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w → w = u)) :
    ValLiveAgreeData (v_param.expandShrLoans As) hv hv := by
  induction hout generalizing v_llbc hv with
  | symbolic _ _ => rw [Val.expandShrLoans_sym]; exact .sym _ _ hv
  | pair h₀ h₁ _ ih₀ ih₁ =>
    obtain ⟨_, _, _, _, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    rw [Val.expandShrLoans_pair]
    exact .pair
      (ih₀ hm₀ (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_left _ hm)))
      (ih₁ hm₁ (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_right _ hm)))
  | shared hflat hfsym hfloan hnrr hntr =>
    rename_i ρ₀ τ₀ σ₀ ℓ₀
    rw [Val.expandShrLoans_borrowShr]
    cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
    | none => dsimp only; exact .borrowShr ℓ₀ τ₀ hv
    | some w =>
      have hw_eq := (hshr_ok ρ₀ ℓ₀ (Val.mkSym σ₀ τ₀) (by simp)).2 w hfs
      dsimp only; rw [hw_eq, Val.expandShrLoansAux_mkSym]
      cases hbor : τ₀.hasBorrows <;> simp only [Val.mkSym, hbor]
      · exact .sym _ _ hv
      · exact .symB _ _ hv
  | sharedUnfold hbor hunf hfl hinner hdisjLoan ih =>
    rename_i ρ₀ τ₀ ℓ₀ v_in A_in
    have hty : DataValHasTy hv (eraseTyData τ₀) := by
      cases htm with
      | plain hnb _ => simp [Ty.hasBorrows] at hnb
      | shr hnb => simp [hbor] at hnb
      | shrProj _ _ hty => exact hty
    obtain ⟨ls, hnd_ls, hmem_ls, hag⟩ := projOutput_valLiveAgree_expandShrLoansGen_ns As hinner
      fun r ℓ u hm => (hshr_ok r ℓ u (List.mem_append_right _ hm)).2
    have hlen_le : ls.length ≤ absListLoanShrCount As :=
      absListLoanShrCount_ge_of_nodup_loans hnd_ls fun ℓ hℓ => by
        obtain ⟨r, u, hm⟩ := hmem_ls ℓ hℓ
        exact (hshr_ok r ℓ u (List.mem_append_right _ hm)).1
    rw [Val.expandShrLoans_borrowShr]
    cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
    | none => dsimp only; exact .borrowShr ℓ₀ τ₀ hv
    | some w =>
      have hw_eq := (hshr_ok ρ₀ ℓ₀ v_in (by simp)).2 w hfs
      dsimp only; rw [hw_eq]
      exact hag hty hlen_le
  | «mut» _ _ _ => rw [Val.expandShrLoans_borrowMut, Val.expandShrLoans_sym]; exact .borrowMut _ (.sym _ _ hv)
  | symProj _ _ _ _ _ => rw [Val.expandShrLoans_symB]; exact .symB _ _ hv

theorem projOutput_mem_allRegions_ns {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v A) {r : RegionVar} {w : Val}
    (hw : w ∈ (A r).1) : r ∈ τ.allRegions := by
  induction h with
  | symbolic _ _ => cases hw
  | «mut» _ _ _ | shared _ _ _ _ _ =>
    dsimp only at hw; split at hw
    · rename_i heq; rw [beq_iff_eq.mp heq]; exact .head _
    · cases hw
  | sharedUnfold _ _ _ _ _ ih =>
    dsimp only at hw; rcases List.mem_append.mp hw with hw_top | hw_in
    · split at hw_top
      · rename_i heq; rw [beq_iff_eq.mp heq]; exact .head _
      · cases hw_top
    · exact .tail _ (ih hw_in)
  | @symProj τ₀ _ _ _ _ _ _ =>
    dsimp only at hw; by_cases hcr : τ₀.containsRegion r <;> simp [hcr] at hw
  | pair _ _ _ ih₀ ih₁ =>
    exact List.mem_append.mpr ((List.mem_append.mp hw).imp ih₀ ih₁)

theorem projOutputList_mem_allRegions_ns {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A) {r : RegionVar} {w : Val}
    (hw : w ∈ (A r).1) : ∃ τ ∈ τs, r ∈ τ.allRegions := by
  induction h with
  | nil => cases hw
  | cons h₀ _ _ ih =>
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact ⟨_, .head _, projOutput_mem_allRegions_ns h₀ hw₀⟩
    · obtain ⟨τ, hτ, hr⟩ := ih hw₁; exact ⟨τ, .tail _ hτ, hr⟩

theorem InitParamsBundle.maps_agree_ns {params : List (Var × Ty)}
    {A_ext A_out : RegionVar → List Val × List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ) :
    (∀ m ∈ muts,
      initLoanMap muts paramShrs.flatten m.ℓ_out = m.ℓ_pl ∧
      initLoanMap muts paramShrs.flatten m.ℓ_ext = m.ℓ_pl ∧
      (m.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl) ∧
      initLoanExt muts paramShrs.flatten m.ℓ_out = none) ∧
    (∀ e ∈ paramShrs.flatten,
      initLoanMap muts paramShrs.flatten e.ℓ_out = e.ℓ_pl ∧
      initLoanMap muts paramShrs.flatten e.ℓ_ext = e.ℓ_pl ∧
      (e.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl) ∧
      initLoanExt muts paramShrs.flatten e.ℓ_out = none ∧
      initShrCtxStatic paramShrs.flatten e.ℓ_out = some (e.u_pl, e.hv) ∧
      (e.ρ ≠ staticRegion → initShrCtxStatic paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv)) ∧
      (e.ρ ≠ staticRegion → initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv)) ∧
      initShrExt paramShrs.flatten e.ℓ_out = none) := by
  have hm_out : ∀ m ∈ muts, AbsMap.containsLoan A_out m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have he_out : ∀ e ∈ paramShrs.flatten, AbsMap.containsLoan A_out e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in,
      (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have hm_ext : ∀ m ∈ muts, AbsMap.containsLoan A_ext m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ),
      (hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he_ext : ∀ e ∈ paramShrs.flatten, AbsMap.containsLoan A_ext e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ,
      (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hno_ext_of_out : ∀ {ℓ}, AbsMap.containsLoan A_out ℓ →
      muts.find? (fun m => m.ℓ_ext == ℓ) = none ∧ paramShrs.flatten.find? (fun e => e.ℓ_ext == ℓ) = none :=
    fun hout =>
      ⟨List.find?_eq_none.mpr fun m hm hc => hdisjExt _ (hm_ext m hm) ((beq_iff_eq.mp hc) ▸ hout),
       List.find?_eq_none.mpr fun e he hc => hdisjExt _ (he_ext e he) ((beq_iff_eq.mp hc) ▸ hout)⟩
  refine ⟨fun m hm => ?_, fun e he => ?_⟩
  · obtain ⟨hm_ne, hs_ne⟩ := hno_ext_of_out (hm_out m hm)
    have hfm_ne := list_find?_filter_eq_none_of_find?_none (fun x : InitMutLeaf => x.ρ != staticRegion) _ hm_ne
    have hfs_ne := list_find?_filter_eq_none_of_find?_none (fun x : InitShrLeaf => x.ρ != staticRegion) _ hs_ne
    have hle_out : initLoanExt muts paramShrs.flatten m.ℓ_out = none := by
      dsimp only [initLoanExt]; rw [hfm_ne, hfs_ne]; rfl
    have hle_ext : m.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl := fun hne => by
      dsimp only [initLoanExt]
      rw [list_find?_filter_key_unique (fun x : InitMutLeaf => x.ρ != staticRegion) InitMutLeaf.ℓ_ext hb.muts_ext_nodup hm,
        bne_iff_ne.mpr hne]; rfl
    have hm_find := list_find?_unique_key InitMutLeaf.ℓ_out hb.muts_out_nodup hm
    have hm_efind := list_find?_unique_key InitMutLeaf.ℓ_ext hb.muts_ext_nodup hm
    exact ⟨by dsimp only [initLoanMap]; rw [hm_ne, hs_ne, hm_find],
      by dsimp only [initLoanMap]; rw [hm_efind], hle_ext, hle_out⟩
  · obtain ⟨hm_ne, hs_ne⟩ := hno_ext_of_out (he_out e he)
    have hfm_ne := list_find?_filter_eq_none_of_find?_none (fun x : InitMutLeaf => x.ρ != staticRegion) _ hm_ne
    have hfs_ne := list_find?_filter_eq_none_of_find?_none (fun x : InitShrLeaf => x.ρ != staticRegion) _ hs_ne
    have hle_out : initLoanExt muts paramShrs.flatten e.ℓ_out = none := by
      dsimp only [initLoanExt]; rw [hfm_ne, hfs_ne]; rfl
    have hm_ext_none : muts.find? (fun m => m.ℓ_ext == e.ℓ_ext) = none :=
      List.find?_eq_none.mpr fun m hm hc => hb.ext_mut_shr_disj m hm e he (beq_iff_eq.mp hc)
    have hfm_ext_none := list_find?_filter_eq_none_of_find?_none (fun x : InitMutLeaf => x.ρ != staticRegion) _ hm_ext_none
    have hm_out_none : muts.find? (fun m => m.ℓ_out == e.ℓ_out) = none :=
      List.find?_eq_none.mpr fun m hm hc => hb.out_mut_shr_disj m hm e he (beq_iff_eq.mp hc)
    have hse_find := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he
    have hso_find := list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he
    have hle_ext : e.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl := fun hne => by
      dsimp only [initLoanExt]
      rw [hfm_ext_none,
        list_find?_filter_key_unique (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he,
        bne_iff_ne.mpr hne]; rfl
    have hse_ext : e.ρ ≠ staticRegion → initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) := fun hne => by
      dsimp only [initShrExt]
      rw [list_find?_filter_key_unique (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he,
        bne_iff_ne.mpr hne]; rfl
    have hse_out : initShrExt paramShrs.flatten e.ℓ_out = none := by
      dsimp only [initShrExt]; rw [hfs_ne]; rfl
    exact ⟨by dsimp only [initLoanMap]; rw [hm_ne, hs_ne, hm_out_none, hso_find],
      by dsimp only [initLoanMap]; rw [hm_ext_none, hse_find],
      hle_ext, hle_out,
      by dsimp only [initShrCtxStatic]; rw [hse_out, hso_find]; rfl,
      fun hne => by dsimp only [initShrCtxStatic]; rw [hse_ext hne],
      hse_ext, hse_out⟩

theorem shrTokBag_out_to_ext_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {es : List InitShrLeaf} (hns : ∀ e ∈ es, e.ρ ≠ staticRegion)
    (hnd_out : (es.map InitShrLeaf.ℓ_out).Nodup)
    (hnd_ext : (es.map InitShrLeaf.ℓ_ext).Nodup)
    (hLS : ∀ e ∈ es, L e.ℓ_out = L e.ℓ_ext ∧ S e.ℓ_out = S e.ℓ_ext)
    {ls_in : List Loan} (hnd_in : ls_in.Nodup)
    (hcov_in : ∀ ℓ, (shrOutFullFold es ℓ).isSome = Bool.true → ℓ ∈ ls_in) :
    shrTokBag (GF := GF) γt L S (shrOutFullFold es) ls_in ⊢
      shrTokBag γt L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) := by
  have hfind_mem : ∀ {xs : List InitShrLeaf} (key : InitShrLeaf → Loan) {ℓ : Loan} {x : InitShrLeaf},
      xs.find? (fun e => key e == ℓ) = some x → x ∈ xs ∧ key x = ℓ := by
    intro xs key ℓ x hf; induction xs with
    | nil => simp at hf
    | cons y ys ih =>
      simp only [List.find?_cons] at hf
      cases hy : key y == ℓ <;> simp only [hy] at hf
      · obtain ⟨hm, heq⟩ := ih hf; exact ⟨.tail _ hm, heq⟩
      · cases hf; exact ⟨.head _, beq_iff_eq.mp hy⟩
  have hrel : shrTokBag (GF := GF) γt L S (shrOutFullFold es) ls_in ⊢
      shrTokBag γt L S (shrOutFullFold es) (es.map InitShrLeaf.ℓ_out) :=
    (shrTokBag_relist (γt := γt) (L := L) (S := S) (f := shrOutFullFold es) hnd_in hnd_out hcov_in fun ℓ hs => by
      rw [shrOutFullFold_apply_ns hnd_out] at hs
      cases hf : es.find? (fun e => e.ℓ_out == ℓ) with
      | none => simp [hf] at hs
      | some e => obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf; exact heq ▸ List.mem_map_of_mem hm).1
  refine hrel.trans ?_
  clear hrel ls_in hnd_in hcov_in
  induction es with
  | nil => exact .rfl
  | cons e es ih =>
    obtain ⟨_, hnd_o⟩ := List.nodup_cons.mp hnd_out
    obtain ⟨_, hnd_e⟩ := List.nodup_cons.mp hnd_ext
    have hns_tl : ∀ e' ∈ es, e'.ρ ≠ staticRegion := fun e' he' => hns e' (.tail _ he')
    rw [shrOutFullFold, shrExtFullFold_cons_of_ne_static (hns e (.head _)), List.map_cons, List.map_cons]
    have h1 := (shrTokBag_add (GF := GF) γt L S (FracMap.single e.ℓ_out e.q.toShrFrac) (shrOutFullFold es)
      (e.ℓ_out :: es.map InitShrLeaf.ℓ_out)).mp
    have h2 := (shrTokBag_add (GF := GF) γt L S (FracMap.single e.ℓ_ext e.q.toShrFrac) (shrExtFullFold es)
      (e.ℓ_ext :: es.map InitShrLeaf.ℓ_ext)).mpr
    have hrest_o : shrTokBag (GF := GF) γt L S (shrOutFullFold es) (e.ℓ_out :: es.map InitShrLeaf.ℓ_out) ⊢
        shrTokBag γt L S (shrOutFullFold es) (es.map InitShrLeaf.ℓ_out) :=
      (shrTokBag_relist (γt := γt) (L := L) (S := S) (f := shrOutFullFold es) hnd_out hnd_o
        (fun ℓ hs => by
          rw [shrOutFullFold_apply_ns hnd_o] at hs
          cases hf : es.find? (fun e' => e'.ℓ_out == ℓ) with
          | none => simp [hf] at hs
          | some e' => obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf
                       exact List.mem_cons_of_mem _ (heq ▸ List.mem_map_of_mem hm))
        (fun ℓ hs => by
          rw [shrOutFullFold_apply_ns hnd_o] at hs
          cases hf : es.find? (fun e' => e'.ℓ_out == ℓ) with
          | none => simp [hf] at hs
          | some e' => obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf; exact heq ▸ List.mem_map_of_mem hm)).1
    have hrest_e : shrTokBag (GF := GF) γt L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) ⊢
        shrTokBag γt L S (shrExtFullFold es) (e.ℓ_ext :: es.map InitShrLeaf.ℓ_ext) :=
      (shrTokBag_relist (γt := γt) (L := L) (S := S) (f := shrExtFullFold es) hnd_e hnd_ext
        (fun ℓ hs => by
          obtain ⟨e', he', _, rfl⟩ := shrExtFullFold_isSome_iff_static.mp hs
          exact List.mem_map_of_mem he')
        (fun ℓ hs => by
          obtain ⟨e', he', _, rfl⟩ := shrExtFullFold_isSome_iff_static.mp hs
          exact List.mem_cons_of_mem _ (List.mem_map_of_mem he'))).1
    iintro H
    icases h1 $$ H with ⟨Hhead, Htail⟩
    icases (shrTokBag_single (γt := γt) (List.mem_cons_self) hnd_out).mp $$ Hhead with Htok
    iapply h2
    isplitl [Htok]
    · iapply (shrTokBag_single (γt := γt) (List.mem_cons_self) hnd_ext).mpr
      obtain ⟨hLe, hSe⟩ := hLS e (.head _)
      dsimp only [optShrTok]
      icases Htok with ⟨%a_pl, %u_pl, %hv_s, %hS_eq, Hshr, Haddr⟩
      iexists a_pl, u_pl, hv_s
      rw [← hLe, ← hSe]; isplitl []; · ipureintro; exact hS_eq
      iframe Hshr Haddr
    · iapply hrest_e
      iapply (ih hns_tl hnd_o hnd_e (fun e' he' => hLS e' (.tail _ he')))
      iapply hrest_o $$ Htail

theorem absMutLoanInputs_to_borrowOutputs_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {ms : List InitMutLeaf}
    (hL : ∀ m ∈ ms, L m.ℓ_out = L m.ℓ_ext) (hvs : List DataVal) :
    absMutLoanInputs (GF := GF) γt L (ms.map fun m => (m.ℓ_out, m.τ)) hvs ⊢
      absMutBorrowOutputs γt L (ms.map fun m => (m.ℓ_ext, m.τ)) hvs := by
  induction ms generalizing hvs with
  | nil => cases hvs <;> exact .rfl
  | cons m ms ih =>
    cases hvs with
    | nil => simp only [List.map_cons, absMutLoanInputs, absMutBorrowOutputs]; exact .rfl
    | cons hv hvs =>
      simp only [List.map_cons, absMutLoanInputs, absMutBorrowOutputs]
      iintro ⟨⟨%v_in, Hpt, %hown⟩, Hrest⟩
      isplitl [Hpt]
      · iexists v_in; rw [hL m (.head _)]; iframe Hpt; ipureintro; exact hown
      · iapply (ih (fun m' hm' => hL m' (.tail _ hm'))) $$ Hrest

theorem absProjMutInputs_to_outputs_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    {bs : List InitSymBLeaf} (hS_eq : ∀ b ∈ bs, S_sym b.σ = S_sym b.σ_ext) (hvs : List DataVal) :
    absProjMutInputs (GF := GF) γt S_sym (bs.map fun b => .projLoans b.σ b.τ [r]) hvs ⊢
      absProjMutOutputs γt S_sym (bs.map fun b => .projBorrows b.σ_ext b.τ [r]) hvs := by
  induction bs generalizing hvs with
  | nil => cases hvs <;> exact .rfl
  | cons b bs ih =>
    simp only [List.map_cons, absProjMutInputs, absProjMutOutputs]
    cases hgb : giveBackDataTy? [r] b.τ with
    | none => exact ih (fun b' hb' => hS_eq b' (.tail _ hb')) hvs
    | some d =>
      cases hvs with
      | nil => exact .rfl
      | cons hv hvs =>
        iintro ⟨Hhd, Htl⟩
        isplitl [Hhd]
        · dsimp only [projMutAtom]; rw [← hS_eq b (.head _)]; iexact Hhd
        · iapply ih (fun b' hb' => hS_eq b' (.tail _ hb')) $$ Htl

theorem absProjShrInputs_to_outputs_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    {bs : List InitSymBLeaf} (hS_eq : ∀ b ∈ bs, S_sym b.σ = S_sym b.σ_ext) :
    absProjShrInputs (GF := GF) γt S_sym (bs.map fun b => .projLoans b.σ b.τ [r]) ⊢
      absProjShrOutputs γt S_sym (bs.map fun b => .projBorrows b.σ_ext b.τ [r]) := by
  induction bs with
  | nil => exact .rfl
  | cons b bs ih =>
    simp only [List.map_cons, absProjShrInputs, absProjShrOutputs]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · dsimp only [projShrAtom]; rw [← hS_eq b (.head _)]; iexact Hhd
    · iapply ih (fun b' hb' => hS_eq b' (.tail _ hb')) $$ Htl

theorem initRegionOf_mem_ns {absIds : List AbsId} {regions : List RegionVar}
    (hlen : absIds.length = regions.length) (hnd : absIds.Nodup)
    {id : AbsId} {r : RegionVar} (hm : (id, r) ∈ absIds.zip regions) :
    initRegionOf absIds regions id = some r := by
  have hf : (absIds.zip regions).find? (fun p => p.1 == id) = some (id, r) := by
    have hnd_fst : ((absIds.zip regions).map Prod.fst).Nodup := by
      have : (absIds.zip regions).map Prod.fst = absIds := by
        clear hm hnd; induction absIds generalizing regions with
        | nil => simp
        | cons x xs ih =>
          cases regions with | nil => simp at hlen | cons y ys =>
            simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (x :: ·) (ih (Nat.succ.inj hlen))
      rw [this]; exact hnd
    exact list_find?_unique_key Prod.fst hnd_fst hm
  simp [initRegionOf, hf]

private theorem unfoldedValMatch_extra_props_ns {syms : List InitSymLeaf} {shrs : List InitShrLeaf}
    {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal}
    (h : UnfoldedValMatch syms shrs τ v u_pl hv) :
    activeBorrowMutTys v = [] ∧
    valHasNoLoanShr v = Bool.true ∧
    (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
    absValNoNestedRef v = Bool.true ∧
    (∀ σ τ', valContainsSymWithTy v σ τ' = Bool.true →
      ∃ s ∈ syms, s.σ = σ ∧ s.τ = τ' ∧ DataValHasTy s.hv (eraseTyData s.τ)) := by
  induction h with
  | sym _ _ hm hp _ =>
    refine ⟨rfl, rfl, fun _ => rfl, rfl, fun σ τ' hwc => ?_⟩
    simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hwc
    obtain ⟨rfl, rfl⟩ := hwc
    obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2, h3⟩ := heq
    exact ⟨s, hs, h1, h2, h2 ▸ h3 ▸ hp.valHasType⟩
  | pair _ _ ih₀ ih₁ =>
    exact ⟨by simp [activeBorrowMutTys, ih₀.1, ih₁.1],
      by simp [valHasNoLoanShr, ih₀.2.1, ih₁.2.1],
      fun ℓ => by simp [Val.findSharedLoan?, ih₀.2.2.1 ℓ, ih₁.2.2.1 ℓ],
      by simp [absValNoNestedRef, ih₀.2.2.2.1, ih₁.2.2.2.1],
      fun σ τ' hwc => by
        simp only [valContainsSymWithTy, Bool.or_eq_true] at hwc
        exact hwc.elim (ih₀.2.2.2.2 σ τ') (ih₁.2.2.2.2 σ τ')⟩
  | borrowShr _ => exact ⟨rfl, rfl, fun _ => rfl, rfl, fun _ _ h => by simp [valContainsSymWithTy] at h⟩

theorem initAbsEntry_own_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val × List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {S_sym : SymCtx} (hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ = S_sym b.σ_ext)
    {ρ : SemEnv Eff} {id_r : AbsId} {r : RegionVar} (hne_r : r ≠ staticRegion)
    (hback : ρ.getBack id_r = some (fun vals => .ret vals))
    (noPureShr : Bool := Bool.false) :
    ⊢@{IProp GF} OwnAbsEntry (Eff := Eff) γt E
      (initLoanMap muts paramShrs.flatten) (initShrCtxStatic paramShrs.flatten) S_sym ρ
      (shrOutFullFold (paramShrs.flatten.filter (fun e => e.ρ == r)))
      (shrExtFullFold (paramShrs.flatten.filter (fun e => e.ρ == r)))
      (RegionAbs.mk id_r [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [] noPureShr) := by
  let shrs := paramShrs.flatten
  let shrs_r := shrs.filter (fun e => e.ρ == r)
  let L := initLoanMap muts shrs
  let S := initShrCtxStatic shrs
  have hns_r : ∀ e ∈ shrs_r, e.ρ ≠ staticRegion := fun e he =>
    (beq_iff_eq.mp (List.mem_filter.mp he).2).symm ▸ hne_r
  let A_r : RegionAbs := RegionAbs.mk id_r [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [] noPureShr
  change ⊢ OwnAbsEntry γt E L S S_sym ρ (shrOutFullFold shrs_r) (shrExtFullFold shrs_r) A_r
  obtain ⟨hmap_m, hmap_s⟩ := hb.maps_agree_ns hdisjExt
  have hnd_out_r : (shrs_r.map InitShrLeaf.ℓ_out).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_out List.filter_sublist).nodup hb.shrs_out_nodup
  have hnd_ext_r : (shrs_r.map InitShrLeaf.ℓ_ext).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hb.shrs_ext_nodup
  have hmut_in : regionAbsLoanMutTys A_r = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ) := by
    dsimp only [regionAbsLoanMutTys, A_r]; rw [List.flatMap_append, hb.mut_out r]
    have hempty : (A_ext r).1.flatMap activeLoanMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr fun w hw => by
        rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    rw [hempty, List.nil_append]
  have hmut_out : regionAbsBorrowMutTys A_r = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ) := by
    dsimp only [regionAbsBorrowMutTys, A_r]; rw [List.flatMap_append, hb.mut_ext r]
    have hempty : (A_out r).1.flatMap activeBorrowMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr fun w hw => by
        rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hm := hb.shr_match e he
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
          · rw [hm.1]; cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, activeBorrowMutTys]
          · exact (unfoldedValMatch_extra_props_ns hm.2.2.2.2).1
        · rfl
    rw [hempty, List.append_nil]
  have hnum_in_mut : A_r.numLoansMut = ((muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)).length := by
    rw [← regionAbsLoanMutTys_length A_r, hmut_in]
  have hnum_out_mut : A_r.numBorrowsMut = ((muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ)).length := by
    rw [← regionAbsBorrowMutTys_length A_r, hmut_out]
  let bs_r := symBs.filter fun b => b.isOwned && b.τ.containsRegion r
  have hex_no_pl : (A_ext r).2.filterMap AbsProj.projLoansSlotData? = [] := by
    rw [hb.ext_projs_eq r, List.filterMap_eq_nil_iff]; intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hou_no_pb : (A_out r).2.filterMap AbsProj.projBorrowsSlotData? = [] := by
    rw [hb.out_projs_eq r, List.filterMap_eq_nil_iff]; intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hlen_p : ((A_out r).2.filterMap AbsProj.projLoansSlotData?).length =
      ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length := by
    rw [hb.out_projs_eq r, hb.ext_projs_eq r]
    have go_len : ∀ bs : List InitSymBLeaf,
        ((bs.map fun b => AbsProj.projLoans b.σ b.τ [r]).filterMap AbsProj.projLoansSlotData?).length =
        ((bs.map fun b => AbsProj.projBorrows b.σ_ext b.τ [r]).filterMap AbsProj.projBorrowsSlotData?).length := by
      intro bs; induction bs with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.map_cons, List.filterMap_cons, AbsProj.projLoansSlotData?, AbsProj.projBorrowsSlotData?]
        cases giveBackDataTy? [r] b.τ with | none => exact ih | some _ => simp only [Option.map_some, List.length_cons]; exact congrArg Nat.succ ih
    exact go_len _
  have hnum_eq : A_r.numInSlots = A_r.numOutSlots := by
    rw [RegionAbs.numInSlots_eq, RegionAbs.numOutSlots_eq, hnum_in_mut, hnum_out_mut]
    dsimp only [A_r]
    rw [List.filterMap_append, hex_no_pl, List.nil_append, List.filterMap_append, hou_no_pb, List.append_nil, hlen_p]
    simp
  dsimp only [OwnAbsEntry]
  isplitl []
  · iapply TriplesAddrAgree.of_noNested
    intro w hw
    rcases List.mem_append.mp hw with hw_e | hw_o
    · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    · rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1]; cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, valNoNestedLoanShr, valHasNoLoanShr]
        · exact (unfoldedValMatch_extra_props_ns hm.2.2.2.2).2.1
      · rfl
  iexists (fun vals => .ret vals), [], iprop(emp), iprop(emp)
  isplitl []
  · ipureintro; refine ⟨hback, fun ℓ hs => ?_⟩
    rw [shrOutFullFold_apply_ns hnd_out_r] at hs
    cases hf : shrs_r.find? (fun e => e.ℓ_out == ℓ) with
    | none => simp [hf] at hs
    | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have he_eq : e.ℓ_out = ℓ := beq_iff_eq.mp (List.find?_some (p := fun x : InitShrLeaf => x.ℓ_out == ℓ) hf)
      obtain ⟨he_shrs, hr_eq⟩ := List.mem_filter.mp hm
      exact List.any_eq_true.mpr ⟨.loanShr e.ℓ_out e.v_in,
        List.mem_append_right _ ((hb.out_mem r _).mpr (.inl ⟨e, he_shrs, beq_iff_eq.mp hr_eq, rfl⟩)),
        by simp [Val.containsLoanShr, he_eq]⟩
  isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  dsimp only [InterpAbs]
  isplitl []
  · ipureintro; intro ℓ
    rw [shrExtFullFold_apply_of_all_nonStatic hns_r hnd_ext_r]
    cases hf : shrs_r.find? (fun e => e.ℓ_ext == ℓ) with
    | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have he_eq := beq_iff_eq.mp (List.find?_some (p := fun x : InitShrLeaf => x.ℓ_ext == ℓ) hf)
      obtain ⟨he_shrs, hr_eq⟩ := List.mem_filter.mp hm
      have hc : A_r.containsTopBorrowShrRes ℓ = Bool.true :=
        List.any_eq_true.mpr ⟨.borrowShr e.ℓ_ext e.τ,
          List.mem_append_left _ ((hb.ext_mem r _).mpr (.inl ⟨e, he_shrs, beq_iff_eq.mp hr_eq, rfl⟩)),
          by simp [Val.containsTopBorrowShrRes, he_eq]⟩
      simp [hc]
    | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq]
      refine Bool.eq_false_iff.mpr fun hc => ?_
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      rcases List.mem_append.mp hw with hw_e | hw_o
      · rcases (hb.ext_mem r w).mp hw_e with ⟨e, he_s, hr_e, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [Val.containsTopBorrowShrRes, beq_iff_eq] at hwc
          have hm_r : e ∈ shrs_r := List.mem_filter.mpr ⟨he_s, beq_iff_eq.mpr hr_e⟩
          have hnone := List.find?_eq_none.mp hf e hm_r
          simp [hwc] at hnone
        · simp [Val.containsTopBorrowShrRes] at hwc
      · rcases (hb.out_mem r w).mp hw_o with ⟨e, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          simp [Val.containsTopBorrowShrRes] at hwc
  have hcov_ext : (shrs_r.map InitShrLeaf.ℓ_ext).Nodup ∧
      ∀ ℓ, (shrExtFullFold shrs_r ℓ).isSome = Bool.true → ℓ ∈ shrs_r.map InitShrLeaf.ℓ_ext := by
    refine ⟨hnd_ext_r, fun ℓ hs => ?_⟩
    obtain ⟨e, he, _, rfl⟩ := shrExtFullFold_isSome_iff_static.mp hs
    exact List.mem_map_of_mem he
  have hS_r : ∀ b ∈ bs_r, S_sym b.σ = S_sym b.σ_ext := fun b hb_m =>
    hS_eq b (List.mem_filter.mp hb_m).1 (Bool.and_eq_true_iff.mp (List.mem_filter.mp hb_m).2).1
  isplit
  · iintro _ %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr _ _ Hpsi
    imodintro
    iexists (shrs_r.map InitShrLeaf.ℓ_ext)
    isplitl []; · ipureintro; exact hcov_ext
    isplitl [Hshr]
    · iapply (shrTokBag_out_to_ext_ns hns_r hnd_out_r hnd_ext_r (fun e he => by
        have he' := (List.mem_filter.mp he).1
        exact ⟨(hmap_s e he').1.trans (hmap_s e he').2.1.symm,
          (hmap_s e he').2.2.2.2.1.trans ((hmap_s e he').2.2.2.2.2.1 (hns_r e he)).symm⟩) hnd_in hcov_in) $$ Hshr
    · irevert Hpsi; dsimp only [A_r]; iintro Hpsi
      icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mp $$ Hpsi with ⟨_, Hpsi_out⟩
      iapply (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
      isplitl [Hpsi_out]
      · irevert Hpsi_out; rw [hb.out_projs_eq r]; iintro Hpsi_out
        rw [hb.ext_projs_eq r]
        iapply absProjShrInputs_to_outputs_ns hS_r $$ Hpsi_out
      · iapply (absProjShrOutputs_emp_of_noProjBorrows (γt := γt) (S_sym := S_sym) fun σ τ R hm => by
          rw [hb.out_projs_eq r] at hm; obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
        ipureintro; trivial
  · iintro %loanHVs %Φ_fail %Ψ %ls_in ⟨%hlen_lvs, %hnd_in, %hcov_in⟩ Hwp Hmut Hpmut _ Hshr _ _ Hpsi
    irevert Hwp
    simp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail_ret]
    iintro Hwp; imod Hwp with HΨ; imodintro
    iexists loanHVs, (shrs_r.map InitShrLeaf.ℓ_ext)
    isplitl []; · ipureintro; exact ⟨hlen_lvs.trans hnum_eq, hcov_ext⟩
    iframe HΨ
    have htake_eq : loanHVs.take A_r.numBorrowsMut = loanHVs.take A_r.numLoansMut := by
      rw [hnum_out_mut, hnum_in_mut, List.length_map, List.length_map]
    have hdrop_eq : loanHVs.drop A_r.numBorrowsMut = loanHVs.drop A_r.numLoansMut := by
      rw [hnum_out_mut, hnum_in_mut, List.length_map, List.length_map]
    isplitl [Hmut]
    · rw [htake_eq]
      irevert Hmut; rw [hmut_in, hmut_out]; iintro Hmut
      iapply (absMutLoanInputs_to_borrowOutputs_ns fun m hm => by
        have hm' := (List.mem_filter.mp hm).1
        exact (hmap_m m hm').1.trans (hmap_m m hm').2.1.symm) $$ Hmut
    isplitl [Hpmut]
    · rw [hdrop_eq]
      have hlen0_in : (loanHVs.drop A_r.numLoansMut |>.take 0).length =
          ((A_ext r).2.filterMap AbsProj.projLoansSlotData?).length := by simp [hex_no_pl]
      have hdrop_len : (loanHVs.drop A_r.numLoansMut).length =
          ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length := by
        rw [List.length_drop, hlen_lvs, RegionAbs.numInSlots_eq]
        dsimp only [A_r]; rw [List.filterMap_append, hex_no_pl, List.nil_append, hlen_p]; omega
      have hpmut_split : absProjMutInputs (GF := GF) γt S_sym ((A_ext r).2 ++ (A_out r).2)
          (loanHVs.drop A_r.numLoansMut) ⊢
          absProjMutInputs γt S_sym (A_out r).2 (loanHVs.drop A_r.numLoansMut) := by
        conv => lhs; arg 4; rw [← List.take_append_drop 0 (loanHVs.drop A_r.numLoansMut)]
        refine (absProjMutInputs_append (GF := GF) hlen0_in).mp.trans ?_
        rw [List.drop_zero]; iintro ⟨_, H⟩; iexact H
      have hlen_t_out : ((loanHVs.drop A_r.numLoansMut).take
            ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length).length =
          ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length := by
        rw [List.length_take, hdrop_len, Nat.min_self]
      have hpmut_join : absProjMutOutputs (GF := GF) γt S_sym (A_ext r).2 (loanHVs.drop A_r.numLoansMut) ∗
          absProjMutOutputs γt S_sym (A_out r).2 [] ⊢
          absProjMutOutputs γt S_sym ((A_ext r).2 ++ (A_out r).2) (loanHVs.drop A_r.numLoansMut) := by
        conv => rhs; arg 4; rw [← List.take_append_drop ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length
          (loanHVs.drop A_r.numLoansMut)]
        rw [List.take_of_length_le (Nat.le_of_eq hdrop_len), List.drop_of_length_le (Nat.le_of_eq hdrop_len)]
        exact (absProjMutOutputs_append (GF := GF) (by simpa [List.take_of_length_le (Nat.le_of_eq hdrop_len)] using hlen_t_out)).mpr
      irevert Hpmut; dsimp only [A_r]; iintro Hpmut
      icases hpmut_split $$ Hpmut with Hpmut_out
      iapply hpmut_join
      isplitl [Hpmut_out]
      · irevert Hpmut_out; rw [hb.out_projs_eq r]; iintro Hpmut_out
        rw [hb.ext_projs_eq r]
        iapply absProjMutInputs_to_outputs_ns hS_r $$ Hpmut_out
      · have hemp_pm : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.projBorrowsSlotData?.isSome = Bool.false) →
            (emp : IProp GF) ⊢ absProjMutOutputs γt S_sym ps [] := by
          intro ps hps; induction ps with
          | nil => exact .rfl
          | cons p ps ih =>
            have hp0 := hps p List.mem_cons_self
            have ih' := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
            cases p with
            | projBorrows _ τ R =>
              dsimp only [AbsProj.projBorrowsSlotData?] at hp0
              cases hgb : giveBackDataTy? R τ
              · dsimp only [absProjMutOutputs]; rw [hgb]; exact ih'
              · rw [hgb] at hp0; cases hp0
            | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
        iapply (hemp_pm (A_out r).2 fun p hp => by
          rw [hb.out_projs_eq r] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl)
        ipureintro; trivial
    isplitl [Hshr]
    · iapply (shrTokBag_out_to_ext_ns hns_r hnd_out_r hnd_ext_r (fun e he => by
        have he' := (List.mem_filter.mp he).1
        exact ⟨(hmap_s e he').1.trans (hmap_s e he').2.1.symm,
          (hmap_s e he').2.2.2.2.1.trans ((hmap_s e he').2.2.2.2.2.1 (hns_r e he)).symm⟩) hnd_in hcov_in) $$ Hshr
    · irevert Hpsi; dsimp only [A_r]; iintro Hpsi
      icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mp $$ Hpsi with ⟨_, Hpsi_out⟩
      iapply (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
      isplitl [Hpsi_out]
      · irevert Hpsi_out; rw [hb.out_projs_eq r]; iintro Hpsi_out
        rw [hb.ext_projs_eq r]
        iapply absProjShrInputs_to_outputs_ns hS_r $$ Hpsi_out
      · iapply (absProjShrOutputs_emp_of_noProjBorrows (γt := γt) (S_sym := S_sym) fun σ τ R hm => by
          rw [hb.out_projs_eq r] at hm; obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
        ipureintro; trivial

theorem initAbsList_own_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val × List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {S_sym : SymCtx} (hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ = S_sym b.σ_ext)
    {absIds : List AbsId} {regions : List RegionVar}
    (hlen : absIds.length = regions.length) (hnd_abs : absIds.Nodup) (hnd_reg : regions.Nodup)
    (hnoStaticReg : regions.contains staticRegion = Bool.false)
    (hregs : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → e.ρ ∈ regions)
    {ρ : SemEnv Eff} (hbacks : ∀ id ∈ absIds, ρ.getBack id = some (fun vals => .ret vals))
    (noPureShr : Bool := Bool.false) :
    let shrs := paramShrs.flatten
    let A_in := (absIds.zip regions).map fun (id, r) =>
      RegionAbs.mk id [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [] noPureShr
    (foldAbsFrac A_in (initFracsOut shrs absIds regions) = shrExtFullFold shrs) ∧
    (⊢@{IProp GF} OwnAbsList (Eff := Eff) γt E (initLoanMap muts shrs) (initShrCtxStatic shrs) S_sym ρ
      (initFracsReq shrs absIds regions) (initFracsOut shrs absIds regions) A_in) := by
  intro shrs A_in
  refine ⟨?_, ?_⟩
  · funext ℓ
    have hfold_eq : foldAbsFrac A_in (initFracsOut shrs absIds regions) ℓ =
        (regions.foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun e => e.ρ == r))) acc)
          FracMap.empty) ℓ := by
      have go : ∀ (ps : List (AbsId × RegionVar)),
          (∀ p ∈ ps, initRegionOf absIds regions p.1 = some p.2) →
          foldAbsFrac (ps.map fun (id, r) =>
              RegionAbs.mk id [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [] noPureShr)
            (initFracsOut shrs absIds regions) =
          (ps.map Prod.snd).foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun e => e.ρ == r))) acc)
            FracMap.empty := by
        intro ps hps; induction ps with
        | nil => rfl
        | cons p ps ih =>
          rcases p with ⟨id, r⟩
          simp only [List.map_cons, foldAbsFrac_cons, List.foldr_cons]
          have hr : initFracsOut shrs absIds regions id = shrExtFullFold (shrs.filter (fun e => e.ρ == r)) := by
            simp [initFracsOut, hps (id, r) (.head _)]
          rw [hr, ih (fun q hq => hps q (.tail _ hq))]
      have hsnd : ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length → (xs.zip ys).map Prod.snd = ys := by
        intro xs ys hl; induction xs generalizing ys with
        | nil => cases ys <;> simp at hl ⊢
        | cons x xs ih =>
          cases ys with | nil => simp at hl | cons y ys =>
            simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (y :: ·) (ih (Nat.succ.inj hl))
      rw [go (absIds.zip regions) (fun ⟨id, r⟩ hm => initRegionOf_mem_ns hlen hnd_abs hm), hsnd hlen]
    rw [hfold_eq, shrExtFullFold_apply_static hb.shrs_ext_nodup]
    have hfilt_nd : ∀ r, ((shrs.filter (fun e => e.ρ == r)).map InitShrLeaf.ℓ_ext).Nodup :=
      fun r => (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hb.shrs_ext_nodup
    have hfilt_ns : ∀ {r : RegionVar}, r ∈ regions → ∀ e ∈ shrs.filter (fun e => e.ρ == r), e.ρ ≠ staticRegion :=
      fun hr e he => (beq_iff_eq.mp (List.mem_filter.mp he).2).symm ▸ ne_staticRegion_of_mem_regions hnoStaticReg hr
    have hz_list : ∀ {rs : List RegionVar}, (∀ r ∈ rs, r ∈ regions) →
        (∀ r ∈ rs, (shrs.filter (fun x => x.ρ == r)).find? (fun x => x.ℓ_ext == ℓ) = none) →
        (rs.foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun x => x.ρ == r))) acc) FracMap.empty) ℓ = none := by
      intro rs hrs hall; induction rs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.foldr_cons, FracMap.add_apply,
          shrExtFullFold_apply_of_all_nonStatic (hfilt_ns (hrs r (.head _))) (hfilt_nd r),
          hall r (.head _), ih (fun r' hr' => hrs r' (.tail _ hr')) (fun r' hr' => hall r' (.tail _ hr')),
          optQpAdd, Option.map_none]
    cases hf : shrs.find? (fun e => e.ρ != staticRegion && e.ℓ_ext == ℓ) with
    | none =>
      exact hz_list (fun _ h => h) fun r hr =>
        List.find?_eq_none.mpr fun e he hc => by
          have he_m := (List.mem_filter.mp he).1
          have hne_b : (e.ρ != staticRegion) = Bool.true :=
            bne_iff_ne.mpr (hfilt_ns hr e he)
          exact List.find?_eq_none.mp hf e he_m (by simp [hne_b, hc])
    | some e =>
      obtain ⟨he_mem, hne_b, he_eq⟩ :=
        list_find?_filter_some_inv (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hf
      have hne_e : e.ρ ≠ staticRegion := bne_iff_ne.mp hne_b
      have hf_raw : shrs.find? (fun x => x.ℓ_ext == ℓ) = some e := by
        subst he_eq; exact list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he_mem
      have hne_none : ∀ {r : RegionVar}, e.ρ ≠ r →
          (shrs.filter (fun x => x.ρ == r)).find? (fun x => x.ℓ_ext == ℓ) = none := fun hne =>
        List.find?_eq_none.mpr fun x hx hc => by
          obtain ⟨hx_m, hx_r⟩ := List.mem_filter.mp hx
          have h1 := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup hx_m
          rw [beq_iff_eq.mp hc, hf_raw] at h1
          exact hne ((Option.some.inj h1.symm) ▸ beq_iff_eq.mp hx_r)
      have go_some : ∀ {rs : List RegionVar}, (∀ r ∈ rs, r ∈ regions) → rs.Nodup → e.ρ ∈ rs →
          (rs.foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun x => x.ρ == r))) acc) FracMap.empty) ℓ =
            some e.q.toShrFrac := by
        intro rs hrs hnd_r hm_r; induction rs with
        | nil => cases hm_r
        | cons r rs ih =>
          obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hnd_r
          simp only [List.foldr_cons, FracMap.add_apply,
            shrExtFullFold_apply_of_all_nonStatic (hfilt_ns (hrs r (.head _))) (hfilt_nd r)]
          rcases List.mem_cons.mp hm_r with rfl | htl
          · have he_r : e ∈ shrs.filter (fun x => x.ρ == e.ρ) := List.mem_filter.mpr ⟨he_mem, beq_self_eq_true _⟩
            have hf_r : (shrs.filter (fun x => x.ρ == e.ρ)).find? (fun x => x.ℓ_ext == ℓ) = some e := by
              subst he_eq; exact list_find?_unique_key InitShrLeaf.ℓ_ext (hfilt_nd e.ρ) he_r
            rw [hf_r, hz_list (fun r' hr' => hrs r' (.tail _ hr'))
              (fun r' hr' => hne_none fun h => hr_not (by rw [h]; exact hr'))]; simp [optQpAdd]
          · rw [hne_none (fun h => hr_not (by rw [← h]; exact htl)),
              ih (fun r' hr' => hrs r' (.tail _ hr')) hnd_rs htl]; simp [optQpAdd]
      exact go_some (fun _ h => h) hnd_reg (hregs e he_mem hne_e)
  · unfold OwnAbsList
    have go : ∀ (ps : List (AbsId × RegionVar)),
        (∀ p ∈ ps, initRegionOf absIds regions p.1 = some p.2 ∧
          p.2 ≠ staticRegion ∧
          ρ.getBack p.1 = some (fun vals => .ret vals)) →
        ⊢@{IProp GF} [∗list] A ∈ ps.map (fun (id, r) =>
              RegionAbs.mk id [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [] noPureShr),
          OwnAbsEntry (Eff := Eff) γt E (initLoanMap muts shrs) (initShrCtxStatic shrs) S_sym ρ
            (initFracsReq shrs absIds regions A.absId) (initFracsOut shrs absIds regions A.absId) A := by
      intro ps hps; induction ps with
      | nil => dsimp only [List.map]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      | cons p ps ih =>
        rcases p with ⟨id, r⟩
        obtain ⟨hr_eq, hne_r, hb_eq⟩ := hps (id, r) (.head _)
        dsimp only [List.map]
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl []
        · dsimp only [initFracsReq, initFracsOut]
          rw [hr_eq]; dsimp only
          iapply initAbsEntry_own_ns (noPureShr := noPureShr) hb hdisjExt hS_eq hne_r hb_eq
        · iapply ih fun q hq => hps q (.tail _ hq)
    exact go (absIds.zip regions) fun ⟨id, r⟩ hm =>
      ⟨initRegionOf_mem_ns hlen hnd_abs hm,
       ne_staticRegion_of_mem_regions hnoStaticReg (List.of_mem_zip hm).2,
       hbacks id (List.of_mem_zip hm).1⟩

theorem initSym_rho0_props_ns {Eff : LeanDev.ITree.Effect} {fd : FunDecl}
    {A_ext A_out : RegionVar → List Val × List AbsProj} {paramVals : List Val} {As : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hnd_p : (fd.params.map Prod.fst).Nodup) (hh_len : arg_hvs.length = fd.params.length)
    (hnd_As : (As.map RegionAbs.absId).Nodup)
    (hexp : ∀ e ∈ paramShrs.flatten,
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in) :
    let ρ₀ : SemEnv Eff := initSymEnv fd (As.map RegionAbs.absId) paramVals As arg_hvs
    (∀ s ∈ syms, ρ₀.getVar (.sym s.σ) = some s.hv) ∧
    (∀ A ∈ As, A.isStatic = Bool.false → ρ₀.getBack A.absId = some (fun vals => .ret vals)) ∧
    (∀ A ∈ As, A.isStatic = Bool.true → ρ₀.getBack A.absId = some (fun _ => .ret [])) ∧
    List.Forall₂ (fun x hv => ρ₀.getVar (.prog x) = some hv) (fd.params.map Prod.fst) arg_hvs := by
  intro ρ₀
  have hbs := hb.bind_syms As (initParamsEnv (E := Eff) (fd.params.map Prod.fst) arg_hvs).vars hexp
  refine ⟨fun s hs => ?_,
    fun A hA hns => getBack_initSymEnv_nonStatic_of_nodup fd paramVals As arg_hvs hnd_As hA hns,
    fun A hA hst => getBack_initSymEnv_static_of_nodup fd paramVals As arg_hvs hnd_As hA hst, ?_⟩
  · dsimp only [ρ₀, initSymEnv]; rw [getVar_initAbsEnv]
    have hvars : ∀ (pairs : List (Val × DataVal)) (ρ : SemEnv Eff),
        (pairs.foldl (fun acc (vp, dvp) => SemEnv.bindValSyms (Val.expandShrLoans As vp) dvp acc) ρ).vars =
          pairs.foldl (fun acc (vp, dvp) => bindValSymsData (Val.expandShrLoans As vp) dvp acc) ρ.vars := by
      intro pairs ρ; induction pairs generalizing ρ with | nil => rfl | cons p ps ih => exact ih _
    dsimp only [initSymsEnv, SemEnv.getVar]; rw [hvars]; exact hbs.1 s hs
  · have go_f2 : ∀ {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β},
        xs.length = ys.length → (∀ k (hx : k < xs.length) (hy : k < ys.length), R xs[k] ys[k]) →
        List.Forall₂ R xs ys := by
      intro α β R xs ys hlen hget; induction xs generalizing ys with
      | nil => cases ys with | nil => exact .nil | cons _ _ => simp at hlen
      | cons x xs ih =>
        cases ys with | nil => simp at hlen | cons y ys =>
          exact .cons (hget 0 (by simp) (by simp))
            (ih (Nat.succ.inj hlen) fun k hx hy => hget (k + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))
    refine go_f2 (by simp [hh_len]) fun k hk₁ hk₂ => ?_
    simp only [List.length_map] at hk₁
    obtain ⟨⟨x, τ⟩, hx⟩ : ∃ p, fd.params[k]? = some p := ⟨fd.params[k], List.getElem?_eq_getElem hk₁⟩
    have ha : arg_hvs[k]? = some arg_hvs[k] := List.getElem?_eq_getElem hk₂
    simpa [List.getElem_map, Prod.fst, (List.getElem?_eq_some_iff.mp hx).2] using
      getVar_initSymEnv_prog (E := Eff) fd (As.map RegionAbs.absId) paramVals As arg_hvs hnd_p hx ha

private theorem initSym_findSharedLoan_props_ns {fd : FunDecl} {absIds : List AbsId}
    {staticId : AbsId}
    {A_ext A_out : RegionVar → List Val × List AbsProj} {paramVals : List Val} {A_in : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hinit : InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in))
    (hnested : fd.nestedInnerRegions = [])
    (hA_in : A_in = ((absIds.zip fd.regions).map fun (id, r) =>
      RegionAbs.mk id [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [] (!fd.isPureShrCallee)) ++
      mkStaticOutAbs staticId (A_out staticRegion).1)
    (hparams : ProjOutputList State.empty (fd.params.map Prod.snd) paramVals A_out)
    (hb : InitParamsBundle fd.params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hregs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) :
    let Ω₀ := fd.initSymState paramVals A_in
    let Ω_p := (State.empty.pushAbsList A_in).bindVars ((fd.params.map Prod.fst).zip paramVals)
    (∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → e.ρ ∈ fd.regions) ∧
    (∀ m ∈ muts, m.ρ ≠ staticRegion → m.ρ ∈ fd.regions) ∧
    (∀ ℓ, Ω_p.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ) ∧
    (∀ ℓ, A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = Ω₀.findSharedLoanVal? ℓ) ∧
    (∀ e ∈ paramShrs.flatten, Ω₀.findSharedLoanVal? e.ℓ_out = some e.v_in) ∧
    (∀ ℓ w, Ω₀.findSharedLoanVal? ℓ = some w →
      ∃ e ∈ paramShrs.flatten, e.ℓ_out = ℓ ∧ w = e.v_in) := by
  intro Ω₀ Ω_p
  obtain ⟨hwf₀, hu₀, _⟩ := InitSym.partialWF_and_loanShr hinit hnested
  have hlen_abs := InitSym.regions_length hinit
  have he_reg : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → e.ρ ∈ fd.regions := fun e he hne => by
    have hw := (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
    obtain ⟨τ, hτ, hr⟩ := projOutputList_mem_allRegions_ns hparams hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact mem_regions_of_allRegions_ne_static (hregs p hp) hr hne
  have hm_reg : ∀ m ∈ muts, m.ρ ≠ staticRegion → m.ρ ∈ fd.regions := fun m hm hne => by
    have hw := (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩)
    obtain ⟨τ, hτ, hr⟩ := projOutputList_mem_allRegions_ns hparams hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact mem_regions_of_allRegions_ne_static (hregs p hp) hr hne
  have hv_none : ∀ {τs vs A_o}, ProjOutputList State.empty τs vs A_o →
      ∀ v ∈ vs, ∀ ℓ, v.findSharedLoan? ℓ = none := by
    intro τs vs A_o hp; induction hp with
    | nil => nofun
    | cons h₀ _ _ ih =>
      intro v hv ℓ
      exact (List.mem_cons.mp hv).elim (fun h => h ▸ ProjOutput.val_findSharedLoan?_eq_none h₀ ℓ) (fun h => ih v h ℓ)
  have henv_none_of : ∀ {Ω : State} (h : ∀ id v, Ω id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none) (ℓ : Loan),
      Ω.findSharedLoanVal? ℓ = Ω.abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) := by
    intro Ω h ℓ; unfold State.findSharedLoanVal?
    have hn : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) = none :=
      List.findSome?_eq_none_iff.mpr fun ⟨id, v⟩ hm =>
        h id v ((Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm) ℓ
    rw [hn]; rfl
  have hΩ₀_env : ∀ id v, Ω₀ id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none := by
    intro id v hg ℓ
    rcases InitSym.env_lookup_cases hinit hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
    · rfl
    · exact hv_none hparams v (List.of_mem_zip hm).2 ℓ
  have hΩp_env : ∀ id v, Ω_p id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none := by
    have go : ∀ (Ω : State) (ps : List (Var × Val)),
        (∀ id v, Ω id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none) →
        (∀ p ∈ ps, ∀ ℓ, p.2.findSharedLoan? ℓ = none) →
        ∀ id v, (Ω.bindVars ps) id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none := by
      intro Ω ps hΩ hps; induction ps generalizing Ω with
      | nil => exact hΩ
      | cons p ps ih =>
        rcases p with ⟨x, u⟩
        refine ih (Ω.set (.var x) u) (fun id' w' hg' ℓ => ?_) (fun q hq => hps q (.tail _ hq))
        by_cases hx : id' = .var x
        · subst hx; rw [State.set_self] at hg'; cases hg'; exact hps (x, u) (.head _) ℓ
        · rw [State.set_ne _ _ hx] at hg'; exact hΩ id' w' hg' ℓ
    exact go (State.empty.pushAbsList A_in) _ (fun id v hg => by simp [State.pushAbsList_apply, State.empty_apply] at hg)
      (fun p hp ℓ => hv_none hparams p.2 (List.of_mem_zip hp).2 ℓ)
  have hΩp_abs : Ω_p.abs = A_in := by simp [Ω_p, State.pushAbsList, State.empty]
  have hΩ₀_abs : Ω₀.abs = A_in := FunDecl.initSymState_abs fd paramVals A_in
  have hA_eq_Ω₀ : ∀ ℓ, A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = Ω₀.findSharedLoanVal? ℓ :=
    fun ℓ => by rw [henv_none_of hΩ₀_env ℓ, hΩ₀_abs]
  have hΩp_eq_Ω₀ : ∀ ℓ, Ω_p.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ :=
    fun ℓ => by rw [henv_none_of hΩp_env ℓ, hΩp_abs, hA_eq_Ω₀ ℓ]
  refine ⟨he_reg, hm_reg, hΩp_eq_Ω₀, hA_eq_Ω₀, fun e he => ?_, fun ℓ w hfind => ?_⟩
  · have hw_out : Val.loanShr e.ℓ_out e.v_in ∈ (A_out e.ρ).1 :=
      (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
    have hex_A : ∃ A_r ∈ Ω₀.abs, Val.loanShr e.ℓ_out e.v_in ∈ A_r.vals := by
      by_cases hst : e.ρ = staticRegion
      · rw [hst] at hw_out
        refine ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out staticRegion).1, projs := [] }, ?_, hw_out⟩
        rw [hΩ₀_abs, hA_in]
        exact List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hw_out)
      · obtain ⟨idx, hidx, hr_eq⟩ := List.getElem_of_mem (he_reg e he hst)
        have hidx_a : idx < absIds.length := hlen_abs.symm ▸ hidx
        let A_r : RegionAbs := RegionAbs.mk (absIds[idx]'hidx_a) [e.ρ]
          ((A_ext e.ρ).1 ++ (A_out e.ρ).1) ((A_ext e.ρ).2 ++ (A_out e.ρ).2) [] [] (!fd.isPureShrCallee)
        refine ⟨A_r, ?_, List.mem_append_right _ hw_out⟩
        rw [hΩ₀_abs, hA_in]
        have hz := List.getElem_mem (l := absIds.zip fd.regions) (n := idx) (by simp [List.length_zip]; omega)
        refine List.mem_append_left _ (List.mem_map.mpr ⟨(absIds[idx]'hidx_a, e.ρ), ?_, rfl⟩)
        simpa [List.getElem_zip, hr_eq] using hz
    obtain ⟨A_r, hA_mem, hw_mem⟩ := hex_A
    obtain ⟨j, hj, hw_eq⟩ := List.getElem_of_mem hw_mem
    have hlook : Ω₀.lookup (.abs A_r.absId j) = some (.loanShr e.ℓ_out e.v_in) := by
      have hfind_abs : Ω₀.findAbs? A_r.absId = some A_r :=
        list_find?_unique_key RegionAbs.absId hwf₀.allUniqueAbs hA_mem
      simp [State.lookup, hfind_abs, hj, hw_eq]
    exact State.findSharedLoanVal?_of_lookup_loanShr (hu₀ e.ℓ_out) hlook (hwf₀.allUniqueAbs.uniqueAbsIn _)
  · rw [← hA_eq_Ω₀ ℓ] at hfind
    obtain ⟨_, A, _, hA_eq, hAf, _⟩ := List.findSome?_eq_some_iff.mp hfind
    have hAm : A ∈ A_in := by rw [hA_eq]; simp
    obtain ⟨_, z, _, hz_eq, hzf, _⟩ := List.findSome?_eq_some_iff.mp hAf
    have hzm : z ∈ A.vals := by rw [hz_eq]; simp
    have hout_case : ∀ {r : RegionVar}, z ∈ (A_out r).1 →
        ∃ e ∈ paramShrs.flatten, e.ℓ_out = ℓ ∧ w = e.v_in := fun {r} hz_o => by
      rcases (hb.out_mem r z).mp hz_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hfz : e.v_in.findSharedLoan? ℓ = none := by
          have hm := hb.shr_match e he
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
          · rw [hm.1]; cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.findSharedLoan?]
          · exact (unfoldedValMatch_extra_props_ns hm.2.2.2.2).2.2.1 ℓ
        simp only [Val.findSharedLoan?, hfz] at hzf
        by_cases hl : e.ℓ_out == ℓ
        · simp only [hl, ↓reduceIte, Option.some.injEq] at hzf
          exact ⟨e, he, beq_iff_eq.mp hl, hzf.symm⟩
        · simp [hl] at hzf
      · simp [Val.findSharedLoan?] at hzf
    rw [hA_in] at hAm
    rcases List.mem_append.mp hAm with hAm_main | hAm_stat
    · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hAm_main
      rcases List.mem_append.mp hzm with hz_e | hz_o
      · rcases (hb.ext_mem r z).mp hz_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.findSharedLoan?] at hzf
      · exact hout_case hz_o
    · rw [(mem_mkStaticOutAbs_absId hAm_stat).2.2.1] at hzm
      exact hout_case hzm

/-- Stage 1a `InitSym.mk` entry soundness lifted onto `OwnStateNestedBaseFrameAt` and
    `NestedReorgBaseWF` with the trivial `NestedResCtx`. -/
theorem initSym_mk_entry_nested_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {prog : Prog} {fnEnv : FnEnv Eff} {fd : LLBC.FunDecl} {f_sem : FnSem Eff}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    (hfind_sem : fnEnv i.fnName = some f_sem)
    {absIds : List AbsId} {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val}
    {Ω₀ : State} {e_body : ContITree Eff (FnOutcome Eff)}
    (hinit : InitSym (toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hregs : ∀ p ∈ (toSymbolicFunDecl fd).params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ (toSymbolicFunDecl fd).regions)
    (hsem_eq : ∀ args : EraseTuple ((toSymbolicFunDecl fd).params.map Prod.snd),
      f_sem (toDataTuple ((toSymbolicFunDecl fd).params.map Prod.snd) args) =
        initSymWrapITree (toSymbolicFunDecl fd) (Ω₀.abs.map RegionAbs.absId) paramVals Ω₀.abs e_body
          (toDataTuple ((toSymbolicFunDecl fd).params.map Prod.snd) args))
    {calleeEnv : PL.Iris.VarEnv} {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = i.arg_pls.length)
    (hl_len : localBlocks'.length = (PL.compileFunDecl fd).locals.length)
    (henv : ∀ x, calleeEnv x = PL.lookupVarBlock
      ((PL.compileFunDecl fd).params.zip paramBlocks ++
        ((PL.compileFunDecl fd).retVar, retBlock) ::
          ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x) :
    ⊢@{IProp GF}
      funSpecPreBodyNested γt E fnEnv i -∗
      (retBlock ↦sz fd.retTy.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
        localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
      LLBC.Iris.LUpd γt E iprop(
        ∃ (muts : List InitMutLeaf) (paramShrs : List (List InitShrLeaf)) (syms : List InitSymLeaf)
            (symBs : List InitSymBLeaf)
            (A_out : RegionVar → List Val × List AbsProj) (ρ₀ : SemEnv Eff),
          ⌜InitParamsBundle (toSymbolicFunDecl fd).params A_ext paramVals A_out i.arg_llbcs i.arg_hvs i.shrArgs
              muts paramShrs syms symBs ∧
            (∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ) ∧
            (∀ σ, AbsMap.containsSym A_ext σ → ¬ AbsMap.containsSym A_out σ) ∧
            (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
              ∀ hvs, hvs.length = (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
                  fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
                absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
                  concreteProjMut γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
                    fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs) ∧
            (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
              absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
                rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
                  concreteProjShr γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
                    fun q => adtShrSlotsAt r q.1.2 q.2)) ∧
            EnvMatchesBMap (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock) calleeEnv ∧
            NestedReorgBaseWF Ω₀ ρ₀⌝ ∗
          OwnStateNestedBaseFrameAt γt E (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
            (shrExtFullFold paramShrs.flatten)
            (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
            ({} : NestedResCtx GF) Ω₀ ρ₀ (initExtSymCtx symBs) ∗
          LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (e_body ρ₀) i.Ψ_itree) := by
  let fd_sym := toSymbolicFunDecl fd
  let bMap := entryBMap fd_sym paramBlocks localBlocks' retBlock
  obtain ⟨_, _, hnd_pl⟩ := InitSym.nodup_plCompileFunDecl hinit
  have hlen_p_sym : fd_sym.params.length = fd.params.length := by simp [fd_sym, toSymbolicFunDecl]
  have hlen_l_sym : fd_sym.locals.length = fd.locals.length := by simp [fd_sym, toSymbolicFunDecl]
  have hlen_pls : i.arg_pls.length = fd_sym.params.length := by
    dsimp only [fd_sym]; rw [← hi_fd]; exact i.hlen_pls
  have hb_len_f : paramBlocks.length = fd.params.length := hb_len.trans (hlen_pls.trans hlen_p_sym)
  have hl_len_f : localBlocks'.length = fd.locals.length := by simpa [PL.compileFunDecl] using hl_len
  have hbmap_env : EnvMatchesBMap bMap calleeEnv := bMap_entry_matches_calleeEnv_ns hnd_pl hb_len_f hl_len_f henv
  obtain ⟨hwf₀, hu₀, hclean₀⟩ := InitSym.partialWF_and_loanShr hinit hnested
  obtain ⟨henv_bor₀, hshr_bor₀⟩ := InitSym.borrowsHaveLoan hinit hregs
  cases hinit with
  | mkNested hne => exact absurd hnested hne
  | mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hnested' hself hout hstaticDisj hnoStaticReg hparamShape =>
    rename_i A_out A_in staticId
    have h_init : InitSym fd_sym absIds A_ext paramVals (fd_sym.initSymState paramVals A_in) :=
      .mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hnested' hself hout hstaticDisj hnoStaticReg hparamShape
    iintro Hpre Hret_sz Hret_sl Hblocks
    dsimp only [funSpecPreBodyNested]
    have hisN2 : i.fd.isStage1bNested2Sig = Bool.false := by
      simp only [FunDecl.isStage1bNested2Sig, Bool.and_eq_false_iff, Bool.not_eq_false']
      left; left; left
      rw [hi_fd, nestedInnerRegionsOf_eq]
      change fd_sym.nestedInnerRegions.isEmpty = Bool.true
      rw [hnested]; rfl
    icases Hpre with ⟨%f_sem', ⟨%hfind_sem', %hl_len, %hh_len, _, %htm_raw, %hsm_raw⟩, Hargs, Hraw, Hwp⟩
    have htm : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        fd_sym.params (i.arg_llbcs.zip i.arg_hvs) := by
      dsimp only [fd_sym]; rw [← hi_fd]
      by_cases hflat_sig : i.fd.isStage1aFlatSig = Bool.true
      · simpa [hflat_sig] using htm_raw
      · have hfl_f : i.fd.isStage1aFlatSig = Bool.false := Bool.eq_false_iff.mpr hflat_sig
        simp only [hfl_f, hisN2, Bool.false_eq_true, ↓reduceIte] at htm_raw
        have hflat_params : ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj},
            InitExtern State.empty τ A → τ.flatMut = Bool.true := by
          intro τ A h_e
          induction h_e with
          | symbolic hnb => exact Ty.flatMut_of_hasBorrows_false hnb
          | pair _ _ _ _ ih₀ ih₁ => simp [Ty.flatMut, ih₀, ih₁]
          | shared hnb _ => simpa [Ty.flatMut] using Ty.flatMut_of_hasBorrows_false hnb
          | sharedOpaque _ hfl _ _ _ => exact hfl
          | sharedUnfold _ hunf _ _ _ _ => exact Ty.canUnfoldShared_flatMut hunf
          | «mut» hnb _ => simpa [Ty.flatMut] using hnb
          | symProj _ hfl _ _ _ => exact hfl
        have dag_to_llbc : ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
            τ.flatMut = Bool.true → TyMatchesLLBCDag τ v hv → TyMatchesLLBC τ v hv := by
          intro τ v hv hfl hd
          induction hd with
          | plain hnb hp => exact .plain hnb hp
          | pair _ _ ih₀ ih₁ =>
            simp only [Ty.flatMut, Bool.and_eq_true] at hfl
            exact .pair (ih₀ hfl.1) (ih₁ hfl.2)
          | «mut» hnb hp => exact .mut hnb hp
          | shr hnb => exact .shr hnb
          | left _ hsz ih =>
            simp only [Ty.flatMut, Bool.and_eq_true] at hfl
            exact .left (ih hfl.1) hsz
          | right _ hsz ih =>
            simp only [Ty.flatMut, Bool.and_eq_true] at hfl
            exact .right (ih hfl.2) hsz
          | adt hbor heq hmv hlen => exact .adt hbor heq hmv hlen
          | mutProj hbor _ _ => simp [Ty.flatMut, hbor] at hfl
          | shrProj hbor hfl' ht => exact .shrProj hbor hfl' ht
        let rec list_flat : ∀ {τs : List Ty} {A : RegionVar → List Val × List AbsProj},
            InitExternList State.empty τs A → ∀ τ ∈ τs, τ.flatMut = Bool.true
          | [], _, .nil, _, hτ => by cases hτ
          | _ :: _, _, .cons hh ht _ _, τ, hτ => by
            rcases List.mem_cons.mp hτ with rfl | htl
            · exact hflat_params hh
            · exact list_flat ht τ htl
        have hfl_ps : ∀ p ∈ i.fd.params, p.2.flatMut = Bool.true := fun p hp => by
          rw [hi_fd] at hp
          exact list_flat hext p.2 (List.mem_map_of_mem hp)
        have go : ∀ {ps : List (Var × Ty)} {qs : List (LLBC.Val × DataVal)},
            (∀ p ∈ ps, p.2.flatMut = Bool.true) →
            List.Forall₂ (fun p v_hv => TyMatchesLLBCDag p.2 v_hv.1 v_hv.2) ps qs →
            List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps qs := by
          intro ps qs hfp hf
          induction hf with
          | nil => exact .nil
          | cons hh _ ih =>
            exact .cons (dag_to_llbc (hfp _ (.head _)) hh) (ih fun q hq => hfp q (.tail _ hq))
        exact go hfl_ps htm_raw
    have hsm : ShrTokMatch i.shrArgs ((fd_sym.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
      dsimp only [fd_sym]; rw [← hi_fd]
      by_cases hflat_sig : i.fd.isStage1aFlatSig = Bool.true
      · simpa [hflat_sig] using hsm_raw
      · have hfl_f : i.fd.isStage1aFlatSig = Bool.false := Bool.eq_false_iff.mpr hflat_sig
        simp only [hfl_f, hisN2, Bool.false_eq_true, ↓reduceIte] at hsm_raw
        have hleq : ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
              fun q => llbcShrLeavesDag q.1.2 q.2.1 q.2.2) =
            ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
              fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
          congr 1; funext q; exact llbcShrLeavesDag_eq_llbcShrLeaves q.1.2 q.2.1 q.2.2
        rwa [hleq] at hsm_raw
    have hfsem_eq : f_sem' = f_sem := Option.some.inj (hfind_sem'.symm.trans hfind_sem)
    irevert Hwp; rw [hfsem_eq]; iintro Hwp
    rw [hi_fd] at hl_len hh_len
    obtain ⟨muts, paramShrs, syms, symBs, hb, hpmut_ext, hpshr_ext, halloc⟩ :=
      InitParamsBundle.exists_of_projOutputList (GF := GF) (γt := γt) hext hparams hl_len hh_len htm hsm
    have hpin₀ := InitSym.extSymCtxPin_of_mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars hnodupRegions hnested' hself hout hstaticDisj hnoStaticReg hparamShape hregs hb
    have hproj₀ := InitSym.stateProjWF_of_mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars hnodupRegions hnested' hself hout hstaticDisj hnoStaticReg hparamShape hb
    have hS_param : ∀ b ∈ symBs, initSymCtx symBs b.σ = some b.real := fun b hb_m =>
      initSymCtx_apply_param hb.symBs_nodup hb_m
    have hS_ext : ∀ b ∈ symBs, b.isOwned = Bool.true → initSymCtx symBs b.σ_ext = some b.real :=
      fun b hb_m hb_own =>
        (hpin₀ b.σ_ext b.real (initExtSymCtx_apply_of_mem hb.symBs_ext_nodup hb_m hb_own)).2.2.2
    obtain ⟨he_reg, hm_reg, hΩp_eq_Ω₀, hA_eq_Ω₀, hfind_out, hfind_inv⟩ :=
      initSym_findSharedLoan_props_ns h_init hnested' hA_in hparams hb hregs
    have hexp : ∀ e ∈ paramShrs.flatten,
        (fd_sym.initSymState paramVals A_in).abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
          some e.v_in := fun e he => by
      rw [FunDecl.initSymState_abs, hA_eq_Ω₀ e.ℓ_out]; exact hfind_out e he
    have hnd_p : (fd_sym.params.map Prod.fst).Nodup := by
      simp only [List.nodup_cons, List.nodup_append] at hnodupVars; exact hnodupVars.2.1
    let As₀ := (fd_sym.initSymState paramVals A_in).abs
    have hΩ₀_abs : As₀ = A_in := FunDecl.initSymState_abs fd_sym paramVals A_in
    let ρ₀ : SemEnv Eff := initSymEnv fd_sym (As₀.map RegionAbs.absId) paramVals As₀ i.arg_hvs
    obtain ⟨hsym_ρ, hback_ρ_ns, hback_ρ_st, hpar_ρ⟩ :=
      initSym_rho0_props_ns (Eff := Eff) hb hnd_p hh_len hwf₀.allUniqueAbs hexp
    icases (PL.Iris.ownBlocks_append _ _).mp $$ Hblocks with ⟨Hp_blocks, Hl_blocks⟩
    imod (register_param_blocks_ns hb_len (hl_len.trans hlen_pls.symm)) $$ Hp_blocks Hargs with Hp_vars
    have hcomp_l_eq : (PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 PL.Cell.bot) =
        fd.locals.map (fun p => List.replicate p.2.sizeof PL.Cell.bot) := by
      simp [PL.compileFunDecl, PL.compileVarDecl, List.map_map, Function.comp_def]
    irevert Hl_blocks; rw [hcomp_l_eq]; iintro Hl_blocks
    imod (register_bot_blocks_ns hl_len_f) $$ Hl_blocks with Hl_vars
    have hret_ty_eq : toLLBCTy fd_sym.retTy = fd.retTy := toLLBCTy_toSymbolicTy_eq_ns fd.retTy
    irevert Hret_sz Hret_sl; rw [← hret_ty_eq]; iintro Hret_sz Hret_sl
    imod (LLBC.Iris.llbcThread_register_block_bot (τ := toLLBCTy fd_sym.retTy)) $$
      Hret_sz Hret_sl with Hret_var
    -- Construct `OwnStateNested` on `Ω_p` via shared builder + lift to `OwnStateNestedBaseFrameAt`
    let shrs := paramShrs.flatten
    let A_in_main := (absIds.zip fd_sym.regions).map fun (id, r) =>
      RegionAbs.mk id [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [] (!fd_sym.isPureShrCallee)
    obtain ⟨hmap_m, hmap_s⟩ := hb.maps_agree_ns (fun ℓ hc => (hdisjExtParams ℓ hc).2)
    have hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → initSymCtx symBs b.σ = initSymCtx symBs b.σ_ext :=
      fun b hb_m hb_own => (hS_param b hb_m).trans (hS_ext b hb_m hb_own).symm
    have hback_ρ_ids : ∀ id ∈ absIds, ρ₀.getBack id = some (fun vals => .ret vals) := by
      intro id hid
      obtain ⟨idx, hidx, hid_eq⟩ := List.getElem_of_mem hid
      have hidx_r : idx < fd_sym.regions.length := hlenAbs ▸ hidx
      let r := fd_sym.regions[idx]'hidx_r
      let A_r : RegionAbs := RegionAbs.mk id [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [] (!fd_sym.isPureShrCallee)
      have hA_r_mem : A_r ∈ As₀ := by
        rw [hΩ₀_abs, hA_in]
        have hz := List.getElem_mem (l := absIds.zip fd_sym.regions) (n := idx) (by simp [List.length_zip]; omega)
        refine List.mem_append_left _ (List.mem_map.mpr ⟨(id, r), ?_, rfl⟩)
        simpa [List.getElem_zip, hid_eq, r] using hz
      have hns_Ar : A_r.isStatic = Bool.false :=
        isStatic_false_of_regions_singleton_ne rfl
          (ne_staticRegion_of_mem_regions hnoStaticReg (List.getElem_mem hidx_r))
      exact hback_ρ_ns A_r hA_r_mem hns_Ar
    obtain ⟨hfold_out_main, Habs_own⟩ := initAbsList_own_ns (GF := GF) (Eff := Eff) (γt := γt) (E := E)
      hb (fun ℓ hc => (hdisjExtParams ℓ hc).2) hS_eq hlenAbs hnodupAbs hnodupRegions hnoStaticReg he_reg hback_ρ_ids
      (noPureShr := !fd_sym.isPureShrCallee)
    have hinitReg_static : initRegionOf absIds fd_sym.regions staticId = none := by
      unfold initRegionOf
      cases hf : (absIds.zip fd_sym.regions).find? (fun p => p.1 == staticId) with
      | none => rfl
      | some p =>
        have hp_m := List.mem_of_find?_eq_some hf
        have hp_eq := beq_iff_eq.mp (List.find?_some (p := fun q : AbsId × RegionVar => q.1 == staticId) hf)
        exact False.elim (hstaticDisj (hp_eq ▸ (List.of_mem_zip hp_m).1))
    have hfold_out : foldAbsFrac A_in (initFracsOut shrs absIds fd_sym.regions) = shrExtFullFold shrs := by
      rw [hA_in, foldAbsFrac_append_mkStaticOutAbs]
      · exact hfold_out_main
      · intro B hB ℓ
        rw [(mem_mkStaticOutAbs_absId hB).1]
        simp [initFracsOut, hinitReg_static, FracMap.empty]
    have hv_len : paramVals.length = fd_sym.params.length := InitSym.params_length h_init
    have hv_no_ls : ∀ v ∈ paramVals, ∀ ℓ, v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false := by
      have go_one : ∀ {τ v A_o}, ProjOutput State.empty τ v A_o → ∀ ℓ,
          v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false := by
        intro τ v A_o h₀ ℓ; induction h₀ <;> simp_all [Val.containsLoanShr, Val.containsLoanMut]
      have go : ∀ {τs vs A_o}, ProjOutputList State.empty τs vs A_o → ∀ v ∈ vs, ∀ ℓ,
          v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false := by
        intro τs vs A_o hp; induction hp with
        | nil => nofun
        | cons h₀ _ _ ih => intro v hv ℓ; exact (List.mem_cons.mp hv).elim (fun h => h ▸ go_one h₀ ℓ) (fun h => ih v h ℓ)
      exact go hparams
    have hv_no_fsl : ∀ v ∈ paramVals, ∀ ℓ, v.findSharedLoan? ℓ = none := by
      have go : ∀ {τs vs A_o}, ProjOutputList State.empty τs vs A_o → ∀ v ∈ vs, ∀ ℓ,
          v.findSharedLoan? ℓ = none := by
        intro τs vs A_o hp; induction hp with
        | nil => nofun
        | cons h₀ _ _ ih =>
          intro v hv ℓ; exact (List.mem_cons.mp hv).elim (fun h => h ▸ ProjOutput.val_findSharedLoan?_eq_none h₀ ℓ) (fun h => ih v h ℓ)
      exact go hparams
    have hA_nw : ∀ A ∈ A_in, A.waitsOn = [] := by
      intro A hA; rw [hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hAm; rfl
      · dsimp only [mkStaticOutAbs] at hAs; split at hAs
        · cases hAs
        · simp only [List.mem_singleton] at hAs; subst hAs; rfl
    have hA_np : ∀ A ∈ A_in, ∀ p ∈ A.projs, p.isPending = Bool.false := by
      intro A hA p hp; rw [hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hAm
        rcases List.mem_append.mp hp with hp_e | hp_o
        · rw [hb.ext_projs_eq r] at hp_e; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp_e; rfl
        · rw [hb.out_projs_eq r] at hp_o; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp_o; rfl
      · rw [(mem_mkStaticOutAbs_absId hAs).2.2.2] at hp; cases hp
    have hA_nw_main : ∀ A ∈ A_in_main, A.waitsOn = [] := fun A hA =>
      hA_nw A (by rw [hA_in]; exact List.mem_append_left _ hA)
    have hA_np_main : ∀ A ∈ A_in_main, ∀ p ∈ A.projs, p.isPending = Bool.false := fun A hA =>
      hA_np A (by rw [hA_in]; exact List.mem_append_left _ hA)
    have hA_nolm_main : ∀ A ∈ A_in_main, ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false := by
      intro A hA p hp
      obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
      dsimp only [regionAbsLoanMutTys] at hp; obtain ⟨w, hw, hwp⟩ := List.mem_flatMap.mp hp
      rcases List.mem_append.mp hw with hw_e | hw_o
      · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hwp
      · rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨m, hm, _, rfl⟩
        · have hm := hb.shr_match e he
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
          · rw [hm.1] at hwp
            cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, activeLoanMutTys] at hwp
          · dsimp only [activeLoanMutTys] at hwp
            rw [hm.2.2.2.2.valProps.2.2.2.2.2.2] at hwp; cases hwp
        · simp only [activeLoanMutTys, List.mem_singleton] at hwp; cases hwp
          simp [isNestedMutSlot, hb.mut_noBor m hm]
    have hA_nobm_main : ∀ A ∈ A_in_main, ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false := by
      intro A hA p hp
      obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
      dsimp only [regionAbsBorrowMutTys] at hp; obtain ⟨w, hw, hwp⟩ := List.mem_flatMap.mp hp
      rcases List.mem_append.mp hw with hw_e | hw_o
      · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨m, hm, _, rfl⟩
        · cases hwp
        · simp only [activeBorrowMutTys, Val.ty, List.mem_singleton] at hwp; cases hwp
          simp [isNestedMutSlot, hb.mut_noBor m hm]
      · rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hm := hb.shr_match e he
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
          · rw [hm.1] at hwp
            cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, activeBorrowMutTys] at hwp
          · dsimp only [activeBorrowMutTys] at hwp
            rw [(unfoldedValMatch_extra_props_ns hm.2.2.2.2).1] at hwp; cases hwp
        · cases hwp
    have hprojs_some : ∀ A ∈ A_in, ∀ p ∈ A.projs, p.isPending = Bool.false →
        ∃ sr, initSymCtx symBs p.symId = some sr ∧
          (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
      have hb_ok : ∀ b : InitSymBLeaf, b.τ.hasShrBorrows = Bool.false →
          ShrSpineOK b.τ b.real.lv = Bool.true := fun b hno => by
        have hwf := b.real_wf
        cases hreal : b.real with
        | owned lv shrOrig =>
          rw [hreal] at hwf; exact ShrSpineOK_of_SymTyMatchesOwn hwf.1 hno
        | shared u_pl shrOrig =>
          rw [hreal] at hwf; exact ShrSpineOK_of_SymTyMatchesShr hwf.2.2.2.1 hno
      intro A hA p hp _; rw [hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hAm
        rcases List.mem_append.mp hp with hp_e | hp_o
        · rw [hb.ext_projs_eq r] at hp_e; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hp_e
          have hb_f := List.mem_filter.mp hb_m
          exact ⟨b.real, hS_ext b hb_f.1 (Bool.and_eq_true_iff.mp hb_f.2).1, hb_ok b⟩
        · rw [hb.out_projs_eq r] at hp_o; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hp_o
          exact ⟨b.real, hS_param b (List.mem_filter.mp hb_m).1, hb_ok b⟩
      · rw [(mem_mkStaticOutAbs_absId hAs).2.2.2] at hp; cases hp
    have hdisj_eo : ∀ e ∈ shrs, ∀ e' ∈ shrs, e.ℓ_ext ≠ e'.ℓ_out := fun e he e' he' h =>
      (hdisjExtParams e.ℓ_ext ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ, (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
        by simp [Val.containsLoan]⟩⟩).2
        (h ▸ ⟨e'.ρ, .inl ⟨.loanShr e'.ℓ_out e'.v_in, (hb.out_mem e'.ρ _).mpr (.inl ⟨e', he', rfl, rfl⟩),
          by simp [Val.containsLoan]⟩⟩)
    have hA_mem_of_reg : ∀ {r : RegionVar}, r ∈ fd_sym.regions →
        ∃ id_r, RegionAbs.mk id_r [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [] (!fd_sym.isPureShrCallee) ∈ A_in := by
      intro r hr; obtain ⟨idx, hidx, hr_eq⟩ := List.getElem_of_mem hr
      have hidx_a : idx < absIds.length := hlenAbs.symm ▸ hidx
      refine ⟨absIds[idx]'hidx_a, ?_⟩; rw [hA_in]
      have hz := List.getElem_mem (l := absIds.zip fd_sym.regions) (n := idx) (by simp [List.length_zip]; omega)
      refine List.mem_append_left _ (List.mem_map.mpr ⟨(absIds[idx]'hidx_a, r), ?_, rfl⟩)
      simpa [List.getElem_zip, hr_eq] using hz
    have habs_ls_out : ∀ {r : RegionVar} {w : Val} {ℓ : Loan},
        w ∈ (A_out r).1 → w.containsLoanShr ℓ = Bool.true → ∃ e ∈ shrs, e.ℓ_out = ℓ := by
      intro r w ℓ hw_o hwc
      rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hfl : e.v_in.containsLoanShr ℓ = Bool.false := by
          have hm := hb.shr_match e he
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
          · rw [hm.1]; cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoanShr]
          · exact hm.2.2.2.2.valProps.1 ℓ
        simp only [Val.containsLoanShr, hfl, Bool.or_false, beq_iff_eq] at hwc; exact ⟨e, he, hwc.symm⟩
      · simp [Val.containsLoanShr] at hwc
    have habs_ls_mem : ∀ A ∈ A_in, ∀ ℓ, A.containsLoanShr ℓ = Bool.true → ∃ e ∈ shrs, e.ℓ_out = ℓ := by
      intro A hA ℓ hc; obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      rw [hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hAm
        rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsLoanShr] at hwc
        · exact habs_ls_out hw_o hwc
      · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
        exact habs_ls_out hw hwc
    have habs_fsl_inv : ∀ ℓ w, A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
        ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = e.v_in := fun ℓ w hw =>
      hfind_inv ℓ w (by rw [← hA_eq_Ω₀ ℓ]; exact hw)
    have habs_fsl_out : ∀ e ∈ shrs,
        A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in :=
      fun e he => (hA_eq_Ω₀ e.ℓ_out).trans (hfind_out e he)
    have habs_no_loan_of_ext : ∀ {ℓ : Loan}, AbsMap.containsLoan A_ext ℓ →
        ∀ B ∈ A_in, B.containsLoanShr ℓ = Bool.false ∧ B.containsLoanMut ℓ = Bool.false := by
      intro ℓ hc_e B hB
      rw [hA_in] at hB
      refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, Bool.eq_false_iff.mpr fun hc => ?_⟩ <;>
        (obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
         rcases List.mem_append.mp hB with hBm | hBs
         · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hBm
           rcases List.mem_append.mp hw with hw_e | hw_o
           · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
               simp [Val.containsLoanShr, Val.containsLoanMut] at hwc
           · exact (hdisjExtParams _ hc_e).2 ⟨r, .inl ⟨w, hw_o, by
               first | exact Val.containsLoan_of_containsLoanShr hwc | exact Val.containsLoan_of_containsLoanMut hwc⟩⟩
         · rw [(mem_mkStaticOutAbs_absId hBs).2.2.1] at hw
           exact (hdisjExtParams _ hc_e).2 ⟨staticRegion, .inl ⟨w, hw, by
             first | exact Val.containsLoan_of_containsLoanShr hwc | exact Val.containsLoan_of_containsLoanMut hwc⟩⟩)
    have habs_mut_ext : ∀ m ∈ muts, m.ρ ≠ staticRegion → ∃ A ∈ A_in, Val.borrowMut m.ℓ_ext (.ignored m.τ) ∈ A.vals ∧
        (∀ B ∈ A_in, B.containsLoanShr m.ℓ_ext = Bool.false ∧ B.containsLoanMut m.ℓ_ext = Bool.false) := by
      intro m hm hne; obtain ⟨id_r, hA_m⟩ := hA_mem_of_reg (hm_reg m hm hne)
      have hc_e : AbsMap.containsLoan A_ext m.ℓ_ext :=
        ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ), (hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
      exact ⟨_, hA_m, List.mem_append_left _ ((hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩)),
        habs_no_loan_of_ext hc_e⟩
    have habs_shr_ext : ∀ e ∈ shrs, e.ρ ≠ staticRegion → ∃ A ∈ A_in, Val.borrowShr e.ℓ_ext e.τ ∈ A.vals ∧
        (∀ B ∈ A_in, B.containsLoanShr e.ℓ_ext = Bool.false ∧ B.containsLoanMut e.ℓ_ext = Bool.false) := by
      intro e he hne; obtain ⟨id_r, hA_m⟩ := hA_mem_of_reg (he_reg e he hne)
      have hc_e : AbsMap.containsLoan A_ext e.ℓ_ext :=
        ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ, (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
      exact ⟨_, hA_m, List.mem_append_left _ ((hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)),
        habs_no_loan_of_ext hc_e⟩
    have hfrac_req : ∀ ℓ A, A ∈ A_in → A.containsLoanShr ℓ = Bool.true →
        optQpLe (initFracsReq shrs absIds fd_sym.regions A.absId ℓ)
          (FracMap.add (shrPoolFracFold shrs) (FracMap.add (shrParamFracFold shrs) (shrExtFullFold shrs)) ℓ) := by
      intro ℓ A hA hc
      obtain ⟨e, he, rfl⟩ := habs_ls_mem A hA ℓ hc
      have hft_e : FracMap.add (shrPoolFracFold shrs) (FracMap.add (shrParamFracFold shrs) (shrExtFullFold shrs)) e.ℓ_out =
          some e.q.toShrFrac := by
        have hsum_map : FracMap.add (shrPoolFracFold shrs) (FracMap.add (shrParamFracFold shrs) (shrExtFullFold shrs)) =
            FracMap.add (shrOutFullFold shrs) (shrExtFullFold shrs) := by
          rw [← FracMap.add_assoc, FracMap.add_comm (shrPoolFracFold shrs) (shrParamFracFold shrs),
            shrParamFracFold_add_shrPoolFracFold]
          congr 1; induction shrs <;> simp [shrOutFullFold, *]
        have hf_o := list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he
        have hf_e : shrs.find? (fun x => x.ρ != staticRegion && x.ℓ_ext == e.ℓ_out) = none :=
          List.find?_eq_none.mpr fun x hx hbc =>
            hdisj_eo x hx e he (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hbc).2)
        rw [hsum_map, FracMap.add_apply, shrOutFullFold_apply_ns hb.shrs_out_nodup,
          shrExtFullFold_apply_static hb.shrs_ext_nodup, hf_o, hf_e]; simp [optQpAdd]
      rw [hft_e]; dsimp only [initFracsReq]
      cases initRegionOf absIds fd_sym.regions A.absId with
      | none => trivial
      | some r =>
        dsimp only
        have hnd_r : ((shrs.filter (fun x => x.ρ == r)).map InitShrLeaf.ℓ_out).Nodup :=
          (List.Sublist.map InitShrLeaf.ℓ_out List.filter_sublist).nodup hb.shrs_out_nodup
        rw [shrOutFullFold_apply_ns hnd_r]
        cases hf : (shrs.filter (fun x => x.ρ == r)).find? (fun x => x.ℓ_out == e.ℓ_out) with
        | none => trivial
        | some e' =>
          have hm_f : e' ∈ shrs.filter (fun x => x.ρ == r) := List.mem_of_find?_eq_some hf
          have heq : e'.ℓ_out = e.ℓ_out :=
            beq_iff_eq.mp (List.find?_some (p := fun x : InitShrLeaf => x.ℓ_out == e.ℓ_out) hf)
          have he' : e' = e := by
            have h1 := list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup (List.mem_filter.mp hm_f).1
            rw [heq, list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he] at h1
            exact Option.some.inj h1.symm
          subst he'; exact optQpLe_refl _
    have hA_symB_out : ∀ {r : RegionVar} {w : Val} {σ : SymId},
        w ∈ (A_out r).1 → σ ∈ valAllSymBs w → ∃ u, initSymCtx symBs σ = some (.shared u []) := by
      intro r w σ hw_o hσ_w
      rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1] at hσ_w
          cases hbor : e.τ.hasBorrows
          · simp [Val.mkSym, hbor, valAllSymBs] at hσ_w
          · simp only [Val.mkSym, hbor, valAllSymBs] at hσ_w
            rcases List.mem_singleton.mp hσ_w with rfl
            have hm' := hm.2.2.2.2.2; simp only [hbor, ↓reduceIte] at hm'
            obtain ⟨_, _, b, hb_m, hb_σ, _, _, hb_r⟩ := hm'
            exact ⟨e.u_pl, by rw [← hb_σ, hS_param b hb_m, hb_r]⟩
        · dsimp only [valAllSymBs] at hσ_w
          rw [hm.2.2.2.2.valProps.2.2.2.2.1] at hσ_w; cases hσ_w
      · simp [valAllSymBs] at hσ_w
    have hA_symB_ex : ∀ σ ∈ (A_in.flatMap fun A => A.vals.flatMap valAllSymBs),
        ∃ u, initSymCtx symBs σ = some (.shared u []) := by
      intro σ hmem; rw [hA_in, List.mem_flatMap] at hmem
      obtain ⟨A, hA_m, hσ_A⟩ := hmem
      obtain ⟨w, hw, hσ_w⟩ := List.mem_flatMap.mp hσ_A
      rcases List.mem_append.mp hA_m with hAm | hAs
      · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hAm
        rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [valAllSymBs] at hσ_w
        · exact hA_symB_out hw_o hσ_w
      · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
        exact hA_symB_out hw hσ_w
    have halloc_inst : rawShrTokBag (GF := GF) γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        ([∗list] q ∈ paramShrs.zip (paramVals.zip (i.arg_llbcs.zip i.arg_hvs)),
          OwnValLoanFrac γt (initLoanMap muts shrs) (initShrCtxStatic shrs)
            ρ₀.vars (shrParamFracFold q.1) FracMap.empty q.2.1 q.2.2.1 q.2.2.2 (initSymCtx symBs)) ∗
        ([∗list] e ∈ shrs,
          optShrTok γt (initLoanMap muts shrs) (initShrCtxStatic shrs) e.ℓ_out
            (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
        symRawShrBagOf γt (initSymCtx symBs) (paramVals.flatMap valAllSymBs) :=
      halloc (initLoanMap muts shrs) (initShrCtxStatic shrs) (initSymCtx symBs) ρ₀.vars
        (fun m hm => (hmap_m m hm).1) (fun e he => ⟨(hmap_s e he).1, (hmap_s e he).2.2.2.2.1⟩)
        hsym_ρ hS_param
    obtain ⟨hu_p, fe_p, Hst_p_mk⟩ := initSym_ownStateNested_from_abs (GF := GF) (Eff := Eff) (γt := γt) (E := E)
      (fd := fd_sym) (paramVals := paramVals) (A_in := A_in) (ctx := ({} : NestedResCtx GF))
      (fracsAbsReq := initFracsReq shrs absIds fd_sym.regions)
      (fracsAbsOut := initFracsOut shrs absIds fd_sym.regions)
      (by rw [← hΩ₀_abs]; exact hwf₀.allUniqueAbs) hu₀ hwf₀.uniqueSym hnodupVars hv_len
      (by simpa using hb_len_f.trans hlen_p_sym.symm) (by simpa using hb.len_shrs)
      (by simpa using hl_len) (by simpa using hh_len)
      hsym_ρ hpar_ρ hS_param hprojs_some hb.shrs_out_nodup hb.shrs_ext_nodup hdisj_eo
      (fun m hm => by have h := hmap_m m hm; exact ⟨h.1, fun hne => ⟨h.2.1, h.2.2.1 hne⟩⟩)
      (fun e he => by
        have h := hmap_s e he
        exact ⟨h.1, h.2.2.2.2.1, fun hne => ⟨h.2.1, h.2.2.1 hne, h.2.2.2.2.2.1 hne, h.2.2.2.2.2.2.1 hne⟩⟩)
      hb.shr_match hv_no_ls hv_no_fsl habs_ls_mem habs_fsl_inv habs_fsl_out
      habs_mut_ext habs_shr_ext hfrac_req hfold_out
      (hb.valAllSymBs_perm _ habs_fsl_out) hA_symB_ex halloc_inst
      (fun P hP => by
        have hP_cons : P.consumers = [] := by
          rw [hA_in] at hP
          rcases List.mem_append.mp hP with hPm | hPs
          · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hPm; rfl
          · dsimp only [mkStaticOutAbs] at hPs; split at hPs
            · cases hPs
            · simp only [List.mem_singleton] at hPs; subst hPs; rfl
        have hP_edge : ∀ cid, P.edgeOutTysFor cid = [] := fun cid => by
          rw [hA_in] at hP
          rcases List.mem_append.mp hP with hPm | hPs
          · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hPm; rfl
          · dsimp only [mkStaticOutAbs] at hPs; split at hPs
            · cases hPs
            · simp only [List.mem_singleton] at hPs; subst hPs; rfl
        refine ⟨List.nodup_nil, fun cid => ⟨nofun, fun ⟨C, hC, _, hw⟩ => ?_⟩,
          fun cid => (hP_edge cid).symm, hP_cons.symm⟩
        rw [hA_nw C hC] at hw; cases hw)
    have hstat_noNested : ∀ w ∈ (A_out staticRegion).1, valNoNestedLoanShr w = Bool.true := by
      intro w hw
      rcases (hb.out_mem staticRegion w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1]; cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, valNoNestedLoanShr, valHasNoLoanShr]
        · exact (unfoldedValMatch_extra_props_ns hm.2.2.2.2).2.1
      · rfl
    ihave Habs_ns : OwnAbsListNested (GF := GF) γt E (initLoanMap muts shrs) (initShrCtxStatic shrs) (initSymCtx symBs)
        ρ₀ ({} : NestedResCtx GF) (initFracsReq shrs absIds fd_sym.regions) (initFracsOut shrs absIds fd_sym.regions) A_in $$ []
    · rw [hA_in]
      iapply (ownAbsListNested_append_mkStaticOutAbs
        (hparams.staticRegion_spec hparamShape).2 hstat_noNested
        (fun B hB => ⟨fun _ => .ret [], hback_ρ_st B
          (by rw [FunDecl.initSymState_abs, hA_in]; exact List.mem_append_right _ hB)
          (mkStaticOutAbs_staticWF (hparams.staticRegion_spec hparamShape).2 B hB).1⟩)
        (fun ℓ => by simp [initFracsReq, hinitReg_static, FracMap.empty])
        (fun ℓ => by simp [initFracsOut, hinitReg_static, FracMap.empty]))
      iapply (OwnAbsListNested.of_ownAbsList (ctx := ({} : NestedResCtx GF))
        hA_nw_main hA_np_main hA_nolm_main hA_nobm_main (fun _ _ => rfl)
        (fun A hA => by
          obtain ⟨⟨_, r⟩, hz, rfl⟩ := List.mem_map.mp hA
          exact isStatic_false_of_regions_singleton_ne rfl
            (ne_staticRegion_of_mem_regions hnoStaticReg (List.of_mem_zip hz).2)))
      exact Habs_own
    ihave Hst_p := Hst_p_mk $$ Hp_vars Hraw Habs_ns
    have hb_len_eq : paramBlocks.length = fd_sym.params.length := hb_len_f.trans hlen_p_sym.symm
    have hl_len_eq : localBlocks'.length = fd_sym.locals.length := hl_len_f.trans hlen_l_sym.symm
    have hret_var_sym : toLLBCTy fd_sym.retTy = toLLBCTy (toSymbolicFunDecl fd).retTy := rfl
    ihave Hfr := initSym_register_locals_ret (GF := GF) (Eff := Eff) (γt := γt) (E := E)
      (fd := fd) (paramVals := paramVals) (A_in := A_in)
      (L := initLoanMap muts shrs) (S := initShrCtxStatic shrs) (S_sym := initSymCtx symBs)
      (S_sym_ext := initExtSymCtx symBs) (ctx := ({} : NestedResCtx GF)) (fe_p := fe_p)
      (fracsAbsReq := initFracsReq shrs absIds fd_sym.regions)
      (fracsAbsOut := initFracsOut shrs absIds fd_sym.regions)
      (qTargets := shrExtFullFold shrs) (shrs := shrs)
      (L_ext := initLoanExt muts shrs) (S_ext := initShrExt shrs) (ρ₀ := ρ₀)
      hnodupVars hl_len_f hu_p hpin₀ $$ Hst_p Hl_vars Hret_var
    have habs_sym_out : ∀ {r : RegionVar} {w : Val} {σ : SymId} {τ : Ty},
        w ∈ (A_out r).1 → valContainsSymWithTy w σ τ = Bool.true →
        ∃ hv, ρ₀.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
      intro r w σ τ hw_o hwc
      rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1] at hwc
          have h_eq : σ = e.σ ∧ τ = e.τ := by
            cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, valContainsSymWithTy] at hwc
            · exact ⟨hwc.1.symm, hwc.2.symm⟩
            · exact ⟨hwc.1.symm, hwc.2.symm⟩
          rcases h_eq with ⟨rfl, rfl⟩
          obtain ⟨_, _, _, hsym_m, hmatch⟩ := hm.2
          obtain ⟨s, hs, hp⟩ := List.mem_map.mp hsym_m
          injection hp with h1 h2; injection h2 with _ h3
          refine ⟨e.hv, by rw [← h1, ← h3]; exact hsym_ρ s hs, ?_⟩
          cases hbor : e.τ.hasBorrows
          · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hmatch; exact hmatch.valHasType
          · simp only [hbor, ↓reduceIte] at hmatch; exact hmatch.1.valHasType
        · obtain ⟨s, hs, rfl, rfl, hty⟩ := (unfoldedValMatch_extra_props_ns hm.2.2.2.2).2.2.2.2 σ τ hwc
          exact ⟨s.hv, hsym_ρ s hs, hty⟩
      · simp [valContainsSymWithTy] at hwc
    have habs_sym : ∀ σ τ, (∃ A ∈ (fd_sym.initSymState paramVals A_in).abs, ∃ w ∈ A.vals,
        valContainsSymWithTy w σ τ = Bool.true) →
        ∃ hv, ρ₀.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
      rintro σ τ ⟨A, hA, w, hw, hwc⟩
      rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hAm
        rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [valContainsSymWithTy] at hwc
        · exact habs_sym_out hw_o hwc
      · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
        exact habs_sym_out hw hwc
    icases ownStateNestedBaseFrameAt_extract_envSymWT $$ Hfr with ⟨%henvWT, Hfr⟩
    have habs_noNested_out : ∀ {r : RegionVar} {w : Val}, w ∈ (A_out r).1 → absValNoNestedRef w = Bool.true := by
      intro r w hw_o
      rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1]; cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, absValNoNestedRef]
        · exact (unfoldedValMatch_extra_props_ns hm.2.2.2.2).2.2.2.1
      · rfl
    have hrwf_nested : NestedReorgBaseWF (fd_sym.initSymState paramVals A_in) ρ₀ :=
      { wf := hwf₀
        uniqueLoanShr := hu₀
        loanShrClean := hclean₀
        envBorrowsHaveLoan := henv_bor₀
        sharedLoansBorrowsHaveLoan := hshr_bor₀
        symWT := fun σ τ hcon => by
          rcases hcon with ⟨id, v, hg, hwc⟩ | hA
          · exact (henvWT id v hg) σ τ hwc
          · exact habs_sym σ τ hA
        projWF := hproj₀
        waitsOnWF := InitSym.waitsOnWF h_init ⟨fun _ => 0, fun _ hr => by rw [hnested'] at hr; cases hr⟩
        pendingProjWF := InitSym.pendingProjWF h_init hregs
        pendingProjSlotWF := State.PendingProjSlotWF.of_no_pending fun B hB p hp => by
          rw [FunDecl.initSymState_abs] at hB
          exact hA_np B hB p hp
        absNoNestedRef := fun A hA w hw => by
          rw [FunDecl.initSymState_abs, hA_in] at hA
          rcases List.mem_append.mp hA with hAm | hAs
          · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hAm
            rcases List.mem_append.mp hw with hw_e | hw_o
            · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
            · exact habs_noNested_out hw_o
          · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
            exact habs_noNested_out hw
        staticRegionsWF := InitSym.staticRegionsWF h_init }
    have hwp_eq : f_sem i.arg_hvs = e_body ρ₀ := by
      have hhasTy := forall₂_dataValHasTy_of_tyMatchesLLBC_ns hl_len hh_len htm hsm
      obtain ⟨args_t, hargs_t⟩ := exists_toDataTuple_of_forall2_hasTy hhasTy
      have hsem_apply := hsem_eq args_t
      rw [hargs_t] at hsem_apply
      have hshr_ok_full : ∀ r ℓ u, Val.loanShr ℓ u ∈ (A_out r).1 →
          (∃ A ∈ (fd_sym.initSymState paramVals A_in).abs, ∃ z ∈ A.vals, z.containsLoanShr ℓ = Bool.true) ∧
          (∀ w, (fd_sym.initSymState paramVals A_in).abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) =
            some w → w = u) := by
        intro r ℓ u hmem
        have hex_A : ∃ A ∈ (fd_sym.initSymState paramVals A_in).abs, Val.loanShr ℓ u ∈ A.vals := by
          by_cases hst : r = staticRegion
          · subst hst
            refine ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out staticRegion).1, projs := [] }, ?_, hmem⟩
            rw [FunDecl.initSymState_abs, hA_in]
            exact List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hmem)
          · have hr_reg : r ∈ fd_sym.regions := by
              obtain ⟨τ, hτ, hr⟩ := projOutputList_mem_allRegions_ns hparams hmem
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
              exact mem_regions_of_allRegions_ne_static (hregs p hp) hr hst
            obtain ⟨id_r, hA_m⟩ := hA_mem_of_reg hr_reg
            exact ⟨_, by rw [FunDecl.initSymState_abs]; exact hA_m, List.mem_append_right _ hmem⟩
        obtain ⟨A_r, hA_r, hm_Ar⟩ := hex_A
        refine ⟨⟨A_r, hA_r, .loanShr ℓ u, hm_Ar, by simp [Val.containsLoanShr]⟩, fun w hw => ?_⟩
        rcases (hb.out_mem r (.loanShr ℓ u)).mp hmem with ⟨e, he, _, heq⟩ | ⟨_, _, _, heq⟩
        · cases heq
          have hfo := hexp e he
          rw [hfo] at hw
          exact Option.some.inj hw.symm
        · cases heq
      have hfor_init : List.Forall₂
          (fun v_param hv => ValLiveAgreeData (v_param.expandShrLoans (fd_sym.initSymState paramVals A_in).abs) hv hv)
          paramVals i.arg_hvs := by
        have go : ∀ {ps : List (Var × Ty)} {vs : List Val} {A_o : RegionVar → List Val × List AbsProj}
            {vls : List LLBC.Val} {hvs : List DataVal},
            ProjOutputList State.empty (ps.map Prod.snd) vs A_o →
            (∀ r w, w ∈ (A_o r).1 → w ∈ (A_out r).1) →
            List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps (vls.zip hvs) →
            vls.length = ps.length → hvs.length = ps.length →
            List.Forall₂
              (fun v_param hv => ValLiveAgreeData (v_param.expandShrLoans (fd_sym.initSymState paramVals A_in).abs) hv hv)
              vs hvs := by
          intro ps vs A_o vls hvs hp hsub htm' hvl hhl
          induction ps generalizing vs A_o vls hvs with
          | nil => cases hp; cases hvs with | nil => exact .nil | cons _ _ => simp at hhl
          | cons p ps ih =>
            cases vls with | nil => simp at hvl | cons vl vls =>
            cases hvs with | nil => simp at hhl | cons hv hvs =>
            cases hp with | cons hp₀ hp₁ _ => cases htm' with | cons ht₀ ht₁ =>
            exact .cons (projOutput_valLiveAgree_expandShrLoans_ns _ hp₀ ht₀
                (fun r ℓ u hm => hshr_ok_full r ℓ u (hsub r _ (List.mem_append_left _ hm))))
              (ih hp₁ (fun r w hw => hsub r w (List.mem_append_right _ hw)) ht₁
                (Nat.succ.inj hvl) (Nat.succ.inj hhl))
        exact go hparams (fun _ _ h => h) htm hl_len hh_len
      rw [hsem_apply]
      exact initSymWrapITree_eq fd_sym (As₀.map RegionAbs.absId) paramVals As₀ e_body i.arg_hvs hfor_init
    iapply LLBC.Iris.LUpd_intro
    iexists muts, paramShrs, syms, symBs, A_out, ρ₀
    isplitl []
    · ipureintro; exact ⟨hb, fun ℓ hc => (hdisjExtParams ℓ hc).2, fun σ hc => (hdisjExtParamsSym σ hc).2,
        hpmut_ext, hpshr_ext, hbmap_env, hrwf_nested⟩
    isplitl [Hfr]; · iexact Hfr
    · rw [← hwp_eq]; iexact Hwp

end InitSymMkEntry

end LeanDev.LLBCSharp.IrisWP
