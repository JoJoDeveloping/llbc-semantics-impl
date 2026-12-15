import LeanDev.LLBCSharp.IrisWP.FnSoundNestedFinal
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagContract
import LeanDev.LLBCSharp.StateWF.DagWF
import LeanDev.LLBCSharp.Basic.SemanticsDag

/-!
# Stage 2b General-DAG Entry Soundness (`FnSoundDagInit`)

Proves parameter-bundle decomposition, state well-formedness bridges (`PartialStateWF`,
`StateProjWF`, `ExtSymCtxPin`, `NestedReorgBaseWF`), and entry soundness (`initSymDag_entry_sound`)
for Stage 2b general-DAG functions (`InitSymDag`, `wellShapedDagSig`, `buildDagAbsList`):
depth ≥ 3 `.refMut` chains, multi-outer `(outerOf ρ).length ≥ 2`, intermediate regions
simultaneously inner & outer, sibling `fd.outlives` constraints, and multi-inner products.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: `InitSymBLeafDag`, `InitParamBundleDag`, and `InitParamsBundleDag` -/

/-- Symbolic `.symB` parameter leaf for Stage 2b general DAGs (`nestedMutShapeOk` instead of `flatMut`). -/
structure InitSymBLeafDag where
  σ : SymId
  σ_ext : SymId
  τ : Ty
  hv : DataVal
  real : SymReal
  shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  isOwned : Bool
  noRefInRef : τ.noRefInRef = Bool.true
  shapeOk : τ.nestedMutShapeOk = Bool.true
  hasBorrows : τ.hasBorrows = Bool.true
  real_wf : match real with
    | .owned lv shrOrig =>
      SymTyMatchesOwn τ lv hv ∧ SymShrTokMatch shrOrig (symShrLeaves τ lv hv) ∧
        ShrTokMatch shrArgs (llbcShrLeavesDag τ lv hv) ∧
        shrOrig = shrArgs.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) ∧
        isOwned = Bool.true
    | .shared u_pl shrOrig =>
      τ.hasTopRef = Bool.false ∧ shrOrig = [] ∧ shrArgs = [] ∧
        SymTyMatchesShr τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧
        isOwned = Bool.false

def InitSymBLeaf.toDag (b : InitSymBLeaf) : InitSymBLeafDag :=
  { σ := b.σ
    σ_ext := b.σ_ext
    τ := b.τ
    hv := b.hv
    real := b.real
    shrArgs := b.shrArgs
    isOwned := b.isOwned
    noRefInRef := b.noRefInRef
    shapeOk := Ty.flatMut_imp_nestedMutShapeOk b.flatMut
    hasBorrows := b.hasBorrows
    real_wf := by
      have hw := b.real_wf
      cases hr : b.real with
      | owned lv shrOrig =>
        rw [hr] at hw
        exact ⟨hw.1, hw.2.1, by rw [llbcShrLeavesDag_eq_llbcShrLeaves]; exact hw.2.2.1,
          hw.2.2.2.1, hw.2.2.2.2⟩
      | shared u_pl shrOrig =>
        rw [hr] at hw; exact hw }

def initExtSymCtxDag (symBs : List InitSymBLeafDag) (σ : SymId) : Option SymReal :=
  ((symBs.filter InitSymBLeafDag.isOwned).find? (fun b => b.σ_ext == σ)).map InitSymBLeafDag.real

def initSymCtxDag (symBs : List InitSymBLeafDag) (σ : SymId) : Option SymReal :=
  match (symBs.find? (fun b => b.σ == σ)).map InitSymBLeafDag.real with
  | some sr => some sr
  | none => initExtSymCtxDag symBs σ

theorem initExtSymCtxDag_apply_of_mem {symBs : List InitSymBLeafDag}
    (hnd : ((symBs.filter InitSymBLeafDag.isOwned).map InitSymBLeafDag.σ_ext).Nodup)
    {b : InitSymBLeafDag} (hb : b ∈ symBs) (hown : b.isOwned = Bool.true) :
    initExtSymCtxDag symBs b.σ_ext = some b.real := by
  have hm : b ∈ symBs.filter InitSymBLeafDag.isOwned := List.mem_filter.mpr ⟨hb, hown⟩
  have hf := list_find?_unique_key InitSymBLeafDag.σ_ext hnd hm
  simp [initExtSymCtxDag, hf]

theorem initSymCtxDag_apply_param {symBs : List InitSymBLeafDag}
    (hnd : (symBs.map InitSymBLeafDag.σ).Nodup)
    {b : InitSymBLeafDag} (hb : b ∈ symBs) :
    initSymCtxDag symBs b.σ = some b.real := by
  have hf := list_find?_unique_key InitSymBLeafDag.σ hnd hb
  simp [initSymCtxDag, hf]

theorem initSymCtxDag_apply_ext {symBs : List InitSymBLeafDag}
    (hnd_ext : ((symBs.filter InitSymBLeafDag.isOwned).map InitSymBLeafDag.σ_ext).Nodup)
    (hdisj : ∀ b₁ ∈ symBs, b₁.isOwned = Bool.true → ∀ b₂ ∈ symBs, b₁.σ_ext ≠ b₂.σ)
    {b : InitSymBLeafDag} (hb : b ∈ symBs) (hown : b.isOwned = Bool.true) :
    initSymCtxDag symBs b.σ_ext = some b.real := by
  have hf_none : symBs.find? (fun x => x.σ == b.σ_ext) = none :=
    List.find?_eq_none.mpr fun x hx heq => hdisj b hb hown x hx (beq_iff_eq.mp heq).symm
  simp [initSymCtxDag, hf_none, initExtSymCtxDag_apply_of_mem hnd_ext hb hown]

/-- Pure parameter decomposition bundle for Stage 2b `InitExternDag` / `ProjOutputDag`. -/
structure InitParamBundleDag (τ : Ty)
    (A_ext : RegionVar → List Val × List AbsProj) (P_ext : RegionVar → List AbsProj)
    (v_param : Val)
    (A_out : RegionVar → List Val × List AbsProj) (P_out : RegionVar → List AbsProj)
    (v_llbc : LLBC.Val) (hv : DataVal)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List InitMutLeaf) (shrs : List InitShrLeaf)
    (syms : List InitSymLeaf) (symBs : List InitSymBLeafDag) : Prop where
  shrArgs_perm : shrArgs.Perm
    ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap InitSymBLeafDag.shrArgs)
  shr_match : ∀ e ∈ shrs,
    if e.isUnfolded then
      e.τ.hasBorrows = Bool.true ∧ e.τ.canUnfoldShared = Bool.true ∧
        TyMatchesLLBC e.τ e.u_pl e.hv ∧ e.u_pl.sizeof = e.τ.sizeof ∧
        UnfoldedValMatch syms shrs e.τ e.v_in e.u_pl e.hv
    else
      e.v_in = Val.mkSym e.σ e.τ ∧
        e.τ.flatMut = Bool.true ∧ e.τ.noRefInRef = Bool.true ∧ e.u_pl.sizeof = e.τ.sizeof ∧
        (e.σ, e.τ, e.hv) ∈ syms.map (fun s => (s.σ, s.τ, s.hv)) ∧
        (if e.τ.hasBorrows = Bool.true then
          SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
            ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
        else ShrPlainValTy e.τ e.u_pl e.hv)
  sym_ty : ∀ s ∈ syms, DataValHasTy s.hv (eraseTyData s.τ)
  symB_sub_syms : ∀ b ∈ symBs, (b.σ, b.τ, b.hv) ∈ syms.map fun s => (s.σ, s.τ, s.hv)
  mut_nested_props : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false ∨
    (m.τ.hasBorrows = Bool.true ∧ m.τ.nestedMutShapeOk = Bool.true ∧
      m.τ.noRefInRef = Bool.true ∧ m.τ.containsRegion m.ρ = Bool.false)
  mut_out : ∀ r, (A_out r).1.flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)
  mut_ext : ∀ r, (A_ext r).1.flatMap activeBorrowMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ)
  mut_llbc : ∀ r, llbcLoansAt r τ v_llbc =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  out_mem : ∀ r w, w ∈ (A_out r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_out e.v_in) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_out m.τ)
  ext_mem : ∀ r w, w ∈ (A_ext r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .borrowMut m.ℓ_ext (.ignored m.τ))
  out_projs_eq : ∀ r, (A_out r).2 =
    (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map fun b => .projLoans b.σ b.τ [r]
  ext_projs_eq : ∀ r, (A_ext r).2 =
    (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map fun b => .projBorrows b.σ_ext b.τ [r]
  pipe_ext_eq : ∀ r, P_ext r =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m =>
      .pendingProjLoans m.ℓ_ext m.τ [r]
  pipe_out_eq : ∀ r, P_out r =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m =>
      .pendingProjBorrows m.ℓ_out m.τ [r]
  val_syms : ∀ σ τ', (σ, τ') ∈ valAllSymTys v_param → ∃ s ∈ syms, s.σ = σ ∧ s.τ = τ'
  sym_occurs : ∀ s ∈ syms, v_param.containsSym s.σ = Bool.true ∨ AbsMap.containsSym A_out s.σ
  muts_out_nodup : (muts.map InitMutLeaf.ℓ_out).Nodup
  shrs_out_nodup : (shrs.map InitShrLeaf.ℓ_out).Nodup
  shrs_ext_nodup : (shrs.map InitShrLeaf.ℓ_ext).Nodup
  muts_ext_nodup : (muts.map InitMutLeaf.ℓ_ext).Nodup
  out_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out
  ext_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_ext ≠ e.ℓ_ext
  syms_nodup : (syms.map InitSymLeaf.σ).Nodup
  symBs_nodup : (symBs.map InitSymBLeafDag.σ).Nodup
  symBs_ext_nodup : ((symBs.filter InitSymBLeafDag.isOwned).map InitSymBLeafDag.σ_ext).Nodup
  shr_mem : ∀ ℓ, v_param.containsBorrowShrRes ℓ = Bool.true → ∃ e ∈ shrs, e.ℓ_out = ℓ
  bind_syms : ∀ (As : List RegionAbs) (ρ : DataEnv),
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) →
    (∀ s ∈ syms, (bindValSymsData (v_param.expandShrLoans As) hv ρ).lookup? (.sym s.σ) = some s.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ .sym s.σ) →
      (bindValSymsData (v_param.expandShrLoans As) hv ρ).lookup? y = ρ.lookup? y)
  valAllSymBs_perm : ∀ (As : List RegionAbs),
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) →
    (valAllSymBs (v_param.expandShrLoans As)).Perm (symBs.map InitSymBLeafDag.σ)
  projBorrows_len : ∀ r, ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length =
    (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagParamMutSlotsAt r τ v_llbc).length

private theorem tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      τ.flatMut = Bool.true → TyMatchesLLBCDag τ v hv → TyMatchesLLBC τ v hv
  | _, _, _, _, .plain hnb hp => .plain hnb hp
  | _, _, _, hfl, .pair h₀ h₁ => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hfl
    exact .pair (tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut hfl.1 h₀)
      (tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut hfl.2 h₁)
  | _, _, _, _, .«mut» hnb hp => .mut hnb hp
  | _, _, _, _, .shr hnb => .shr hnb
  | _, _, _, hfl, .left h₀ hsz => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hfl
    exact .left (tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut hfl.1 h₀) hsz
  | _, _, _, hfl, .right h₁ hsz => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hfl
    exact .right (tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut hfl.2 h₁) hsz
  | _, _, _, _, .adt hbor heq hmv hlen => .adt hbor heq hmv hlen
  | _, _, _, hfl, .mutProj hbor _ _ => by simp [Ty.flatMut, hbor] at hfl
  | _, _, _, _, .shrProj hbor hfl' ht => .shrProj hbor hfl' ht

private theorem initExternDag_eq_nil_of_hasBorrows_false {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternDag Ω τ A P → τ.hasBorrows = Bool.false →
      (∀ r, A r = ([], [])) ∧ (∀ r, P r = [])
  | _, _, _, .symbolic _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _, _, _, .pair h₀ h₁ _ _, hnb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    have ih₀ := initExternDag_eq_nil_of_hasBorrows_false h₀ hnb.1
    have ih₁ := initExternDag_eq_nil_of_hasBorrows_false h₁ hnb.2
    exact ⟨fun r => by simp [ih₀.1 r, ih₁.1 r], fun r => by simp [ih₀.2 r, ih₁.2 r]⟩
  | _, _, _, .shared _ _, hnb | _, _, _, .sharedOpaque _ _ _ _ _, hnb
  | _, _, _, .sharedUnfold _ _ _ _ _, hnb | _, _, _, .mut _ _, hnb
  | _, _, _, .refMutNested _ _ _ _ _ _, hnb => by simp [Ty.hasBorrows] at hnb
  | _, _, _, .symProj hbor _ _ _ _, hnb => by rw [hbor] at hnb; cases hnb

private theorem initExternDag_to_initExtern_of_canUnfoldShared {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternDag Ω τ A P → τ.canUnfoldShared = Bool.true →
      InitExtern Ω τ A ∧ (∀ r, P r = [])
  | _, _, _, .symbolic hnb, _ => ⟨.symbolic hnb, fun _ => rfl⟩
  | _, _, _, .pair h₀ h₁ hdl hds, hunf => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    obtain ⟨he₀, hp₀⟩ := initExternDag_to_initExtern_of_canUnfoldShared h₀ hunf.1
    obtain ⟨he₁, hp₁⟩ := initExternDag_to_initExtern_of_canUnfoldShared h₁ hunf.2
    have hdl' : DisjAbsLoan _ _ := fun ℓ hc => (hdl ℓ (.inl hc)).1
    have hds' : DisjAbsSym _ _ := fun σ hc => (hds σ (.inl hc)).1
    exact ⟨.pair he₀ he₁ hdl' hds', fun r => by simp [hp₀ r, hp₁ r]⟩
  | _, _, _, .shared hnb hfl, _ => ⟨.shared hnb hfl, fun _ => rfl⟩
  | _, _, _, .sharedOpaque hbor hflat hfl hnr hnt, _ => ⟨.sharedOpaque hbor hflat hfl hnr hnt, fun _ => rfl⟩
  | _, _, _, .sharedUnfold hbor hunf hfl hin hdl, _ =>
    let ⟨he_in, hp_in⟩ := initExternDag_to_initExtern_of_canUnfoldShared hin hunf
    ⟨.sharedUnfold hbor hunf hfl he_in hdl.1, hp_in⟩
  | _, _, _, .mut _ _, hunf | _, _, _, .refMutNested _ _ _ _ _ _, hunf => by
    simp [Ty.canUnfoldShared] at hunf
  | .adt _, _, _, .symProj _ _ _ _ _, hunf | .sum _ _, _, _, .symProj _ _ _ _ _, hunf => by
    simp [Ty.canUnfoldShared] at hunf
  | .bool, _, _, .symProj _ _ _ hh _, _ | .int, _, _, .symProj _ _ _ hh _, _
  | .unit, _, _, .symProj _ _ _ hh _, _ | .rawPtr _, _, _, .symProj _ _ _ hh _, _
  | .unsafeCell _, _, _, .symProj _ _ _ hh _, _ | .pair _ _, _, _, .symProj _ _ _ hh _, _
  | .ref _ _, _, _, .symProj _ _ _ hh _, _ | .refMut _ _, _, _, .symProj _ _ _ hh _, _ => by
    simp [Ty.isSymProjHeadDag] at hh

private theorem projOutputDag_to_projOutput_of_canUnfoldShared {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P → τ.canUnfoldShared = Bool.true →
      ProjOutput Ω τ v A ∧ (∀ r, P r = [])
  | _, _, _, _, .symbolic hnb hf, _ => ⟨.symbolic hnb hf, fun _ => rfl⟩
  | _, _, _, _, .pair h₀ h₁ hd, hunf => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    obtain ⟨ho₀, hp₀⟩ := projOutputDag_to_projOutput_of_canUnfoldShared h₀ hunf.1
    obtain ⟨ho₁, hp₁⟩ := projOutputDag_to_projOutput_of_canUnfoldShared h₁ hunf.2
    have hd' : DisjProjOutput _ _ _ _ :=
      ⟨fun σ hc => let hh := hd.1 σ (hc.imp id .inl); ⟨hh.1, hh.2.1⟩,
       fun ℓ hc => let hh := hd.2 ℓ (hc.imp id .inl); ⟨hh.1, hh.2.1⟩⟩
    exact ⟨.pair ho₀ ho₁ hd', fun r => by simp [hp₀ r, hp₁ r]⟩
  | _, _, _, _, .shared hfl hfs hfl' hnr hnt, _ => ⟨.shared hfl hfs hfl' hnr hnt, fun _ => rfl⟩
  | _, _, _, _, .sharedUnfold hbor hunf hfl hin hdl, _ =>
    let ⟨ho_in, hp_in⟩ := projOutputDag_to_projOutput_of_canUnfoldShared hin hunf
    ⟨.sharedUnfold hbor hunf hfl ho_in ⟨hdl.1, hdl.2.1⟩, hp_in⟩
  | _, _, _, _, .mut _ _ _, hunf | _, _, _, _, .refMutNested _ _ _ _ _ _, hunf => by
    simp [Ty.canUnfoldShared] at hunf
  | .adt _, _, _, _, .symProj _ _ _ _ _, hunf | .sum _ _, _, _, _, .symProj _ _ _ _ _, hunf => by
    simp [Ty.canUnfoldShared] at hunf
  | .bool, _, _, _, .symProj _ _ _ hh _, _ | .int, _, _, _, .symProj _ _ _ hh _, _
  | .unit, _, _, _, .symProj _ _ _ hh _, _ | .rawPtr _, _, _, _, .symProj _ _ _ hh _, _
  | .unsafeCell _, _, _, _, .symProj _ _ _ hh _, _ | .pair _ _, _, _, _, .symProj _ _ _ hh _, _
  | .ref _ _, _, _, _, .symProj _ _ _ hh _, _ | .refMut _ _, _, _, _, .symProj _ _ _ hh _, _ => by
    simp [Ty.isSymProjHeadDag] at hh

private theorem flatMap_shrArgs_toDag (symBs : List InitSymBLeaf) :
    (symBs.map InitSymBLeaf.toDag).flatMap InitSymBLeafDag.shrArgs =
      symBs.flatMap InitSymBLeaf.shrArgs := by
  induction symBs with | nil => rfl | cons b bs ih => simp [InitSymBLeaf.toDag, ih]

private theorem map_projLoans_filter_toDag (r : RegionVar) (symBs : List InitSymBLeaf) :
    (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map
        (fun b => AbsProj.projLoans b.σ b.τ [r]) =
      ((symBs.map InitSymBLeaf.toDag).filter fun b => b.isOwned && b.τ.containsRegion r).map
        (fun b => AbsProj.projLoans b.σ b.τ [r]) := by
  induction symBs with | nil => rfl | cons b bs ih =>
    by_cases h : b.isOwned && b.τ.containsRegion r <;> simp [InitSymBLeaf.toDag, h, ih]

private theorem map_projBorrows_filter_toDag (r : RegionVar) (symBs : List InitSymBLeaf) :
    (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map
        (fun b => AbsProj.projBorrows b.σ_ext b.τ [r]) =
      ((symBs.map InitSymBLeaf.toDag).filter fun b => b.isOwned && b.τ.containsRegion r).map
        (fun b => AbsProj.projBorrows b.σ_ext b.τ [r]) := by
  induction symBs with | nil => rfl | cons b bs ih =>
    by_cases h : b.isOwned && b.τ.containsRegion r <;> simp [InitSymBLeaf.toDag, h, ih]

private theorem map_σ_ext_filter_toDag (symBs : List InitSymBLeaf) :
    ((symBs.map InitSymBLeaf.toDag).filter InitSymBLeafDag.isOwned).map InitSymBLeafDag.σ_ext =
      (symBs.filter InitSymBLeaf.isOwned).map InitSymBLeaf.σ_ext := by
  induction symBs with | nil => rfl | cons b bs ih =>
    by_cases h : b.isOwned <;> simp [InitSymBLeaf.toDag, h, ih]

private theorem projOutput_shr_mem_dag {Ω : State} {τ : Ty} {v_param : Val}
    {A_out : RegionVar → List Val × List AbsProj}
    (hp : ProjOutput Ω τ v_param A_out) :
    ∀ ℓ, v_param.containsBorrowShrRes ℓ = Bool.true →
      ∃ r w, w ∈ (A_out r).1 ∧ w.containsLoanShr ℓ = Bool.true := by
  induction hp with
  | symbolic _ _ | «mut» _ _ _ | symProj _ _ _ _ _ =>
    intro ℓ hc; simp [Val.containsBorrowShrRes] at hc
  | pair _ _ _ ih₀ ih₁ =>
    intro ℓ hc; simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
    exact hc.elim
      (fun h0 => let ⟨r, w, hw, hc⟩ := ih₀ ℓ h0; ⟨r, w, List.mem_append_left _ hw, hc⟩)
      (fun h1 => let ⟨r, w, hw, hc⟩ := ih₁ ℓ h1; ⟨r, w, List.mem_append_right _ hw, hc⟩)
  | @shared ρ τ₀ σ _ _ _ _ _ _ =>
    intro ℓ hc; simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc; subst hc
    exact ⟨ρ, .loanShr ℓ (Val.mkSym σ τ₀), by simp, by
      cases τ₀.hasBorrows <;> simp [Val.mkSym, Val.containsLoanShr]⟩
  | @sharedUnfold ρ _ _ v_in _ _ _ _ _ _ =>
    intro ℓ hc; simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc; subst hc
    exact ⟨ρ, .loanShr ℓ v_in, by simp, by simp [Val.containsLoanShr]⟩

private theorem initParamBundle_toDag {Ω_o : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    {v_param : Val} {A_out : RegionVar → List Val × List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {shrs : List InitShrLeaf}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hout : ProjOutput Ω_o τ v_param A_out)
    (hb : InitParamBundle τ A_ext v_param A_out v_llbc hv shrArgs muts shrs syms symBs)
    (hnil : ∀ r, llbcDagParamMutSlotsAt r τ v_llbc = []) :
    InitParamBundleDag τ A_ext (fun _ => []) v_param A_out (fun _ => []) v_llbc hv shrArgs
      muts shrs syms (symBs.map InitSymBLeaf.toDag) where
  shrArgs_perm := by simpa [flatMap_shrArgs_toDag] using hb.shrArgs_perm
  shr_match := fun e he => by
    have hm := hb.shr_match e he
    cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      cases htb : e.τ.hasBorrows <;> simp only [htb, Bool.false_eq_true, ↓reduceIte] at h6 ⊢
      · exact h6
      · obtain ⟨hs, ht, b, hb_m, hb_σ, hb_τ, hb_hv, hb_real⟩ := h6
        exact ⟨hs, ht, b.toDag, List.mem_map_of_mem hb_m, hb_σ, hb_τ, hb_hv, hb_real⟩
    · exact hm
  sym_ty := hb.sym_ty
  symB_sub_syms := fun b hb_m => by
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb_m
    exact hb.symB_sub_syms b0 hb0
  mut_nested_props := fun m hm => .inl (hb.mut_noBor m hm)
  mut_out := hb.mut_out
  mut_ext := hb.mut_ext
  mut_llbc := hb.mut_llbc
  out_mem := hb.out_mem
  ext_mem := hb.ext_mem
  out_projs_eq := fun r => by rw [hb.out_projs_eq r, map_projLoans_filter_toDag]
  ext_projs_eq := fun r => by rw [hb.ext_projs_eq r, map_projBorrows_filter_toDag]
  pipe_ext_eq := fun r => by
    symm; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro m hm h; simp [isNestedMutSlot, hb.mut_noBor m hm] at h
  pipe_out_eq := fun r => by
    symm; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro m hm h; simp [isNestedMutSlot, hb.mut_noBor m hm] at h
  val_syms := hb.val_syms
  sym_occurs := hb.sym_occurs
  muts_out_nodup := hb.muts_out_nodup
  shrs_out_nodup := hb.shrs_out_nodup
  shrs_ext_nodup := hb.shrs_ext_nodup
  muts_ext_nodup := hb.muts_ext_nodup
  out_mut_shr_disj := hb.out_mut_shr_disj
  ext_mut_shr_disj := hb.ext_mut_shr_disj
  syms_nodup := hb.syms_nodup
  symBs_nodup := by
    have : (symBs.map InitSymBLeaf.toDag).map InitSymBLeafDag.σ = symBs.map InitSymBLeaf.σ := by
      rw [List.map_map]; rfl
    rw [this]; exact hb.symBs_nodup
  symBs_ext_nodup := by rw [map_σ_ext_filter_toDag]; exact hb.symBs_ext_nodup
  shr_mem := fun ℓ hc => by
    obtain ⟨r, w, hw, hwc⟩ := projOutput_shr_mem_dag hout ℓ hc
    rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp only [Val.containsLoanShr, Bool.or_eq_true] at hwc
      rcases hwc with heq | hsub
      · exact ⟨e, he, (beq_iff_eq.mp heq).symm⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1] at hsub; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.containsLoanShr] at hsub
        · rw [hm.2.2.2.2.valProps.1 ℓ] at hsub; cases hsub
    · simp [Val.containsLoanShr] at hwc
  bind_syms := fun As ρ hexp => hb.bind_syms As ρ hexp
  valAllSymBs_perm := fun As hexp => by
    have hp := hb.valAllSymBs_perm As hexp
    have hmap : symBs.map InitSymBLeaf.σ = (symBs.map InitSymBLeaf.toDag).map InitSymBLeafDag.σ := by
      rw [List.map_map]; rfl
    exact hmap ▸ hp
  projBorrows_len := fun r => by rw [hnil r, List.append_nil]; exact hb.projBorrows_len r

private theorem hasBorrows_false_imp_flatMut :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.flatMut = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, hasBorrows_false_imp_flatMut h.1, hasBorrows_false_imp_flatMut h.2]
  | .ref _ _, h => by simp [Ty.hasBorrows] at h
  | .refMut _ τ, h => by simp [Ty.hasBorrows] at h
  | .unsafeCell τ, h => by simpa [Ty.flatMut, Ty.hasBorrows] using h
  | .adt s, h => by
    have hf := Ty.hasBorrows_false_imp_nestedMutShapeOk h
    simpa [Ty.nestedMutShapeOk, Ty.flatMut] using hf

private theorem llbcDagParamMutSlotsAt_eq_nil_of_flatMut :
    ∀ {r : RegionVar} {τ : Ty} {v : LLBC.Val},
      τ.flatMut = Bool.true → llbcDagParamMutSlotsAt r τ v = []
  | _, .bool, _, _ | _, .int, _, _ | _, .unit, _, _ | _, .rawPtr _, _, _
  | _, .ref _ _, _, _ | _, .unsafeCell _, _, _ | _, .adt _, _, _ | _, .sum _ _, _, _ => rfl
  | r, .pair τ₀ τ₁, v, hfl => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hfl
    cases v with
    | pair v₀ v₁ =>
      simp [llbcDagParamMutSlotsAt, llbcDagParamMutSlotsAt_eq_nil_of_flatMut hfl.1,
        llbcDagParamMutSlotsAt_eq_nil_of_flatMut hfl.2]
    | _ => rfl
  | _, .refMut _ τ_in, v, hfl => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at hfl
    cases v with
    | borrowMut _ _ => simp [llbcDagParamMutSlotsAt, hfl]
    | _ => rfl

private theorem llbcDagAdtShrSlotsAt_eq_nil_of_flatMut :
    ∀ {r : RegionVar} {τ : Ty} {v : LLBC.Val},
      τ.flatMut = Bool.true → llbcDagAdtShrSlotsAt r τ v = []
  | _, .bool, _, _ | _, .int, _, _ | _, .unit, _, _ | _, .rawPtr _, _, _
  | _, .ref _ _, _, _ | _, .unsafeCell _, _, _ | _, .adt _, _, _ | _, .sum _ _, _, _ => rfl
  | r, .pair τ₀ τ₁, v, hfl => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hfl
    cases v with
    | pair v₀ v₁ =>
      simp [llbcDagAdtShrSlotsAt, llbcDagAdtShrSlotsAt_eq_nil_of_flatMut hfl.1,
        llbcDagAdtShrSlotsAt_eq_nil_of_flatMut hfl.2]
    | _ => rfl
  | _, .refMut _ τ_in, v, hfl => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at hfl
    cases v with
    | borrowMut _ _ => simp [llbcDagAdtShrSlotsAt, hfl]
    | _ => rfl

private theorem initParamBundleDag_of_flat {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {Ω_e Ω_o : State} {τ : Ty}
    {A_ext A_out : RegionVar → List Val × List AbsProj} {v_param : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hfl : τ.flatMut = Bool.true)
    (hext : InitExtern Ω_e τ A_ext) (hout : ProjOutput Ω_o τ v_param A_out)
    (htm : TyMatchesLLBCDag τ v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeavesDag τ v_llbc hv)) :
    ∃ (muts : List InitMutLeaf) (shrs : List InitShrLeaf)
      (syms : List InitSymLeaf) (symBs : List InitSymBLeafDag),
      InitParamBundleDag τ A_ext (fun _ => []) v_param A_out (fun _ => []) v_llbc hv shrArgs
        muts shrs syms symBs ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        (llbcMutProjSlotsAt r τ v_llbc = [] ∨ llbcDagParamMutSlotsAt r τ v_llbc = []) →
        ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagParamMutSlotsAt r τ v_llbc).length →
          absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
            concreteProjMut γt r (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagParamMutSlotsAt r τ v_llbc) hvs) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
          rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeafDag.shrArgs)) ∗
            concreteProjShr γt r (adtShrSlotsAt r τ v_llbc ++ llbcDagAdtShrSlotsAt r τ v_llbc)) ∧
      (∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
        (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ shrs, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv) →
        (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        rawShrTokBag (GF := GF) γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
          OwnValLoanFrac γt L S ρ (shrParamFracFold shrs) FracMap.empty v_param v_llbc hv S_sym' ∗
          ([∗list] e ∈ shrs, optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
          symRawShrBagOf γt S_sym' (valAllSymBs v_param)) := by
  have htm' := tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut hfl htm
  have hsm' : ShrTokMatch shrArgs (llbcShrLeaves τ v_llbc hv) := by
    rwa [← llbcShrLeavesDag_eq_llbcShrLeaves]
  obtain ⟨muts, shrs, syms, symBs, hb, hpm, hps, halloc⟩ :=
    InitParamBundle.exists_of_projOutput (GF := GF) (γt := γt) hext hout htm' hsm'
  refine ⟨muts, shrs, syms, symBs.map InitSymBLeaf.toDag,
    initParamBundle_toDag hout hb (fun _ => llbcDagParamMutSlotsAt_eq_nil_of_flatMut hfl),
    fun r S_sym' hSb _ hvs hlen => ?_,
    fun r S_sym' hSb => ?_,
    fun L S S_sym' ρ hL hLS hρ hS => halloc L S S_sym' ρ hL hLS hρ (fun b hb_m => hS b.toDag (List.mem_map_of_mem hb_m))⟩
  · have hSb' : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real :=
      fun b hb_m ho => hSb b.toDag (List.mem_map_of_mem hb_m) ho
    rw [llbcDagParamMutSlotsAt_eq_nil_of_flatMut hfl, List.append_nil] at hlen ⊢
    exact hpm r S_sym' hSb' hvs hlen
  · have hSb' : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real :=
      fun b hb_m ho => hSb b.toDag (List.mem_map_of_mem hb_m) ho
    rw [flatMap_shrArgs_toDag, llbcDagAdtShrSlotsAt_eq_nil_of_flatMut hfl, List.append_nil]
    exact hps r S_sym' hSb'

private theorem initParamBundleDag_of_pair {Ω_o : State} {τ₀ τ₁ : Ty}
    {A₀_e A₁_e : RegionVar → List Val × List AbsProj} {P₀_e P₁_e : RegionVar → List AbsProj}
    {v₀ v₁ : Val} {A₀_o A₁_o : RegionVar → List Val × List AbsProj} {P₀_o P₁_o : RegionVar → List AbsProj}
    {v₀_l v₁_l : LLBC.Val} {hv₀ hv₁ : DataVal}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List InitMutLeaf} {sh₀ sh₁ : List InitShrLeaf}
    {sy₀ sy₁ : List InitSymLeaf} {sb₀ sb₁ : List InitSymBLeafDag}
    (_ho₀ : ProjOutputDag Ω_o τ₀ v₀ A₀_o P₀_o)
    (_ho₁ : ProjOutputDag Ω_o τ₁ v₁ A₁_o P₁_o)
    (hdisj_e_loan : DisjAbsDagLoan A₀_e P₀_e A₁_e P₁_e)
    (hdisj_e_sym : DisjAbsDagSym A₀_e P₀_e A₁_e P₁_e)
    (hdisj_o : DisjProjOutputDag v₀ A₀_o P₀_o v₁ A₁_o P₁_o)
    (hb₀ : InitParamBundleDag τ₀ A₀_e P₀_e v₀ A₀_o P₀_o v₀_l hv₀ xs₀ m₀ sh₀ sy₀ sb₀)
    (hb₁ : InitParamBundleDag τ₁ A₁_e P₁_e v₁ A₁_o P₁_o v₁_l hv₁ xs₁ m₁ sh₁ sy₁ sb₁) :
    InitParamBundleDag (.pair τ₀ τ₁)
      (fun ρ => ((A₀_e ρ).1 ++ (A₁_e ρ).1, (A₀_e ρ).2 ++ (A₁_e ρ).2)) (fun ρ => P₀_e ρ ++ P₁_e ρ)
      (.pair v₀ v₁)
      (fun ρ => ((A₀_o ρ).1 ++ (A₁_o ρ).1, (A₀_o ρ).2 ++ (A₁_o ρ).2)) (fun ρ => P₀_o ρ ++ P₁_o ρ)
      (.pair v₀_l v₁_l) (.pair hv₀ hv₁) (xs₀ ++ xs₁) (m₀ ++ m₁) (sh₀ ++ sh₁) (sy₀ ++ sy₁) (sb₀ ++ sb₁) := by
  have hm₀_out : ∀ m ∈ m₀, AbsMapDag.containsLoan A₀_o m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb₀.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hm₁_out : ∀ m ∈ m₁, AbsMapDag.containsLoan A₁_o m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb₁.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he₀_out : ∀ e ∈ sh₀, AbsMapDag.containsLoan A₀_o e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in, (hb₀.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he₁_out : ∀ e ∈ sh₁, AbsMapDag.containsLoan A₁_o e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in, (hb₁.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hm₀_ext : ∀ m ∈ m₀, AbsMapDag.containsLoan A₀_e m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ), (hb₀.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hm₁_ext : ∀ m ∈ m₁, AbsMapDag.containsLoan A₁_e m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ), (hb₁.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he₀_ext : ∀ e ∈ sh₀, AbsMapDag.containsLoan A₀_e e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ, (hb₀.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he₁_ext : ∀ e ∈ sh₁, AbsMapDag.containsLoan A₁_e e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ, (hb₁.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hsy_disj : ∀ s₀ ∈ sy₀, ∀ s₁ ∈ sy₁, s₀.σ ≠ s₁.σ := fun s₀ hs₀ s₁ hs₁ heq => by
    have h0 : v₀.containsSym s₀.σ = Bool.true ∨ AbsMapDag.containsSym A₀_o s₀.σ := hb₀.sym_occurs s₀ hs₀
    have hd := hdisj_o.1 s₀.σ (h0.imp id .inl)
    rcases hb₁.sym_occurs s₁ hs₁ with hv1 | hA1
    · rw [← heq, hd.1] at hv1; cases hv1
    · exact hd.2.1 (heq ▸ hA1)
  have hsb_disj : ∀ b₀ ∈ sb₀, ∀ b₁ ∈ sb₁, b₀.σ ≠ b₁.σ := fun b₀ hb0' b₁ hb1' heq => by
    obtain ⟨s0, hs0, hp0⟩ := List.mem_map.mp (hb₀.symB_sub_syms b₀ hb0')
    obtain ⟨s1, hs1, hp1⟩ := List.mem_map.mp (hb₁.symB_sub_syms b₁ hb1')
    have heq0 : s0.σ = b₀.σ := (Prod.mk.inj hp0).1
    have heq1 : s1.σ = b₁.σ := (Prod.mk.inj hp1).1
    exact hsy_disj s0 hs0 s1 hs1 (heq0 ▸ heq1 ▸ heq)
  exact
    { shrArgs_perm := by
        rw [List.map_append, List.flatMap_append]
        refine (hb₀.shrArgs_perm.append hb₁.shrArgs_perm).trans ?_
        simp only [List.append_assoc]
        refine List.Perm.append (List.Perm.refl _) ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append List.perm_append_comm (List.Perm.refl _)
      shr_match := fun e he => by
        rcases List.mem_append.mp he with h0 | h1
        · have hm := hb₀.shr_match e h0
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          · obtain ⟨h1', h2, h3, h4, h5, h6⟩ := hm
            refine ⟨h1', h2, h3, h4, by rw [List.map_append, List.mem_append]; exact .inl h5, ?_⟩
            cases htb : e.τ.hasBorrows <;> simp only [htb, Bool.false_eq_true, ↓reduceIte] at h6 ⊢
            · exact h6
            · obtain ⟨hs, ht, b, hb_m, hrest⟩ := h6
              exact ⟨hs, ht, b, List.mem_append_left _ hb_m, hrest⟩
          · obtain ⟨h1', h2, h3, h4, h5⟩ := hm
            exact ⟨h1', h2, h3, h4, h5.mono (fun s hs => List.mem_append_left _ hs)
              (fun e' he' => by rw [List.map_append]; exact List.mem_append_left _ he')⟩
        · have hm := hb₁.shr_match e h1
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          · obtain ⟨h1', h2, h3, h4, h5, h6⟩ := hm
            refine ⟨h1', h2, h3, h4, by rw [List.map_append, List.mem_append]; exact .inr h5, ?_⟩
            cases htb : e.τ.hasBorrows <;> simp only [htb, Bool.false_eq_true, ↓reduceIte] at h6 ⊢
            · exact h6
            · obtain ⟨hs, ht, b, hb_m, hrest⟩ := h6
              exact ⟨hs, ht, b, List.mem_append_right _ hb_m, hrest⟩
          · obtain ⟨h1', h2, h3, h4, h5⟩ := hm
            exact ⟨h1', h2, h3, h4, h5.mono (fun s hs => List.mem_append_right _ hs)
              (fun e' he' => by rw [List.map_append]; exact List.mem_append_right _ he')⟩
      sym_ty := fun s hs => (List.mem_append.mp hs).elim (hb₀.sym_ty s) (hb₁.sym_ty s)
      symB_sub_syms := fun b hb_m => by
        rw [List.map_append]
        rcases List.mem_append.mp hb_m with h0 | h1
        · exact List.mem_append_left _ (hb₀.symB_sub_syms b h0)
        · exact List.mem_append_right _ (hb₁.symB_sub_syms b h1)
      mut_nested_props := fun m hm => (List.mem_append.mp hm).elim (hb₀.mut_nested_props m) (hb₁.mut_nested_props m)
      mut_out := fun r => by simp [List.flatMap_append, List.filter_append, hb₀.mut_out r, hb₁.mut_out r]
      mut_ext := fun r => by simp [List.flatMap_append, List.filter_append, hb₀.mut_ext r, hb₁.mut_ext r]
      mut_llbc := fun r => by simp [llbcLoansAt, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r]
      out_mem := fun r w => by
        simp only [List.mem_append]
        constructor
        · rintro (h0 | h1)
          · rcases (hb₀.out_mem r w).mp h0 with ⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩
            · exact .inl ⟨e, .inl he, hr, hw⟩
            · exact .inr ⟨m, .inl hm, hr, hw⟩
          · rcases (hb₁.out_mem r w).mp h1 with ⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩
            · exact .inl ⟨e, .inr he, hr, hw⟩
            · exact .inr ⟨m, .inr hm, hr, hw⟩
        · rintro (⟨e, h0 | h1, hr, hw⟩ | ⟨m, h0 | h1, hr, hw⟩)
          · exact .inl ((hb₀.out_mem r w).mpr (.inl ⟨e, h0, hr, hw⟩))
          · exact .inr ((hb₁.out_mem r w).mpr (.inl ⟨e, h1, hr, hw⟩))
          · exact .inl ((hb₀.out_mem r w).mpr (.inr ⟨m, h0, hr, hw⟩))
          · exact .inr ((hb₁.out_mem r w).mpr (.inr ⟨m, h1, hr, hw⟩))
      ext_mem := fun r w => by
        simp only [List.mem_append]
        constructor
        · rintro (h0 | h1)
          · rcases (hb₀.ext_mem r w).mp h0 with ⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩
            · exact .inl ⟨e, .inl he, hr, hw⟩
            · exact .inr ⟨m, .inl hm, hr, hw⟩
          · rcases (hb₁.ext_mem r w).mp h1 with ⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩
            · exact .inl ⟨e, .inr he, hr, hw⟩
            · exact .inr ⟨m, .inr hm, hr, hw⟩
        · rintro (⟨e, h0 | h1, hr, hw⟩ | ⟨m, h0 | h1, hr, hw⟩)
          · exact .inl ((hb₀.ext_mem r w).mpr (.inl ⟨e, h0, hr, hw⟩))
          · exact .inr ((hb₁.ext_mem r w).mpr (.inl ⟨e, h1, hr, hw⟩))
          · exact .inl ((hb₀.ext_mem r w).mpr (.inr ⟨m, h0, hr, hw⟩))
          · exact .inr ((hb₁.ext_mem r w).mpr (.inr ⟨m, h1, hr, hw⟩))
      out_projs_eq := fun r => by simp [List.filter_append, hb₀.out_projs_eq r, hb₁.out_projs_eq r]
      ext_projs_eq := fun r => by simp [List.filter_append, hb₀.ext_projs_eq r, hb₁.ext_projs_eq r]
      pipe_ext_eq := fun r => by simp [List.filter_append, hb₀.pipe_ext_eq r, hb₁.pipe_ext_eq r]
      pipe_out_eq := fun r => by simp [List.filter_append, hb₀.pipe_out_eq r, hb₁.pipe_out_eq r]
      val_syms := fun σ τ' h => by
        rcases List.mem_append.mp h with h0 | h1
        · obtain ⟨s, hs, hrest⟩ := hb₀.val_syms σ τ' h0; exact ⟨s, List.mem_append_left _ hs, hrest⟩
        · obtain ⟨s, hs, hrest⟩ := hb₁.val_syms σ τ' h1; exact ⟨s, List.mem_append_right _ hs, hrest⟩
      sym_occurs := fun s hs => by
        rcases List.mem_append.mp hs with hs0 | hs1
        · rcases hb₀.sym_occurs s hs0 with hv | ⟨r, hr⟩
          · exact .inl (by simp [Val.containsSym, hv])
          · exact .inr ⟨r, hr.imp (fun ⟨w, hw, hc⟩ => ⟨w, List.mem_append_left _ hw, hc⟩)
              (fun ⟨p, hp, hc⟩ => ⟨p, List.mem_append_left _ hp, hc⟩)⟩
        · rcases hb₁.sym_occurs s hs1 with hv | ⟨r, hr⟩
          · exact .inl (by simp [Val.containsSym, hv])
          · exact .inr ⟨r, hr.imp (fun ⟨w, hw, hc⟩ => ⟨w, List.mem_append_right _ hw, hc⟩)
              (fun ⟨p, hp, hc⟩ => ⟨p, List.mem_append_right _ hp, hc⟩)⟩
      muts_out_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.muts_out_nodup, hb₁.muts_out_nodup, fun ℓ h0 _ h1 heq => ?_⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h0; obtain ⟨m', hm', heq'⟩ := List.mem_map.mp h1
        exact (hdisj_o.2 _ (.inr (.inl (hm₀_out m hm)))).2.1 (heq ▸ heq' ▸ hm₁_out m' hm')
      shrs_out_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.shrs_out_nodup, hb₁.shrs_out_nodup, fun ℓ h0 _ h1 heq => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h0; obtain ⟨e', he', heq'⟩ := List.mem_map.mp h1
        exact (hdisj_o.2 _ (.inr (.inl (he₀_out e he)))).2.1 (heq ▸ heq' ▸ he₁_out e' he')
      shrs_ext_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.shrs_ext_nodup, hb₁.shrs_ext_nodup, fun ℓ h0 _ h1 heq => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h0; obtain ⟨e', he', heq'⟩ := List.mem_map.mp h1
        exact (hdisj_e_loan _ (.inl (he₀_ext e he))).1 (heq ▸ heq' ▸ he₁_ext e' he')
      muts_ext_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.muts_ext_nodup, hb₁.muts_ext_nodup, fun ℓ h0 _ h1 heq => ?_⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h0; obtain ⟨m', hm', heq'⟩ := List.mem_map.mp h1
        exact (hdisj_e_loan _ (.inl (hm₀_ext m hm))).1 (heq ▸ heq' ▸ hm₁_ext m' hm')
      out_mut_shr_disj := fun m hm e he heq => by
        rcases List.mem_append.mp hm with hm0 | hm1 <;> rcases List.mem_append.mp he with he0 | he1
        · exact hb₀.out_mut_shr_disj m hm0 e he0 heq
        · exact (hdisj_o.2 _ (.inr (.inl (hm₀_out m hm0)))).2.1 (heq ▸ he₁_out e he1)
        · exact (hdisj_o.2 _ (.inr (.inl (he₀_out e he0)))).2.1 (heq ▸ hm₁_out m hm1)
        · exact hb₁.out_mut_shr_disj m hm1 e he1 heq
      ext_mut_shr_disj := fun m hm e he heq => by
        rcases List.mem_append.mp hm with hm0 | hm1 <;> rcases List.mem_append.mp he with he0 | he1
        · exact hb₀.ext_mut_shr_disj m hm0 e he0 heq
        · exact (hdisj_e_loan _ (.inl (hm₀_ext m hm0))).1 (heq ▸ he₁_ext e he1)
        · exact (hdisj_e_loan _ (.inl (he₀_ext e he0))).1 (heq ▸ hm₁_ext m hm1)
        · exact hb₁.ext_mut_shr_disj m hm1 e he1 heq
      syms_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.syms_nodup, hb₁.syms_nodup, fun σ h0 _ h1 heq => ?_⟩
        obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp h0; obtain ⟨s1, hs1, heq'⟩ := List.mem_map.mp h1
        exact hsy_disj s0 hs0 s1 hs1 (heq.trans heq'.symm)
      symBs_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.symBs_nodup, hb₁.symBs_nodup, fun σ h0 _ h1 heq => ?_⟩
        obtain ⟨b0, hb0', rfl⟩ := List.mem_map.mp h0; obtain ⟨b1, hb1', heq'⟩ := List.mem_map.mp h1
        exact hsb_disj b0 hb0' b1 hb1' (heq.trans heq'.symm)
      symBs_ext_nodup := by
        rw [List.filter_append, List.map_append, List.nodup_append]
        refine ⟨hb₀.symBs_ext_nodup, hb₁.symBs_ext_nodup, fun σ h0 _ h1 heq => ?_⟩
        obtain ⟨b0, hf0, rfl⟩ := List.mem_map.mp h0; obtain ⟨b1, hf1, heq'⟩ := List.mem_map.mp h1
        obtain ⟨hb0', hown0⟩ := List.mem_filter.mp hf0; obtain ⟨hb1', hown1⟩ := List.mem_filter.mp hf1
        obtain ⟨r0, hcr0⟩ := Ty.exists_containsRegion_of_hasBorrows b0.hasBorrows
        obtain ⟨r1, hcr1⟩ := Ty.exists_containsRegion_of_hasBorrows b1.hasBorrows
        have hc0 : AbsMapDag.containsSym A₀_e b0.σ_ext :=
          ⟨r0, .inr ⟨.projBorrows b0.σ_ext b0.τ [r0],
            by rw [hb₀.ext_projs_eq r0]; exact List.mem_map.mpr ⟨b0, List.mem_filter.mpr ⟨hb0', by simp [hown0, hcr0]⟩, rfl⟩,
            by simp [AbsProj.containsSym]⟩⟩
        have hc1 : AbsMapDag.containsSym A₁_e b0.σ_ext :=
          ⟨r1, .inr ⟨.projBorrows b1.σ_ext b1.τ [r1],
            by rw [hb₁.ext_projs_eq r1]; exact List.mem_map.mpr ⟨b1, List.mem_filter.mpr ⟨hb1', by simp [hown1, hcr1]⟩, rfl⟩,
            by simp [AbsProj.containsSym, heq, heq']⟩⟩
        exact (hdisj_e_sym b0.σ_ext (.inl hc0)).1 hc1
      shr_mem := fun ℓ h => by
        simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
        rcases h with h0 | h1
        · obtain ⟨e, he, eq⟩ := hb₀.shr_mem ℓ h0; exact ⟨e, List.mem_append_left _ he, eq⟩
        · obtain ⟨e, he, eq⟩ := hb₁.shr_mem ℓ h1; exact ⟨e, List.mem_append_right _ he, eq⟩
      bind_syms := fun As ρ hexp => by
        have hb_s₀ := hb₀.bind_syms As ρ (fun e he => hexp e (List.mem_append_left _ he))
        have hb_s₁ := hb₁.bind_syms As (bindValSymsData (v₀.expandShrLoans As) hv₀ ρ)
          (fun e he => hexp e (List.mem_append_right _ he))
        rw [Val.expandShrLoans_pair]; dsimp only [bindValSymsData]
        refine ⟨fun s hs => ?_, fun y hy => ?_⟩
        · rcases List.mem_append.mp hs with hs0 | hs1
          · rw [hb_s₁.2 (.sym s.σ) (fun s₁ hs₁ h => hsy_disj s hs0 s₁ hs₁ (VarKey.sym.inj h))]
            exact hb_s₀.1 s hs0
          · exact hb_s₁.1 s hs1
        · rw [hb_s₁.2 y (fun s₁ hs1 => hy s₁ (List.mem_append_right _ hs1)),
            hb_s₀.2 y (fun s0 hs0 => hy s0 (List.mem_append_left _ hs0))]
      valAllSymBs_perm := fun As hexp => by
        rw [Val.expandShrLoans_pair]; dsimp only [valAllSymBs]; rw [List.map_append]
        exact List.Perm.append (hb₀.valAllSymBs_perm As (fun e he => hexp e (List.mem_append_left _ he)))
          (hb₁.valAllSymBs_perm As (fun e he => hexp e (List.mem_append_right _ he)))
      projBorrows_len := fun r => by
        simp only [List.filterMap_append, List.length_append, hb₀.projBorrows_len r, hb₁.projBorrows_len r,
          llbcMutProjSlotsAt, llbcDagParamMutSlotsAt]
        omega }


private theorem llbcShrLeaves_eq_nil_of_hasRef_false_dag :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      τ.hasRef = Bool.false → llbcShrLeaves τ v hv = []
  | .pair _ _, .pair v₀ v₁, .pair hv₀ hv₁, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    simp [llbcShrLeaves, llbcShrLeaves_eq_nil_of_hasRef_false_dag h.1,
      llbcShrLeaves_eq_nil_of_hasRef_false_dag h.2]
  | .sum _ _, .left _ _, .inl _, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    dsimp only [llbcShrLeaves]
    exact llbcShrLeaves_eq_nil_of_hasRef_false_dag h.1
  | .sum _ _, .right _ _, .inr _, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    dsimp only [llbcShrLeaves]
    exact llbcShrLeaves_eq_nil_of_hasRef_false_dag h.2
  | .ref _ _, .borrowShr _, _, h => by simp [Ty.hasRef] at h
  | .refMut _ _, .borrowMut _ _, _, h => by
    dsimp only [Ty.hasRef] at h; simp [llbcShrLeaves, h]
  | .pair _ _, .lit _, _, _ | .pair _ _, .rawPtr _ _, _, _ | .pair _ _, .bot _, _, _
  | .pair _ _, .left _ _, _, _ | .pair _ _, .right _ _, _, _ | .pair _ _, .ptr _, _, _
  | .pair _ _, .borrowShr _, _, _ | .pair _ _, .borrowRes _, _, _ | .pair _ _, .loanMut _ _, _, _
  | .pair _ _, .loanShr _ _, _, _ | .pair _ _, .borrowMut _ _, _, _ | .pair _ _, .loc _ _, _, _
  | .pair _ _, .unsafeCell _ _ _, _, _ | .pair _ _, .adt _ _ _ _, _, _
  | .pair _ _, .unsafeCellShr _ _ _, _, _ | .pair _ _, .adtShr _ _ _, _, _
  | .pair _ _, .pair _ _, .lit _, _ | .pair _ _, .pair _ _, .rawPtr _ _, _
  | .pair _ _, .pair _ _, .cellId _, _ | .pair _ _, .pair _ _, .adt _ _, _
  | .pair _ _, .pair _ _, .inl _, _ | .pair _ _, .pair _ _, .inr _, _
  | .sum _ _, .lit _, _, _ | .sum _ _, .rawPtr _ _, _, _ | .sum _ _, .bot _, _, _
  | .sum _ _, .pair _ _, _, _ | .sum _ _, .ptr _, _, _
  | .sum _ _, .borrowShr _, _, _ | .sum _ _, .borrowRes _, _, _ | .sum _ _, .loanMut _ _, _, _
  | .sum _ _, .loanShr _ _, _, _ | .sum _ _, .borrowMut _ _, _, _ | .sum _ _, .loc _ _, _, _
  | .sum _ _, .unsafeCell _ _ _, _, _ | .sum _ _, .adt _ _ _ _, _, _
  | .sum _ _, .unsafeCellShr _ _ _, _, _ | .sum _ _, .adtShr _ _ _, _, _
  | .sum _ _, .left _ _, .lit _, _ | .sum _ _, .left _ _, .rawPtr _ _, _
  | .sum _ _, .left _ _, .cellId _, _ | .sum _ _, .left _ _, .adt _ _, _
  | .sum _ _, .left _ _, .pair _ _, _ | .sum _ _, .left _ _, .inr _, _
  | .sum _ _, .right _ _, .lit _, _ | .sum _ _, .right _ _, .rawPtr _ _, _
  | .sum _ _, .right _ _, .cellId _, _ | .sum _ _, .right _ _, .adt _ _, _
  | .sum _ _, .right _ _, .pair _ _, _ | .sum _ _, .right _ _, .inl _, _
  | .ref _ _, .lit _, _, _ | .ref _ _, .rawPtr _ _, _, _ | .ref _ _, .bot _, _, _
  | .ref _ _, .pair _ _, _, _ | .ref _ _, .left _ _, _, _ | .ref _ _, .right _ _, _, _
  | .ref _ _, .ptr _, _, _ | .ref _ _, .borrowRes _, _, _ | .ref _ _, .loanMut _ _, _, _
  | .ref _ _, .loanShr _ _, _, _ | .ref _ _, .borrowMut _ _, _, _ | .ref _ _, .loc _ _, _, _
  | .ref _ _, .unsafeCell _ _ _, _, _ | .ref _ _, .adt _ _ _ _, _, _
  | .ref _ _, .unsafeCellShr _ _ _, _, _ | .ref _ _, .adtShr _ _ _, _, _
  | .refMut _ _, .lit _, _, _ | .refMut _ _, .rawPtr _ _, _, _ | .refMut _ _, .bot _, _, _
  | .refMut _ _, .pair _ _, _, _ | .refMut _ _, .left _ _, _, _ | .refMut _ _, .right _ _, _, _
  | .refMut _ _, .ptr _, _, _ | .refMut _ _, .borrowShr _, _, _ | .refMut _ _, .borrowRes _, _, _
  | .refMut _ _, .loanMut _ _, _, _ | .refMut _ _, .loanShr _ _, _, _ | .refMut _ _, .loc _ _, _, _
  | .refMut _ _, .unsafeCell _ _ _, _, _ | .refMut _ _, .adt _ _ _ _, _, _
  | .refMut _ _, .unsafeCellShr _ _ _, _, _ | .refMut _ _, .adtShr _ _ _, _, _
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ | .unsafeCell _, _, _, _
  | .adt _, _, _, _ => rfl

private theorem llbcShrLeaves_containsRegion_dag {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} :
    ∀ x ∈ llbcShrLeaves τ v_llbc hv,
      τ.containsRegion x.1 = Bool.true ∧
      (∀ r', x.2.2.1.containsRegion r' = Bool.true → τ.containsRegion r' = Bool.true) := by
  induction τ generalizing v_llbc hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro x hx; cases v_llbc <;> cases hv <;> simp only [llbcShrLeaves, List.mem_append, List.not_mem_nil] at hx
    · exact hx.elim
        (fun h => let h0 := ih₀ x h; ⟨by simp [Ty.containsRegion, h0.1], fun r' hr' => by simp [Ty.containsRegion, h0.2 r' hr']⟩)
        (fun h => let h1 := ih₁ x h; ⟨by simp [Ty.containsRegion, h1.1], fun r' hr' => by simp [Ty.containsRegion, h1.2 r' hr']⟩)
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro x hx; cases v_llbc <;> cases hv <;> simp only [llbcShrLeaves, List.not_mem_nil] at hx
    · let h0 := ih₀ x hx
      exact ⟨by simp [Ty.containsRegion, h0.1], fun r' hr' => by simp [Ty.containsRegion, h0.2 r' hr']⟩
    · let h1 := ih₁ x hx
      exact ⟨by simp [Ty.containsRegion, h1.1], fun r' hr' => by simp [Ty.containsRegion, h1.2 r' hr']⟩
  | ref ρ₀ τ₀ =>
    intro x hx; cases v_llbc <;> simp only [llbcShrLeaves, List.mem_singleton, List.not_mem_nil] at hx
    subst hx; exact ⟨by simp [Ty.containsRegion], fun r' hr' => by simp [Ty.containsRegion, hr']⟩
  | refMut ρ₀ τ₀ ih =>
    intro x hx; cases v_llbc <;> simp only [llbcShrLeaves] at hx
    all_goals first
      | cases hx
      | (split at hx
         · let hi := ih x hx
           exact ⟨by simp [Ty.containsRegion, hi.1], fun r' hr' => by simp [Ty.containsRegion, hi.2 r' hr']⟩
         · cases hx)
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    intro x hx; cases v_llbc <;> cases hv <;> simp [llbcShrLeaves] at hx

private theorem shrTokAt_eq_nil_of_containsRegion_false_dag {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hsm : ShrTokMatch shrArgs (llbcShrLeaves τ v_llbc hv))
    (hcf : τ.containsRegion r = Bool.false) :
    shrTokAt r shrArgs = [] := by
  rw [shrTokAt, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro x hx heq
  have h1 : x.1 = r := beq_iff_eq.mp heq
  have hall : ∀ y ∈ shrArgs, τ.containsRegion y.1 = Bool.true := by
    have hys : ∀ l ∈ llbcShrLeaves τ v_llbc hv,
        τ.containsRegion l.1 = Bool.true ∧
        (∀ r', l.2.2.1.containsRegion r' = Bool.true → τ.containsRegion r' = Bool.true) :=
      llbcShrLeaves_containsRegion_dag
    clear heq h1 hx
    suffices hgen : ∀ (n : Nat) (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
        (leaves : List (RegionVar × LLBC.Loan × Ty × DataVal)),
        xs.length ≤ n → ShrTokMatch xs leaves →
        (∀ l ∈ leaves, τ.containsRegion l.1 = Bool.true ∧
          (∀ r', l.2.2.1.containsRegion r' = Bool.true → τ.containsRegion r' = Bool.true)) →
        ∀ y ∈ xs, τ.containsRegion y.1 = Bool.true from
      hgen shrArgs.length shrArgs (llbcShrLeaves τ v_llbc hv) (Nat.le_refl _) hsm hys
    intro n; refine Nat.strongRecOn n (fun n ih_n => ?_)
    intro xs leaves hlen hsm hys y hy
    cases leaves with
    | nil => rw [ShrTokMatch.nil_iff] at hsm; subst hsm; cases hy
    | cons l leaves' =>
      rcases l with ⟨r_l, ℓ_leaf, τ', hv'⟩
      cases xs with
      | nil => cases hy
      | cons x rest =>
        rcases x with ⟨r_x, ℓ_pl, q, u_pl⟩
        rw [ShrTokMatch_cons_cons] at hsm
        rcases hsm with ⟨rfl, _, _, _, htail⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact (hys _ (.head _)).1
        · have htl := fun l' hl' => hys l' (.tail _ hl')
          cases hhr : τ'.hasRef
          · simp only [hhr, Bool.false_eq_true, ↓reduceIte] at htail
            exact ih_n rest.length (by simp at hlen; omega) rest leaves' (Nat.le_refl _) htail htl y hy'
          · simp only [hhr, ↓reduceIte] at htail
            cases hsp : splitCallShrFor τ' u_pl rest with
            | none => rw [hsp] at htail; cases htail
            | some p =>
              rcases p with ⟨xs_sub, xs_after⟩
              rw [hsp] at htail; dsimp only at htail
              have happ := splitShrListFor_eq_some_append _ hsp
              rcases (List.mem_append.mp (happ.1 ▸ hy')) with hy_sub | hy_after
              · have hsub_hys : ∀ l' ∈ llbcShrLeaves τ' u_pl hv',
                    τ.containsRegion l'.1 = Bool.true ∧
                    (∀ r', l'.2.2.1.containsRegion r' = Bool.true → τ.containsRegion r' = Bool.true) := by
                  intro l' hl'
                  have hsub' := llbcShrLeaves_containsRegion_dag l' hl'
                  have hpar := (hys _ (.head _)).2
                  exact ⟨hpar _ hsub'.1, fun r' hr' => hpar _ (hsub'.2 r' hr')⟩
                have hlt : xs_sub.length < n := by
                  have hle : xs_sub.length ≤ rest.length := by rw [← happ.1]; simp
                  simp at hlen; omega
                exact ih_n xs_sub.length hlt xs_sub (llbcShrLeaves τ' u_pl hv') (Nat.le_refl _)
                  htail.1 hsub_hys y hy_sub
              · have hlt : xs_after.length < n := by
                  have hle : xs_after.length ≤ rest.length := by rw [← happ.1]; simp
                  simp at hlen; omega
                exact ih_n xs_after.length hlt xs_after leaves' (Nat.le_refl _) htail.2 htl y hy_after
  rw [← h1, hall x hx] at hcf; cases hcf

private theorem length_projBorrowsSlotData_eq_dag (σ : SymId) (r : RegionVar) (τ_in : Ty) (v : LLBC.Val) :
    ([AbsProj.projBorrows σ τ_in [r]].filterMap AbsProj.projBorrowsSlotData?).length =
      (if (giveBackDataTyDag? [r] τ_in).isSome then [(τ_in, v)] else []).length := by
  by_cases hs : (giveBackDataTy? [r] τ_in).isSome = Bool.true
  · obtain ⟨dty, hd⟩ := Option.isSome_iff_exists.mp hs
    simp [AbsProj.projBorrowsSlotData?, giveBackDataTyDag?, hd]
  · have hn : giveBackDataTy? [r] τ_in = none := Option.not_isSome_iff_eq_none.mp hs
    simp [AbsProj.projBorrowsSlotData?, giveBackDataTyDag?, hn]

private theorem InitParamBundleDag.of_refMutNested {Ω_e : State} {ρ' : RegionVar} {τ_in : Ty} {ℓ_out : Loan} {σ : SymId}
    {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hext : InitExternDag Ω_e (.refMut ρ' τ_in) A_ext P_ext)
    (hbor : τ_in.hasBorrows = Bool.true) (hshape : τ_in.nestedMutShapeOk = Bool.true)
    (hnoSelf : τ_in.containsRegion ρ' = Bool.false) (hnoRefInRef : τ_in.noRefInRef = Bool.true)
    (htm : TyMatchesLLBCDag (.refMut ρ' τ_in) v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeavesDag (.refMut ρ' τ_in) v_llbc hv)) :
    ∃ (ℓ_ext : Loan) (σ_ext : SymId) (ℓ_pl : LLBC.Loan) (v_in_llbc : LLBC.Val)
      (hsym_own : SymTyMatchesOwn τ_in v_in_llbc hv)
      (hsm_in : ShrTokMatch shrArgs (llbcShrLeavesDag τ_in v_in_llbc hv)),
      let shrOrig := shrArgs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
      let b : InitSymBLeafDag :=
        ⟨σ, σ_ext, τ_in, hv, .owned v_in_llbc shrOrig, shrArgs, true, hnoRefInRef, hshape, hbor,
          ⟨hsym_own, hsm_in.to_symShrTokMatch_of_nestedMutShapeOk hshape, hsm_in, rfl, rfl⟩⟩
      let m : InitMutLeaf := ⟨ρ', ℓ_out, ℓ_ext, ℓ_pl, τ_in⟩
      v_llbc = .borrowMut ℓ_pl v_in_llbc ∧
      (∀ ρ_x, A_ext ρ_x = (if ρ_x == ρ' then [.borrowMut ℓ_ext (.ignored τ_in)] else [],
                           if τ_in.containsRegion ρ_x then [.projBorrows σ_ext τ_in [ρ_x]] else [])) ∧
      (∀ ρ_x, P_ext ρ_x = if τ_in.containsRegion ρ_x then [.pendingProjLoans ℓ_ext τ_in [ρ_x]] else []) ∧
      InitParamBundleDag (.refMut ρ' τ_in) A_ext P_ext (.borrowMut ℓ_out (.symB σ τ_in))
        (fun ρ => (if ρ == ρ' then [.loanMut ℓ_out τ_in] else [],
                   if τ_in.containsRegion ρ then [.projLoans σ τ_in [ρ]] else []))
        (fun ρ => if τ_in.containsRegion ρ then [.pendingProjBorrows ℓ_out τ_in [ρ]] else [])
        (.borrowMut ℓ_pl v_in_llbc) hv shrArgs [m] [] [⟨σ, τ_in, hv⟩] [b] := by
  cases hext with
  | symbolic hnb => simp [Ty.hasBorrows] at hnb
  | symProj _ _ _ hh _ => simp [Ty.isSymProjHeadDag] at hh
  | «mut» hnb _ => rw [hnb] at hbor; cases hbor
  | @refMutNested _ _ ℓ_ext σ_ext _ _ _ _ _ _ =>
    cases htm with
    | plain hnb _ => simp [Ty.hasBorrows] at hnb
    | «mut» hnb _ => rw [hnb] at hbor; cases hbor
    | @mutProj _ _ ℓ_pl v_in _ _ _ hsym_own =>
      have hsm_in : ShrTokMatch shrArgs (llbcShrLeavesDag τ_in v_in hv) := by
        rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm ⊢
        dsimp only [llbcShrLeaves] at hsm
        cases hhr : τ_in.hasRef
        · simp only [hhr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at hsm
          rw [hsm, llbcShrLeaves_eq_nil_of_hasRef_false_dag hhr]; simp
        · simp only [hhr, ↓reduceIte] at hsm; exact hsm
      refine ⟨ℓ_ext, σ_ext, ℓ_pl, v_in, hsym_own, hsm_in, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
      exact
        { shrArgs_perm := by simp
          shr_match := by nofun
          sym_ty := fun s hs => by
            simp only [List.mem_singleton] at hs; subst hs; exact hsym_own.valHasType
          symB_sub_syms := fun b hb => by
            simp only [List.mem_singleton] at hb; subst hb; simp
          mut_nested_props := fun m hm => by
            simp only [List.mem_singleton] at hm; subst hm
            exact .inr ⟨hbor, hshape, hnoRefInRef, hnoSelf⟩
          mut_out := fun r => by
            by_cases hr : r == ρ'
            · have hr' : (ρ' == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
              simp [hr, hr', activeLoanMutTys]
            · have hr' : (ρ' == r) = Bool.false := beq_false_of_ne fun heq => hr (beq_iff_eq.mpr heq.symm)
              simp [hr, hr']
          mut_ext := fun r => by
            by_cases hr : r == ρ'
            · have hr' : (ρ' == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
              simp [hr, hr', activeBorrowMutTys, Val.ty]
            · have hr' : (ρ' == r) = Bool.false := beq_false_of_ne fun heq => hr (beq_iff_eq.mpr heq.symm)
              simp [hr, hr']
          mut_llbc := fun r => by
            by_cases hr : ρ' == r <;> simp [llbcLoansAt, hr]
          out_mem := fun r w => by
            by_cases hr : r == ρ'
            · have h_eq := beq_iff_eq.mp hr; subst h_eq; simp
            · have h_ne : ρ' ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm); simp [hr, h_ne]
          ext_mem := fun r w => by
            by_cases hr : r == ρ'
            · have h_eq := beq_iff_eq.mp hr; subst h_eq; simp
            · have h_ne : ρ' ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm); simp [hr, h_ne]
          out_projs_eq := fun r => by cases hcr : τ_in.containsRegion r <;> simp [hcr]
          ext_projs_eq := fun r => by cases hcr : τ_in.containsRegion r <;> simp [hcr]
          pipe_ext_eq := fun r => by
            cases hcr : τ_in.containsRegion r <;> simp [isNestedMutSlot, hbor, hshape, hcr]
          pipe_out_eq := fun r => by
            cases hcr : τ_in.containsRegion r <;> simp [isNestedMutSlot, hbor, hshape, hcr]
          val_syms := fun σ' τ' h => by
            simp only [valAllSymTys, List.mem_singleton] at h; cases h; exact ⟨_, .head _, rfl, rfl⟩
          sym_occurs := fun s hs => by
            simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
          muts_out_nodup := by simp
          shrs_out_nodup := .nil
          shrs_ext_nodup := .nil
          muts_ext_nodup := by simp
          out_mut_shr_disj := by nofun
          ext_mut_shr_disj := by nofun
          syms_nodup := by simp
          symBs_nodup := by simp
          symBs_ext_nodup := by simp
          shr_mem := by nofun
          bind_syms := fun As ρ _ => by
            refine ⟨fun s hs => ?_, fun y hy => ?_⟩
            · simp only [List.mem_singleton] at hs; subst hs; simp [bindValSymsData, DataEnv.lookup?_set]
            · have hne : y ≠ .sym σ := hy _ (.head _)
              simp [bindValSymsData, DataEnv.lookup?_set, hne]
          valAllSymBs_perm := fun _ _ => by simp [valAllSymBs]
          projBorrows_len := fun r => by
            dsimp only [llbcMutProjSlotsAt, llbcDagParamMutSlotsAt]
            by_cases hcr : τ_in.containsRegion r = Bool.true
            · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by
                subst h; rw [hnoSelf] at hcr; cases hcr
              simp only [hcr, ↓reduceIte, List.filterMap_cons, AbsProj.projBorrowsSlotData?,
                List.filterMap_nil, hne, hbor, hshape, Bool.and_self, List.nil_append]
              exact length_projBorrowsSlotData_eq_dag σ_ext r τ_in v_in
            · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
              simp [hcf, hbor, hshape] }

private theorem exists_of_projOutputDag_pair_combine {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω_o : State}
    {τ₀ τ₁ : Ty} {v₀ v₁ : Val}
    {A₀_e A₁_e A₀_o A₁_o : RegionVar → List Val × List AbsProj}
    {P₀_e P₁_e P₀_o P₁_o : RegionVar → List AbsProj}
    {v₀_l v₁_l : LLBC.Val} {hv₀ hv₁ : DataVal}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List InitMutLeaf} {sh₀ sh₁ : List InitShrLeaf}
    {sy₀ sy₁ : List InitSymLeaf} {sb₀ sb₁ : List InitSymBLeafDag}
    (_ho₀ : ProjOutputDag Ω_o τ₀ v₀ A₀_o P₀_o) (_ho₁ : ProjOutputDag Ω_o τ₁ v₁ A₁_o P₁_o)
    (hdisj_e_l : DisjAbsDagLoan A₀_e P₀_e A₁_e P₁_e)
    (hdisj_e_s : DisjAbsDagSym A₀_e P₀_e A₁_e P₁_e)
    (hdisj_o : DisjProjOutputDag v₀ A₀_o P₀_o v₁ A₁_o P₁_o)
    (hb₀ : InitParamBundleDag τ₀ A₀_e P₀_e v₀ A₀_o P₀_o v₀_l hv₀ xs₀ m₀ sh₀ sy₀ sb₀)
    (hb₁ : InitParamBundleDag τ₁ A₁_e P₁_e v₁ A₁_o P₁_o v₁_l hv₁ xs₁ m₁ sh₁ sy₁ sb₁)
    (hpm₀ : ∀ r (S_sym' : SymCtx), (∀ b ∈ sb₀, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      (llbcMutProjSlotsAt r τ₀ v₀_l = [] ∨ llbcDagParamMutSlotsAt r τ₀ v₀_l = []) →
      ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcDagParamMutSlotsAt r τ₀ v₀_l).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A₀_e r).2 hvs ⊢
          concreteProjMut γt r (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcDagParamMutSlotsAt r τ₀ v₀_l) hvs)
    (hpm₁ : ∀ r (S_sym' : SymCtx), (∀ b ∈ sb₁, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      (llbcMutProjSlotsAt r τ₁ v₁_l = [] ∨ llbcDagParamMutSlotsAt r τ₁ v₁_l = []) →
      ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ₁ v₁_l ++ llbcDagParamMutSlotsAt r τ₁ v₁_l).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A₁_e r).2 hvs ⊢
          concreteProjMut γt r (llbcMutProjSlotsAt r τ₁ v₁_l ++ llbcDagParamMutSlotsAt r τ₁ v₁_l) hvs)
    (hps₀ : ∀ r (S_sym' : SymCtx), (∀ b ∈ sb₀, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A₀_e r).2 ⊢
        rawShrTokBag γt (shrTokAt r (sb₀.flatMap InitSymBLeafDag.shrArgs)) ∗
          concreteProjShr γt r (adtShrSlotsAt r τ₀ v₀_l ++ llbcDagAdtShrSlotsAt r τ₀ v₀_l))
    (hps₁ : ∀ r (S_sym' : SymCtx), (∀ b ∈ sb₁, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A₁_e r).2 ⊢
        rawShrTokBag γt (shrTokAt r (sb₁.flatMap InitSymBLeafDag.shrArgs)) ∗
          concreteProjShr γt r (adtShrSlotsAt r τ₁ v₁_l ++ llbcDagAdtShrSlotsAt r τ₁ v₁_l))
    (halloc₀ : ∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
      (∀ m ∈ m₀, L m.ℓ_out = m.ℓ_pl) → (∀ e ∈ sh₀, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
      (∀ s ∈ sy₀, ρ.lookup? (.sym s.σ) = some s.hv) → (∀ b ∈ sb₀, S_sym' b.σ = some b.real) →
      rawShrTokBag (GF := GF) γt (xs₀.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        OwnValLoanFrac γt L S ρ (shrParamFracFold sh₀) FracMap.empty v₀ v₀_l hv₀ S_sym' ∗
        ([∗list] e ∈ sh₀, optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
        symRawShrBagOf γt S_sym' (valAllSymBs v₀))
    (halloc₁ : ∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
      (∀ m ∈ m₁, L m.ℓ_out = m.ℓ_pl) → (∀ e ∈ sh₁, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
      (∀ s ∈ sy₁, ρ.lookup? (.sym s.σ) = some s.hv) → (∀ b ∈ sb₁, S_sym' b.σ = some b.real) →
      rawShrTokBag (GF := GF) γt (xs₁.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        OwnValLoanFrac γt L S ρ (shrParamFracFold sh₁) FracMap.empty v₁ v₁_l hv₁ S_sym' ∗
        ([∗list] e ∈ sh₁, optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
        symRawShrBagOf γt S_sym' (valAllSymBs v₁)) :
    ∃ (muts : List InitMutLeaf) (shrs : List InitShrLeaf)
      (syms : List InitSymLeaf) (symBs : List InitSymBLeafDag),
      InitParamBundleDag (.pair τ₀ τ₁)
        (fun ρ => ((A₀_e ρ).1 ++ (A₁_e ρ).1, (A₀_e ρ).2 ++ (A₁_e ρ).2)) (fun ρ => P₀_e ρ ++ P₁_e ρ)
        (.pair v₀ v₁)
        (fun ρ => ((A₀_o ρ).1 ++ (A₁_o ρ).1, (A₀_o ρ).2 ++ (A₁_o ρ).2)) (fun ρ => P₀_o ρ ++ P₁_o ρ)
        (.pair v₀_l v₁_l) (.pair hv₀ hv₁) (xs₀ ++ xs₁) muts shrs syms symBs ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        (llbcMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l) = [] ∨
          llbcDagParamMutSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l) = []) →
        ∀ hvs, hvs.length = (llbcMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l) ++
            llbcDagParamMutSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l)).length →
          absProjMutOutputs (GF := GF) γt S_sym' ((A₀_e r).2 ++ (A₁_e r).2) hvs ⊢
            concreteProjMut γt r (llbcMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l) ++
              llbcDagParamMutSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l)) hvs) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        absProjShrOutputs (GF := GF) γt S_sym' ((A₀_e r).2 ++ (A₁_e r).2) ⊢
          rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeafDag.shrArgs)) ∗
            concreteProjShr γt r (adtShrSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l) ++
              llbcDagAdtShrSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l))) ∧
      (∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
        (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ shrs, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv) →
        (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        rawShrTokBag (GF := GF) γt ((xs₀ ++ xs₁).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
          OwnValLoanFrac γt L S ρ (shrParamFracFold shrs) FracMap.empty (.pair v₀ v₁) (.pair v₀_l v₁_l)
            (.pair hv₀ hv₁) S_sym' ∗
          ([∗list] e ∈ shrs, optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
          symRawShrBagOf γt S_sym' (valAllSymBs (.pair v₀ v₁))) := by
  refine ⟨m₀ ++ m₁, sh₀ ++ sh₁, sy₀ ++ sy₁, sb₀ ++ sb₁,
    initParamBundleDag_of_pair _ho₀ _ho₁ hdisj_e_l hdisj_e_s hdisj_o hb₀ hb₁, ?_, ?_, ?_⟩
  · intro r S_sym' hSb hdisj hvs hlen
    rcases hdisj with hmut_nil | hnest_nil
    · dsimp only [llbcMutProjSlotsAt, llbcDagParamMutSlotsAt] at hmut_nil hlen ⊢
      obtain ⟨hm0, hm1⟩ := List.append_eq_nil_iff.mp hmut_nil
      have hlen0 := hb₀.projBorrows_len r; have hlen1 := hb₁.projBorrows_len r
      rw [hm0, List.nil_append] at hlen0; rw [hm1, List.nil_append] at hlen1
      rw [hm0, hm1, List.nil_append, List.nil_append] at hlen ⊢
      exact absProjMutOutputs_append_ent_concreteProjMut hlen0
        (by simpa [hm0] using hpm₀ r S_sym' (fun b hb ho => hSb b (List.mem_append_left _ hb) ho) (.inl hm0))
        (by simpa [hm1] using hpm₁ r S_sym' (fun b hb ho => hSb b (List.mem_append_right _ hb) ho) (.inl hm1))
        hvs hlen
    · dsimp only [llbcMutProjSlotsAt, llbcDagParamMutSlotsAt] at hnest_nil hlen ⊢
      obtain ⟨hn0, hn1⟩ := List.append_eq_nil_iff.mp hnest_nil
      have hlen0 := hb₀.projBorrows_len r; have hlen1 := hb₁.projBorrows_len r
      rw [hn0, List.append_nil] at hlen0; rw [hn1, List.append_nil] at hlen1
      rw [hn0, hn1, List.append_nil, List.append_nil] at hlen ⊢
      exact absProjMutOutputs_append_ent_concreteProjMut hlen0
        (by simpa [hn0] using hpm₀ r S_sym' (fun b hb ho => hSb b (List.mem_append_left _ hb) ho) (.inr hn0))
        (by simpa [hn1] using hpm₁ r S_sym' (fun b hb ho => hSb b (List.mem_append_right _ hb) ho) (.inr hn1))
        hvs hlen
  · intro r S_sym' hSb
    dsimp only [adtShrSlotsAt, llbcDagAdtShrSlotsAt]
    rw [List.flatMap_append, show shrTokAt r (sb₀.flatMap InitSymBLeafDag.shrArgs ++ sb₁.flatMap InitSymBLeafDag.shrArgs) =
      shrTokAt r (sb₀.flatMap InitSymBLeafDag.shrArgs) ++ shrTokAt r (sb₁.flatMap InitSymBLeafDag.shrArgs) from by simp [shrTokAt]]
    iintro H
    icases (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H with ⟨H₀, H₁⟩
    icases (hps₀ r S_sym' fun b hb ho => hSb b (List.mem_append_left _ hb) ho) $$ H₀ with ⟨Hs₀, Hc₀⟩
    icases (hps₁ r S_sym' fun b hb ho => hSb b (List.mem_append_right _ hb) ho) $$ H₁ with ⟨Hs₁, Hc₁⟩
    icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
      (adtShrSlotsAt r τ₀ v₀_l) (llbcDagAdtShrSlotsAt r τ₀ v₀_l)).mp $$ Hc₀ with ⟨Ha₀, Hn₀⟩
    icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
      (adtShrSlotsAt r τ₁ v₁_l) (llbcDagAdtShrSlotsAt r τ₁ v₁_l)).mp $$ Hc₁ with ⟨Ha₁, Hn₁⟩
    isplitl [Hs₀ Hs₁]
    · iapply (rawShrTokBag_append _ _).mpr; iframe Hs₀ Hs₁
    · iapply (concreteProjShr_append _ _).mpr
      isplitl [Ha₀ Ha₁]
      · iapply (concreteProjShr_append _ _).mpr; iframe Ha₀ Ha₁
      · iapply (concreteProjShr_append _ _).mpr; iframe Hn₀ Hn₁
  · intro L S S_sym' ρ hL hLS hρ hSb
    rw [List.map_append]; iintro Hraw
    icases (rawShrTokBag_append (γt := γt) _ _).mp $$ Hraw with ⟨Hr₀, Hr₁⟩
    icases halloc₀ L S S_sym' ρ (fun m hm => hL m (List.mem_append_left _ hm))
      (fun e he => hLS e (List.mem_append_left _ he)) (fun s hs => hρ s (List.mem_append_left _ hs))
      (fun b hb => hSb b (List.mem_append_left _ hb)) $$ Hr₀ with ⟨Hv₀, Htok₀, Hsb₀⟩
    icases halloc₁ L S S_sym' ρ (fun m hm => hL m (List.mem_append_right _ hm))
      (fun e he => hLS e (List.mem_append_right _ he)) (fun s hs => hρ s (List.mem_append_right _ hs))
      (fun b hb => hSb b (List.mem_append_right _ hb)) $$ Hr₁ with ⟨Hv₁, Htok₁, Hsb₁⟩
    isplitl [Hv₀ Hv₁]
    · dsimp only [OwnValLoanFrac]
      iexists v₀_l, v₁_l, hv₀, hv₁, shrParamFracFold sh₀, shrParamFracFold sh₁, FracMap.empty, FracMap.empty
      isplitl []; · ipureintro; exact ⟨rfl, rfl, shrParamFracFold_append sh₀ sh₁, (FracMap.empty_add _).symm⟩
      · iframe Hv₀ Hv₁
    · isplitl [Htok₀ Htok₁]
      · iapply BI.BigSepL.bigSepL_append.mpr; iframe Htok₀ Htok₁
      · dsimp only [valAllSymBs]; iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb₀ Hsb₁

private theorem InitParamBundleDag.exists_of_projOutputDag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω_e Ω_o : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    {v_param : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hext : InitExternDag Ω_e τ A_ext P_ext) (hout : ProjOutputDag Ω_o τ v_param A_out P_out)
    (htm : TyMatchesLLBCDag τ v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeavesDag τ v_llbc hv)) :
    ∃ (muts : List InitMutLeaf) (shrs : List InitShrLeaf)
      (syms : List InitSymLeaf) (symBs : List InitSymBLeafDag),
      InitParamBundleDag τ A_ext P_ext v_param A_out P_out v_llbc hv shrArgs muts shrs syms symBs ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        (llbcMutProjSlotsAt r τ v_llbc = [] ∨ llbcDagParamMutSlotsAt r τ v_llbc = []) →
        ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagParamMutSlotsAt r τ v_llbc).length →
          absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
            concreteProjMut γt r (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagParamMutSlotsAt r τ v_llbc) hvs) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
          rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeafDag.shrArgs)) ∗
            concreteProjShr γt r (adtShrSlotsAt r τ v_llbc ++ llbcDagAdtShrSlotsAt r τ v_llbc)) ∧
      (∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
        (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ shrs, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv) →
        (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        rawShrTokBag (GF := GF) γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
          OwnValLoanFrac γt L S ρ (shrParamFracFold shrs) FracMap.empty v_param v_llbc hv S_sym' ∗
          ([∗list] e ∈ shrs, optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
          symRawShrBagOf γt S_sym' (valAllSymBs v_param)) := by
  suffices hmain : ∀ (n : Nat) {Ω_e Ω_o : State} {τ : Ty}
      {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
      {v_param : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
      {v_llbc : LLBC.Val} {hv : DataVal} {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)},
      sizeOf τ ≤ n → InitExternDag Ω_e τ A_ext P_ext → ProjOutputDag Ω_o τ v_param A_out P_out →
      TyMatchesLLBCDag τ v_llbc hv → ShrTokMatch shrArgs (llbcShrLeavesDag τ v_llbc hv) →
      ∃ (muts : List InitMutLeaf) (shrs : List InitShrLeaf)
        (syms : List InitSymLeaf) (symBs : List InitSymBLeafDag),
        InitParamBundleDag τ A_ext P_ext v_param A_out P_out v_llbc hv shrArgs muts shrs syms symBs ∧
        (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
          (llbcMutProjSlotsAt r τ v_llbc = [] ∨ llbcDagParamMutSlotsAt r τ v_llbc = []) →
          ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagParamMutSlotsAt r τ v_llbc).length →
            absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
              concreteProjMut γt r (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagParamMutSlotsAt r τ v_llbc) hvs) ∧
        (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
          absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
            rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeafDag.shrArgs)) ∗
              concreteProjShr γt r (adtShrSlotsAt r τ v_llbc ++ llbcDagAdtShrSlotsAt r τ v_llbc)) ∧
        (∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
          (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
          (∀ e ∈ shrs, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
          (∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv) →
          (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
          rawShrTokBag (GF := GF) γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
            OwnValLoanFrac γt L S ρ (shrParamFracFold shrs) FracMap.empty v_param v_llbc hv S_sym' ∗
            ([∗list] e ∈ shrs, optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
            symRawShrBagOf γt S_sym' (valAllSymBs v_param)) from
    hmain (sizeOf τ) (Nat.le_refl _) hext hout htm hsm
  intro n; induction n using Nat.strongRecOn with | _ n ih =>
  intro Ω_e Ω_o τ A_ext P_ext v_param A_out P_out v_llbc hv shrArgs hsz hext hout htm hsm
  have ref_hext : ∀ {ρ₀ : RegionVar} {τ₀ : Ty} {Ae : RegionVar → List Val × List AbsProj}
      {Pe : RegionVar → List AbsProj},
      InitExternDag Ω_e (.ref ρ₀ τ₀) Ae Pe → InitExtern Ω_e (.ref ρ₀ τ₀) Ae ∧ (∀ r, Pe r = []) := by
    intro ρ₀ τ₀ Ae Pe he; cases he with
    | symbolic hnb => simp [Ty.hasBorrows] at hnb
    | symProj _ _ _ hh _ => simp [Ty.isSymProjHeadDag] at hh
    | shared hnb hfl => exact ⟨.shared hnb hfl, fun _ => rfl⟩
    | sharedOpaque hbor hflat hfl hnr hnt => exact ⟨.sharedOpaque hbor hflat hfl hnr hnt, fun _ => rfl⟩
    | sharedUnfold hbor hunf hfl hin hdl =>
      obtain ⟨he_in, hp_in⟩ := initExternDag_to_initExtern_of_canUnfoldShared hin hunf
      exact ⟨.sharedUnfold hbor hunf hfl he_in hdl.1, hp_in⟩
  cases hout with
  | symbolic hnb hfresh =>
    obtain ⟨hAe, hPe⟩ := initExternDag_eq_nil_of_hasBorrows_false hext hnb
    rw [show A_ext = fun _ => ([], []) from funext hAe, show P_ext = fun _ => [] from funext hPe]
    exact initParamBundleDag_of_flat (hasBorrows_false_imp_flatMut hnb) (.symbolic (Ω := Ω_e) hnb)
      (.symbolic hnb hfresh) htm hsm
  | @pair τ₀ τ₁ v₀ v₁ A₀_o A₁_o P₀_o P₁_o ho₀ ho₁ hdisj_o =>
    obtain ⟨v₀_l, v₁_l, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
    have hsm₀' : ShrTokMatch xs₀ (llbcShrLeavesDag τ₀ v₀_l hv₀) := by rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
    have hsm₁' : ShrTokMatch xs₁ (llbcShrLeavesDag τ₁ v₁_l hv₁) := by rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
    have hsz₀ : sizeOf τ₀ < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
    have hsz₁ : sizeOf τ₁ < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
    cases hext with
    | @pair _ _ A₀_e A₁_e P₀_e P₁_e he₀ he₁ hdisj_e_l hdisj_e_s =>
      obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hpm₀, hps₀, halloc₀⟩ :=
        ih (sizeOf τ₀) hsz₀ (Nat.le_refl _) he₀ ho₀ hm₀ hsm₀'
      obtain ⟨m₁, sh₁, sy₁, sb₁, hb₁, hpm₁, hps₁, halloc₁⟩ :=
        ih (sizeOf τ₁) hsz₁ (Nat.le_refl _) he₁ ho₁ hm₁ hsm₁'
      exact exists_of_projOutputDag_pair_combine
        ho₀ ho₁ hdisj_e_l hdisj_e_s hdisj_o hb₀ hb₁ hpm₀ hpm₁ hps₀ hps₁ halloc₀ halloc₁
    | symbolic hnb =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      have hdl : DisjAbsDagLoan (fun _ => ([], [])) (fun _ => []) (fun _ => ([], [])) (fun _ => []) :=
        fun _ h => by rcases h with ⟨_, ⟨_, h1, _⟩ | ⟨_, h1, _⟩⟩ | ⟨_, _, h1, _⟩ <;> cases h1
      have hds : DisjAbsDagSym (fun _ => ([], [])) (fun _ => []) (fun _ => ([], [])) (fun _ => []) :=
        fun _ h => by rcases h with ⟨_, ⟨_, h1, _⟩ | ⟨_, h1, _⟩⟩ | ⟨_, _, h1, _⟩ <;> cases h1
      obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hpm₀, hps₀, halloc₀⟩ :=
        ih (sizeOf τ₀) hsz₀ (Nat.le_refl _) (.symbolic (Ω := Ω_e) hnb.1) ho₀ hm₀ hsm₀'
      obtain ⟨m₁, sh₁, sy₁, sb₁, hb₁, hpm₁, hps₁, halloc₁⟩ :=
        ih (sizeOf τ₁) hsz₁ (Nat.le_refl _) (.symbolic (Ω := Ω_e) hnb.2) ho₁ hm₁ hsm₁'
      exact exists_of_projOutputDag_pair_combine
        ho₀ ho₁ hdl hds hdisj_o hb₀ hb₁ hpm₀ hpm₁ hps₀ hps₁ halloc₀ halloc₁
    | symProj _ _ _ hh _ => simp [Ty.isSymProjHeadDag] at hh
  | @shared ρ₀ τ₀ σ ℓ hfl hf_s hf_l hnr hnt =>
    obtain ⟨he, hPe⟩ := ref_hext hext
    rw [show P_ext = fun _ => [] from funext hPe]
    exact initParamBundleDag_of_flat hfl he (.shared hfl hf_s hf_l hnr hnt) htm hsm
  | @sharedUnfold ρ₀ τ₀ ℓ v_in A_in P_in hbor hunf hf_l ho_in hdl =>
    obtain ⟨he, hPe⟩ := ref_hext hext
    obtain ⟨ho', hp_o⟩ := projOutputDag_to_projOutput_of_canUnfoldShared ho_in hunf
    rw [show P_ext = fun _ => [] from funext hPe, show P_out = fun _ => [] from funext hp_o]
    exact initParamBundleDag_of_flat (Ty.canUnfoldShared_flatMut hunf) he
      (.sharedUnfold hbor hunf hf_l ho' ⟨hdl.1, hdl.2.1⟩) htm hsm
  | @«mut» ρ₀ τ₀ σ ℓ hnb hf_s hf_l =>
    cases hext with
    | symbolic hnb' => simp [Ty.hasBorrows] at hnb'
    | symProj _ _ _ hh _ => simp [Ty.isSymProjHeadDag] at hh
    | refMutNested hbor' _ _ _ _ _ => rw [hnb] at hbor'; cases hbor'
    | @«mut» _ _ ℓ_e hnb' hfl' =>
      exact initParamBundleDag_of_flat (by simpa [Ty.flatMut] using hnb)
        (.mut hnb' hfl') (.mut hnb hf_s hf_l) htm hsm
  | @refMutNested ρ' τ_in ℓ_out σ hbor hshape hnoSelf _ _ hnoRefInRef =>
    obtain ⟨ℓ_ext, σ_ext, ℓ_pl, v_in, hsym_own, hsm_in, heq, _, _, hb⟩ :=
      InitParamBundleDag.of_refMutNested hext hbor hshape hnoSelf hnoRefInRef htm hsm
    subst heq
    have htm_in := TyMatchesLLBCDag.of_symTyMatchesOwn hsym_own hshape
    refine ⟨[⟨ρ', ℓ_out, ℓ_ext, ℓ_pl, τ_in⟩], [], [⟨σ, τ_in, hv⟩], [_], hb,
      fun r S_sym' hSb _ hvs hlen => ?_,
      fun r S_sym' hSb => ?_,
      fun L S S_sym' ρ hL _ hρ hSb => ?_⟩
    · have hSb0 := hSb _ (.head _) rfl
      rw [hb.ext_projs_eq r]
      dsimp only [llbcMutProjSlotsAt, llbcDagParamMutSlotsAt] at hlen ⊢
      by_cases hcr : τ_in.containsRegion r = Bool.true
      · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by
          subst h; rw [hnoSelf] at hcr; cases hcr
        simp only [List.filter_cons, hcr, ↓reduceIte, List.map_cons,
          List.filter_nil, List.map_nil, hne, hbor, hshape, Bool.and_self, List.nil_append] at hlen ⊢
        cases hgb : giveBackDataTy? [r] τ_in with
        | none =>
          simp only [giveBackDataTyDag?, hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            List.length_nil] at hlen ⊢
          cases hvs with
          | nil => dsimp only [absProjMutOutputs, concreteProjMut]; rw [hgb]; iintro _; ipureintro; trivial
          | cons _ _ => simp at hlen
        | some _ =>
          simp only [giveBackDataTyDag?, hgb, Option.isSome_some, ↓reduceIte, List.length_cons,
            List.length_nil] at hlen ⊢
          cases hvs with
          | nil => simp at hlen
          | cons dv rest =>
            cases rest with
            | cons _ _ => simp at hlen
            | nil =>
              dsimp only [absProjMutOutputs, projMutAtom, concreteProjMut]
              rw [hSb0, hgb]; dsimp only [SymReal.lv]
              iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
              · ipureintro; trivial
      · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        simp only [List.filter_cons, hcf, Bool.false_eq_true, ↓reduceIte,
          List.filter_nil, List.map_nil, Bool.and_false, List.nil_append] at hlen ⊢
        cases hvs with
        | nil => dsimp only [absProjMutOutputs, concreteProjMut]; iintro _; ipureintro; trivial
        | cons _ _ => simp at hlen
    · have hSb0 := hSb _ (.head _) rfl
      rw [hb.ext_projs_eq r]
      simp only [List.filter_cons, Bool.true_and, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        adtShrSlotsAt, llbcDagAdtShrSlotsAt, List.nil_append]
      rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm_in
      by_cases hcr : τ_in.containsRegion r = Bool.true
      · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by
          subst h; rw [hnoSelf] at hcr; cases hcr
        simp only [hcr, ↓reduceIte, List.map_cons, absProjShrOutputs, projShrAtom, hne, hbor, hshape, Bool.and_self]
        rw [hSb0]; dsimp only [SymReal.shrOrig, SymReal.lv]
        iintro ⟨Hres, _⟩
        have hsm_dag : ShrTokMatch shrArgs (llbcShrLeavesDag τ_in v_in hv) := by
          rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
        iapply (projResShr_iff_rawShrTokBag_concreteProjShr_of_nestedMutShapeOk (γt := γt) (r := r)
          htm_in hshape hsm_dag).mp
        iexact Hres
      · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil,
          absProjShrOutputs, Bool.and_false]
        rw [shrTokAt_eq_nil_of_containsRegion_false_dag hsm_in hcf]
        dsimp only [rawShrTokBag, concreteProjShr]
        iintro _; isplitl [] <;> (ipureintro; trivial)
    · have hSb0 := hSb _ (.head _)
      let shrOrig := shrArgs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
      have hsz_in : v_in.sizeof = τ_in.sizeof := hsym_own.sizeof_eq
      iintro Hraw
      isplitl []
      · dsimp only [OwnValLoanFrac, shrParamFracFold, List.foldr_nil]
        iexists v_in
        isplitl []; · ipureintro; exact congrArg (LLBC.Val.borrowMut · v_in) (hL _ (.head _)).symm
        · iexists shrOrig; ipureintro
          exact ⟨hρ _ (.head _), hSb0, hsym_own,
            hsm_in.to_symShrTokMatch_of_nestedMutShapeOk hshape, hsz_in, rfl, rfl⟩
      · isplitl []
        · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
        · dsimp only [valAllSymBs, symRawShrBagOf]
          rw [hSb0]; dsimp only [SymReal.shrOrig]
          isplitl [Hraw]
          · iapply (symRawShrTokBag_iff_rawShrTokBag shrOrig).mpr
            have hmap : (shrOrig.map fun y => (y.1, y.2.1.toShrFrac, y.2.2)) =
                shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2) := by
              dsimp only [shrOrig]; rw [List.map_map]; rfl
            rw [hmap]; iexact Hraw
          · ipureintro; trivial
  | @symProj τ₀ σ hbor hfl hf hh hnr =>
    cases hext with
    | symbolic hnb => rw [hnb] at hbor; cases hbor
    | @symProj _ σ_e _ hfl_e hfe hh_e hnr_e =>
      exact initParamBundleDag_of_flat hfl (.symProj hbor hfl_e hfe hh_e hnr_e)
        (.symProj hbor hfl hf hh hnr) htm hsm
    | pair _ _ _ _ => simp [Ty.isSymProjHeadDag] at hh
    | shared _ _ => simp [Ty.isSymProjHeadDag] at hh
    | sharedOpaque _ _ _ _ _ => simp [Ty.isSymProjHeadDag] at hh
    | sharedUnfold _ _ _ _ _ => simp [Ty.isSymProjHeadDag] at hh
    | «mut» _ _ => simp [Ty.isSymProjHeadDag] at hh
    | refMutNested _ _ _ _ _ _ => simp [Ty.isSymProjHeadDag] at hh

/-- List-level parameter decomposition bundle for Stage 2b `InitSymDag`. -/
structure InitParamsBundleDag (params : List (Var × Ty))
    (A_ext : RegionVar → List Val × List AbsProj) (P_ext : RegionVar → List AbsProj)
    (paramVals : List Val)
    (A_out : RegionVar → List Val × List AbsProj) (P_out : RegionVar → List AbsProj)
    (arg_llbcs : List LLBC.Val) (arg_hvs : List DataVal)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List InitMutLeaf) (paramShrs : List (List InitShrLeaf))
    (syms : List InitSymLeaf) (symBs : List InitSymBLeafDag) : Prop where
  len_shrs : paramShrs.length = params.length
  shrArgs_perm : shrArgs.Perm
    ((paramShrs.flatten.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap InitSymBLeafDag.shrArgs)
  shr_match : ∀ e ∈ paramShrs.flatten,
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
        else ShrPlainValTy e.τ e.u_pl e.hv)
  sym_ty : ∀ s ∈ syms, DataValHasTy s.hv (eraseTyData s.τ)
  symB_sub_syms : ∀ b ∈ symBs, (b.σ, b.τ, b.hv) ∈ syms.map fun s => (s.σ, s.τ, s.hv)
  mut_nested_props : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false ∨
    (m.τ.hasBorrows = Bool.true ∧ m.τ.nestedMutShapeOk = Bool.true ∧
      m.τ.noRefInRef = Bool.true ∧ m.τ.containsRegion m.ρ = Bool.false)
  mut_out : ∀ r, (A_out r).1.flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)
  mut_ext : ∀ r, (A_ext r).1.flatMap activeBorrowMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ)
  mut_llbc : ∀ r, (params.zip arg_llbcs).flatMap (fun q => llbcLoansAt r q.1.2 q.2) =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  out_mem : ∀ r w, w ∈ (A_out r).1 ↔
    (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .loanShr e.ℓ_out e.v_in) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_out m.τ)
  ext_mem : ∀ r w, w ∈ (A_ext r).1 ↔
    (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .borrowMut m.ℓ_ext (.ignored m.τ))
  out_projs_eq : ∀ r, (A_out r).2 =
    (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map fun b => .projLoans b.σ b.τ [r]
  ext_projs_eq : ∀ r, (A_ext r).2 =
    (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map fun b => .projBorrows b.σ_ext b.τ [r]
  pipe_ext_eq : ∀ r, P_ext r =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m =>
      .pendingProjLoans m.ℓ_ext m.τ [r]
  pipe_out_eq : ∀ r, P_out r =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m =>
      .pendingProjBorrows m.ℓ_out m.τ [r]
  val_syms : ∀ v ∈ paramVals, ∀ σ τ', (σ, τ') ∈ valAllSymTys v → ∃ s ∈ syms, s.σ = σ ∧ s.τ = τ'
  sym_occurs : ∀ s ∈ syms,
    (paramVals.any (fun v => v.containsSym s.σ)) = Bool.true ∨ AbsMapDag.containsSym A_out s.σ
  param_shr_mem : ∀ {k : Nat} (hk : k < params.length) (hk_v : k < paramVals.length) {ℓ : Loan},
    (paramVals[k]'hk_v).containsBorrowShrRes ℓ = Bool.true →
    ∃ e ∈ paramShrs[k]'(by omega), e.ℓ_out = ℓ
  muts_out_nodup : (muts.map InitMutLeaf.ℓ_out).Nodup
  shrs_out_nodup : (paramShrs.flatten.map InitShrLeaf.ℓ_out).Nodup
  shrs_ext_nodup : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup
  muts_ext_nodup : (muts.map InitMutLeaf.ℓ_ext).Nodup
  out_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ paramShrs.flatten, m.ℓ_out ≠ e.ℓ_out
  ext_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ paramShrs.flatten, m.ℓ_ext ≠ e.ℓ_ext
  syms_nodup : (syms.map InitSymLeaf.σ).Nodup
  symBs_nodup : (symBs.map InitSymBLeafDag.σ).Nodup
  symBs_ext_nodup : ((symBs.filter InitSymBLeafDag.isOwned).map InitSymBLeafDag.σ_ext).Nodup
  bind_syms : ∀ (As : List RegionAbs) (ρ : DataEnv),
    (∀ e ∈ paramShrs.flatten, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) →
    let ρ' := (paramVals.zip arg_hvs).foldl
      (fun acc (v_param, hv) => bindValSymsData (v_param.expandShrLoans As) hv acc) ρ
    (∀ s ∈ syms, ρ'.lookup? (.sym s.σ) = some s.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ .sym s.σ) → ρ'.lookup? y = ρ.lookup? y)
  valAllSymBs_perm : ∀ (As : List RegionAbs),
    (∀ e ∈ paramShrs.flatten, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) →
    (paramVals.flatMap fun v => valAllSymBs (v.expandShrLoans As)).Perm (symBs.map InitSymBLeafDag.σ)
  projBorrows_len : ∀ r, ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length =
    ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2).length

private theorem InitParamsBundleDag.of_cons {p : Var × Ty} {ps : List (Var × Ty)}
    {A₀_e A₁_e : RegionVar → List Val × List AbsProj} {P₀_e P₁_e : RegionVar → List AbsProj}
    {v₀ : Val} {vs : List Val}
    {A₀ A₁ : RegionVar → List Val × List AbsProj} {P₀ P₁ : RegionVar → List AbsProj}
    {l₀ : LLBC.Val} {ls : List LLBC.Val}
    {hv₀ : DataVal} {hvs : List DataVal}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List InitMutLeaf} {sh₀ : List InitShrLeaf} {psh₁ : List (List InitShrLeaf)}
    {sy₀ sy₁ : List InitSymLeaf} {sb₀ sb₁ : List InitSymBLeafDag}
    (_hlen_l : ls.length = ps.length) (_hlen_v : vs.length = ps.length) (_hlen_h : hvs.length = ps.length)
    (hdisj_e_l : DisjAbsDagLoan A₀_e P₀_e A₁_e P₁_e)
    (hdisj_e_s : DisjAbsDagSym A₀_e P₀_e A₁_e P₁_e)
    (hdisj : DisjProjOutputDagList v₀ A₀ P₀ vs A₁ P₁)
    (hb₀ : InitParamBundleDag p.2 A₀_e P₀_e v₀ A₀ P₀ l₀ hv₀ xs₀ m₀ sh₀ sy₀ sb₀)
    (hb₁ : InitParamsBundleDag ps A₁_e P₁_e vs A₁ P₁ ls hvs xs₁ m₁ psh₁ sy₁ sb₁) :
    InitParamsBundleDag (p :: ps)
      (fun ρ => ((A₀_e ρ).1 ++ (A₁_e ρ).1, (A₀_e ρ).2 ++ (A₁_e ρ).2)) (fun ρ => P₀_e ρ ++ P₁_e ρ)
      (v₀ :: vs)
      (fun ρ => ((A₀ ρ).1 ++ (A₁ ρ).1, (A₀ ρ).2 ++ (A₁ ρ).2)) (fun ρ => P₀ ρ ++ P₁ ρ)
      (l₀ :: ls) (hv₀ :: hvs) (xs₀ ++ xs₁)
      (m₀ ++ m₁) (sh₀ :: psh₁) (sy₀ ++ sy₁) (sb₀ ++ sb₁) := by
  have hm₀_out : ∀ m ∈ m₀, AbsMapDag.containsLoan A₀ m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb₀.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hm₁_out : ∀ m ∈ m₁, AbsMapDag.containsLoan A₁ m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb₁.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he₀_out : ∀ e ∈ sh₀, AbsMapDag.containsLoan A₀ e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in, (hb₀.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he₁_out : ∀ e ∈ psh₁.flatten, AbsMapDag.containsLoan A₁ e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in, (hb₁.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hm₀_ext : ∀ m ∈ m₀, AbsMapDag.containsLoan A₀_e m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ), (hb₀.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hm₁_ext : ∀ m ∈ m₁, AbsMapDag.containsLoan A₁_e m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ), (hb₁.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he₀_ext : ∀ e ∈ sh₀, AbsMapDag.containsLoan A₀_e e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ, (hb₀.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he₁_ext : ∀ e ∈ psh₁.flatten, AbsMapDag.containsLoan A₁_e e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ, (hb₁.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hsy_disj : ∀ s₀ ∈ sy₀, ∀ s₁ ∈ sy₁, s₀.σ ≠ s₁.σ := fun s₀ hs₀ s₁ hs₁ heq => by
    have h0 : v₀.containsSym s₀.σ = Bool.true ∨ AbsMapDag.containsSym A₀ s₀.σ := hb₀.sym_occurs s₀ hs₀
    have hd := hdisj.1 s₀.σ (h0.imp id .inl)
    rcases hb₁.sym_occurs s₁ hs₁ with hv1 | hA1
    · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hv1
      have hf := List.any_eq_false.mp hd.1 w hw; rw [heq, hcw] at hf; exact absurd rfl hf
    · exact hd.2.1 (heq ▸ hA1)
  have hsb_disj : ∀ b₀ ∈ sb₀, ∀ b₁ ∈ sb₁, b₀.σ ≠ b₁.σ := fun b₀ hb0' b₁ hb1' heq => by
    obtain ⟨s0, hs0, hp0⟩ := List.mem_map.mp (hb₀.symB_sub_syms b₀ hb0')
    obtain ⟨s1, hs1, hp1⟩ := List.mem_map.mp (hb₁.symB_sub_syms b₁ hb1')
    exact hsy_disj s0 hs0 s1 hs1 ((Prod.mk.inj hp0).1 ▸ (Prod.mk.inj hp1).1 ▸ heq)
  exact
    { len_shrs := by simp [hb₁.len_shrs]
      shrArgs_perm := by
        simp only [List.flatten_cons, List.map_append, List.flatMap_append]
        refine (hb₀.shrArgs_perm.append hb₁.shrArgs_perm).trans ?_
        simp only [List.append_assoc]
        refine List.Perm.append (List.Perm.refl _) ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append List.perm_append_comm (List.Perm.refl _)
      shr_match := fun e he => by
        simp only [List.flatten_cons, List.mem_append] at he
        rcases he with h0 | h1
        · have hm := hb₀.shr_match e h0
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          · obtain ⟨h1', h2, h3, h4, h5, h6⟩ := hm
            refine ⟨h1', h2, h3, h4, by rw [List.map_append, List.mem_append]; exact .inl h5, ?_⟩
            cases htb : e.τ.hasBorrows <;> simp only [htb, Bool.false_eq_true, ↓reduceIte] at h6 ⊢
            · exact h6
            · obtain ⟨hs, ht, b, hb_m, hrest⟩ := h6
              exact ⟨hs, ht, b, List.mem_append_left _ hb_m, hrest⟩
          · obtain ⟨h1', h2, h3, h4, h5⟩ := hm
            exact ⟨h1', h2, h3, h4, h5.mono (fun s hs => List.mem_append_left _ hs)
              (fun e' he' => by rw [List.flatten_cons, List.map_append]; exact List.mem_append_left _ he')⟩
        · have hm := hb₁.shr_match e h1
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          · obtain ⟨h1', h2, h3, h4, h5, h6⟩ := hm
            refine ⟨h1', h2, h3, h4, by rw [List.map_append, List.mem_append]; exact .inr h5, ?_⟩
            cases htb : e.τ.hasBorrows <;> simp only [htb, Bool.false_eq_true, ↓reduceIte] at h6 ⊢
            · exact h6
            · obtain ⟨hs, ht, b, hb_m, hrest⟩ := h6
              exact ⟨hs, ht, b, List.mem_append_right _ hb_m, hrest⟩
          · obtain ⟨h1', h2, h3, h4, h5⟩ := hm
            exact ⟨h1', h2, h3, h4, h5.mono (fun s hs => List.mem_append_right _ hs)
              (fun e' he' => by rw [List.flatten_cons, List.map_append]; exact List.mem_append_right _ he')⟩
      sym_ty := fun s hs => (List.mem_append.mp hs).elim (hb₀.sym_ty s) (hb₁.sym_ty s)
      symB_sub_syms := fun b hb_m => by
        rw [List.map_append]
        rcases List.mem_append.mp hb_m with h0 | h1
        · exact List.mem_append_left _ (hb₀.symB_sub_syms b h0)
        · exact List.mem_append_right _ (hb₁.symB_sub_syms b h1)
      mut_nested_props := fun m hm => (List.mem_append.mp hm).elim (hb₀.mut_nested_props m) (hb₁.mut_nested_props m)
      mut_out := fun r => by simp [List.flatMap_append, List.filter_append, hb₀.mut_out r, hb₁.mut_out r]
      mut_ext := fun r => by simp [List.flatMap_append, List.filter_append, hb₀.mut_ext r, hb₁.mut_ext r]
      mut_llbc := fun r => by
        simp [List.zip_cons_cons, List.flatMap_cons, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r]
      out_mem := fun r w => by
        simp only [List.mem_append, List.flatten_cons]
        constructor
        · rintro (h0 | h1)
          · rcases (hb₀.out_mem r w).mp h0 with ⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩
            · exact .inl ⟨e, .inl he, hr, hw⟩
            · exact .inr ⟨m, .inl hm, hr, hw⟩
          · rcases (hb₁.out_mem r w).mp h1 with ⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩
            · exact .inl ⟨e, .inr he, hr, hw⟩
            · exact .inr ⟨m, .inr hm, hr, hw⟩
        · rintro (⟨e, h0 | h1, hr, hw⟩ | ⟨m, h0 | h1, hr, hw⟩)
          · exact .inl ((hb₀.out_mem r w).mpr (.inl ⟨e, h0, hr, hw⟩))
          · exact .inr ((hb₁.out_mem r w).mpr (.inl ⟨e, h1, hr, hw⟩))
          · exact .inl ((hb₀.out_mem r w).mpr (.inr ⟨m, h0, hr, hw⟩))
          · exact .inr ((hb₁.out_mem r w).mpr (.inr ⟨m, h1, hr, hw⟩))
      ext_mem := fun r w => by
        simp only [List.mem_append, List.flatten_cons]
        constructor
        · rintro (h0 | h1)
          · rcases (hb₀.ext_mem r w).mp h0 with ⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩
            · exact .inl ⟨e, .inl he, hr, hw⟩
            · exact .inr ⟨m, .inl hm, hr, hw⟩
          · rcases (hb₁.ext_mem r w).mp h1 with ⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩
            · exact .inl ⟨e, .inr he, hr, hw⟩
            · exact .inr ⟨m, .inr hm, hr, hw⟩
        · rintro (⟨e, h0 | h1, hr, hw⟩ | ⟨m, h0 | h1, hr, hw⟩)
          · exact .inl ((hb₀.ext_mem r w).mpr (.inl ⟨e, h0, hr, hw⟩))
          · exact .inr ((hb₁.ext_mem r w).mpr (.inl ⟨e, h1, hr, hw⟩))
          · exact .inl ((hb₀.ext_mem r w).mpr (.inr ⟨m, h0, hr, hw⟩))
          · exact .inr ((hb₁.ext_mem r w).mpr (.inr ⟨m, h1, hr, hw⟩))
      out_projs_eq := fun r => by simp [List.filter_append, hb₀.out_projs_eq r, hb₁.out_projs_eq r]
      ext_projs_eq := fun r => by simp [List.filter_append, hb₀.ext_projs_eq r, hb₁.ext_projs_eq r]
      pipe_ext_eq := fun r => by simp [List.filter_append, hb₀.pipe_ext_eq r, hb₁.pipe_ext_eq r]
      pipe_out_eq := fun r => by simp [List.filter_append, hb₀.pipe_out_eq r, hb₁.pipe_out_eq r]
      val_syms := fun v hv σ τ' h => by
        rcases List.mem_cons.mp hv with rfl | hv_tl
        · obtain ⟨s, hs, hrest⟩ := hb₀.val_syms σ τ' h; exact ⟨s, List.mem_append_left _ hs, hrest⟩
        · obtain ⟨s, hs, hrest⟩ := hb₁.val_syms v hv_tl σ τ' h; exact ⟨s, List.mem_append_right _ hs, hrest⟩
      sym_occurs := fun s hs => by
        rcases List.mem_append.mp hs with hs0 | hs1
        · rcases hb₀.sym_occurs s hs0 with hv | ⟨r, hr⟩
          · exact .inl (by simp [hv])
          · exact .inr ⟨r, hr.imp (fun ⟨w, hw, hc⟩ => ⟨w, List.mem_append_left _ hw, hc⟩)
              (fun ⟨q, hq, hc⟩ => ⟨q, List.mem_append_left _ hq, hc⟩)⟩
        · rcases hb₁.sym_occurs s hs1 with hv | ⟨r, hr⟩
          · exact .inl (by simp [hv])
          · exact .inr ⟨r, hr.imp (fun ⟨w, hw, hc⟩ => ⟨w, List.mem_append_right _ hw, hc⟩)
              (fun ⟨q, hq, hc⟩ => ⟨q, List.mem_append_right _ hq, hc⟩)⟩
      param_shr_mem := fun {k} hk hk_v {ℓ} hcb => by
        cases k with
        | zero => exact hb₀.shr_mem ℓ hcb
        | succ k' =>
          exact hb₁.param_shr_mem (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hk_v) hcb
      muts_out_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.muts_out_nodup, hb₁.muts_out_nodup, fun ℓ h0 _ h1 heq => ?_⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h0; obtain ⟨m', hm', heq'⟩ := List.mem_map.mp h1
        exact (hdisj.2 _ (.inr (.inl (hm₀_out m hm)))).2.1 (heq ▸ heq' ▸ hm₁_out m' hm')
      shrs_out_nodup := by
        rw [List.flatten_cons, List.map_append, List.nodup_append]
        refine ⟨hb₀.shrs_out_nodup, hb₁.shrs_out_nodup, fun ℓ h0 _ h1 heq => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h0; obtain ⟨e', he', heq'⟩ := List.mem_map.mp h1
        exact (hdisj.2 _ (.inr (.inl (he₀_out e he)))).2.1 (heq ▸ heq' ▸ he₁_out e' he')
      shrs_ext_nodup := by
        rw [List.flatten_cons, List.map_append, List.nodup_append]
        refine ⟨hb₀.shrs_ext_nodup, hb₁.shrs_ext_nodup, fun ℓ h0 _ h1 heq => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h0; obtain ⟨e', he', heq'⟩ := List.mem_map.mp h1
        exact (hdisj_e_l _ (.inl (he₀_ext e he))).1 (heq ▸ heq' ▸ he₁_ext e' he')
      muts_ext_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.muts_ext_nodup, hb₁.muts_ext_nodup, fun ℓ h0 _ h1 heq => ?_⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h0; obtain ⟨m', hm', heq'⟩ := List.mem_map.mp h1
        exact (hdisj_e_l _ (.inl (hm₀_ext m hm))).1 (heq ▸ heq' ▸ hm₁_ext m' hm')
      out_mut_shr_disj := fun m hm e he heq => by
        simp only [List.flatten_cons, List.mem_append] at he
        rcases List.mem_append.mp hm with hm0 | hm1 <;> rcases he with he0 | he1
        · exact hb₀.out_mut_shr_disj m hm0 e he0 heq
        · exact (hdisj.2 _ (.inr (.inl (hm₀_out m hm0)))).2.1 (heq ▸ he₁_out e he1)
        · exact (hdisj.2 _ (.inr (.inl (he₀_out e he0)))).2.1 (heq ▸ hm₁_out m hm1)
        · exact hb₁.out_mut_shr_disj m hm1 e he1 heq
      ext_mut_shr_disj := fun m hm e he heq => by
        simp only [List.flatten_cons, List.mem_append] at he
        rcases List.mem_append.mp hm with hm0 | hm1 <;> rcases he with he0 | he1
        · exact hb₀.ext_mut_shr_disj m hm0 e he0 heq
        · exact (hdisj_e_l _ (.inl (hm₀_ext m hm0))).1 (heq ▸ he₁_ext e he1)
        · exact (hdisj_e_l _ (.inl (he₀_ext e he0))).1 (heq ▸ hm₁_ext m hm1)
        · exact hb₁.ext_mut_shr_disj m hm1 e he1 heq
      syms_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.syms_nodup, hb₁.syms_nodup, fun σ h0 _ h1 heq => ?_⟩
        obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp h0; obtain ⟨s1, hs1, heq'⟩ := List.mem_map.mp h1
        exact hsy_disj s0 hs0 s1 hs1 (heq.trans heq'.symm)
      symBs_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.symBs_nodup, hb₁.symBs_nodup, fun σ h0 _ h1 heq => ?_⟩
        obtain ⟨b0, hb0', rfl⟩ := List.mem_map.mp h0; obtain ⟨b1, hb1', heq'⟩ := List.mem_map.mp h1
        exact hsb_disj b0 hb0' b1 hb1' (heq.trans heq'.symm)
      symBs_ext_nodup := by
        rw [List.filter_append, List.map_append, List.nodup_append]
        refine ⟨hb₀.symBs_ext_nodup, hb₁.symBs_ext_nodup, fun σ h0 _ h1 heq => ?_⟩
        obtain ⟨b0, hf0, rfl⟩ := List.mem_map.mp h0; obtain ⟨b1, hf1, heq'⟩ := List.mem_map.mp h1
        obtain ⟨hb0', hown0⟩ := List.mem_filter.mp hf0; obtain ⟨hb1', hown1⟩ := List.mem_filter.mp hf1
        obtain ⟨r0, hcr0⟩ := Ty.exists_containsRegion_of_hasBorrows b0.hasBorrows
        obtain ⟨r1, hcr1⟩ := Ty.exists_containsRegion_of_hasBorrows b1.hasBorrows
        have hc0 : AbsMapDag.containsSym A₀_e b0.σ_ext :=
          ⟨r0, .inr ⟨.projBorrows b0.σ_ext b0.τ [r0],
            by rw [hb₀.ext_projs_eq r0]; exact List.mem_map.mpr ⟨b0, List.mem_filter.mpr ⟨hb0', by simp [hown0, hcr0]⟩, rfl⟩,
            by simp [AbsProj.containsSym]⟩⟩
        have hc1 : AbsMapDag.containsSym A₁_e b0.σ_ext :=
          ⟨r1, .inr ⟨.projBorrows b1.σ_ext b1.τ [r1],
            by rw [hb₁.ext_projs_eq r1]; exact List.mem_map.mpr ⟨b1, List.mem_filter.mpr ⟨hb1', by simp [hown1, hcr1]⟩, rfl⟩,
            by simp [AbsProj.containsSym, heq, heq']⟩⟩
        exact (hdisj_e_s b0.σ_ext (.inl hc0)).1 hc1
      bind_syms := fun As ρ hexp => by
        have hb_s₀ := hb₀.bind_syms As ρ (fun e he => hexp e (by rw [List.flatten_cons]; exact List.mem_append_left _ he))
        have hb_s₁ := hb₁.bind_syms As (bindValSymsData (v₀.expandShrLoans As) hv₀ ρ)
          (fun e he => hexp e (by rw [List.flatten_cons]; exact List.mem_append_right _ he))
        simp only [List.zip_cons_cons, List.foldl_cons]
        refine ⟨fun s hs => ?_, fun y hy => ?_⟩
        · rcases List.mem_append.mp hs with hs0 | hs1
          · rw [hb_s₁.2 (.sym s.σ) (fun s₁ hs₁ h => hsy_disj s hs0 s₁ hs₁ (VarKey.sym.inj h))]
            exact hb_s₀.1 s hs0
          · exact hb_s₁.1 s hs1
        · rw [hb_s₁.2 y (fun s₁ hs1 => hy s₁ (List.mem_append_right _ hs1)),
            hb_s₀.2 y (fun s0 hs0 => hy s0 (List.mem_append_left _ hs0))]
      valAllSymBs_perm := fun As hexp => by
        simp only [List.flatMap_cons, List.map_append]
        exact List.Perm.append
          (hb₀.valAllSymBs_perm As (fun e he => hexp e (by rw [List.flatten_cons]; exact List.mem_append_left _ he)))
          (hb₁.valAllSymBs_perm As (fun e he => hexp e (by rw [List.flatten_cons]; exact List.mem_append_right _ he)))
      projBorrows_len := fun r => by
        simp only [List.filterMap_append, List.length_append, List.zip_cons_cons, List.flatMap_cons,
          hb₀.projBorrows_len r, hb₁.projBorrows_len r] }

private theorem list_isEmpty_append {α : Type _} (xs ys : List α) :
    (xs ++ ys).isEmpty = (xs.isEmpty && ys.isEmpty) := by
  cases xs <;> simp

private theorem llbcDagParamMutSlotsAt_eq_nil_of_empty {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val},
      (τ.nestedMutInnerDataTysAtDag r).isEmpty = Bool.true → llbcDagParamMutSlotsAt r τ v = []
  | .pair τ₀ τ₁, .pair v₀ v₁, h => by
    simp only [Ty.nestedMutInnerDataTysAtDag, list_isEmpty_append, Bool.and_eq_true] at h
    simp [llbcDagParamMutSlotsAt, llbcDagParamMutSlotsAt_eq_nil_of_empty h.1,
      llbcDagParamMutSlotsAt_eq_nil_of_empty h.2]
  | .refMut ρ' τ_in, .borrowMut _ _, h => by
    dsimp only [Ty.nestedMutInnerDataTysAtDag] at h
    dsimp only [llbcDagParamMutSlotsAt]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      cases hgb : giveBackDataTyDag? [r] τ_in <;> simp [hgb] at h ⊢
    · rename_i hc; simp [hc]
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .pair _ _, .lit _, _ | .pair _ _, .rawPtr _ _, _ | .pair _ _, .bot _, _
  | .pair _ _, .left _ _, _ | .pair _ _, .right _ _, _ | .pair _ _, .ptr _, _
  | .pair _ _, .borrowShr _, _ | .pair _ _, .borrowRes _, _ | .pair _ _, .loanMut _ _, _
  | .pair _ _, .loanShr _ _, _ | .pair _ _, .borrowMut _ _, _ | .pair _ _, .loc _ _, _
  | .pair _ _, .unsafeCell _ _ _, _ | .pair _ _, .adt _ _ _ _, _
  | .pair _ _, .unsafeCellShr _ _ _, _ | .pair _ _, .adtShr _ _ _, _
  | .sum _ _, _, _ | .ref _ _, _, _ | .unsafeCell _, _, _ | .adt _, _, _
  | .refMut _ _, .lit _, _ | .refMut _ _, .rawPtr _ _, _ | .refMut _ _, .bot _, _
  | .refMut _ _, .pair _ _, _ | .refMut _ _, .left _ _, _ | .refMut _ _, .right _ _, _
  | .refMut _ _, .ptr _, _ | .refMut _ _, .borrowShr _, _ | .refMut _ _, .borrowRes _, _
  | .refMut _ _, .loanMut _ _, _ | .refMut _ _, .loanShr _ _, _ | .refMut _ _, .loc _ _, _
  | .refMut _ _, .unsafeCell _ _ _, _ | .refMut _ _, .adt _ _ _ _, _
  | .refMut _ _, .unsafeCellShr _ _ _, _ | .refMut _ _, .adtShr _ _ _, _ => rfl

private theorem llbcMutProjSlotsAt_eq_nil_of_mayEmit_false {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val},
      τ.mayEmitDirectMutProjDag r = Bool.false → llbcMutProjSlotsAt r τ v = []
  | .pair τ₀ τ₁, .pair v₀ v₁, h => by
    simp only [Ty.mayEmitDirectMutProjDag, Bool.or_eq_false_iff] at h
    simp [llbcMutProjSlotsAt, llbcMutProjSlotsAt_eq_nil_of_mayEmit_false h.1,
      llbcMutProjSlotsAt_eq_nil_of_mayEmit_false h.2]
  | .sum τ₀ τ₁, v, h => by
    dsimp only [Ty.mayEmitDirectMutProjDag] at h
    dsimp only [llbcMutProjSlotsAt, giveBackDataTyDag?] at h ⊢
    simp [h]
  | .adt s, v, h => by
    dsimp only [Ty.mayEmitDirectMutProjDag, giveBackDataTyDag?] at h
    dsimp only [llbcMutProjSlotsAt]
    rw [h]; rfl
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .pair _ _, .lit _, _ | .pair _ _, .rawPtr _ _, _ | .pair _ _, .bot _, _
  | .pair _ _, .left _ _, _ | .pair _ _, .right _ _, _ | .pair _ _, .ptr _, _
  | .pair _ _, .borrowShr _, _ | .pair _ _, .borrowRes _, _ | .pair _ _, .loanMut _ _, _
  | .pair _ _, .loanShr _ _, _ | .pair _ _, .borrowMut _ _, _ | .pair _ _, .loc _ _, _
  | .pair _ _, .unsafeCell _ _ _, _ | .pair _ _, .adt _ _ _ _, _
  | .pair _ _, .unsafeCellShr _ _ _, _ | .pair _ _, .adtShr _ _ _, _
  | .ref _ _, _, _ | .refMut _ _, _, _ | .unsafeCell _, _, _ => rfl

private theorem nestedMutInnerDataTysAtDag_empty_of_not_mem_allRegions {r : RegionVar} :
    ∀ {τ : Ty}, r ∉ τ.allRegions → (τ.nestedMutInnerDataTysAtDag r).isEmpty = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .sum _ _, _
  | .ref _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, hr => by
    simp only [Ty.allRegions, List.mem_append, not_or] at hr
    dsimp only [Ty.nestedMutInnerDataTysAtDag]
    rw [list_isEmpty_append, nestedMutInnerDataTysAtDag_empty_of_not_mem_allRegions hr.1,
      nestedMutInnerDataTysAtDag_empty_of_not_mem_allRegions hr.2]
  | .refMut ρ' τ_in, hr => by
    simp only [Ty.allRegions, List.mem_cons, not_or] at hr
    have hcr : τ_in.containsRegion r = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hr.2 (Ty.mem_allRegions_of_containsRegion hc)
    simp [Ty.nestedMutInnerDataTysAtDag, hcr]

private theorem exists_outer_of_nestedMutInnerDataTysAtDag_nonempty {r : RegionVar} :
    ∀ {τ : Ty}, (τ.nestedMutInnerDataTysAtDag r).isEmpty = Bool.false →
      ∃ ρ', ρ' ∈ τ.collectNestedOuterRegionsDag r
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .sum _ _, h
  | .ref _ _, h | .unsafeCell _, h | .adt _, h => by simp [Ty.nestedMutInnerDataTysAtDag] at h
  | .pair τ₀ τ₁, h => by
    simp only [Ty.nestedMutInnerDataTysAtDag, list_isEmpty_append, Bool.and_eq_false_iff] at h
    rcases h with h0 | h1
    · obtain ⟨ρ', hρ'⟩ := exists_outer_of_nestedMutInnerDataTysAtDag_nonempty h0
      exact ⟨ρ', List.mem_eraseDups.mpr (List.mem_append_left _ hρ')⟩
    · obtain ⟨ρ', hρ'⟩ := exists_outer_of_nestedMutInnerDataTysAtDag_nonempty h1
      exact ⟨ρ', List.mem_eraseDups.mpr (List.mem_append_right _ hρ')⟩
  | .refMut ρ' τ_in, h => by
    dsimp only [Ty.nestedMutInnerDataTysAtDag] at h
    dsimp only [Ty.collectNestedOuterRegionsDag]
    split at h
    · rename_i hc; simp only [hc, ↓reduceIte]
      exact ⟨ρ', List.mem_eraseDups.mpr List.mem_cons_self⟩
    · simp at h

theorem wellShapedDagSig_params_facts {fd : FunDecl}
    (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hws : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true)
    (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    (hregs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) :
    ∀ r : RegionVar,
      (∀ p ∈ fd.params, (p.2.nestedMutInnerDataTysAtDag r).isEmpty = Bool.true) ∨
      (∀ p ∈ fd.params, p.2.mayEmitDirectMutProjDag r = Bool.false) := by
  have hni_eq : nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy =
      fd.nestedInnerRegionsDag := rfl
  have hne' : ¬ (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧
      fd.outlives = []) := by rwa [hni_eq]
  have ⟨_, _, _, _, _, hper, _, _⟩ := wellShapedDagSig_unfold_ne hne' hws
  intro r
  by_cases hr : r ∈ fd.nestedInnerRegionsDag
  · rcases (hper r hr).2.2.2.1 with hemp | hno
    · refine .inl fun p hp => ?_
      have hall := List.isEmpty_iff.mp hemp
      rw [List.flatMap_eq_nil_iff] at hall
      exact List.isEmpty_iff.mpr (hall p.2 (List.mem_map_of_mem hp))
    · exact .inr fun p hp => hno p.2 (List.mem_map_of_mem hp)
  · refine .inl fun p hp => ?_
    by_cases hst : r = staticRegion
    · subst hst
      rw [nestedMutInnerDataTysAtDag_staticRegion_eq_nil
        (List.all_eq_true.mp hparamShape p.2 (List.mem_map_of_mem hp))]
      rfl
    · by_cases hmem : r ∈ p.2.allRegions
      · cases hemp : (p.2.nestedMutInnerDataTysAtDag r).isEmpty with
        | true => rfl
        | false =>
          exfalso
          obtain ⟨ρ', hρ'⟩ := exists_outer_of_nestedMutInnerDataTysAtDag_nonempty hemp
          have hr_in : r ∈ fd.regions := mem_regions_of_allRegions_ne_static (hregs p hp) hmem hst
          have hcol : ρ' ∈ outerRegionsOfInnerDag fd.params fd.retTy r := by
            dsimp only [outerRegionsOfInnerDag]
            exact List.mem_eraseDups.mpr (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨p, hp, hρ'⟩))
          have hni : isNestedInnerRegionDag fd.params fd.retTy r = Bool.true := by
            dsimp only [isNestedInnerRegionDag]
            cases he : (outerRegionsOfInnerDag fd.params fd.retTy r).isEmpty
            · rfl
            · exact False.elim ((List.isEmpty_iff.mp he ▸ hcol) |> List.not_mem_nil)
          have hni' : isNestedInnerRegionDag ((fd.params.map Prod.snd).map fun τ => ("", τ)) fd.retTy r =
              Bool.true := by
            simpa [isNestedInnerRegionDag, outerRegionsOfInnerDag, List.flatMap_map] using hni
          exact hr (List.mem_filter.mpr ⟨hr_in, hni'⟩)
      · exact nestedMutInnerDataTysAtDag_empty_of_not_mem_allRegions hmem

theorem InitParamsBundleDag.exists_of_projOutputDagList {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω_e Ω_o : State} :
    ∀ {params : List (Var × Ty)} {A_ext : RegionVar → List Val × List AbsProj}
      {P_ext : RegionVar → List AbsProj} {paramVals : List Val}
      {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
      {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
      {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)},
      InitExternDagList Ω_e (params.map Prod.snd) A_ext P_ext →
      ProjOutputDagList Ω_o (params.map Prod.snd) paramVals A_out P_out →
      arg_llbcs.length = params.length → arg_hvs.length = params.length →
      (∀ r, (∀ p ∈ params, (p.2.nestedMutInnerDataTysAtDag r).isEmpty = Bool.true) ∨
        (∀ p ∈ params, p.2.mayEmitDirectMutProjDag r = Bool.false)) →
      List.Forall₂ (fun p v_hv => TyMatchesLLBCDag p.2 v_hv.1 v_hv.2) params (arg_llbcs.zip arg_hvs) →
      ShrTokMatch shrArgs ((params.zip (arg_llbcs.zip arg_hvs)).flatMap fun q =>
        llbcShrLeavesDag q.1.2 q.2.1 q.2.2) →
      ∃ (muts : List InitMutLeaf) (paramShrs : List (List InitShrLeaf))
        (syms : List InitSymLeaf) (symBs : List InitSymBLeafDag),
        InitParamsBundleDag params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
          muts paramShrs syms symBs ∧
        (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
          ∀ hvs, hvs.length = ((params.zip arg_llbcs).flatMap fun q =>
              llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2).length →
            absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
              concreteProjMut γt r ((params.zip arg_llbcs).flatMap fun q =>
                llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) hvs) ∧
        (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
          absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
            rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeafDag.shrArgs)) ∗
              concreteProjShr γt r ((params.zip arg_llbcs).flatMap fun q =>
                adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2)) ∧
        (∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
          (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
          (∀ e ∈ paramShrs.flatten, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
          (∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv) →
          (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
          rawShrTokBag (GF := GF) γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
            ([∗list] q ∈ paramShrs.zip (paramVals.zip (arg_llbcs.zip arg_hvs)),
              OwnValLoanFrac γt L S ρ (shrParamFracFold q.1) FracMap.empty q.2.1 q.2.2.1 q.2.2.2 S_sym') ∗
            ([∗list] e ∈ paramShrs.flatten,
              optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
            symRawShrBagOf γt S_sym' (paramVals.flatMap valAllSymBs))
  | [], _, _, [], _, _, [], [], shrArgs, .nil, .nil, _, _, _, .nil, hsm => by
    simp only [List.zip_nil_left, List.flatMap_nil] at hsm
    rw [ShrTokMatch.nil_iff] at hsm; subst hsm
    refine ⟨[], [], [], [], ⟨rfl, by simp, by nofun, by nofun, by nofun, by nofun,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, by simp, by simp,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, by nofun, by nofun, by nofun,
      .nil, .nil, .nil, .nil, by nofun, by nofun, .nil, .nil, .nil,
      fun _ _ _ => ⟨by nofun, fun _ _ => rfl⟩, fun _ _ => .nil, fun _ => rfl⟩,
      fun r _ _ hvs hlen => ?_, fun r _ _ => ?_, fun _ _ _ _ _ _ _ _ => ?_⟩
    · simp only [List.zip_nil_left, List.flatMap_nil] at hlen ⊢
      cases hvs with
      | nil => dsimp only [absProjMutOutputs, concreteProjMut]; iintro _; ipureintro; trivial
      | cons _ _ => simp at hlen
    · simp only [List.flatMap_nil, shrTokAt, List.filter_nil, List.map_nil, List.zip_nil_left]
      dsimp only [absProjShrOutputs, rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · iintro _; isplitl []
      · simp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      · isplitl []
        · simp only [List.flatten_nil]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
        · simp only [List.flatMap_nil, symRawShrBagOf]; ipureintro; trivial
  | p :: ps, _, _, v :: vs, _, _, l :: ls, hv :: hvs, shrArgs,
      .cons he₀ he₁ hdisj_e_l hdisj_e_s, .cons ho₀ ho₁ hdisj_o, hll, hlh, hdual, .cons htm₀ htm₁, hsm => by
    simp only [List.zip_cons_cons, List.flatMap_cons] at hsm
    rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
    have hsm₀' : ShrTokMatch xs₀ (llbcShrLeavesDag p.2 l hv) := by rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
    have hsm₁' : ShrTokMatch xs₁ ((ps.zip (ls.zip hvs)).flatMap fun q => llbcShrLeavesDag q.1.2 q.2.1 q.2.2) := by
      simpa only [llbcShrLeavesDag_eq_llbcShrLeaves] using hsm₁
    obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hpm₀, hps₀, halloc₀⟩ :=
      InitParamBundleDag.exists_of_projOutputDag (GF := GF) (γt := γt) he₀ ho₀ htm₀ hsm₀'
    obtain ⟨m₁, psh₁, sy₁, sb₁, hb₁, hpm₁, hps₁, halloc₁⟩ :=
      InitParamsBundleDag.exists_of_projOutputDagList (GF := GF) (γt := γt) he₁ ho₁
        (Nat.succ.inj hll) (Nat.succ.inj hlh)
        (fun r => (hdual r).imp (fun h p hp => h p (.tail _ hp)) (fun h p hp => h p (.tail _ hp)))
        htm₁ hsm₁'
    refine ⟨m₀ ++ m₁, sh₀ :: psh₁, sy₀ ++ sy₁, sb₀ ++ sb₁,
      InitParamsBundleDag.of_cons (Nat.succ.inj hll) (by simpa using ho₁.length_eq) (Nat.succ.inj hlh)
        hdisj_e_l hdisj_e_s hdisj_o hb₀ hb₁, ?_, ?_, ?_⟩
    · intro r S_sym' hSb hvs_in hlen_in
      have hdisj_r : llbcMutProjSlotsAt r p.2 l = [] ∨ llbcDagParamMutSlotsAt r p.2 l = [] := by
        rcases hdual r with hemp | hno
        · exact .inr (llbcDagParamMutSlotsAt_eq_nil_of_empty (hemp p (.head _)))
        · exact .inl (llbcMutProjSlotsAt_eq_nil_of_mayEmit_false (hno p (.head _)))
      have hlen0 := hb₀.projBorrows_len r
      exact absProjMutOutputs_append_ent_concreteProjMut hlen0
        (hpm₀ r S_sym' (fun b hb ho => hSb b (List.mem_append_left _ hb) ho) hdisj_r)
        (hpm₁ r S_sym' (fun b hb ho => hSb b (List.mem_append_right _ hb) ho))
        hvs_in hlen_in
    · intro r S_sym' hSb
      simp only [List.zip_cons_cons, List.flatMap_cons]
      rw [List.flatMap_append, show shrTokAt r (sb₀.flatMap InitSymBLeafDag.shrArgs ++ sb₁.flatMap InitSymBLeafDag.shrArgs) =
        shrTokAt r (sb₀.flatMap InitSymBLeafDag.shrArgs) ++ shrTokAt r (sb₁.flatMap InitSymBLeafDag.shrArgs) from by simp [shrTokAt]]
      iintro H
      icases (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H with ⟨H₀, H₁⟩
      icases (hps₀ r S_sym' fun b hb ho => hSb b (List.mem_append_left _ hb) ho) $$ H₀ with ⟨Hs₀, Hc₀⟩
      icases (hps₁ r S_sym' fun b hb ho => hSb b (List.mem_append_right _ hb) ho) $$ H₁ with ⟨Hs₁, Hc₁⟩
      isplitl [Hs₀ Hs₁]
      · iapply (rawShrTokBag_append _ _).mpr; iframe Hs₀ Hs₁
      · iapply (concreteProjShr_append _ _).mpr; iframe Hc₀ Hc₁
    · intro L S S_sym' ρ hL hLS hρ hSb
      rw [List.map_append]; iintro Hraw
      icases (rawShrTokBag_append (γt := γt) _ _).mp $$ Hraw with ⟨Hr₀, Hr₁⟩
      icases halloc₀ L S S_sym' ρ (fun m hm => hL m (List.mem_append_left _ hm))
        (fun e he => hLS e (by rw [List.flatten_cons]; exact List.mem_append_left _ he))
        (fun s hs => hρ s (List.mem_append_left _ hs))
        (fun b hb => hSb b (List.mem_append_left _ hb)) $$ Hr₀ with ⟨Hv₀, Htok₀, Hsb₀⟩
      icases halloc₁ L S S_sym' ρ (fun m hm => hL m (List.mem_append_right _ hm))
        (fun e he => hLS e (by rw [List.flatten_cons]; exact List.mem_append_right _ he))
        (fun s hs => hρ s (List.mem_append_right _ hs))
        (fun b hb => hSb b (List.mem_append_right _ hb)) $$ Hr₁ with ⟨Hv₁, Htok₁, Hsb₁⟩
      isplitl [Hv₀ Hv₁]
      · simp only [List.zip_cons_cons]; iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hv₀ Hv₁
      · isplitl [Htok₀ Htok₁]
        · rw [List.flatten_cons]; iapply BI.BigSepL.bigSepL_append.mpr; iframe Htok₀ Htok₁
        · rw [List.flatMap_cons]; iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb₀ Hsb₁

theorem initParamsBundleDag_disj_ext_out {params : List (Var × Ty)}
    {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    (hdisjExt : ∀ ℓ, AbsMapDag.containsLoan A_ext ℓ → ¬ AbsMapDag.containsLoan A_out ℓ) :
    (∀ m ∈ muts, ∀ m' ∈ muts, m.ℓ_ext ≠ m'.ℓ_out) ∧
    (∀ e ∈ paramShrs.flatten, ∀ e' ∈ paramShrs.flatten, e.ℓ_ext ≠ e'.ℓ_out) ∧
    (∀ m ∈ muts, ∀ e ∈ paramShrs.flatten, m.ℓ_ext ≠ e.ℓ_out ∧ e.ℓ_ext ≠ m.ℓ_out) := by
  have hm_ext : ∀ m ∈ muts, AbsMapDag.containsLoan A_ext m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ), (hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hm_out : ∀ m ∈ muts, AbsMapDag.containsLoan A_out m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he_ext : ∀ e ∈ paramShrs.flatten, AbsMapDag.containsLoan A_ext e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ, (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he_out : ∀ e ∈ paramShrs.flatten, AbsMapDag.containsLoan A_out e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in, (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  refine ⟨fun m hm m' hm' h => hdisjExt m.ℓ_ext (hm_ext m hm) (h ▸ hm_out m' hm'),
    fun e he e' he' h => hdisjExt e.ℓ_ext (he_ext e he) (h ▸ he_out e' he'),
    fun m hm e he => ⟨fun h => hdisjExt m.ℓ_ext (hm_ext m hm) (h ▸ he_out e he),
      fun h => hdisjExt e.ℓ_ext (he_ext e he) (h ▸ hm_out m hm)⟩⟩

private theorem find?_eq_some_dag {α : Type _} (key : α → Loan) {x : α} :
    ∀ (xs : List α), (xs.map key).Nodup → x ∈ xs → xs.find? (fun y => key y == key x) = some x
  | [], _, h => nomatch h
  | y :: ys, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · simp
    · have hne : key y ≠ key x := fun h => hnd.1 (h ▸ List.mem_map_of_mem htl)
      simp [beq_false_of_ne hne, find?_eq_some_dag key ys hnd.2 htl]

theorem initParamsBundleDag_maps_agree {params : List (Var × Ty)}
    {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    (hdisjExt : ∀ ℓ, AbsMapDag.containsLoan A_ext ℓ → ¬ AbsMapDag.containsLoan A_out ℓ) :
    (∀ m ∈ muts, initLoanMap muts paramShrs.flatten m.ℓ_out = m.ℓ_pl ∧
      initLoanMap muts paramShrs.flatten m.ℓ_ext = m.ℓ_pl ∧
      (m.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl) ∧
      initLoanExt muts paramShrs.flatten m.ℓ_out = none) ∧
    (∀ e ∈ paramShrs.flatten, initLoanMap muts paramShrs.flatten e.ℓ_out = e.ℓ_pl ∧
      initLoanMap muts paramShrs.flatten e.ℓ_ext = e.ℓ_pl ∧
      (e.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl) ∧
      initLoanExt muts paramShrs.flatten e.ℓ_out = none ∧
      initShrCtxStatic paramShrs.flatten e.ℓ_out = some (e.u_pl, e.hv) ∧
      (e.ρ ≠ staticRegion → initShrCtxStatic paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv)) ∧
      (e.ρ ≠ staticRegion → initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv)) ∧
      initShrExt paramShrs.flatten e.ℓ_out = none) := by
  obtain ⟨hdisj_m, hdisj_s, hdisj_ms⟩ := initParamsBundleDag_disj_ext_out hb hdisjExt
  have hnone : ∀ {α : Type _} (key : α → Loan) {xs : List α} {ℓ : Loan},
      (∀ x ∈ xs, key x ≠ ℓ) → xs.find? (fun x => key x == ℓ) = none := by
    intro α key xs ℓ hne
    exact List.find?_eq_none.mpr fun x hx h => hne x hx (beq_iff_eq.mp h)
  refine ⟨fun m hm => ?_, fun e he => ?_⟩
  · have hmo := find?_eq_some_dag InitMutLeaf.ℓ_out muts hb.muts_out_nodup hm
    have hme := find?_eq_some_dag InitMutLeaf.ℓ_ext muts hb.muts_ext_nodup hm
    have hm_ne_out : ∀ m' ∈ muts, m'.ℓ_out ≠ m.ℓ_ext := fun m' hm' h => hdisj_m m hm m' hm' h.symm
    have hm_ne_ext : ∀ m' ∈ muts, m'.ℓ_ext ≠ m.ℓ_out := fun m' hm' h => hdisj_m m' hm' m hm h
    have hme_ext : m.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl := fun hne_m => by
      dsimp only [initLoanExt]
      simp only [list_find?_filter_key_unique (fun x : InitMutLeaf => x.ρ != staticRegion) InitMutLeaf.ℓ_ext
        hb.muts_ext_nodup hm, bne_iff_ne.mpr hne_m, ↓reduceIte]
    have hmo_ext : initLoanExt muts paramShrs.flatten m.ℓ_out = none := by
      dsimp only [initLoanExt]
      rw [list_find?_filter_eq_none_of_find?_none _ _ (hnone InitMutLeaf.ℓ_ext hm_ne_ext),
        list_find?_filter_eq_none_of_find?_none _ _
          (hnone InitShrLeaf.ℓ_ext (fun e he h => (hdisj_ms m hm e he).2 h))]
      rfl
    refine ⟨by rw [initLoanMap, hnone InitMutLeaf.ℓ_ext hm_ne_ext,
        hnone InitShrLeaf.ℓ_ext (fun e he h => (hdisj_ms m hm e he).2 h), hmo],
      by rw [initLoanMap, hme], hme_ext, hmo_ext⟩
  · have hso := find?_eq_some_dag InitShrLeaf.ℓ_out paramShrs.flatten hb.shrs_out_nodup he
    have hse := find?_eq_some_dag InitShrLeaf.ℓ_ext paramShrs.flatten hb.shrs_ext_nodup he
    have hs_ne_out : ∀ e' ∈ paramShrs.flatten, e'.ℓ_out ≠ e.ℓ_ext := fun e' he' h => hdisj_s e he e' he' h.symm
    have hs_ne_ext : ∀ e' ∈ paramShrs.flatten, e'.ℓ_ext ≠ e.ℓ_out := fun e' he' h => hdisj_s e' he' e he h
    have hm_ne_e_ext : muts.find? (fun m => m.ℓ_ext == e.ℓ_ext) = none :=
      hnone InitMutLeaf.ℓ_ext (fun m hm h => hb.ext_mut_shr_disj m hm e he h)
    have hse_filt : e.ρ ≠ staticRegion →
        paramShrs.flatten.find? (fun x => x.ρ != staticRegion && x.ℓ_ext == e.ℓ_ext) = some e := fun hne_e => by
      simp only [list_find?_filter_key_unique (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext
        hb.shrs_ext_nodup he, bne_iff_ne.mpr hne_e, ↓reduceIte]
    have hse_ext : e.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl := fun hne_e => by
      dsimp only [initLoanExt]
      rw [list_find?_filter_eq_none_of_find?_none _ _ hm_ne_e_ext, hse_filt hne_e]
      rfl
    have hso_ext : initLoanExt muts paramShrs.flatten e.ℓ_out = none := by
      dsimp only [initLoanExt]
      rw [list_find?_filter_eq_none_of_find?_none _ _
          (hnone InitMutLeaf.ℓ_ext (fun m hm h => (hdisj_ms m hm e he).1 h)),
        list_find?_filter_eq_none_of_find?_none _ _ (hnone InitShrLeaf.ℓ_ext hs_ne_ext)]
      rfl
    have hse_shr_ext : e.ρ ≠ staticRegion → initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) :=
      fun hne_e => by dsimp only [initShrExt]; rw [hse_filt hne_e]; rfl
    have hso_shr_ext : initShrExt paramShrs.flatten e.ℓ_out = none := by
      dsimp only [initShrExt]
      rw [list_find?_filter_eq_none_of_find?_none _ _ (hnone InitShrLeaf.ℓ_ext hs_ne_ext)]
      rfl
    refine ⟨by rw [initLoanMap, hnone InitMutLeaf.ℓ_ext (fun m hm h => (hdisj_ms m hm e he).1 h),
        hnone InitShrLeaf.ℓ_ext hs_ne_ext,
        hnone InitMutLeaf.ℓ_out (fun m hm h => hb.out_mut_shr_disj m hm e he h), hso],
      by rw [initLoanMap, hm_ne_e_ext, hse],
      hse_ext, hso_ext,
      by rw [initShrCtxStatic, hso_shr_ext, hso]; rfl,
      fun hne_e => by rw [initShrCtxStatic, hse_shr_ext hne_e],
      hse_shr_ext, hso_shr_ext⟩

/-! ## Section 2: `InitSymDag` State Well-Formedness (`PartialStateWF`, `StateProjWF`, `ExtSymCtxPin`) -/

theorem initSymState_env_lookup_cases_dag {fd : FunDecl} {paramVals : List Val} {A_in : List RegionAbs}
    (hnd : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    {id : Ident} {v : Val} (hg : (fd.initSymState paramVals A_in) id = some v) :
    (∃ τ, v = .bot τ) ∨ ∃ x, id = .var x ∧ (x, v) ∈ (fd.params.map Prod.fst).zip paramVals := by
  have hret_nd := List.nodup_cons.mp hnd
  have hpl_nd := List.nodup_append.mp hret_nd.2
  have hget : ∀ (Ω : State) (ps : List (Var × Val)),
      (∀ id' w', Ω id' = some w' → (∃ τ, w' = .bot τ) ∨ ∃ x, id' = .var x ∧ (x, w') ∈ ps) →
      ∀ (qs : List (Var × Val)), (∀ q ∈ qs, q ∈ ps) →
      ∀ id' w', (Ω.bindVars qs) id' = some w' →
        (∃ τ, w' = .bot τ) ∨ ∃ x, id' = .var x ∧ (x, w') ∈ ps := by
    intro Ω ps hΩ qs; induction qs generalizing Ω with
    | nil => exact fun _ => hΩ
    | cons q qs ih =>
      intro hqs id' w' hg'
      refine ih (Ω.set (.var q.1) q.2) (fun id'' w'' hg'' => ?_) (fun r hr => hqs r (.tail _ hr)) id' w' hg'
      by_cases he : id'' = .var q.1
      · subst he; rw [State.set_self] at hg''; cases hg''; exact .inr ⟨q.1, rfl, hqs q (.head _)⟩
      · rw [State.set_ne _ _ he] at hg''; exact hΩ id'' w'' hg''
  have hget_bot : ∀ (Ω : State) (ls : List (Var × Ty)),
      (∀ id' w', Ω id' = some w' → (∃ τ, w' = .bot τ) ∨ ∃ x, id' = .var x ∧ (x, w') ∈ (fd.params.map Prod.fst).zip paramVals) →
      ∀ id' w', (Ω.bindBotVars ls) id' = some w' →
        (∃ τ, w' = .bot τ) ∨ ∃ x, id' = .var x ∧ (x, w') ∈ (fd.params.map Prod.fst).zip paramVals := by
    intro Ω ls; induction ls generalizing Ω with
    | nil => exact fun h => h
    | cons l ls ih =>
      intro hΩ id' w' hg'
      refine ih (Ω.set (.var l.1) (.bot l.2)) (fun id'' w'' hg'' => ?_) id' w' hg'
      by_cases he : id'' = .var l.1
      · subst he; rw [State.set_self] at hg''; cases hg''; exact .inl ⟨l.2, rfl⟩
      · rw [State.set_ne _ _ he] at hg''; exact hΩ id'' w'' hg''
  dsimp only [FunDecl.initSymState] at hg
  rw [State.pushAbsList_apply] at hg
  by_cases he : id = .var fd.retVar
  · subst he; rw [State.set_self] at hg; cases hg; exact .inl ⟨fd.retTy, rfl⟩
  · rw [State.set_ne _ _ he] at hg
    refine hget_bot _ fd.locals (fun id' w' hg' => ?_) id v hg
    exact hget _ ((fd.params.map Prod.fst).zip paramVals) (fun id'' w'' hg'' => by
      simp [State.empty_apply] at hg'')
      ((fd.params.map Prod.fst).zip paramVals) (fun _ h => h) id' w' hg'

private theorem amo_and_zero_helpers_dag {fd : FunDecl} {paramVals : List Val} {A_in : List RegionAbs}
    (_hlen : paramVals.length = fd.params.length)
    (hnd_vars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup) :
    (∀ (cnt : Val → Nat), (∀ τ, cnt (.bot τ) = 0) →
      listSumCnt cnt paramVals + absSumCnt cnt (fd.initSymState paramVals A_in).abs ≤ 1 →
      (∀ id v, (fd.initSymState paramVals A_in) id = some v → cnt v ≤ 1) ∧
      (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → (fd.initSymState paramVals A_in) id₁ = some v₁ →
        (fd.initSymState paramVals A_in) id₂ = some v₂ → 1 ≤ cnt v₁ → cnt v₂ = 0) ∧
      absSumCnt cnt (fd.initSymState paramVals A_in).abs ≤ 1 ∧
      ¬ ((∃ id v, (fd.initSymState paramVals A_in) id = some v ∧ 1 ≤ cnt v) ∧
        1 ≤ absSumCnt cnt (fd.initSymState paramVals A_in).abs)) ∧
    (∀ (cnt : Val → Nat), (∀ τ, cnt (.bot τ) = 0) →
      listSumCnt cnt paramVals = 0 → absSumCnt cnt (fd.initSymState paramVals A_in).abs = 0 →
      (∀ id v, (fd.initSymState paramVals A_in) id = some v → cnt v = 0) ∧
      absSumCnt cnt (fd.initSymState paramVals A_in).abs = 0) := by
  have hnd_p : (fd.params.map Prod.fst).Nodup := by
    simp only [List.nodup_cons, List.nodup_append] at hnd_vars; exact hnd_vars.2.1
  have zip_nodup_cnt_le : ∀ {cnt : Val → Nat} {ps : List Var} {vs : List Val} {x₁ x₂ : Var} {v₁ v₂ : Val},
      ps.Nodup → (x₁, v₁) ∈ ps.zip vs → (x₂, v₂) ∈ ps.zip vs →
      cnt v₁ ≤ listSumCnt cnt vs ∧ (x₁ ≠ x₂ → cnt v₁ + cnt v₂ ≤ listSumCnt cnt vs) := by
    intro cnt ps vs x₁ x₂ v₁ v₂ hnd h₁ h₂
    induction ps generalizing vs x₁ x₂ v₁ v₂ with
    | nil => cases h₁
    | cons p ps ih =>
      cases vs with
      | nil => cases h₁
      | cons v vs =>
        rw [List.nodup_cons] at hnd
        rw [List.zip_cons_cons] at h₁ h₂
        simp only [listSumCnt_cons]
        rcases List.mem_cons.mp h₁ with heq₁ | htl₁ <;> rcases List.mem_cons.mp h₂ with heq₂ | htl₂
        · cases heq₁; cases heq₂; exact ⟨Nat.le_add_right _ _, fun hne => absurd rfl hne⟩
        · cases heq₁; have := (ih hnd.2 htl₂ htl₂).1
          exact ⟨Nat.le_add_right _ _, fun _ => by omega⟩
        · cases heq₂; have := (ih hnd.2 htl₁ htl₁).1
          exact ⟨Nat.le_trans this (Nat.le_add_left _ _), fun _ => by omega⟩
        · obtain ⟨ha, hb⟩ := ih hnd.2 htl₁ htl₂
          exact ⟨Nat.le_trans ha (Nat.le_add_left _ _), fun hne => Nat.le_trans (hb hne) (Nat.le_add_left _ _)⟩
  refine ⟨fun cnt hbot hsum => ⟨?_, ?_, by omega, ?_⟩, fun cnt hbot hvp habs => ⟨?_, habs⟩⟩
  · intro id v hg
    rcases initSymState_env_lookup_cases_dag hnd_vars hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · rw [hbot]; omega
    · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm hm).1; omega
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    rcases initSymState_env_lookup_cases_dag hnd_vars h₁ with ⟨τ, rfl⟩ | ⟨x₁, rfl, hm₁⟩
    · rw [hbot] at hp₁; omega
    · rcases initSymState_env_lookup_cases_dag hnd_vars h₂ with ⟨τ, rfl⟩ | ⟨x₂, rfl, hm₂⟩
      · exact hbot τ
      · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm₁ hm₂).2 (fun h => hne (congrArg Ident.var h)); omega
  · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
    rcases initSymState_env_lookup_cases_dag hnd_vars hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · rw [hbot] at hp; omega
    · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm hm).1; omega
  · intro id v hg
    rcases initSymState_env_lookup_cases_dag hnd_vars hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · exact hbot τ
    · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm hm).1; omega

private theorem countSym_eq_zero_of_containsSym_false_dag {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.false) : v.countSym σ = 0 :=
  Nat.eq_zero_of_not_pos fun hp => by
    rw [Val.containsSym_iff_countSym_pos.mpr hp] at h; cases h

private theorem list_sum_zero_of_empty_dag {regions : List RegionVar} {f : Val → Nat} :
    (regions.map fun _ => listSumCnt f []).sum = 0 :=
  list_sum_eq_zero_iff.mpr fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl

private theorem list_sum_ite_eq_zero_dag {regions : List RegionVar} {ρ : RegionVar}
    {f : Val → Nat} {w : Val} {P : RegionVar → List AbsProj} (hw : f w = 0) :
    (regions.map fun r => listSumCnt f ((if r == ρ then [w] else [], P r).1)).sum = 0 :=
  list_sum_eq_zero_iff.mpr fun _ h => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    by_cases hr : r == ρ
    · simp only [hr, ↓reduceIte, listSumCnt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hw]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem list_sum_ite_fst_le_one_dag {regions : List RegionVar} {ρ : RegionVar}
    {f : Val → Nat} {w : Val} {P : RegionVar → List AbsProj}
    (hnd : regions.Nodup) (hw : f w ≤ 1) :
    (regions.map fun r => listSumCnt f ((if r == ρ then [w] else [], P r).1)).sum ≤ 1 := by
  induction regions with
  | nil => simp
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hr : r == ρ
    · have hz : (rs.map fun r' => listSumCnt f ((if r' == ρ then [w] else [], P r').1)).sum = 0 :=
        list_sum_eq_zero_iff.mpr fun _ h => by
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
          have hne : (r' == ρ) = Bool.false := beq_false_of_ne fun heq =>
            hnd.1 ((beq_iff_eq.mp hr) ▸ heq ▸ hr')
          simp only [hne, Bool.false_eq_true, ↓reduceIte]; rfl
      simp only [hr, ↓reduceIte, listSumCnt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      simp only [listSumCnt] at hz
      omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, listSumCnt, List.map_nil, List.sum_nil, Nat.zero_add]
      exact ih hnd.2

private theorem projOutputDag_canTakeImmBor_and_outerLoanShr {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputDag Ω τ v A P) :
    v.canTakeImmBor = Bool.true ∧ v.outerLoanShr?.isNone = Bool.true := by
  induction h with
  | symbolic _ _ | symProj _ _ _ _ _ | shared _ _ _ _ _ | sharedUnfold _ _ _ _ _ | «mut» _ _ _ | refMutNested _ _ _ _ _ _ =>
    simp [Val.canTakeImmBor, Val.outerLoanShr?]
  | pair _ _ _ ih₀ ih₁ =>
    simp [Val.canTakeImmBor, Val.outerLoanShr?, ih₀.1, ih₁.1]

private theorem projOutputDag_countBorrowMut_eq_zero_of_canUnfoldShared {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputDag Ω τ v A P) (hunf : τ.canUnfoldShared = Bool.true) (ℓ : Loan) :
    v.countBorrowMut ℓ = 0 := by
  induction h with
  | symbolic _ _ | symProj _ _ _ _ _ | shared _ _ _ _ _ | sharedUnfold _ _ _ _ _ => rfl
  | «mut» _ _ _ | refMutNested _ _ _ _ _ _ => simp [Ty.canUnfoldShared] at hunf
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp [Val.countBorrowMut, ih₀ hunf.1, ih₁ hunf.2]

private theorem projOutputDag_ty_eqUpToRegions {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P → EqUpToRegions v.ty τ
  | _, _, _, _, .symbolic _ _ => EqUpToRegions.refl _
  | _, _, _, _, .pair h₀ h₁ _ => EqUpToRegions.pair (projOutputDag_ty_eqUpToRegions h₀) (projOutputDag_ty_eqUpToRegions h₁)
  | _, _, _, _, .shared _ _ _ _ _ => EqUpToRegions.ref _ _ (EqUpToRegions.refl _)
  | _, _, _, _, .sharedUnfold _ _ _ _ _ => EqUpToRegions.ref _ _ (EqUpToRegions.refl _)
  | _, _, _, _, .«mut» _ _ _ => EqUpToRegions.refMut _ _ (EqUpToRegions.refl _)
  | _, _, _, _, .refMutNested _ _ _ _ _ _ => EqUpToRegions.refMut _ _ (EqUpToRegions.refl _)
  | _, _, _, _, .symProj _ _ _ _ _ => EqUpToRegions.refl _

private theorem projOutputDag_pair_wf_counts_aux {regions : List RegionVar}
    {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val × List AbsProj}
    {P₀ P₁ : RegionVar → List AbsProj}
    (hdisj : DisjProjOutputDag v₀ A₀ P₀ v₁ A₁ P₁)
    (hc₀ : (v₀.noStackedLoanShr = Bool.true ∧ v₀.isEnvVal = Bool.true ∧ v₀.badLoanShrClean = 0 ∧
      (∀ r w, w ∈ (A₀ r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ ℓ, v₀.countLoanShr ℓ = 0 ∧ v₀.countLoanMut ℓ = 0 ∧
        (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A₀ r).1).sum = 0)) ∧
      (∀ σ, v₀.countSym σ + (regions.map fun r => listSumCnt (Val.countSym σ) (A₀ r).1).sum ≤ 1) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum ≤ 1 ∧
        (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum ≤ 1 ∧
        v₀.countBorrowMut ℓ ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum →
          (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum = 0 ∧ v₀.countBorrowMut ℓ = 0) ∧
        ∃ τ_c, v₀.badBorrowShrResTy ℓ τ_c = 0 ∧
          (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A₀ r).1).sum = 0 ∧
          (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A₀ r).1).sum = 0))
    (hc₁ : (v₁.noStackedLoanShr = Bool.true ∧ v₁.isEnvVal = Bool.true ∧ v₁.badLoanShrClean = 0 ∧
      (∀ r w, w ∈ (A₁ r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ ℓ, v₁.countLoanShr ℓ = 0 ∧ v₁.countLoanMut ℓ = 0 ∧
        (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A₁ r).1).sum = 0)) ∧
      (∀ σ, v₁.countSym σ + (regions.map fun r => listSumCnt (Val.countSym σ) (A₁ r).1).sum ≤ 1) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum ≤ 1 ∧
        (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum ≤ 1 ∧
        v₁.countBorrowMut ℓ ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum →
          (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum = 0 ∧ v₁.countBorrowMut ℓ = 0) ∧
        ∃ τ_c, v₁.badBorrowShrResTy ℓ τ_c = 0 ∧
          (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A₁ r).1).sum = 0 ∧
          (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A₁ r).1).sum = 0)) :
    ((Val.pair v₀ v₁).noStackedLoanShr = Bool.true ∧ (Val.pair v₀ v₁).isEnvVal = Bool.true ∧
      (Val.pair v₀ v₁).badLoanShrClean = 0 ∧
      (∀ r w, w ∈ (A₀ r).1 ++ (A₁ r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ ℓ, (Val.pair v₀ v₁).countLoanShr ℓ = 0 ∧ (Val.pair v₀ v₁).countLoanMut ℓ = 0 ∧
        (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum = 0)) ∧
    (∀ σ, (Val.pair v₀ v₁).countSym σ + (regions.map fun r => listSumCnt (Val.countSym σ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1 ∧
      (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1 ∧
      (Val.pair v₀ v₁).countBorrowMut ℓ ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum →
        (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum = 0 ∧
        (Val.pair v₀ v₁).countBorrowMut ℓ = 0) ∧
      ∃ τ_c, (Val.pair v₀ v₁).badBorrowShrResTy ℓ τ_c = 0 ∧
        (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) ((A₀ r).1 ++ (A₁ r).1)).sum = 0 ∧
        (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) ((A₀ r).1 ++ (A₁ r).1)).sum = 0) := by
  obtain ⟨⟨hns₀, hev₀, hcl₀, hAw₀, hz₀_b⟩, hsym₀, hl₀⟩ := hc₀
  obtain ⟨⟨hns₁, hev₁, hcl₁, hAw₁, hz₁_b⟩, hsym₁, hl₁⟩ := hc₁
  have hsumA : ∀ f : Val → Nat,
      (regions.map fun r => listSumCnt f ((A₀ r).1 ++ (A₁ r).1)).sum =
      (regions.map fun r => listSumCnt f (A₀ r).1).sum + (regions.map fun r => listSumCnt f (A₁ r).1).sum :=
    fun f => by simp only [fun r => listSumCnt_append f (A₀ r).1 (A₁ r).1, list_sum_add_ns]
  refine ⟨⟨by simp [Val.noStackedLoanShr, hns₀, hns₁], by simp [Val.isEnvVal, hev₀, hev₁],
      by simp [Val.badLoanShrClean, hcl₀, hcl₁],
      fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
      fun ℓ => ⟨by simp [Val.countLoanShr, (hz₀_b ℓ).1, (hz₁_b ℓ).1],
        by simp [Val.countLoanMut, (hz₀_b ℓ).2.1, (hz₁_b ℓ).2.1],
        by rw [hsumA, (hz₀_b ℓ).2.2, (hz₁_b ℓ).2.2]⟩⟩,
    fun σ => ?_, fun ℓ => ?_⟩
  · rw [Val.countSym, hsumA]
    have hz_As : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMapDag.containsSym A σ →
        (regions.map fun r => listSumCnt (Val.countSym σ) (A r).1).sum = 0 := fun hnot =>
      list_sum_eq_zero_iff.mpr fun _ hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact countSym_eq_zero_of_containsSym_false_dag (Bool.eq_false_iff.mpr fun h => hnot ⟨r, .inl ⟨w, hw, h⟩⟩)
    by_cases hc : v₀.containsSym σ = Bool.true ∨ AbsMapDag.containsSym A₀ σ
    · have hd := hdisj.1 σ (hc.imp id .inl)
      have h0_v := countSym_eq_zero_of_containsSym_false_dag hd.1
      have h0_A := hz_As hd.2.1
      have := hsym₀ σ; omega
    · have hv0 := countSym_eq_zero_of_containsSym_false_dag (Bool.eq_false_iff.mpr fun h => hc (.inl h))
      have hA0 := hz_As (fun h => hc (.inr h))
      have := hsym₁ σ; omega
  · obtain ⟨hlm₀, hls₀, hbm₀, hmix₀, τ₀_c, hbb₀, hbbA₀, hbl₀⟩ := hl₀ ℓ
    obtain ⟨hlm₁, hls₁, hbm₁, hmix₁, τ₁_c, hbb₁, hbbA₁, hbl₁⟩ := hl₁ ℓ
    have hz_A : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMapDag.containsLoan A ℓ →
        ∀ f : Val → Nat, (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        (regions.map fun r => listSumCnt f (A r).1).sum = 0 := fun hnot f hf =>
      list_sum_eq_zero_iff.mpr fun _ hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, .inl ⟨w, hw, hc⟩⟩)
    have hz_v : ∀ {w : Val}, w.containsLoan ℓ = Bool.false →
        w.countBorrowMut ℓ = 0 ∧ ∀ τ_r, w.badBorrowShrResTy ℓ τ_r = 0 := fun {w} hw =>
      ⟨(val_counts_zero_of_containsLoan_false hw).2.2.1, fun τ_r => by
        have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w
        have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega⟩
    by_cases hc : v₀.containsLoan ℓ = Bool.true ∨ AbsMapDag.containsLoan A₀ ℓ
    · have hd := hdisj.2 ℓ (hc.imp id .inl)
      have hv1 := hz_v hd.1
      have hA1_lm := hz_A hd.2.1 (Val.countLoanMut ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
      have hA1_ls := hz_A hd.2.1 (Val.countLoanShr ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
      have hA1_bb := hz_A hd.2.1 (Val.badBorrowShrResTy ℓ τ₀_c) fun w hw => by
        have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₀_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
      have hA1_bl := hz_A hd.2.1 (Val.badLoanShrTy ℓ τ₀_c) fun w hw => by
        have := Val.badLoanShrTy_le_countLoanShr ℓ τ₀_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.1; omega
      refine ⟨by rw [hsumA, hA1_lm]; omega, by rw [hsumA, hA1_ls]; omega,
        by rw [Val.countBorrowMut, hv1.1]; omega, fun hp => ?_,
        τ₀_c, by rw [Val.badBorrowShrResTy, hbb₀, hv1.2], by rw [hsumA, hbbA₀, hA1_bb], by rw [hsumA, hbl₀, hA1_bl]⟩
      rw [hsumA, hA1_ls, Nat.add_zero] at hp
      exact ⟨by rw [hsumA, (hmix₀ hp).1, hA1_lm], by rw [Val.countBorrowMut, (hmix₀ hp).2, hv1.1]⟩
    · have hv0 := hz_v (Bool.eq_false_iff.mpr fun h => hc (.inl h))
      have hnA0 : ¬ AbsMapDag.containsLoan A₀ ℓ := fun h => hc (.inr h)
      have hA0_lm := hz_A hnA0 (Val.countLoanMut ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
      have hA0_ls := hz_A hnA0 (Val.countLoanShr ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
      have hA0_bb := hz_A hnA0 (Val.badBorrowShrResTy ℓ τ₁_c) fun w hw => by
        have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₁_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
      have hA0_bl := hz_A hnA0 (Val.badLoanShrTy ℓ τ₁_c) fun w hw => by
        have := Val.badLoanShrTy_le_countLoanShr ℓ τ₁_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.1; omega
      refine ⟨by rw [hsumA, hA0_lm]; omega, by rw [hsumA, hA0_ls]; omega,
        by rw [Val.countBorrowMut, hv0.1]; omega, fun hp => ?_,
        τ₁_c, by rw [Val.badBorrowShrResTy, hv0.2, hbb₁], by rw [hsumA, hA0_bb, hbbA₁], by rw [hsumA, hA0_bl, hbl₁]⟩
      rw [hsumA, hA0_ls, Nat.zero_add] at hp
      exact ⟨by rw [hsumA, hA0_lm, (hmix₁ hp).1], by rw [Val.countBorrowMut, hv0.1, (hmix₁ hp).2]⟩

private theorem projOutputDag_wf_counts {Ω : State} {regions : List RegionVar} (hnd : regions.Nodup) :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P →
      (v.noStackedLoanShr = Bool.true ∧ v.isEnvVal = Bool.true ∧ v.badLoanShrClean = 0 ∧
        (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
        (∀ ℓ, v.countLoanShr ℓ = 0 ∧ v.countLoanMut ℓ = 0 ∧
          (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A r).1).sum = 0)) ∧
      (∀ σ, v.countSym σ + (regions.map fun r => listSumCnt (Val.countSym σ) (A r).1).sum ≤ 1) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1).sum ≤ 1 ∧
        (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1).sum ≤ 1 ∧
        v.countBorrowMut ℓ ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1).sum →
          (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1).sum = 0 ∧ v.countBorrowMut ℓ = 0) ∧
        ∃ τ_c, v.badBorrowShrResTy ℓ τ_c = 0 ∧
          (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A r).1).sum = 0 ∧
          (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A r).1).sum = 0)
  | _, _, _, _, .symbolic _ _ =>
    ⟨⟨rfl, rfl, rfl, by nofun, fun _ => ⟨rfl, rfl, list_sum_eq_zero_iff.mpr fun _ h => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl⟩⟩,
      fun σ => by
        have h0 : (regions.map fun _ => listSumCnt (Val.countSym σ) []).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
        rw [h0]; simp [Val.countSym]; split <;> omega,
      fun ℓ => ⟨by rw [list_sum_zero_of_empty_dag]; exact Nat.zero_le _,
        by rw [list_sum_zero_of_empty_dag]; exact Nat.zero_le _, Nat.zero_le _,
        fun h => by rw [list_sum_zero_of_empty_dag] at h; omega,
        .bool, rfl, list_sum_zero_of_empty_dag, list_sum_zero_of_empty_dag⟩⟩
  | _, _, _, _, .pair h₀ h₁ hdisj =>
    projOutputDag_pair_wf_counts_aux hdisj (projOutputDag_wf_counts hnd h₀) (projOutputDag_wf_counts hnd h₁)
  | _, _, _, _, .shared (ρ := ρ) (τ := τ) (σ := σ) (ℓ := ℓ_out) _ _ _ _ _ => by
    have hms_n : (Val.mkSym σ τ).noStackedLoanShr = Bool.true := by
      cases hhb : τ.hasBorrows <;> simp [Val.mkSym, hhb, Val.noStackedLoanShr]
    have hms_c : (Val.mkSym σ τ).badLoanShrClean = 0 := by
      cases hhb : τ.hasBorrows <;> simp [Val.mkSym, hhb, Val.badLoanShrClean]
    have hms_outer : (Val.mkSym σ τ).outerLoanShr? = none := by
      cases hhb : τ.hasBorrows <;> simp [Val.mkSym, hhb, Val.outerLoanShr?]
    have hms_bis : (Val.mkSym σ τ).badInShared = 0 := by
      cases hhb : τ.hasBorrows <;> simp [Val.mkSym, hhb, Val.badInShared]
    have hms_sym : ∀ σ', (Val.mkSym σ τ).countSym σ' ≤ 1 := fun σ' => by
      cases hhb : τ.hasBorrows <;> by_cases hs : σ' == σ <;> simp [Val.mkSym, hhb, Val.countSym, hs]
    have hms_lm : ∀ ℓ', (Val.mkSym σ τ).countLoanMut ℓ' = 0 := fun ℓ' => by
      cases hhb : τ.hasBorrows <;> simp [Val.mkSym, hhb, Val.countLoanMut]
    have hms_ls : ∀ ℓ', (Val.mkSym σ τ).countLoanShr ℓ' = 0 := fun ℓ' => by
      cases hhb : τ.hasBorrows <;> simp [Val.mkSym, hhb, Val.countLoanShr]
    have hms_bm : ∀ ℓ', (Val.mkSym σ τ).countBorrowMut ℓ' = 0 := fun ℓ' => by
      cases hhb : τ.hasBorrows <;> simp [Val.mkSym, hhb, Val.countBorrowMut]
    have hms_bb : ∀ ℓ' τ_c, (Val.mkSym σ τ).badBorrowShrResTy ℓ' τ_c = 0 := fun ℓ' τ_c => by
      cases hhb : τ.hasBorrows <;> simp [Val.mkSym, hhb, Val.badBorrowShrResTy]
    have hms_bl : ∀ ℓ' τ_c, (Val.mkSym σ τ).badLoanShrTy ℓ' τ_c = 0 := fun ℓ' τ_c => by
      cases hhb : τ.hasBorrows <;> simp [Val.mkSym, hhb, Val.badLoanShrTy]
    have hms_ty : (Val.mkSym σ τ).ty = τ := by cases hhb : τ.hasBorrows <;> simp [Val.mkSym, hhb, Val.ty]
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => ?_, fun ℓ' => ⟨rfl, rfl, ?_⟩⟩, fun σ' => ?_, fun ℓ' => ?_⟩
    · dsimp only at hw; split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
      subst hw; simp [Val.noStackedLoanShr, Val.badLoanShrClean, hms_n, hms_c, hms_outer, hms_bis]
    · exact list_sum_ite_eq_zero_dag (P := fun _ => []) (by simp [Val.countBorrowMut, hms_bm])
    · simp only [Val.countSym, Nat.zero_add]
      exact list_sum_ite_fst_le_one_dag hnd (P := fun _ => []) (by simp [Val.countSym, hms_sym σ'])
    · have hlm_z : (regions.map fun r => listSumCnt (Val.countLoanMut ℓ')
          ((if r == ρ then [Val.loanShr ℓ_out (Val.mkSym σ τ)] else [], ([] : List AbsProj)).1)).sum = 0 :=
        list_sum_ite_eq_zero_dag (P := fun _ => []) (by simp [Val.countLoanMut, hms_lm])
      have hls_le : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ')
          ((if r == ρ then [Val.loanShr ℓ_out (Val.mkSym σ τ)] else [], ([] : List AbsProj)).1)).sum ≤ 1 := by
        refine list_sum_ite_fst_le_one_dag hnd ?_
        simp only [Val.countLoanShr, hms_ls]; split <;> omega
      refine ⟨by rw [hlm_z]; exact Nat.zero_le _, hls_le, Nat.zero_le _, fun _ => ⟨hlm_z, rfl⟩, τ, ?_, ?_, ?_⟩
      · by_cases hl : ℓ' == ℓ_out <;> simp [Val.badBorrowShrResTy, hl, EqUpToRegions.refl]
      · exact list_sum_ite_eq_zero_dag (P := fun _ => []) (by simp [Val.badBorrowShrResTy, hms_bb])
      · exact list_sum_ite_eq_zero_dag (P := fun _ => []) (by
          by_cases hl : ℓ' == ℓ_out <;> simp [Val.badLoanShrTy, hl, hms_ty, EqUpToRegions.refl, hms_bl])
  | _, _, _, _, .sharedUnfold (ρ := ρ) (τ := τ) (ℓ := ℓ_out) (v_in := v_in) (A_in := A_in) hbor hunf _ hinner hdl => by
    obtain ⟨⟨hns_i, _, hcl_i, hAw_i, hz_i⟩, hsym_i, hl_i⟩ := projOutputDag_wf_counts hnd hinner
    obtain ⟨himm_i, houter_i⟩ := projOutputDag_canTakeImmBor_and_outerLoanShr hinner
    have hty_v : EqUpToRegions v_in.ty τ := projOutputDag_ty_eqUpToRegions hinner
    have hsumA : ∀ f : Val → Nat,
        (regions.map fun r => listSumCnt f ((if r == ρ then [.loanShr ℓ_out v_in] else []) ++ (A_in r).1)).sum =
        (regions.map fun r => listSumCnt f (if r == ρ then [.loanShr ℓ_out v_in] else [])).sum +
        (regions.map fun r => listSumCnt f (A_in r).1).sum :=
      fun f => by rw [← list_sum_add_ns]; congr 1; exact List.map_congr_left fun r _ => listSumCnt_append f _ _
    have hite_le : ∀ {f : Val → Nat}, f (.loanShr ℓ_out v_in) ≤ 1 →
        (regions.map fun r => listSumCnt f (if r == ρ then [.loanShr ℓ_out v_in] else [])).sum ≤ 1 := fun hf =>
      list_sum_ite_fst_le_one_dag hnd (P := fun _ => []) hf
    have hite_eq0 : ∀ {f : Val → Nat}, f (.loanShr ℓ_out v_in) = 0 →
        (regions.map fun r => listSumCnt f (if r == ρ then [.loanShr ℓ_out v_in] else [])).sum = 0 := fun hf =>
      list_sum_ite_eq_zero_dag (P := fun _ => []) hf
    have hns_ls : (Val.loanShr ℓ_out v_in).noStackedLoanShr = Bool.true := by
      simp [Val.noStackedLoanShr, houter_i, hns_i]
    have hcl_ls : (Val.loanShr ℓ_out v_in).badLoanShrClean = 0 := by
      simp [Val.badLoanShrClean, Val.badInShared_eq_zero_iff_canTakeImmBor.mpr himm_i, hcl_i]
    have hbm_z : ∀ ℓ', (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ')
        (if r == ρ then [.loanShr ℓ_out v_in] else [])).sum = 0 := fun ℓ' =>
      hite_eq0 (by simp [Val.countBorrowMut, projOutputDag_countBorrowMut_eq_zero_of_canUnfoldShared hinner hunf ℓ'])
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => ?_, fun ℓ' => ⟨rfl, rfl, ?_⟩⟩, fun σ' => ?_, fun ℓ' => ?_⟩
    · rcases List.mem_append.mp hw with h1 | h2
      · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1
        subst h1; exact ⟨hns_ls, hcl_ls⟩
      · exact hAw_i r w h2
    · rw [hsumA, hbm_z ℓ', (hz_i ℓ').2.2]
    · rw [Val.countSym, hsumA]
      by_cases hvs : v_in.countSym σ' = 0
      · have h1 : (Val.loanShr ℓ_out v_in).countSym σ' = 0 := by simpa [Val.countSym] using hvs
        rw [hite_eq0 h1]; have := hsym_i σ'; omega
      · have := hsym_i σ'
        have h1 : (Val.loanShr ℓ_out v_in).countSym σ' ≤ 1 := by simp [Val.countSym]; omega
        have := hite_le h1; omega
    · obtain ⟨hlm_i, hls_i, _, hmix_i, τ_c, hbb_i, hbbA_i, hbl_i⟩ := hl_i ℓ'
      have hlm_e : (regions.map fun r => listSumCnt (Val.countLoanMut ℓ')
          (if r == ρ then [.loanShr ℓ_out v_in] else [])).sum = 0 :=
        hite_eq0 (by simp [Val.countLoanMut, (hz_i ℓ').2.1])
      have hls_sum : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ')
          ((if r == ρ then [.loanShr ℓ_out v_in] else []) ++ (A_in r).1)).sum ≤ 1 := by
        rw [hsumA]
        by_cases he : ℓ' == ℓ_out
        · have he' : ℓ' = ℓ_out := beq_iff_eq.mp he; subst he'
          have hA_z : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (A_in r).1).sum = 0 :=
            list_sum_eq_zero_iff.mpr fun _ h => by
              obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
              exact list_sum_eq_zero_iff.mpr fun _ hm => by
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
                exact (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun hc =>
                  hdl.2.1 ⟨r, .inl ⟨w, hw, hc⟩⟩)).2.1
          have h1 := hite_le (f := Val.countLoanShr ℓ') (by simp [Val.countLoanShr, (hz_i ℓ').1])
          omega
        · have h1 := hite_eq0 (f := Val.countLoanShr ℓ') (by simp [Val.countLoanShr, he, (hz_i ℓ').1])
          omega
      have hvi_bl : ∀ τ_r, v_in.badLoanShrTy ℓ' τ_r = 0 := fun τ_r => by
        have := Val.badLoanShrTy_le_countLoanShr ℓ' τ_r v_in
        have := (hz_i ℓ').1; omega
      by_cases he : ℓ_out = ℓ'
      · subst he
        have hA_lm : (regions.map fun r => listSumCnt (Val.countLoanMut ℓ_out) (A_in r).1).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ h => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
            exact list_sum_eq_zero_iff.mpr fun _ hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              exact (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun hc =>
                hdl.2.1 ⟨r, .inl ⟨w, hw, hc⟩⟩)).1
        have hA_bb : (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ_out τ) (A_in r).1).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ h => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
            exact list_sum_eq_zero_iff.mpr fun _ hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ_out τ w
              have := (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun hc =>
                hdl.2.1 ⟨r, .inl ⟨w, hw, hc⟩⟩)).2.2.2; omega
        have hA_bl : (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ_out τ) (A_in r).1).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ h => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
            exact list_sum_eq_zero_iff.mpr fun _ hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              have := Val.badLoanShrTy_le_countLoanShr ℓ_out τ w
              have := (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun hc =>
                hdl.2.1 ⟨r, .inl ⟨w, hw, hc⟩⟩)).2.1; omega
        have hbb_e : (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ_out τ)
            (if r == ρ then [.loanShr ℓ_out v_in] else [])).sum = 0 :=
          hite_eq0 (by
            have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ_out τ v_in
            have := (val_counts_zero_of_containsLoan_false hdl.1).2.2.2
            simp [Val.badBorrowShrResTy]; omega)
        have hbl_e : (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ_out τ)
            (if r == ρ then [.loanShr ℓ_out v_in] else [])).sum = 0 :=
          hite_eq0 (by simp [Val.badLoanShrTy, hty_v, hvi_bl])
        refine ⟨by rw [hsumA, hlm_e]; omega, hls_sum, Nat.zero_le _,
          fun _ => ⟨by rw [hsumA, hlm_e, hA_lm], rfl⟩,
          τ, by simp [Val.badBorrowShrResTy, EqUpToRegions.refl],
          by rw [hsumA, hbb_e, hA_bb], by rw [hsumA, hbl_e, hA_bl]⟩
      · have hne : (ℓ' == ℓ_out) = Bool.false := beq_false_of_ne (fun h => he h.symm)
        have hls_e : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ')
            (if r == ρ then [.loanShr ℓ_out v_in] else [])).sum = 0 :=
          hite_eq0 (by simp [Val.countLoanShr, hne, (hz_i ℓ').1])
        have hbb_e : (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ' τ_c)
            (if r == ρ then [.loanShr ℓ_out v_in] else [])).sum = 0 :=
          hite_eq0 (by simp [Val.badBorrowShrResTy, hbb_i])
        have hbl_e : (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ' τ_c)
            (if r == ρ then [.loanShr ℓ_out v_in] else [])).sum = 0 :=
          hite_eq0 (by simp [Val.badLoanShrTy, hne, hvi_bl])
        refine ⟨by rw [hsumA, hlm_e]; omega, hls_sum, Nat.zero_le _, fun hp => ⟨?_, rfl⟩,
          τ_c, by simp [Val.badBorrowShrResTy, hne], by rw [hsumA, hbb_e, hbbA_i], by rw [hsumA, hbl_e, hbl_i]⟩
        rw [hsumA, hls_e, Nat.zero_add] at hp
        rw [hsumA, hlm_e, (hmix_i hp).1]
  | _, _, _, _, .«mut» (ρ := ρ) (τ := τ) (σ := σ) (ℓ := ℓ_out) _ _ _ => by
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => ?_, fun ℓ' => ⟨rfl, rfl, ?_⟩⟩, fun σ' => ?_, fun ℓ' => ?_⟩
    · dsimp only at hw; split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
      subst hw; exact ⟨rfl, rfl⟩
    · exact list_sum_eq_zero_iff.mpr fun _ h => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
        by_cases hr : r == ρ <;> simp [hr, listSumCnt, Val.countBorrowMut]
    · have hz : (regions.map fun r => listSumCnt (Val.countSym σ')
          ((if r == ρ then [Val.loanMut ℓ_out τ] else [], ([] : List AbsProj)).1)).sum = 0 :=
        list_sum_eq_zero_iff.mpr fun _ h => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
          by_cases hr : r == ρ <;> simp [hr, listSumCnt, Val.countSym]
      rw [hz]; simp [Val.countSym]; split <;> omega
    · have hlm_le : (regions.map fun r => listSumCnt (Val.countLoanMut ℓ')
          ((if r == ρ then [Val.loanMut ℓ_out τ] else [], ([] : List AbsProj)).1)).sum ≤ 1 := by
        refine list_sum_ite_fst_le_one_dag hnd ?_
        simp only [Val.countLoanMut]; split <;> omega
      have hls_z : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ')
          ((if r == ρ then [Val.loanMut ℓ_out τ] else [], ([] : List AbsProj)).1)).sum = 0 :=
        list_sum_eq_zero_iff.mpr fun _ h => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
          by_cases hr : r == ρ <;> simp [hr, listSumCnt, Val.countLoanShr]
      refine ⟨hlm_le, by rw [hls_z]; exact Nat.zero_le _, by simp [Val.countBorrowMut]; split <;> omega,
        fun h => by rw [hls_z] at h; omega,
        .bool, by simp [Val.badBorrowShrResTy],
        list_sum_eq_zero_iff.mpr (fun _ h => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp h; by_cases hr : r == ρ <;> simp [hr, listSumCnt, Val.badBorrowShrResTy]),
        list_sum_eq_zero_iff.mpr (fun _ h => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp h; by_cases hr : r == ρ <;> simp [hr, listSumCnt, Val.badLoanShrTy])⟩
  | _, _, _, _, .refMutNested (ρ' := ρ') (τ_in := τ_in) (ℓ := ℓ_out) (σ := σ) _ _ _ _ _ _ => by
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => ?_, fun ℓ' => ⟨rfl, rfl, ?_⟩⟩, fun σ' => ?_, fun ℓ' => ?_⟩
    · dsimp only at hw; split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
      subst hw; exact ⟨rfl, rfl⟩
    · exact list_sum_eq_zero_iff.mpr fun _ h => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
        by_cases hr : r == ρ' <;> simp [hr, listSumCnt, Val.countBorrowMut]
    · have hz : (regions.map fun r => listSumCnt (Val.countSym σ')
          ((if r == ρ' then [Val.loanMut ℓ_out τ_in] else [],
            if τ_in.containsRegion r then [AbsProj.projLoans σ τ_in [r]] else []).1)).sum = 0 :=
        list_sum_eq_zero_iff.mpr fun _ h => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
          by_cases hr : r == ρ' <;> simp [hr, listSumCnt, Val.countSym]
      rw [hz]; simp [Val.countSym]; split <;> omega
    · have hlm_le : (regions.map fun r => listSumCnt (Val.countLoanMut ℓ')
          ((if r == ρ' then [Val.loanMut ℓ_out τ_in] else [],
            if τ_in.containsRegion r then [AbsProj.projLoans σ τ_in [r]] else []).1)).sum ≤ 1 := by
        refine list_sum_ite_fst_le_one_dag hnd ?_
        simp only [Val.countLoanMut]; split <;> omega
      have hls_z : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ')
          ((if r == ρ' then [Val.loanMut ℓ_out τ_in] else [],
            if τ_in.containsRegion r then [AbsProj.projLoans σ τ_in [r]] else []).1)).sum = 0 :=
        list_sum_eq_zero_iff.mpr fun _ h => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
          by_cases hr : r == ρ' <;> simp [hr, listSumCnt, Val.countLoanShr]
      refine ⟨hlm_le, by rw [hls_z]; exact Nat.zero_le _, by simp [Val.countBorrowMut]; split <;> omega,
        fun h => by rw [hls_z] at h; omega,
        .bool, by simp [Val.badBorrowShrResTy],
        list_sum_eq_zero_iff.mpr (fun _ h => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp h; by_cases hr : r == ρ' <;> simp [hr, listSumCnt, Val.badBorrowShrResTy]),
        list_sum_eq_zero_iff.mpr (fun _ h => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp h; by_cases hr : r == ρ' <;> simp [hr, listSumCnt, Val.badLoanShrTy])⟩
  | _, _, _, _, .symProj (τ := τ) (σ := σ) _ _ _ _ _ => by
    have hfst : ∀ r : RegionVar,
        ((fun ρ => if τ.containsRegion ρ then (([] : List Val), [AbsProj.projLoans σ τ [ρ]]) else ([], [])) r).1 = [] := fun r => by
      dsimp only; split <;> rfl
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => ?_, fun _ => ⟨rfl, rfl, ?_⟩⟩, fun σ' => ?_, fun _ => ?_⟩
    · rw [hfst] at hw; cases hw
    · exact list_sum_eq_zero_iff.mpr fun _ h => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp h; rw [hfst]; rfl
    · have hz : (regions.map fun r => listSumCnt (Val.countSym σ')
          ((fun ρ => if τ.containsRegion ρ then (([] : List Val), [AbsProj.projLoans σ τ [ρ]]) else ([], [])) r).1).sum = 0 :=
        list_sum_eq_zero_iff.mpr fun _ h => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp h; rw [hfst]; rfl
      rw [hz]; by_cases h : σ' == σ <;> simp [Val.countSym, h]
    · have hz_f : ∀ f : Val → Nat,
          (regions.map fun r => listSumCnt f
            ((fun ρ => if τ.containsRegion ρ then (([] : List Val), [AbsProj.projLoans σ τ [ρ]]) else ([], [])) r).1).sum = 0 :=
        fun f => list_sum_eq_zero_iff.mpr fun _ h => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp h; rw [hfst]; rfl
      exact ⟨by rw [hz_f]; exact Nat.zero_le _, by rw [hz_f]; exact Nat.zero_le _,
        Nat.zero_le _, fun h => by rw [hz_f] at h; omega,
        .bool, rfl, hz_f _, hz_f _⟩

private theorem projOutputDagList_cons_wf_counts_aux {regions : List RegionVar}
    {v₀ : Val} {vs₁ : List Val}
    {A₀ A₁ : RegionVar → List Val × List AbsProj} {P₀ P₁ : RegionVar → List AbsProj}
    (hdisj : DisjProjOutputDagList v₀ A₀ P₀ vs₁ A₁ P₁)
    (hc₀ : (v₀.noStackedLoanShr = Bool.true ∧ v₀.isEnvVal = Bool.true ∧ v₀.badLoanShrClean = 0 ∧
      (∀ r w, w ∈ (A₀ r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ ℓ, v₀.countLoanShr ℓ = 0 ∧ v₀.countLoanMut ℓ = 0 ∧
        (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A₀ r).1).sum = 0)) ∧
      (∀ σ, v₀.countSym σ + (regions.map fun r => listSumCnt (Val.countSym σ) (A₀ r).1).sum ≤ 1) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum ≤ 1 ∧
        (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum ≤ 1 ∧
        v₀.countBorrowMut ℓ ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum →
          (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum = 0 ∧ v₀.countBorrowMut ℓ = 0) ∧
        ∃ τ_c, v₀.badBorrowShrResTy ℓ τ_c = 0 ∧
          (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A₀ r).1).sum = 0 ∧
          (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A₀ r).1).sum = 0))
    (hc₁ : ((∀ v ∈ vs₁, v.noStackedLoanShr = Bool.true ∧ v.isEnvVal = Bool.true ∧ v.badLoanShrClean = 0) ∧
      (∀ r w, w ∈ (A₁ r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ ℓ, (∀ v ∈ vs₁, v.countLoanShr ℓ = 0 ∧ v.countLoanMut ℓ = 0) ∧
        (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A₁ r).1).sum = 0)) ∧
      (∀ σ, listSumCnt (Val.countSym σ) vs₁ + (regions.map fun r => listSumCnt (Val.countSym σ) (A₁ r).1).sum ≤ 1) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum ≤ 1 ∧
        (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum ≤ 1 ∧
        listSumCnt (Val.countBorrowMut ℓ) vs₁ ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum →
          (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum = 0 ∧
          listSumCnt (Val.countBorrowMut ℓ) vs₁ = 0) ∧
        ∃ τ_c, listSumCnt (Val.badBorrowShrResTy ℓ τ_c) vs₁ = 0 ∧
          (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A₁ r).1).sum = 0 ∧
          (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A₁ r).1).sum = 0)) :
    ((∀ v ∈ v₀ :: vs₁, v.noStackedLoanShr = Bool.true ∧ v.isEnvVal = Bool.true ∧ v.badLoanShrClean = 0) ∧
      (∀ r w, w ∈ (A₀ r).1 ++ (A₁ r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ ℓ, (∀ v ∈ v₀ :: vs₁, v.countLoanShr ℓ = 0 ∧ v.countLoanMut ℓ = 0) ∧
        (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum = 0)) ∧
    (∀ σ, listSumCnt (Val.countSym σ) (v₀ :: vs₁) +
      (regions.map fun r => listSumCnt (Val.countSym σ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1 ∧
      (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1 ∧
      listSumCnt (Val.countBorrowMut ℓ) (v₀ :: vs₁) ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum →
        (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum = 0 ∧
        listSumCnt (Val.countBorrowMut ℓ) (v₀ :: vs₁) = 0) ∧
      ∃ τ_c, listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (v₀ :: vs₁) = 0 ∧
        (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) ((A₀ r).1 ++ (A₁ r).1)).sum = 0 ∧
        (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) ((A₀ r).1 ++ (A₁ r).1)).sum = 0) := by
  obtain ⟨⟨hns₀, hev₀, hcl₀, hAw₀, hz₀_b⟩, hsym₀, hl₀⟩ := hc₀
  obtain ⟨⟨hv₁_ok, hAw₁, hz₁_b⟩, hsym₁, hl₁⟩ := hc₁
  have hsumA : ∀ f : Val → Nat,
      (regions.map fun r => listSumCnt f ((A₀ r).1 ++ (A₁ r).1)).sum =
      (regions.map fun r => listSumCnt f (A₀ r).1).sum + (regions.map fun r => listSumCnt f (A₁ r).1).sum :=
    fun f => by rw [← list_sum_add_ns]; congr 1; exact List.map_congr_left fun r _ => listSumCnt_append f _ _
  have hz_vs : ∀ {ws : List Val} {f : Val → Nat}, (∀ w ∈ ws, f w = 0) → listSumCnt f ws = 0 := fun h =>
    list_sum_eq_zero_iff.mpr fun _ hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact h w hw
  have hdisj_vs : ∀ {p : Val → Bool} {ws : List Val}, ws.any p = Bool.false → ∀ w ∈ ws, p w = Bool.false :=
    fun ha w hw => Bool.eq_false_iff.mpr fun ht => by
      have := List.any_eq_true.mpr ⟨w, hw, ht⟩; rw [ha] at this; cases this
  refine ⟨⟨fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ ⟨hns₀, hev₀, hcl₀⟩) (hv₁_ok v),
      fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
      fun ℓ => ⟨fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ ⟨(hz₀_b ℓ).1, (hz₀_b ℓ).2.1⟩) ((hz₁_b ℓ).1 v),
        by rw [hsumA, (hz₀_b ℓ).2.2, (hz₁_b ℓ).2]⟩⟩,
    fun σ => ?_, fun ℓ => ?_⟩
  · simp only [listSumCnt_cons, hsumA]
    have hz_As : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMapDag.containsSym A σ →
        (regions.map fun r => listSumCnt (Val.countSym σ) (A r).1).sum = 0 := fun hnot =>
      list_sum_eq_zero_iff.mpr fun _ hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact countSym_eq_zero_of_containsSym_false_dag (Bool.eq_false_iff.mpr fun h => hnot ⟨r, .inl ⟨w, hw, h⟩⟩)
    by_cases hc : v₀.containsSym σ = Bool.true ∨ AbsMapDag.containsSym A₀ σ
    · have hd := hdisj.1 σ (hc.imp id (fun h => .inl h))
      have hvs1 := hz_vs fun w hw => countSym_eq_zero_of_containsSym_false_dag (hdisj_vs hd.1 w hw)
      have hA1 := hz_As hd.2.1
      rw [hvs1, hA1]; have := hsym₀ σ; omega
    · have hv0 := countSym_eq_zero_of_containsSym_false_dag (Bool.eq_false_iff.mpr fun h => hc (.inl h))
      have hA0 := hz_As (fun h => hc (.inr h))
      rw [hv0, hA0]; have := hsym₁ σ; omega
  · obtain ⟨hlm₀, hls₀, hbm₀, hmix₀, τ₀_c, hbb₀, hbbA₀, hbl₀⟩ := hl₀ ℓ
    obtain ⟨hlm₁, hls₁, hbm₁, hmix₁, τ₁_c, hbb₁, hbbA₁, hbl₁⟩ := hl₁ ℓ
    have hz_A : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMapDag.containsLoan A ℓ →
        ∀ f : Val → Nat, (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        (regions.map fun r => listSumCnt f (A r).1).sum = 0 := fun hnot f hf =>
      list_sum_eq_zero_iff.mpr fun _ hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, .inl ⟨w, hw, hc⟩⟩)
    have hz_v : ∀ {w : Val}, w.containsLoan ℓ = Bool.false →
        w.countBorrowMut ℓ = 0 ∧ ∀ τ_r, w.badBorrowShrResTy ℓ τ_r = 0 := fun {w} hw =>
      ⟨(val_counts_zero_of_containsLoan_false hw).2.2.1, fun τ_r => by
        have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w
        have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega⟩
    simp only [listSumCnt_cons]
    by_cases hc : v₀.containsLoan ℓ = Bool.true ∨ AbsMapDag.containsLoan A₀ ℓ
    · have hd := hdisj.2 ℓ (hc.imp id (fun h => .inl h))
      have hvs1_bm := hz_vs fun w hw => (hz_v (hdisj_vs hd.1 w hw)).1
      have hvs1_bb := hz_vs fun w hw => (hz_v (hdisj_vs hd.1 w hw)).2 τ₀_c
      have hA1_lm := hz_A hd.2.1 (Val.countLoanMut ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
      have hA1_ls := hz_A hd.2.1 (Val.countLoanShr ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
      have hA1_bb := hz_A hd.2.1 (Val.badBorrowShrResTy ℓ τ₀_c) fun w hw => by
        have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₀_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
      have hA1_bl := hz_A hd.2.1 (Val.badLoanShrTy ℓ τ₀_c) fun w hw => by
        have := Val.badLoanShrTy_le_countLoanShr ℓ τ₀_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.1; omega
      refine ⟨by rw [hsumA, hA1_lm]; omega, by rw [hsumA, hA1_ls]; omega,
        by rw [hvs1_bm]; omega, fun hp => ?_,
        τ₀_c, by rw [hbb₀, hvs1_bb], by rw [hsumA, hbbA₀, hA1_bb], by rw [hsumA, hbl₀, hA1_bl]⟩
      rw [hsumA, hA1_ls, Nat.add_zero] at hp
      exact ⟨by rw [hsumA, (hmix₀ hp).1, hA1_lm], by rw [(hmix₀ hp).2, hvs1_bm]⟩
    · have hv0 := hz_v (Bool.eq_false_iff.mpr fun h => hc (.inl h))
      have hnA0 : ¬ AbsMapDag.containsLoan A₀ ℓ := fun h => hc (.inr h)
      have hA0_lm := hz_A hnA0 (Val.countLoanMut ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
      have hA0_ls := hz_A hnA0 (Val.countLoanShr ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
      have hA0_bb := hz_A hnA0 (Val.badBorrowShrResTy ℓ τ₁_c) fun w hw => by
        have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₁_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
      have hA0_bl := hz_A hnA0 (Val.badLoanShrTy ℓ τ₁_c) fun w hw => by
        have := Val.badLoanShrTy_le_countLoanShr ℓ τ₁_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.1; omega
      refine ⟨by rw [hsumA, hA0_lm]; omega, by rw [hsumA, hA0_ls]; omega,
        by rw [hv0.1]; omega, fun hp => ?_,
        τ₁_c, by rw [hv0.2, hbb₁], by rw [hsumA, hA0_bb, hbbA₁], by rw [hsumA, hA0_bl, hbl₁]⟩
      rw [hsumA, hA0_ls, Nat.zero_add] at hp
      exact ⟨by rw [hsumA, hA0_lm, (hmix₁ hp).1], by rw [hv0.1, (hmix₁ hp).2]⟩

private theorem projOutputDagList_wf_counts {Ω : State} {regions : List RegionVar} (hnd : regions.Nodup) :
    ∀ {τs : List Ty} {vs : List Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDagList Ω τs vs A P →
      ((∀ v ∈ vs, v.noStackedLoanShr = Bool.true ∧ v.isEnvVal = Bool.true ∧ v.badLoanShrClean = 0) ∧
        (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
        (∀ ℓ, (∀ v ∈ vs, v.countLoanShr ℓ = 0 ∧ v.countLoanMut ℓ = 0) ∧
          (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A r).1).sum = 0)) ∧
      (∀ σ, listSumCnt (Val.countSym σ) vs + (regions.map fun r => listSumCnt (Val.countSym σ) (A r).1).sum ≤ 1) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1).sum ≤ 1 ∧
        (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1).sum ≤ 1 ∧
        listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1).sum →
          (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1).sum = 0 ∧
          listSumCnt (Val.countBorrowMut ℓ) vs = 0) ∧
        ∃ τ_c, listSumCnt (Val.badBorrowShrResTy ℓ τ_c) vs = 0 ∧
          (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A r).1).sum = 0 ∧
          (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A r).1).sum = 0)
  | _, _, _, _, .nil =>
    ⟨⟨by nofun, by nofun, fun _ => ⟨by nofun, list_sum_zero_of_empty_dag⟩⟩,
      fun _ => by rw [list_sum_zero_of_empty_dag]; exact Nat.zero_le _,
      fun _ => ⟨by rw [list_sum_zero_of_empty_dag]; exact Nat.zero_le _,
        by rw [list_sum_zero_of_empty_dag]; exact Nat.zero_le _,
        Nat.zero_le _, fun h => by rw [list_sum_zero_of_empty_dag] at h; omega,
        .bool, rfl, list_sum_zero_of_empty_dag, list_sum_zero_of_empty_dag⟩⟩
  | _, _, _, _, .cons hhead htail hdisj =>
    projOutputDagList_cons_wf_counts_aux hdisj
      (projOutputDag_wf_counts hnd hhead) (projOutputDagList_wf_counts hnd htail)

private theorem valContainsSymBWithTy_implies_any_dag {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsSymBWithTy v σ τ = Bool.true) : valContainsAnySymWithTy v σ τ = Bool.true :=
  valContainsAnySymWithTy_of_valContainsSymBWithTy h

private theorem valContainsSymBWithTy_unique_dag {v : Val} {σ : SymId} {τ₁ τ₂ : Ty}
    (hcnt : v.countSym σ ≤ 1)
    (h₁ : valContainsSymBWithTy v σ τ₁ = Bool.true)
    (h₂ : valContainsSymBWithTy v σ τ₂ = Bool.true) : τ₁ = τ₂ := by
  induction v with
  | symB σ' τ' =>
    simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
    exact h₁.2.symm.trans h₂.2
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.countSym] at hcnt
    simp only [valContainsSymBWithTy, Bool.or_eq_true] at h₁ h₂
    rcases h₁ with h10 | h11 <;> rcases h₂ with h20 | h21
    · exact ih₀ (by omega) h10 h20
    · have := Val.containsSym_iff_countSym_pos.mp (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_dag h10))
      have := Val.containsSym_iff_countSym_pos.mp (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_dag h21))
      omega
    · have := Val.containsSym_iff_countSym_pos.mp (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_dag h11))
      have := Val.containsSym_iff_countSym_pos.mp (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_dag h20))
      omega
    · exact ih₁ (by omega) h11 h21
  | left v _ ih | right v _ ih | loanShr _ v ih | borrowMut _ v ih =>
    simp only [Val.countSym] at hcnt; exact ih hcnt h₁ h₂
  | lit _ | rawPtr _ _ _ | sym _ _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | bot _ =>
    simp [valContainsSymBWithTy] at h₁

private theorem projOutputDag_canUnfoldShared_no_symB {Ω : State}
    {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (hu : τ.canUnfoldShared = Bool.true) (hp : ProjOutputDag Ω τ v A P) :
    ∀ σ τ', valContainsSymBWithTy v σ τ' = Bool.false := by
  induction hp with
  | symbolic _ _ | shared _ _ _ _ _ | sharedUnfold _ _ _ _ _ => exact fun _ _ => rfl
  | «mut» _ _ _ | refMutNested _ _ _ _ _ _ => simp [Ty.canUnfoldShared] at hu
  | @symProj τ₀ _ _ _ _ hh _ => exact fun _ _ => by cases τ₀ <;> simp [Ty.isSymProjHeadDag, Ty.canUnfoldShared] at hh hu
  | pair _ _ _ ih₀ ih₁ =>
    intro σ τ'
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hu
    simp [valContainsSymBWithTy, ih₀ hu.1 σ τ', ih₁ hu.2 σ τ']

private theorem projOutputDagList_symB_facts {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputDagList Ω τs vs A P) :
    (∀ v ∈ vs, ∀ σ τ, valContainsSymBWithTy v σ τ = Bool.true → τ.noRefInRef = Bool.true) ∧
    (∀ r w σ τ, w ∈ (A r).1 → valContainsSymBWithTy w σ τ = Bool.true → τ.noRefInRef = Bool.true) ∧
    (∀ r σ τ R, AbsProj.projLoans σ τ R ∈ (A r).2 → ∃ v ∈ vs, valContainsSymBWithTy v σ τ = Bool.true) := by
  have go1 : ∀ {τ' v' A' P'}, ProjOutputDag Ω τ' v' A' P' →
      (∀ σ τ, valContainsSymBWithTy v' σ τ = Bool.true → τ.noRefInRef = Bool.true) ∧
      (∀ r w σ τ, w ∈ (A' r).1 → valContainsSymBWithTy w σ τ = Bool.true → τ.noRefInRef = Bool.true) ∧
      (∀ r σ τ R, AbsProj.projLoans σ τ R ∈ (A' r).2 → valContainsSymBWithTy v' σ τ = Bool.true) := by
    intro τ' v' A' P' hp; induction hp with
    | symbolic _ _ =>
      exact ⟨fun _ _ hc => by simp [valContainsSymBWithTy] at hc, by nofun, by nofun⟩
    | «mut» _ _ _ =>
      refine ⟨fun _ _ hc => by simp [valContainsSymBWithTy] at hc,
        fun _ _ _ _ hw hc => by
          dsimp only at hw; split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
          subst hw; simp [valContainsSymBWithTy] at hc,
        by nofun⟩
    | @shared _ τ₀ _ _ _ _ _ _ =>
      refine ⟨fun _ _ hc => by simp [valContainsSymBWithTy] at hc,
        fun _ w _ _ hw hc => by
          dsimp only at hw; split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
          subst hw; cases hhb : τ₀.hasBorrows <;> simp_all [Val.mkSym, valContainsSymBWithTy],
        by nofun⟩
    | sharedUnfold _ hunf _ hinner _ ih =>
      refine ⟨fun _ _ hc => by simp [valContainsSymBWithTy] at hc,
        fun r w σ τ hw hc => by
          rcases List.mem_append.mp hw with h1 | h2
          · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1
            subst h1; exact ih.1 σ τ hc
          · exact ih.2.1 r w σ τ h2 hc,
        fun r σ τ R hp => by
          have := ih.2.2 r σ τ R hp
          rw [projOutputDag_canUnfoldShared_no_symB hunf hinner σ τ] at this
          cases this⟩
    | refMutNested _ _ _ _ _ hnr =>
      refine ⟨fun σ τ hc => by
          simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc
          exact hc.2 ▸ hnr,
        fun _ _ _ _ hw hc => by
          dsimp only at hw; split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
          subst hw; simp [valContainsSymBWithTy] at hc,
        fun r σ τ R hp => by
          dsimp only at hp; split at hp <;> simp only [List.mem_singleton, List.not_mem_nil] at hp
          cases hp; simp [valContainsSymBWithTy]⟩
    | symProj _ _ _ _ hnr =>
      refine ⟨fun σ τ hc => by
          simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc
          exact hc.2 ▸ hnr,
        fun _ _ _ _ hw _ => by
          dsimp only at hw; split at hw <;> simp at hw,
        fun r σ τ R hp => by
          dsimp only at hp; split at hp <;> simp only [List.mem_singleton, List.not_mem_nil] at hp
          cases hp; simp [valContainsSymBWithTy]⟩
    | pair _ _ _ ih₀ ih₁ =>
      refine ⟨fun σ τ hc => by
          simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc
          exact hc.elim (ih₀.1 σ τ) (ih₁.1 σ τ),
        fun r w σ τ hw hc => (List.mem_append.mp hw).elim (ih₀.2.1 r w σ τ · hc) (ih₁.2.1 r w σ τ · hc),
        fun r σ τ R hp => by
          simp only [valContainsSymBWithTy, Bool.or_eq_true]
          exact (List.mem_append.mp hp).elim (fun h0 => .inl (ih₀.2.2 r σ τ R h0)) (fun h1 => .inr (ih₁.2.2 r σ τ R h1))⟩
  induction h with
  | nil => exact ⟨by nofun, by nofun, by nofun⟩
  | cons hhead _ _ ih =>
    have g := go1 hhead
    refine ⟨fun v hv σ τ hc => (List.mem_cons.mp hv).elim (fun e => g.1 σ τ (e ▸ hc)) (fun hv' => ih.1 v hv' σ τ hc),
      fun r w σ τ hw hc => (List.mem_append.mp hw).elim (fun h1 => g.2.1 r w σ τ h1 hc) (fun h2 => ih.2.1 r w σ τ h2 hc),
      fun r σ τ R hp => (List.mem_append.mp hp).elim
        (fun h1 => ⟨_, .head _, g.2.2 r σ τ R h1⟩)
        (fun h2 => let ⟨v, hv, hc⟩ := ih.2.2 r σ τ R h2; ⟨v, .tail _ hv, hc⟩)⟩

private theorem list_sum_ite_eq_zero_dag' {regions : List RegionVar} {ρ : RegionVar}
    {f : Val → Nat} {w : Val} (hw : f w = 0) :
    (regions.map fun r => listSumCnt f (if r == ρ then [w] else [])).sum = 0 :=
  list_sum_ite_eq_zero_dag (P := fun _ => []) hw

private theorem list_sum_ite_pair_eq_zero_dag {regions : List RegionVar} {ρ : RegionVar}
    {f : Val → Nat} {w : Val} (hw : f w = 0) :
    (regions.map fun r => listSumCnt f (if r == ρ then ([w], ([] : List AbsProj)) else ([], [])).1).sum = 0 :=
  list_sum_eq_zero_iff.mpr fun _ h => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    by_cases hr : r == ρ <;>
      simp only [hr, ↓reduceIte, Bool.false_eq_true, listSumCnt, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, hw]

private theorem list_sum_ite_pair_le_one_dag {regions : List RegionVar} {ρ : RegionVar}
    {f : Val → Nat} {w : Val} (hnd : regions.Nodup) (hw : f w ≤ 1) :
    (regions.map fun r => listSumCnt f (if r == ρ then ([w], ([] : List AbsProj)) else ([], [])).1).sum ≤ 1 := by
  induction regions with
  | nil => simp
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hr : r == ρ
    · have hz : (rs.map fun r' => listSumCnt f (if r' == ρ then ([w], ([] : List AbsProj)) else ([], [])).1).sum = 0 :=
        list_sum_eq_zero_iff.mpr fun _ h => by
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
          have hne : (r' == ρ) = Bool.false := beq_false_of_ne fun heq =>
            hnd.1 ((beq_iff_eq.mp hr) ▸ heq ▸ hr')
          simp only [hne, Bool.false_eq_true, ↓reduceIte]; rfl
      simp only [hr, ↓reduceIte, listSumCnt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      simp only [listSumCnt] at hz
      omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, listSumCnt, List.map_nil, List.sum_nil, Nat.zero_add]
      exact ih hnd.2

private theorem initExternDag_wf_counts {Ω : State} {regions : List RegionVar} (hnd : regions.Nodup)
    {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : InitExternDag Ω τ A P) :
    (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
      (∀ σ, w.containsSym σ = Bool.false) ∧ absValNoNestedRef w = Bool.true) ∧
    (∀ r σ τ' R, AbsProj.projBorrows σ τ' R ∈ (A r).2 → r ∈ τ.allRegions) ∧
    (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A r).1).sum = 0) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1).sum = 0 ∧
      (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1).sum = 0 ∧
      (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A r).1).sum ≤ 1 ∧
      (∃ τ_c, (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A r).1).sum = 0) ∧
      (∀ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A r).1).sum = 0)) := by
  induction h with
  | symbolic _ =>
    exact ⟨by nofun, by nofun, fun _ => list_sum_zero_of_empty_dag, fun _ =>
      ⟨list_sum_zero_of_empty_dag, list_sum_zero_of_empty_dag,
        by rw [list_sum_zero_of_empty_dag]; exact Nat.zero_le _,
        ⟨.int, list_sum_zero_of_empty_dag⟩,
        fun _ => list_sum_zero_of_empty_dag⟩⟩
  | @pair _ _ A₀ A₁ _ _ _ _ hdisjLoan _ ih₀ ih₁ =>
    have hsumA : ∀ f : Val → Nat,
        (regions.map fun r => listSumCnt f ((A₀ r).1 ++ (A₁ r).1)).sum =
        (regions.map fun r => listSumCnt f (A₀ r).1).sum + (regions.map fun r => listSumCnt f (A₁ r).1).sum :=
      fun f => by rw [← list_sum_add_ns]; congr 1; exact List.map_congr_left fun r _ => listSumCnt_append f _ _
    refine ⟨fun r w hw => (List.mem_append.mp hw).elim (ih₀.1 r w) (ih₁.1 r w),
      fun r σ τ' R hp => (List.mem_append.mp hp).elim
        (fun h => List.mem_append_left _ (ih₀.2.1 r σ τ' R h))
        (fun h => List.mem_append_right _ (ih₁.2.1 r σ τ' R h)),
      fun σ => by rw [hsumA, ih₀.2.2.1 σ, ih₁.2.2.1 σ],
      fun ℓ => ⟨by rw [hsumA, (ih₀.2.2.2 ℓ).1, (ih₁.2.2.2 ℓ).1],
        by rw [hsumA, (ih₀.2.2.2 ℓ).2.1, (ih₁.2.2.2 ℓ).2.1], ?_, ?_,
        fun τ_c => by rw [hsumA, (ih₀.2.2.2 ℓ).2.2.2.2 τ_c, (ih₁.2.2.2 ℓ).2.2.2.2 τ_c]⟩⟩
    · by_cases hc : AbsMapDag.containsLoan A₀ ℓ
      · have hd := (hdisjLoan ℓ (.inl hc)).1
        have hz₁ : (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A₁ r).1).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun _ hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              exact (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun h => hd ⟨r, .inl ⟨w, hw, h⟩⟩)).2.2.1
        rw [hsumA, hz₁, Nat.add_zero]; exact (ih₀.2.2.2 ℓ).2.2.1
      · have hz₀ : (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A₀ r).1).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun _ hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              exact (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun h => hc ⟨r, .inl ⟨w, hw, h⟩⟩)).2.2.1
        rw [hsumA, hz₀, Nat.zero_add]; exact (ih₁.2.2.2 ℓ).2.2.1
    · by_cases hc : AbsMapDag.containsLoan A₀ ℓ
      · have hd := (hdisjLoan ℓ (.inl hc)).1
        obtain ⟨τ_c, hbb₀⟩ := (ih₀.2.2.2 ℓ).2.2.2.1
        have hz₁ : (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A₁ r).1).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun _ hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_c w
              have hcz := (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun h => hd ⟨r, .inl ⟨w, hw, h⟩⟩)).2.2.2
              omega
        exact ⟨τ_c, by rw [hsumA, hbb₀, hz₁]⟩
      · obtain ⟨τ_c, hbb₁⟩ := (ih₁.2.2.2 ℓ).2.2.2.1
        have hz₀ : (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A₀ r).1).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun _ hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_c w
              have hcz := (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun h => hc ⟨r, .inl ⟨w, hw, h⟩⟩)).2.2.2
              omega
        exact ⟨τ_c, by rw [hsumA, hz₀, hbb₁]⟩
  | @shared ρ τ _ _ _ | @sharedOpaque ρ τ _ _ _ _ _ _ =>
    exact ⟨fun r _ hw => by
        dsimp only at hw
        by_cases hr : r == ρ <;> simp only [hr, ↓reduceIte, Bool.false_eq_true, List.mem_singleton, List.not_mem_nil] at hw
        subst hw; exact ⟨rfl, rfl, fun _ => rfl, rfl⟩,
      fun r _ _ _ hp => by dsimp only at hp; by_cases hr : r == ρ <;> simp [hr] at hp,
      fun _ => list_sum_ite_pair_eq_zero_dag rfl,
      fun _ => ⟨list_sum_ite_pair_eq_zero_dag rfl, list_sum_ite_pair_eq_zero_dag rfl,
        list_sum_ite_pair_le_one_dag hnd (Nat.zero_le _),
        ⟨τ, list_sum_ite_pair_eq_zero_dag (by simp [Val.badBorrowShrResTy, EqUpToRegions.refl])⟩,
        fun _ => list_sum_ite_pair_eq_zero_dag (by simp [Val.badLoanShrTy])⟩⟩
  | @sharedUnfold ρ τ ℓ_out A_in _ _ _ _ _ hdisjLoan ih =>
    have hsumA : ∀ f : Val → Nat,
        (regions.map fun r => listSumCnt f ((if r == ρ then [.borrowShr ℓ_out τ] else []) ++ (A_in r).1)).sum =
        (regions.map fun r => listSumCnt f (if r == ρ then [.borrowShr ℓ_out τ] else [])).sum +
        (regions.map fun r => listSumCnt f (A_in r).1).sum :=
      fun f => by rw [← list_sum_add_ns]; congr 1; exact List.map_congr_left fun r _ => listSumCnt_append f _ _
    refine ⟨fun r w hw => (List.mem_append.mp hw).elim
        (fun h => by
          by_cases hr : r == ρ <;> simp only [hr, ↓reduceIte, Bool.false_eq_true, List.mem_singleton, List.not_mem_nil] at h
          subst h; exact ⟨rfl, rfl, fun _ => rfl, rfl⟩)
        (ih.1 r w),
      fun r σ τ' R hp => List.mem_cons_of_mem _ (ih.2.1 r σ τ' R hp),
      fun σ => by rw [hsumA, list_sum_ite_eq_zero_dag' rfl, ih.2.2.1 σ],
      fun ℓ => ⟨by rw [hsumA, list_sum_ite_eq_zero_dag' rfl, (ih.2.2.2 ℓ).1],
        by rw [hsumA, list_sum_ite_eq_zero_dag' rfl, (ih.2.2.2 ℓ).2.1],
        by rw [hsumA, list_sum_ite_eq_zero_dag' rfl, Nat.zero_add]; exact (ih.2.2.2 ℓ).2.2.1,
        ?_,
        fun τ_c => by rw [hsumA, list_sum_ite_eq_zero_dag' (by simp [Val.badLoanShrTy]), (ih.2.2.2 ℓ).2.2.2.2 τ_c]⟩⟩
    by_cases hℓ : ℓ == ℓ_out
    · have hℓ_eq : ℓ = ℓ_out := beq_iff_eq.mp hℓ
      subst hℓ_eq
      have hz_in : (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ) (A_in r).1).sum = 0 :=
        list_sum_eq_zero_iff.mpr fun _ hn => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
          exact list_sum_eq_zero_iff.mpr fun _ hm => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
            have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ w
            have hcz := (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun h => hdisjLoan.1 ⟨r, .inl ⟨w, hw, h⟩⟩)).2.2.2
            omega
      exact ⟨τ, by rw [hsumA, list_sum_ite_eq_zero_dag' (by simp [Val.badBorrowShrResTy, EqUpToRegions.refl]), hz_in]⟩
    · have hne : ℓ ≠ ℓ_out := fun he => hℓ (beq_iff_eq.mpr he)
      obtain ⟨τ_c, hbb_in⟩ := (ih.2.2.2 ℓ).2.2.2.1
      have hw0 : Val.badBorrowShrResTy ℓ τ_c (.borrowShr ℓ_out τ) = 0 := by
        simp [Val.badBorrowShrResTy, beq_false_of_ne hne]
      exact ⟨τ_c, by rw [hsumA, list_sum_ite_eq_zero_dag' hw0, hbb_in]⟩
  | @«mut» ρ _ _ _ _ =>
    exact ⟨fun r _ hw => by
        dsimp only at hw
        by_cases hr : r == ρ <;> simp only [hr, ↓reduceIte, Bool.false_eq_true, List.mem_singleton, List.not_mem_nil] at hw
        subst hw; exact ⟨rfl, rfl, fun _ => rfl, rfl⟩,
      fun r _ _ _ hp => by dsimp only at hp; by_cases hr : r == ρ <;> simp [hr] at hp,
      fun _ => list_sum_ite_pair_eq_zero_dag rfl,
      fun _ => ⟨list_sum_ite_pair_eq_zero_dag rfl, list_sum_ite_pair_eq_zero_dag rfl,
        list_sum_ite_pair_le_one_dag hnd (by simp [Val.countBorrowMut]; split <;> omega),
        ⟨.int, list_sum_ite_pair_eq_zero_dag (by simp [Val.badBorrowShrResTy])⟩,
        fun _ => list_sum_ite_pair_eq_zero_dag (by simp [Val.badLoanShrTy])⟩⟩
  | @refMutNested ρ' τ_in ℓ_out σ_ext _ _ _ _ _ _ =>
    exact ⟨fun _ _ hw => by
        dsimp only at hw; split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
        subst hw; exact ⟨rfl, rfl, fun _ => rfl, rfl⟩,
      fun r _ _ _ hp => by
        dsimp only at hp; split at hp <;> simp only [List.mem_singleton, List.not_mem_nil] at hp
        rename_i hcr; exact List.mem_cons_of_mem _ (Ty.mem_allRegions_of_containsRegion hcr),
      fun _ => list_sum_ite_eq_zero_dag' rfl,
      fun _ => ⟨list_sum_ite_eq_zero_dag' rfl, list_sum_ite_eq_zero_dag' rfl,
        list_sum_ite_fst_le_one_dag hnd (P := fun r => if τ_in.containsRegion r then [.projBorrows σ_ext τ_in [r]] else [])
          (by simp [Val.countBorrowMut]; split <;> omega),
        ⟨.int, list_sum_ite_eq_zero_dag' (by simp [Val.badBorrowShrResTy])⟩,
        fun _ => list_sum_ite_eq_zero_dag' (by simp [Val.badLoanShrTy])⟩⟩
  | @symProj τ σ_ext _ _ _ _ _ =>
    have hfst : ∀ r : RegionVar,
        ((fun ρ => if τ.containsRegion ρ then (([] : List Val), [AbsProj.projBorrows σ_ext τ [ρ]]) else ([], [])) r).1 = [] := fun r => by
      dsimp only; split <;> rfl
    have hz_f : ∀ f : Val → Nat,
        (regions.map fun r => listSumCnt f
          ((fun ρ => if τ.containsRegion ρ then (([] : List Val), [AbsProj.projBorrows σ_ext τ [ρ]]) else ([], [])) r).1).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun _ h => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp h; rw [hfst]; rfl
    refine ⟨(fun r w hw => by rw [hfst] at hw; cases hw), fun r _ _ _ hp => ?_, fun _ => hz_f _,
      fun _ => ⟨hz_f _, hz_f _, by rw [hz_f]; exact Nat.zero_le _, ⟨.int, hz_f _⟩, fun _ => hz_f _⟩⟩
    dsimp only at hp; split at hp <;> simp only [List.mem_singleton, List.not_mem_nil] at hp
    rename_i hcr; exact Ty.mem_allRegions_of_containsRegion hcr

private theorem initExternDagList_wf_counts {Ω : State} {regions : List RegionVar} (hnd : regions.Nodup) :
    ∀ {τs : List Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternDagList Ω τs A P →
      (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ σ, w.containsSym σ = Bool.false) ∧ absValNoNestedRef w = Bool.true) ∧
      (∀ r σ τ' R, AbsProj.projBorrows σ τ' R ∈ (A r).2 → r ∈ τs.flatMap Ty.allRegions) ∧
      (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A r).1).sum = 0) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1).sum = 0 ∧
        (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1).sum = 0 ∧
        (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A r).1).sum ≤ 1 ∧
        (∃ τ_c, (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A r).1).sum = 0) ∧
        (∀ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A r).1).sum = 0))
  | _, _, _, .nil =>
    ⟨by nofun, by nofun, fun _ => list_sum_zero_of_empty_dag, fun _ =>
      ⟨list_sum_zero_of_empty_dag, list_sum_zero_of_empty_dag,
        by rw [list_sum_zero_of_empty_dag]; exact Nat.zero_le _,
        ⟨.int, list_sum_zero_of_empty_dag⟩,
        fun _ => list_sum_zero_of_empty_dag⟩⟩
  | _, _, _, .cons (A_head := A₀) (A_tail := A₁) hhead htail hdisjLoan _ => by
    obtain ⟨hw₀, hr₀, hs₀, hl₀⟩ := initExternDag_wf_counts hnd hhead
    obtain ⟨hw₁, hr₁, hs₁, hl₁⟩ := initExternDagList_wf_counts hnd htail
    have hsumA : ∀ f : Val → Nat,
        (regions.map fun r => listSumCnt f ((A₀ r).1 ++ (A₁ r).1)).sum =
        (regions.map fun r => listSumCnt f (A₀ r).1).sum + (regions.map fun r => listSumCnt f (A₁ r).1).sum :=
      fun f => by rw [← list_sum_add_ns]; congr 1; exact List.map_congr_left fun r _ => listSumCnt_append f _ _
    refine ⟨fun r w hw => (List.mem_append.mp hw).elim (hw₀ r w) (hw₁ r w),
      fun r σ τ' R hp => by
        rw [List.flatMap_cons]
        exact (List.mem_append.mp hp).elim
          (fun h => List.mem_append_left _ (hr₀ r σ τ' R h))
          (fun h => List.mem_append_right _ (hr₁ r σ τ' R h)),
      fun σ => by rw [hsumA, hs₀ σ, hs₁ σ], fun ℓ => ⟨by rw [hsumA, (hl₀ ℓ).1, (hl₁ ℓ).1],
        by rw [hsumA, (hl₀ ℓ).2.1, (hl₁ ℓ).2.1], ?_, ?_,
        fun τ_c => by rw [hsumA, (hl₀ ℓ).2.2.2.2 τ_c, (hl₁ ℓ).2.2.2.2 τ_c]⟩⟩
    · by_cases hc : AbsMapDag.containsLoan A₀ ℓ
      · have hd := (hdisjLoan ℓ (.inl hc)).1
        have hz₁ : (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A₁ r).1).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun _ hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              exact (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun h => hd ⟨r, .inl ⟨w, hw, h⟩⟩)).2.2.1
        rw [hsumA, hz₁]; exact Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (hl₀ ℓ).2.2.1
      · have hz₀ : (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A₀ r).1).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun _ hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              exact (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun h => hc ⟨r, .inl ⟨w, hw, h⟩⟩)).2.2.1
        rw [hsumA, hz₀]; exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (hl₁ ℓ).2.2.1
    · by_cases hc : AbsMapDag.containsLoan A₀ ℓ
      · have hd := (hdisjLoan ℓ (.inl hc)).1
        obtain ⟨τ_c, hbb₀⟩ := (hl₀ ℓ).2.2.2.1
        have hz₁ : (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A₁ r).1).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun _ hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_c w
              have hcz := (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun h => hd ⟨r, .inl ⟨w, hw, h⟩⟩)).2.2.2
              omega
        exact ⟨τ_c, by rw [hsumA, hbb₀, hz₁]⟩
      · obtain ⟨τ_c, hbb₁⟩ := (hl₁ ℓ).2.2.2.1
        have hz₀ : (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A₀ r).1).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun _ hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun _ hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_c w
              have hcz := (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun h => hc ⟨r, .inl ⟨w, hw, h⟩⟩)).2.2.2
              omega
        exact ⟨τ_c, by rw [hsumA, hz₀, hbb₁]⟩

private theorem buildDagAbsList_absSumCnt (f : Val → Nat)
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar))
    (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool) :
    absSumCnt f (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      (fun _ => []) pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr) =
    (regions.map fun r => listSumCnt f (mainVals r)).sum := by
  dsimp only [absSumCnt, buildDagAbsList]
  have go_flat : ∀ (rs : List RegionVar) (g : RegionVar → List RegionAbs),
      ((rs.flatMap g).map fun A => listSumCnt f A.vals).sum =
      (rs.map fun r => ((g r).map fun A => listSumCnt f A.vals).sum).sum := by
    intro rs g; induction rs with
    | nil => simp
    | cons r rs ih => rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
  rw [go_flat]
  congr 1; exact List.map_congr_left fun r _ => by
    by_cases hni : nestedInner.contains r = Bool.true <;>
      simp only [hni, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, listSumCnt, Nat.zero_add, Nat.add_zero]

theorem initSymDag_bindVars_lookup? {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSymDag fd absIds A_ext paramVals Ω₀) {x : LLBC.Var} {v : Val}
    (hmem : (x, v) ∈ (fd.params.map Prod.fst).zip paramVals) :
    Ω₀ (.var x) = some v := by
  have hlen : (fd.params.map Prod.fst).length = paramVals.length := by
    rw [List.length_map, InitSymDag.params_length hinit]
  have hnd := InitSymDag.nodup_vars hinit
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
  rcases hnd with ⟨⟨hret_p, hret_l⟩, hp_nd, _, hdisj_pl⟩
  have hx_p : x ∈ fd.params.map Prod.fst := (List.of_mem_zip hmem).1
  have hx_ret : x ≠ fd.retVar := fun h => hret_p (h ▸ hx_p)
  have hx_l : x ∉ fd.locals.map Prod.fst := fun h => hdisj_pl x hx_p x h rfl
  have hne_ret : (Ident.var x == Ident.var fd.retVar) = Bool.false :=
    beq_false_of_ne (fun h => hx_ret (by injection h))
  cases hinit
  simp only [FunDecl.initSymState, State.pushAbsList_apply, State.set_apply, hne_ret,
    Bool.false_eq_true, ↓reduceIte]
  rw [State.bindBotVars_apply_of_not_mem _ _ (fun q hq h =>
    hx_l (by cases h; exact List.mem_map_of_mem hq))]
  refine State.bindVars_apply_mem _ _ ?_ hmem
  have go : ∀ (xs : List Var) (ys : List Val), xs.length = ys.length → (xs.zip ys).map Prod.fst = xs := by
    intro xs; induction xs with
    | nil => intro ys h; cases ys <;> simp_all
    | cons x' xs' ih =>
      intro ys h; cases ys with
      | nil => simp at h
      | cons y' ys' => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (x' :: ·) (ih ys' (Nat.succ.inj h))
  rw [go _ _ hlen]; exact hp_nd

theorem InitSymDag.partialWF_and_loanShr {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSymDag fd absIds A_ext paramVals Ω₀) :
    PartialStateWF Ω₀ ∧ Ω₀.UniqueLoanShr ∧ Ω₀.LoanShrClean := by
  have hspec := InitSymDag.abs_spec hinit
  cases hinit with
  | @mk pipeIds A_out_params P_ext P_out_params _ A_in staticId hdag hself hlenAbs hlenPipe hnodupAbs
      hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hwsDag
      hstaticDisj hnoStaticReg hparamShape =>
    have hlen_p : paramVals.length = fd.params.length := by
      have := hparams.length_eq; simp only [List.length_map] at this; exact this
    have hnd_st : (staticRegion :: fd.regions).Nodup :=
      nodup_static_cons_regions hnodupRegions hnoStaticReg
    obtain ⟨amo, zero⟩ := amo_and_zero_helpers_dag (A_in := A_in) hlen_p hnodupVars
    obtain ⟨⟨hv_ok, hAo_ok, hz_p⟩, hsym_p, hl_p⟩ := projOutputDagList_wf_counts hnd_st hparams
    obtain ⟨hAe_ok, _, hsym_e, hl_e⟩ := initExternDagList_wf_counts hnodupRegions hext
    have habs_cnt : ∀ f : Val → Nat,
        absSumCnt f (fd.initSymState paramVals A_in).abs =
        (fd.regions.map fun r => listSumCnt f (A_ext r).1).sum +
        ((staticRegion :: fd.regions).map fun r => listSumCnt f (A_out_params r).1).sum := fun f => by
      have hsplit_app : absSumCnt f (fd.initSymState paramVals A_in).abs =
          absSumCnt f (buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
            fd.outerRegionsOfInnerDag fd.outlives
            (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
            (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
            (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) +
          absSumCnt f (mkStaticOutAbs staticId (A_out_params staticRegion).1) := by
        dsimp only [absSumCnt]
        rw [FunDecl.initSymState_abs, hA_in, List.map_append, List.sum_append]
      rw [hsplit_app, buildDagAbsList_absSumCnt, absSumCnt_mkStaticOutAbs_static]
      have hmain_split : (fd.regions.map fun r => listSumCnt f ((A_ext r).1 ++ (A_out_params r).1)).sum =
          (fd.regions.map fun r => listSumCnt f (A_ext r).1).sum +
          (fd.regions.map fun r => listSumCnt f (A_out_params r).1).sum := by
        rw [← list_sum_add_ns]
        congr 1; exact List.map_congr_left fun r _ => listSumCnt_append f _ _
      rw [hmain_split, List.map_cons, List.sum_cons]
      omega
    have hz_vs : ∀ {ℓ : Loan}, (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false →
        ∀ f : Val → Nat, (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        listSumCnt f paramVals = 0 := fun ha f hf =>
      list_sum_eq_zero_iff.mpr fun _ hm => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        exact hf w (Bool.eq_false_iff.mpr fun hc => by
          have := List.any_eq_true.mpr ⟨w, hw, hc⟩; rw [ha] at this; cases this)
    have hz_abs_rs : ∀ (rs : List RegionVar) {A : RegionVar → List Val × List AbsProj} {ℓ : Loan},
        ¬ AbsMapDag.containsLoan A ℓ →
        ∀ f : Val → Nat, (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        (rs.map fun r => listSumCnt f (A r).1).sum = 0 := fun rs {_ _} hnot f hf =>
      list_sum_eq_zero_iff.mpr fun _ hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, .inl ⟨w, hw, hc⟩⟩)
    have hz_abs : ∀ {A : RegionVar → List Val × List AbsProj} {ℓ : Loan},
        ¬ AbsMapDag.containsLoan A ℓ →
        ∀ f : Val → Nat, (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        (fd.regions.map fun r => listSumCnt f (A r).1).sum = 0 := hz_abs_rs fd.regions
    have hz_abs_out : ∀ {A : RegionVar → List Val × List AbsProj} {ℓ : Loan},
        ¬ AbsMapDag.containsLoan A ℓ →
        ∀ f : Val → Nat, (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        ((staticRegion :: fd.regions).map fun r => listSumCnt f (A r).1).sum = 0 :=
      hz_abs_rs (staticRegion :: fd.regions)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · -- allUniqueAbs
      exact hspec.2.1
    · -- noMixedLoans
      intro ℓ
      obtain ⟨_, hls_p, _, hmix_p, _, _, _, _⟩ := hl_p ℓ
      have hls_e := (hl_e ℓ).2.1
      have hvs_ls_z : listSumCnt (Val.countLoanShr ℓ) paramVals = 0 :=
        list_sum_eq_zero_iff.mpr fun _ hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact ((hz_p ℓ).1 w hw).1
      intro h1
      have hls_sum : 1 ≤ absSumCnt (Val.countLoanShr ℓ) (fd.initSymState paramVals A_in).abs := by
        rcases h1 with ⟨id, v, hg, hpos⟩ | ⟨A, hA, hcA⟩
        · exfalso; rcases initSymState_env_lookup_cases_dag hnodupVars hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
          · cases hpos
          · have := Val.containsLoanShr_iff_countLoanShr_pos.mp hpos
            have := ((hz_p ℓ).1 _ (List.of_mem_zip hm).2).1; omega
        · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcA
          obtain ⟨w, hw, hcw⟩ := hcA
          have := Val.containsLoanShr_iff_countLoanShr_pos.mp hcw
          exact Nat.le_trans this (Nat.le_trans (listSumCnt_mem_le_ns hw) (absSumCnt_mem_le_ns hA))
      rw [habs_cnt, hls_e, Nat.zero_add] at hls_sum
      have ⟨hAp_lm, hvs_bm⟩ := hmix_p hls_sum
      have hlm_z : listSumCnt (Val.countLoanMut ℓ) paramVals = 0 :=
        list_sum_eq_zero_iff.mpr fun _ hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact ((hz_p ℓ).1 w hw).2
      have hbm_z : ((staticRegion :: fd.regions).map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_out_params r).1).sum = 0 :=
        (hz_p ℓ).2
      have hlm0 := zero (Val.countLoanMut ℓ) (fun _ => rfl) hlm_z (by rw [habs_cnt, (hl_e ℓ).1, hAp_lm])
      have hbm0 : (∀ id v, (fd.initSymState paramVals A_in) id = some v → v.countBorrowMut ℓ = 0) ∧
          absSumCnt (Val.countBorrowMut ℓ) (fd.initSymState paramVals A_in).abs = 0 := by
        by_cases hc_e : AbsMapDag.containsLoan A_ext ℓ
        · obtain ⟨hvs_nl, _, _⟩ := hdisjExtParams ℓ (.inl hc_e)
          exfalso
          have hex : ∃ r w, w ∈ (A_out_params r).1 ∧ w.containsLoan ℓ = Bool.true :=
            Classical.byContradiction fun hn => by
              have hzA : ((staticRegion :: fd.regions).map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out_params r).1).sum = 0 :=
                list_sum_eq_zero_iff.mpr fun _ hn1 => by
                  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn1
                  exact list_sum_eq_zero_iff.mpr fun _ hm => by
                    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
                    exact (val_counts_zero_of_containsLoan_false (Bool.eq_false_iff.mpr fun hc => hn ⟨r, w, hw, hc⟩)).2.1
              omega
          obtain ⟨r, w, hw, hcw⟩ := hex
          exact (hdisjExtParams ℓ (.inl hc_e)).2.1 ⟨r, .inl ⟨w, hw, hcw⟩⟩
        · have hzAe_bm := hz_abs hc_e (Val.countBorrowMut ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1
          exact zero (Val.countBorrowMut ℓ) (fun _ => rfl) hvs_bm (by rw [habs_cnt, hzAe_bm, hbm_z])
      exact ⟨by
          intro hlm
          rcases hlm with ⟨id, v, hg, hpos⟩ | ⟨A, hA, hcA⟩
          · have := Val.containsLoanMut_iff_countLoanMut_pos.mp hpos; have := hlm0.1 id v hg; omega
          · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcA
            obtain ⟨w, hw, hcw⟩ := hcA
            have := Val.containsLoanMut_iff_countLoanMut_pos.mp hcw
            have := Nat.le_trans this (Nat.le_trans (listSumCnt_mem_le_ns hw) (absSumCnt_mem_le_ns hA))
            have := hlm0.2; omega,
        by
          intro hbm
          rcases hbm with ⟨id, v, hg, hpos⟩ | ⟨A, hA, hcA⟩
          · have := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hpos; have := hbm0.1 id v hg; omega
          · simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hcA
            obtain ⟨w, hw, hcw⟩ := hcA
            have := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hcw
            have := Nat.le_trans this (Nat.le_trans (listSumCnt_mem_le_ns hw) (absSumCnt_mem_le_ns hA))
            have := hbm0.2; omega⟩
    · -- uniqueSym
      intro σ
      exact atMostOneSym_iff.mpr (amo (Val.countSym σ) (fun _ => rfl) (by rw [habs_cnt, hsym_e σ, Nat.zero_add]; exact hsym_p σ))
    · -- uniqueLoanMut
      intro ℓ
      have hvs_lm_z : listSumCnt (Val.countLoanMut ℓ) paramVals = 0 :=
        list_sum_eq_zero_iff.mpr fun _ hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact ((hz_p ℓ).1 w hw).2
      exact atMostOneLoanMut_iff.mpr (amo (Val.countLoanMut ℓ) (fun _ => rfl) (by
        rw [hvs_lm_z, habs_cnt, (hl_e ℓ).1, Nat.zero_add, Nat.zero_add]; exact (hl_p ℓ).1))
    · -- uniqueBorrowMut
      intro ℓ
      refine atMostOneBorrowMut_iff.mpr (amo (Val.countBorrowMut ℓ) (fun _ => rfl) ?_)
      rw [habs_cnt, (hz_p ℓ).2, Nat.add_zero]
      by_cases hc_e : AbsMapDag.containsLoan A_ext ℓ
      · obtain ⟨hvs_nl, _, _⟩ := hdisjExtParams ℓ (.inl hc_e)
        rw [hz_vs hvs_nl _ fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1, Nat.zero_add]
        exact (hl_e ℓ).2.2.1
      · have hzAe_bm := hz_abs hc_e (Val.countBorrowMut ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1
        rw [hzAe_bm, Nat.add_zero]; exact (hl_p ℓ).2.2.1
    · -- noStackedLoanShr
      refine ⟨fun id v hg => ?_, fun A hA v hw => ?_⟩
      · rcases initSymState_env_lookup_cases_dag hnodupVars hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
        · rfl
        · exact (hv_ok v (List.of_mem_zip hm).2).1
      · rw [FunDecl.initSymState_abs, hA_in] at hA
        rcases List.mem_append.mp hA with hAm | hAs
        · rcases buildDagAbsList_mem_cases hAm with ⟨r, _, _, rfl⟩ | ⟨r, _, rfl⟩
          · cases hw
          · exact (List.mem_append.mp hw).elim (fun h1 => (hAe_ok r v h1).1) (fun h2 => (hAo_ok r v h2).1)
        · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
          exact (hAo_ok staticRegion v hw).1
    · -- envIsEnvVal
      intro id v hg
      rcases initSymState_env_lookup_cases_dag hnodupVars hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
      · rfl
      · exact (hv_ok v (List.of_mem_zip hm).2).2.1
    · -- sharedLoansTyped
      intro ℓ
      obtain ⟨_, _, _, _, τ_c, hbb_p, hbbA_p, hbl_p⟩ := hl_p ℓ
      obtain ⟨hlm_e, hls_e, _, ⟨τ_e, hbb_e⟩, hbl_e_fn⟩ := hl_e ℓ
      have hbl_v_any : ∀ τ_r, listSumCnt (Val.badLoanShrTy ℓ τ_r) paramVals = 0 := fun τ_r =>
        list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          have := Val.badLoanShrTy_le_countLoanShr ℓ τ_r w
          have := ((hz_p ℓ).1 w hw).1; omega
      by_cases hc_e : AbsMapDag.containsLoan A_ext ℓ
      · obtain ⟨hvs_nl, hAp_nl, _⟩ := hdisjExtParams ℓ (.inl hc_e)
        exact ⟨τ_e,
          zero _ (fun _ => rfl) (hbl_v_any τ_e) (by
            rw [habs_cnt, hbl_e_fn τ_e, hz_abs_out hAp_nl _ fun w hw => by
              have := Val.badLoanShrTy_le_countLoanShr ℓ τ_e w
              have := (val_counts_zero_of_containsLoan_false hw).2.1; omega]),
          zero _ (fun _ => rfl) (hz_vs hvs_nl _ fun w hw => by
            have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_e w
            have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega)
            (by rw [habs_cnt, hbb_e, hz_abs_out hAp_nl _ fun w hw => by
              have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_e w
              have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega])⟩
      · exact ⟨τ_c,
          zero _ (fun _ => rfl) (hbl_v_any τ_c) (by rw [habs_cnt, hbl_e_fn τ_c, hbl_p]),
          zero _ (fun _ => rfl) hbb_p (by rw [habs_cnt, hz_abs hc_e _ (fun w hw => by
            have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_c w
            have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega), hbbA_p])⟩
    · -- UniqueLoanShr
      intro ℓ
      have hvs_ls_z : listSumCnt (Val.countLoanShr ℓ) paramVals = 0 :=
        list_sum_eq_zero_iff.mpr fun _ hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact ((hz_p ℓ).1 w hw).1
      exact amo (Val.countLoanShr ℓ) (fun _ => rfl) (by
        rw [hvs_ls_z, habs_cnt, (hl_e ℓ).2.1, Nat.zero_add, Nat.zero_add]; exact (hl_p ℓ).2.1)
    · -- LoanShrClean
      refine zero Val.badLoanShrClean (fun _ => rfl)
        (list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact (hv_ok w hw).2.2)
        (by
          rw [habs_cnt]
          have h1 : (fd.regions.map fun r => listSumCnt Val.badLoanShrClean (A_ext r).1).sum = 0 :=
            list_sum_eq_zero_iff.mpr fun _ hn => by
              obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
              exact list_sum_eq_zero_iff.mpr fun _ hm => by
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact (hAe_ok r w hw).2.1
          have h2 : ((staticRegion :: fd.regions).map fun r => listSumCnt Val.badLoanShrClean (A_out_params r).1).sum = 0 :=
            list_sum_eq_zero_iff.mpr fun _ hn => by
              obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
              exact list_sum_eq_zero_iff.mpr fun _ hm => by
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact (hAo_ok r w hw).2
          rw [h1, h2])

theorem InitSymDag.stateProjWF {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs} {staticId : AbsId}
    (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false)
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hnodupAbs : (absIds ++ pipeIds).Nodup)
    (hext : InitExternDagList State.empty (fd.params.map Prod.snd) A_ext P_ext)
    (hparams : ProjOutputDagList State.empty (fd.params.map Prod.snd) paramVals A_out_params P_out_params)
    (hdisjExtParams : ∀ ℓ, (AbsMapDag.containsLoan A_ext ℓ ∨ PipeProjMapDag.containsLoan P_ext ℓ) →
      (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧
        ¬ AbsMapDag.containsLoan A_out_params ℓ ∧ ¬ PipeProjMapDag.containsLoan P_out_params ℓ)
    (hdisjExtParamsSym : ∀ σ, (AbsMapDag.containsSym A_ext σ ∨ PipeProjMapDag.containsSym P_ext σ) →
      (paramVals.any (fun v => v.containsSym σ)) = Bool.false ∧
        ¬ AbsMapDag.containsSym A_out_params σ ∧ ¬ PipeProjMapDag.containsSym P_out_params σ)
    (hA_in : A_in = buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
      fd.outerRegionsOfInnerDag fd.outlives (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    (hnodupRegions : fd.regions.Nodup)
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true)
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag fd.params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs) :
    StateProjWF (fd.initSymState paramVals A_in) := by
  have h_init : InitSymDag fd absIds A_ext paramVals (fd.initSymState paramVals A_in) :=
    .mk hdag hself hlenAbs hlenPipe hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars hnodupRegions hwsDag hstaticDisj hnoStaticReg hparamShape
  obtain ⟨hpwf, _, _⟩ := InitSymDag.partialWF_and_loanShr h_init
  have hsbf := projOutputDagList_symB_facts hparams
  have hno_sym_ext := (initExternDagList_wf_counts hnodupRegions hext).1
  have hsym_count_le1 : ∀ σ, (fd.initSymState paramVals A_in).AtMostOneSym σ := hpwf.uniqueSym
  have hloan_ty_eq : ∀ (A : RegionAbs) (σ : SymId) (τ τ' : Ty) (R : List RegionVar),
      A ∈ (fd.initSymState paramVals A_in).abs →
      StateSymBType (fd.initSymState paramVals A_in) σ τ →
      AbsProj.projLoans σ τ' R ∈ A.projs → τ' = τ := by
    intro A σ τ τ' R hA hsb hpl
    have hr_o : ∃ r, AbsProj.projLoans σ τ' R ∈ (A_out_params r).2 := by
      rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · rcases buildDagAbsList_mem_cases hAm with ⟨r, _, _, rfl⟩ | ⟨r, _, rfl⟩
        · rcases List.mem_append.mp hpl with h1 | h2
          · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
          · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2; cases heq
        · rcases List.mem_append.mp hpl with h1 | h2
          · rw [hb.ext_projs_eq r] at h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
          · exact ⟨r, h2⟩
      · rw [(mem_mkStaticOutAbs_absId hAs).2.2.2] at hpl; cases hpl
    obtain ⟨r, hpl_o⟩ := hr_o
    obtain ⟨v_p, hv_p, hcb_p⟩ := hsbf.2.2 r σ τ' R hpl_o
    have hlen_p2 : fd.params.length = paramVals.length := (InitSymDag.params_length h_init).symm
    have hlen_p : (fd.params.map Prod.fst).length = paramVals.length := by rw [List.length_map, hlen_p2]
    obtain ⟨idx, hidx, hv_idx⟩ := List.getElem_of_mem hv_p
    have hidx' : idx < (fd.params.map Prod.fst).length := hlen_p ▸ hidx
    have hzm : ((fd.params.map Prod.fst)[idx], paramVals[idx]) ∈ (fd.params.map Prod.fst).zip paramVals := by
      have := List.getElem_mem (l := (fd.params.map Prod.fst).zip paramVals) (n := idx)
        (by simp [List.length_zip, hlen_p2]; exact hidx)
      simpa [List.getElem_zip] using this
    have hlook_p : (fd.initSymState paramVals A_in) (.var (fd.params.map Prod.fst)[idx]) = some v_p := by
      rw [← hv_idx]; exact initSymDag_bindVars_lookup? h_init hzm
    have hcs_p : 1 ≤ v_p.countSym σ := Val.containsSym_iff_countSym_pos.mp
      (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_dag hcb_p))
    have hamo := atMostOneSym_iff.mp (hsym_count_le1 σ)
    rcases hsb with ⟨id', v', hg', hcb'⟩ | ⟨B', hB', w', hw', hcb'⟩
    · have hcs' : 1 ≤ v'.countSym σ := Val.containsSym_iff_countSym_pos.mp
        (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_dag hcb'))
      have hid_eq : id' = .var (fd.params.map Prod.fst)[idx] :=
        Classical.byContradiction fun hne' => by have := hamo.2.1 _ _ _ _ hne' hg' hlook_p hcs'; omega
      subst hid_eq; rw [hlook_p] at hg'; cases hg'
      exact valContainsSymBWithTy_unique_dag (hamo.1 _ _ hlook_p) hcb_p hcb'
    · exfalso; apply hamo.2.2.2
      have hpos := Val.containsSym_iff_countSym_pos.mp
        (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_dag hcb'))
      exact ⟨⟨_, _, hlook_p, hcs_p⟩,
        Nat.le_trans hpos (Nat.le_trans (listSumCnt_mem_le_ns hw') (absSumCnt_mem_le_ns hB'))⟩
  refine ⟨?_, ?_, ?_,
    fun A hA σ τ hsb τ' R hpl => (hloan_ty_eq A σ τ τ' R hA hsb hpl) ▸ EqUpToRegions.refl _,
    fun A hA σ τ hsb τ' R hpl => (hloan_ty_eq A σ τ τ' R hA hsb hpl) ▸ tyRefRegionsMatch_refl R _,
    ?_, ?_⟩
  · -- inSlotNodup
    have hout_lm_nodup : ∀ r,
        (∀ ℓ, listSumCnt (Val.countLoanMut ℓ) (A_out_params r).1 ≤ 1) →
        (((A_out_params r).1.flatMap Val.activeLoansMutData).map
          (fun p => (SlotKey.loan p.1, p.2))).Nodup := fun r hlm_le => by
      have hout_vals : ∀ w ∈ (A_out_params r).1,
          (w.activeLoansMutData = [] ∧ ∀ ℓ', w.countLoanMut ℓ' = 0) ∨ (∃ ℓ τ', w = .loanMut ℓ τ') := fun w hw => by
        rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
        · refine .inl ?_
          have hm := hb.shr_match e he
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
          · rw [hm.1]; cases htb : e.τ.hasBorrows <;>
              exact ⟨by simp [Val.mkSym, htb, Val.activeLoansMutData], fun _ => by simp [Val.mkSym, htb, Val.countLoanMut]⟩
          · exact ⟨by simp [Val.activeLoansMutData, hm.2.2.2.2.valProps.2.2.1],
              fun ℓ' => by simp [Val.countLoanMut, hm.2.2.2.2.valProps.2.1 ℓ']⟩
        · exact .inr ⟨_, _, rfl⟩
      generalize (A_out_params r).1 = out_ws at hlm_le hout_vals
      induction out_ws with
      | nil => simp
      | cons w ws ih =>
        have hih := ih (fun ℓ => Nat.le_trans (Nat.le_add_left _ _) (by simpa [listSumCnt] using hlm_le ℓ))
          (fun u hu => hout_vals u (.tail _ hu))
        rcases hout_vals w (.head _) with ⟨hw_emp, _⟩ | ⟨ℓ₀, τ₀, rfl⟩
        · simp [List.flatMap_cons, hw_emp, hih]
        · simp only [List.flatMap_cons, Val.activeLoansMutData, List.singleton_append, List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, hih⟩
          obtain ⟨⟨ℓ', τ''⟩, hm', heq⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq, SlotKey.loan.injEq] at heq; obtain ⟨rfl, _⟩ := heq
          obtain ⟨u, hu, hum⟩ := List.mem_flatMap.mp hm'
          have huc : 1 ≤ u.countLoanMut ℓ' := by
            rcases hout_vals u (.tail _ hu) with ⟨hu_emp, _⟩ | ⟨_, _, rfl⟩
            · simp [hu_emp] at hum
            · simp only [Val.activeLoansMutData, List.mem_singleton] at hum; cases hum; simp [Val.countLoanMut]
          have hle := hlm_le ℓ'; have hus := Nat.le_trans huc (listSumCnt_mem_le_ns hu)
          dsimp only [listSumCnt] at hle hus
          simp only [List.map_cons, List.sum_cons, Val.countLoanMut, beq_self_eq_true, ↓reduceIte] at hle; omega
    intro A hA
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildDagAbsList_mem_cases hAm with ⟨r, _, _, rfl⟩ | ⟨r, hr, rfl⟩
      · have hp_nil : (P_ext r ++ P_out_params r).filterMap AbsProj.projLoansSlotData? = [] :=
          List.filterMap_eq_nil_iff.mpr fun p hp_m => by
            rcases List.mem_append.mp hp_m with h1 | h2
            · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
            · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
        simp [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData, hp_nil]
      · dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
        have hlm_e : (A_ext r).1.flatMap Val.activeLoansMutData = [] :=
          List.flatMap_eq_nil_iff.mpr fun w hw => by
            rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        have hpl_e : (A_ext r).2.filterMap AbsProj.projLoansSlotData? = [] :=
          List.filterMap_eq_nil_iff.mpr fun p hp_m => by
            rw [hb.ext_projs_eq r] at hp_m; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp_m; rfl
        rw [List.flatMap_append, hlm_e, List.nil_append, List.filterMap_append, hpl_e, List.nil_append, List.nodup_append]
        refine ⟨hout_lm_nodup r fun ℓ => ?_, ?_, ?_⟩
        · have hmemA := buildDagAbsList_mem_main
            (regions := fd.regions) (nestedInner := fd.nestedInnerRegionsDag)
            (absIds := absIds) (pipeIds := pipeIds)
            (outerOf := fd.outerRegionsOfInnerDag) (outlives := fd.outlives)
            (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
            (mainVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
            (mainProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
            (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
            (noPureShr := fd.hasNonStaticMutSignature || !fd.isPureShrCallee) hr
          have hmemA' := List.mem_append_left (mkStaticOutAbs staticId (A_out_params staticRegion).1) hmemA
          rw [← hA_in, ← FunDecl.initSymState_abs (fd := fd) (paramVals := paramVals) (A_in := A_in)] at hmemA'
          have hamo := (atMostOneLoanMut_iff.mp (hpwf.uniqueLoanMut ℓ)).2.2.1
          have hleA := absSumCnt_mem_le_ns (f := Val.countLoanMut ℓ) hmemA'
          change listSumCnt (Val.countLoanMut ℓ) ((A_ext r).1 ++ (A_out_params r).1) ≤ _ at hleA
          rw [listSumCnt_append] at hleA; omega
        · rw [hb.out_projs_eq r]
          have hnd_filt : ((symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map InitSymBLeafDag.σ).Nodup :=
            (List.Sublist.map InitSymBLeafDag.σ List.filter_sublist).nodup hb.symBs_nodup
          clear hlm_e hpl_e hno_sym_ext hsbf hout_lm_nodup
          generalize symBs.filter (fun b => b.isOwned && b.τ.containsRegion r) = bs at hnd_filt
          induction bs with
          | nil => simp
          | cons b bs ih =>
            rw [List.map_cons, List.nodup_cons] at hnd_filt
            simp only [List.map_cons, List.filterMap_cons, AbsProj.projLoansSlotData?]
            cases giveBackDataTy? [r] b.τ with
            | none => exact ih hnd_filt.2
            | some _ =>
              simp only [Option.map_some, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hnd_filt.2⟩
              obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hm
              obtain ⟨b', hb'_m, rfl⟩ := List.mem_map.mp hp_m
              simp only [AbsProj.projLoansSlotData?] at hp_d
              obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hp_d
              simp only [Prod.mk.injEq, SlotKey.symProj.injEq] at heq
              exact hnd_filt.1 (heq.1.1 ▸ List.mem_map_of_mem hb'_m)
        · intro x hx y hy heq
          obtain ⟨⟨ℓ, τ_l⟩, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hy
          rw [hb.out_projs_eq r] at hp_m; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp_m
          simp only [AbsProj.projLoansSlotData?] at hp_d
          obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hp_d; cases heq
    · obtain ⟨_, _, hvals_s, hprojs_s⟩ := mem_mkStaticOutAbs_absId hAs
      dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
      rw [hvals_s, hprojs_s, List.filterMap_nil, List.append_nil]
      refine hout_lm_nodup staticRegion fun ℓ => ?_
      have hamo := (atMostOneLoanMut_iff.mp (hpwf.uniqueLoanMut ℓ)).2.2.1
      have hleA := absSumCnt_mem_le_ns (f := Val.countLoanMut ℓ)
        (show A ∈ (fd.initSymState paramVals A_in).abs by
          rw [FunDecl.initSymState_abs, hA_in]; exact List.mem_append_right _ hAs)
      rw [hvals_s] at hleA
      exact Nat.le_trans hleA hamo
  · -- outSlotNodup
    have hbm_out_nil : ∀ r, (A_out_params r).1.flatMap Val.activeBorrowsMutData = [] :=
      fun r => List.flatMap_eq_nil_iff.mpr fun w hw => by
        rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hm := hb.shr_match e he
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
          · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.activeBorrowsMutData]
          · simp [Val.activeBorrowsMutData, hm.2.2.2.2.valProps.2.2.2.1]
        · rfl
    intro A hA
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildDagAbsList_mem_cases hAm with ⟨r, _, _, rfl⟩ | ⟨r, hr, rfl⟩
      · have hp_nil : (P_ext r ++ P_out_params r).filterMap AbsProj.projBorrowsSlotData? = [] :=
          List.filterMap_eq_nil_iff.mpr fun p hp_m => by
            rcases List.mem_append.mp hp_m with h1 | h2
            · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
            · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
        simp [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData, hp_nil]
      · dsimp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData]
        have hbm_o : (A_out_params r).1.flatMap Val.activeBorrowsMutData = [] := hbm_out_nil r
        have hpb_o : (A_out_params r).2.filterMap AbsProj.projBorrowsSlotData? = [] :=
          List.filterMap_eq_nil_iff.mpr fun p hp_m => by
            rw [hb.out_projs_eq r] at hp_m; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp_m; rfl
        rw [List.flatMap_append, hbm_o, List.append_nil, List.filterMap_append, hpb_o, List.append_nil, List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · have hbm_le : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) (A_ext r).1 ≤ 1 := fun ℓ => by
            have hmemA := buildDagAbsList_mem_main
              (regions := fd.regions) (nestedInner := fd.nestedInnerRegionsDag)
              (absIds := absIds) (pipeIds := pipeIds)
              (outerOf := fd.outerRegionsOfInnerDag) (outlives := fd.outlives)
              (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
              (mainVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
              (mainProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
              (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
              (noPureShr := fd.hasNonStaticMutSignature || !fd.isPureShrCallee) hr
            have hmemA' := List.mem_append_left (mkStaticOutAbs staticId (A_out_params staticRegion).1) hmemA
            rw [← hA_in, ← FunDecl.initSymState_abs (fd := fd) (paramVals := paramVals) (A_in := A_in)] at hmemA'
            have hamo := (atMostOneBorrowMut_iff.mp (hpwf.uniqueBorrowMut ℓ)).2.2.1
            have hleA := absSumCnt_mem_le_ns (f := Val.countBorrowMut ℓ) hmemA'
            change listSumCnt (Val.countBorrowMut ℓ) ((A_ext r).1 ++ (A_out_params r).1) ≤ _ at hleA
            rw [listSumCnt_append] at hleA; omega
          have hext_vals : ∀ w ∈ (A_ext r).1,
              (∃ ℓ τ', w = .borrowShr ℓ τ') ∨ (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) := fun w hw => by
            rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
            · exact .inl ⟨_, _, rfl⟩
            · exact .inr ⟨_, _, rfl⟩
          clear hbm_o hpb_o hno_sym_ext hsbf hbm_out_nil
          generalize (A_ext r).1 = ext_ws at hbm_le hext_vals
          induction ext_ws with
          | nil => simp
          | cons w ws ih =>
            have hih := ih (fun ℓ => Nat.le_trans (Nat.le_add_left _ _) (by simpa [listSumCnt] using hbm_le ℓ))
              (fun u hu => hext_vals u (.tail _ hu))
            rcases hext_vals w (.head _) with ⟨_, _, rfl⟩ | ⟨ℓ₀, τ₀, rfl⟩
            · simp [List.flatMap_cons, Val.activeBorrowsMutData, hih]
            · simp only [List.flatMap_cons, Val.activeBorrowsMutData, Val.ty, List.singleton_append,
                List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, hih⟩
              obtain ⟨⟨ℓ', τ''⟩, hm', heq⟩ := List.mem_map.mp hm
              simp only [Prod.mk.injEq, SlotKey.loan.injEq] at heq; obtain ⟨rfl, _⟩ := heq
              obtain ⟨u, hu, hum⟩ := List.mem_flatMap.mp hm'
              have huc : 1 ≤ u.countBorrowMut ℓ' := by
                rcases hext_vals u (.tail _ hu) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                · simp [Val.activeBorrowsMutData] at hum
                · simp only [Val.activeBorrowsMutData, List.mem_singleton] at hum; cases hum; simp [Val.countBorrowMut]
              have hle := hbm_le ℓ'; have hus := Nat.le_trans huc (listSumCnt_mem_le_ns hu)
              dsimp only [listSumCnt] at hle hus
              simp only [List.map_cons, List.sum_cons, Val.countBorrowMut, beq_self_eq_true, ↓reduceIte] at hle; omega
        · rw [hb.ext_projs_eq r]
          have hnd_filt : ((symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map InitSymBLeafDag.σ_ext).Nodup := by
            have hsub_f : ∀ (xs : List InitSymBLeafDag),
                (xs.filter fun b => b.isOwned && b.τ.containsRegion r).Sublist (xs.filter InitSymBLeafDag.isOwned) := by
              intro xs; induction xs with
              | nil => simp
              | cons b bs ihs =>
                cases h1 : b.isOwned <;> cases h2 : b.τ.containsRegion r <;>
                  simp only [List.filter_cons, h1, h2, Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
                · exact ihs
                · exact ihs
                · exact .cons _ ihs
                · exact .cons_cons _ ihs
            exact ((hsub_f symBs).map InitSymBLeafDag.σ_ext).nodup hb.symBs_ext_nodup
          clear hbm_o hpb_o hno_sym_ext hsbf hbm_out_nil
          generalize symBs.filter (fun b => b.isOwned && b.τ.containsRegion r) = bs at hnd_filt
          induction bs with
          | nil => simp
          | cons b bs ih =>
            rw [List.map_cons, List.nodup_cons] at hnd_filt
            simp only [List.map_cons, List.filterMap_cons, AbsProj.projBorrowsSlotData?]
            cases giveBackDataTy? [r] b.τ with
            | none => exact ih hnd_filt.2
            | some _ =>
              simp only [Option.map_some, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hnd_filt.2⟩
              obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hm
              obtain ⟨b', hb'_m, rfl⟩ := List.mem_map.mp hp_m
              simp only [AbsProj.projBorrowsSlotData?] at hp_d
              obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hp_d
              simp only [Prod.mk.injEq, SlotKey.symProj.injEq] at heq
              exact hnd_filt.1 (heq.1.1 ▸ List.mem_map_of_mem hb'_m)
        · intro x hx y hy heq
          obtain ⟨⟨ℓ, τ_l⟩, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hy
          rw [hb.ext_projs_eq r] at hp_m; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp_m
          simp only [AbsProj.projBorrowsSlotData?] at hp_d
          obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hp_d; cases heq
    · obtain ⟨_, _, hvals_s, hprojs_s⟩ := mem_mkStaticOutAbs_absId hAs
      simp [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
        hvals_s, hprojs_s, hbm_out_nil staticRegion]
  · -- noProjBorrowsInValSymBs
    intro A hA σ τ R hpb hsb
    have hmem_ext : ∃ r, AbsProj.projBorrows σ τ R ∈ (A_ext r).2 := by
      rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · rcases buildDagAbsList_mem_cases hAm with ⟨r, _, _, rfl⟩ | ⟨r, _, rfl⟩
        · rcases List.mem_append.mp hpb with h1 | h2
          · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
          · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2; cases heq
        · rcases List.mem_append.mp hpb with h1 | h2
          · exact ⟨r, h1⟩
          · rw [hb.out_projs_eq r] at h2; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2; cases heq
      · rw [(mem_mkStaticOutAbs_absId hAs).2.2.2] at hpb; cases hpb
    obtain ⟨r, hpb_e⟩ := hmem_ext
    have hcs_e : AbsMapDag.containsSym A_ext σ := ⟨r, .inr ⟨_, hpb_e, by simp [AbsProj.containsSym]⟩⟩
    obtain ⟨hvs_ns, hAo_ns, _⟩ := hdisjExtParamsSym σ (.inl hcs_e)
    rcases mem_stateValSymBs_iff.mp hsb with ⟨id, v, hg, hc_b⟩ | ⟨B, hB, w, hw, hc_b⟩
    · have hc := valContainsSym_of_valContainsSymB hc_b
      rcases initSymState_env_lookup_cases_dag hnodupVars hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
      · cases hc
      · have := List.any_eq_true.mpr ⟨v, (List.of_mem_zip hm).2, hc⟩
        rw [hvs_ns] at this; cases this
    · have hc := valContainsSym_of_valContainsSymB hc_b
      rw [FunDecl.initSymState_abs, hA_in] at hB
      rcases List.mem_append.mp hB with hBm | hBs
      · rcases buildDagAbsList_mem_cases hBm with ⟨r', _, _, rfl⟩ | ⟨r', _, rfl⟩
        · cases hw
        · rcases List.mem_append.mp hw with h1 | h2
          · rw [(hno_sym_ext r' w h1).2.2.1 σ] at hc; cases hc
          · exact hAo_ns ⟨r', .inl ⟨w, h2, hc⟩⟩
      · rw [(mem_mkStaticOutAbs_absId hBs).2.2.1] at hw
        exact hAo_ns ⟨staticRegion, .inl ⟨w, hw, hc⟩⟩
  · -- noRefInRef
    intro σ τ hsb
    rw [tyNoRefInRef_eq]
    rcases hsb with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · rcases initSymState_env_lookup_cases_dag hnodupVars hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
      · simp [valContainsSymBWithTy] at hc
      · exact hsbf.1 v (List.of_mem_zip hm).2 σ τ hc
    · rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · rcases buildDagAbsList_mem_cases hAm with ⟨r, _, _, rfl⟩ | ⟨r, _, rfl⟩
        · cases hw
        · rcases List.mem_append.mp hw with h1 | h2
          · have : w.containsSym σ = Bool.false := (hno_sym_ext r w h1).2.2.1 σ
            have h2' := Val.containsSym_iff_countSym_pos.mp
              (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_dag hc))
            have := countSym_eq_zero_of_containsSym_false_dag this; omega
          · exact hsbf.2.1 r w σ τ h2 hc
      · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
        exact hsbf.2.1 staticRegion w σ τ hw hc
  · -- projLoanRegionsNodup
    intro σ
    rw [FunDecl.initSymState_abs, hA_in, List.flatMap_append]
    have hstat_nil : ((mkStaticOutAbs staticId (A_out_params staticRegion).1).flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) = [] := by
      dsimp only [mkStaticOutAbs]; split <;> rfl
    rw [hstat_nil, List.append_nil]
    dsimp only [buildDagAbsList]
    have go_sub : ∀ (rs : List RegionVar) (f : RegionVar → List RegionAbs),
        (∀ r, ((f r).flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Sublist [r]) →
        ((rs.flatMap f).flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Sublist rs := by
      intro rs f hf; induction rs with
      | nil => simp
      | cons r rs ih =>
        rw [List.flatMap_cons, List.flatMap_append]
        exact List.Sublist.append (hf r) ih
    refine (go_sub fd.regions _ fun r => ?_).nodup hnodupRegions
    have hpipe_nil : ((P_ext r ++ P_out_params r).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions = [] :=
      List.flatMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨hp', _⟩ := List.mem_filter.mp hp
        rcases List.mem_append.mp hp' with h1 | h2
        · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp [AbsProj.isProjLoans] at hp
        · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; simp [AbsProj.isProjLoans] at hp
    have hmain_sub : ((((A_ext r).2 ++ (A_out_params r).2).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Sublist [r] := by
      have hext_f : ((A_ext r).2.filter fun p => p.isProjLoans && (p.symId == σ)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp => by
          rw [hb.ext_projs_eq r] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp [AbsProj.isProjLoans]
      rw [List.filter_append, hext_f, List.nil_append, hb.out_projs_eq r]
      have hnd_s : (symBs.map InitSymBLeafDag.σ).Nodup := hb.symBs_nodup
      clear hext_f hpipe_nil go_sub
      generalize symBs = bs at hnd_s
      induction bs with
      | nil => simp
      | cons b bs ihb =>
        rw [List.map_cons, List.nodup_cons] at hnd_s
        cases h1 : (b.isOwned && b.τ.containsRegion r)
        · simp only [List.filter_cons, h1, Bool.false_eq_true, ↓reduceIte]; exact ihb hnd_s.2
        · simp only [List.filter_cons, h1, ↓reduceIte, List.map_cons, AbsProj.isProjLoans, AbsProj.symId, Bool.true_and]
          cases h2 : (b.σ == σ)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihb hnd_s.2
          · simp only [↓reduceIte, List.flatMap_cons, AbsProj.regions, List.singleton_append]
            have htail_nil : (((bs.filter fun b' => b'.isOwned && b'.τ.containsRegion r).map fun b' =>
                AbsProj.projLoans b'.σ b'.τ [r]).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions = [] :=
              List.flatMap_eq_nil_iff.mpr fun p hp => by
                obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
                obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hp1
                have hb'' := (List.mem_filter.mp hb').1
                simp only [AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, beq_iff_eq] at hp2
                exact absurd ((beq_iff_eq.mp h2).trans hp2.symm ▸ List.mem_map_of_mem hb'') hnd_s.1
            dsimp only [AbsProj.isProjLoans, AbsProj.symId] at htail_nil
            rw [htail_nil]; exact List.Sublist.refl [r]
    by_cases hni : fd.nestedInnerRegionsDag.contains r = Bool.true
    · simp only [hni, ↓reduceIte, List.flatMap_cons, hpipe_nil, List.nil_append, List.flatMap_nil, List.append_nil]
      exact hmain_sub
    · simp only [hni, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hmain_sub

theorem InitSymDag.extSymCtxPin {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs} {staticId : AbsId}
    (hext : InitExternDagList State.empty (fd.params.map Prod.snd) A_ext P_ext)
    (hdisjExtParamsSym : ∀ σ, (AbsMapDag.containsSym A_ext σ ∨ PipeProjMapDag.containsSym P_ext σ) →
      (paramVals.any (fun v => v.containsSym σ)) = Bool.false ∧
        ¬ AbsMapDag.containsSym A_out_params σ ∧ ¬ PipeProjMapDag.containsSym P_out_params σ)
    (hA_in : A_in = buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
      fd.outerRegionsOfInnerDag fd.outlives (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    (hnodupRegions : fd.regions.Nodup)
    (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions)
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag fd.params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs) :
    ExtSymCtxPin (initExtSymCtxDag symBs) (initSymCtxDag symBs) (fd.initSymState paramVals A_in) := by
  have hno_sym_ext := (initExternDagList_wf_counts hnodupRegions hext).1
  have hr_ext := (initExternDagList_wf_counts hnodupRegions hext).2.1
  intro σ sr hlook
  dsimp only [initExtSymCtxDag] at hlook
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hlook
  have hpm := List.find?_some hp
  have hb_f := List.mem_of_find?_eq_some hp
  obtain ⟨hb_m, hb_own⟩ := List.mem_filter.mp hb_f
  have hσ_eq : p.σ_ext = σ := beq_iff_eq.mp hpm
  subst hσ_eq
  obtain ⟨r, hcr⟩ := Ty.exists_containsRegion_of_hasBorrows p.hasBorrows
  have hpb_mem : AbsProj.projBorrows p.σ_ext p.τ [r] ∈ (A_ext r).2 := by
    rw [hb.ext_projs_eq r]
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hb_m, by simp [hb_own, hcr]⟩, rfl⟩
  have hne_r_st : r ≠ staticRegion := fun heq => by
    subst heq
    rw [(hext.staticRegion_projs_nil hparamShape).1] at hpb_mem
    cases hpb_mem
  have hr_fd : r ∈ fd.regions := by
    have hrm := hr_ext r p.σ_ext p.τ [r] hpb_mem
    rw [List.flatMap_map] at hrm
    obtain ⟨q, hq, hqr⟩ := List.mem_flatMap.mp hrm
    exact mem_regions_of_allRegions_ne_static (hparams_regs q hq) hqr hne_r_st
  have hcs_e : AbsMapDag.containsSym A_ext p.σ_ext :=
    ⟨r, .inr ⟨_, hpb_mem, by simp [AbsProj.containsSym]⟩⟩
  obtain ⟨hvs_ns, hAo_ns, _⟩ := hdisjExtParamsSym p.σ_ext (.inl hcs_e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmemA := buildDagAbsList_mem_main
      (regions := fd.regions) (nestedInner := fd.nestedInnerRegionsDag)
      (absIds := absIds) (pipeIds := pipeIds)
      (outerOf := fd.outerRegionsOfInnerDag) (outlives := fd.outlives)
      (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
      (mainVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (mainProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
      (noPureShr := fd.hasNonStaticMutSignature || !fd.isPureShrCallee) hr_fd
    exact ⟨_, by rw [FunDecl.initSymState_abs, hA_in]; exact List.mem_append_left _ hmemA,
      p.τ, [r], List.mem_append_left _ hpb_mem⟩
  · intro A hA pr hpr hpl hne
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildDagAbsList_mem_cases hAm with ⟨r', _, _, rfl⟩ | ⟨r', _, rfl⟩
      · rcases List.mem_append.mp hpr with h1 | h2
        · rw [hb.pipe_ext_eq r'] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; cases hpl
        · rw [hb.pipe_out_eq r'] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; cases hpl
      · rcases List.mem_append.mp hpr with h1 | h2
        · rw [hb.ext_projs_eq r'] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; cases hpl
        · rw [hb.out_projs_eq r'] at h2; obtain ⟨b', hb', rfl⟩ := List.mem_map.mp h2
          have hb'_m := (List.mem_filter.mp hb').1
          obtain ⟨s, hs, heq⟩ := List.mem_map.mp (hb.symB_sub_syms b' hb'_m)
          simp only [Prod.mk.injEq] at heq; obtain ⟨heq_s, _⟩ := heq
          simp only [AbsProj.symId] at hne
          rcases hb.sym_occurs s hs with h_v | h_a
          · rw [heq_s, hne] at h_v; rw [hvs_ns] at h_v; cases h_v
          · rw [heq_s, hne] at h_a; exact hAo_ns h_a
    · rw [(mem_mkStaticOutAbs_absId hAs).2.2.2] at hpr; cases hpr
  · intro hcs
    rcases hcs with ⟨id, v, hg, hc⟩ | ⟨B, hB, hcB⟩
    · rcases initSymState_env_lookup_cases_dag hnodupVars hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
      · cases hc
      · have := List.any_eq_true.mpr ⟨v, (List.of_mem_zip hm).2, hc⟩
        rw [hvs_ns] at this; cases this
    · simp only [RegionAbs.containsValsSym, List.any_eq_true] at hcB
      obtain ⟨w, hw, hc⟩ := hcB
      rw [FunDecl.initSymState_abs, hA_in] at hB
      rcases List.mem_append.mp hB with hBm | hBs
      · rcases buildDagAbsList_mem_cases hBm with ⟨r', _, _, rfl⟩ | ⟨r', _, rfl⟩
        · cases hw
        · rcases List.mem_append.mp hw with h1 | h2
          · rw [(hno_sym_ext r' w h1).2.2.1 p.σ_ext] at hc; cases hc
          · exact hAo_ns ⟨r', .inl ⟨w, h2, hc⟩⟩
      · rw [(mem_mkStaticOutAbs_absId hBs).2.2.1] at hw
        exact hAo_ns ⟨staticRegion, .inl ⟨w, hw, hc⟩⟩
  · refine initSymCtxDag_apply_ext hb.symBs_ext_nodup (fun b₁ hb₁ hb₁_own b₂ hb₂ heq => ?_) hb_m hb_own
    obtain ⟨s, hs, heq_p⟩ := List.mem_map.mp (hb.symB_sub_syms b₂ hb₂)
    simp only [Prod.mk.injEq] at heq_p; obtain ⟨heq_s, _⟩ := heq_p
    obtain ⟨r₁, hcr₁⟩ := Ty.exists_containsRegion_of_hasBorrows b₁.hasBorrows
    have hpb₁ : AbsProj.projBorrows b₁.σ_ext b₁.τ [r₁] ∈ (A_ext r₁).2 := by
      rw [hb.ext_projs_eq r₁]
      exact List.mem_map.mpr ⟨b₁, List.mem_filter.mpr ⟨hb₁, by simp [hb₁_own, hcr₁]⟩, rfl⟩
    obtain ⟨hv₁, ha₁, _⟩ := hdisjExtParamsSym b₁.σ_ext (.inl ⟨r₁, .inr ⟨_, hpb₁, by simp [AbsProj.containsSym]⟩⟩)
    rcases hb.sym_occurs s hs with h_v | h_a
    · rw [heq_s, ← heq] at h_v; rw [hv₁] at h_v; cases h_v
    · rw [heq_s, ← heq] at h_a; exact ha₁ h_a

private theorem unfoldedValMatch_absNoNestedRef {syms : List InitSymLeaf} {shrs : List InitShrLeaf} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      UnfoldedValMatch syms shrs τ v u_pl hv → absValNoNestedRef v = Bool.true
  | _, _, _, _, .sym _ _ _ _ _ | _, _, _, _, .borrowShr _ => rfl
  | _, _, _, _, .pair h₀ h₁ => by
      simp [absValNoNestedRef, unfoldedValMatch_absNoNestedRef h₀, unfoldedValMatch_absNoNestedRef h₁]

theorem InitSymDag.absNoNestedRef {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs} {staticId : AbsId}
    (hext : InitExternDagList State.empty (fd.params.map Prod.snd) A_ext P_ext)
    (hA_in : A_in = buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
      fd.outerRegionsOfInnerDag fd.outlives (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hnodupRegions : fd.regions.Nodup)
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag fd.params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs) :
    ∀ A ∈ (fd.initSymState paramVals A_in).abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true := by
  have hAe_ok := (initExternDagList_wf_counts hnodupRegions hext).1
  have hout_ok : ∀ r w, w ∈ (A_out_params r).1 → absValNoNestedRef w = Bool.true := fun r w h2 => by
    rcases (hb.out_mem r w).mp h2 with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
    · have hm := hb.shr_match e he
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
      · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, absValNoNestedRef]
      · simp [absValNoNestedRef, unfoldedValMatch_absNoNestedRef hm.2.2.2.2]
    · rfl
  intro A hA w hw
  rw [FunDecl.initSymState_abs, hA_in] at hA
  rcases List.mem_append.mp hA with hAm | hAs
  · rcases buildDagAbsList_mem_cases hAm with ⟨r, _, _, rfl⟩ | ⟨r, _, rfl⟩
    · cases hw
    · rcases List.mem_append.mp hw with h1 | h2
      · exact (hAe_ok r w h1).2.2.2
      · exact hout_ok r w h2
  · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
    exact hout_ok staticRegion w hw


/-! ## Section 3: Stage 2b Ghost-Map Sync, `InitSymDag.nestedReorgBaseWF`, & `initSymDag_entry_sound` -/

section DagEntrySound

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-- Synchronous GhostMap resource context for Stage 2b entry (`main` ↔ `pipe`). -/
def initSyncResCtxDag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γOf : Loan → GName) (muts : List InitMutLeaf) (A_in : List RegionAbs := []) : NestedResCtx GF :=
  { resBor := fun ℓ v shr =>
      iprop(γOf ℓ ↪◯MAP[(LLBC.Iris.RtLoc.anon 0)]{.discard} LLBC.Val.pair v (encodeShrListNested shr))
    resLoan := fun ℓ v shr _ =>
      match (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_out == ℓ) with
      | some m =>
          iprop(γOf m.ℓ_ext ↪◯MAP[(LLBC.Iris.RtLoc.anon 0)]{.discard} LLBC.Val.pair v (encodeShrListNested shr))
      | none => iprop(emp)
    consumers := fun pid =>
      match A_in.find? (fun P => P.absId == pid) with
      | some P => P.consumers
      | none => []
    edgeChildTys := fun _ _ => []
    remAbs := fun _ _ _ => iprop(emp)
    remAbsShr := fun _ _ => iprop(emp)
    loanChildSlot? := fun _ => none }

theorem initSyncResCtxDag_universalWF {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γOf : Loan → GName) (muts : List InitMutLeaf) (A_in : List RegionAbs := []) :
    UniversalNestedCtxWF (initSyncResCtxDag (GF := GF) γOf muts A_in) where
  loanChildSlot_isChildOut := fun _ _ h => by cases h
  hresLoan_indep := fun _ _ _ _ _ => .rfl
  hresBor_dup := fun _ _ _ => by dsimp only [initSyncResCtxDag]; iintro #H; isplit <;> iexact H
  hresLoan_dup := fun _ _ _ _ => by
    dsimp only [initSyncResCtxDag]
    split
    · iintro #H; isplit <;> iexact H
    · exact BI.emp_sep.mpr

private theorem list_map_zero_sum_dag {α : Type _} (l : List α) : (l.map fun _ => 0).sum = 0 := by
  induction l <;> simp [*]

private theorem emp_to_absChildOutShrOutputs_syncDag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γOf : Loan → GName) (muts : List InitMutLeaf)
    (A_in : List RegionAbs) (pid : AbsId) :
    ∀ cs : List AbsId, (emp : IProp GF) ⊢ absChildOutShrOutputs (initSyncResCtxDag γOf muts A_in) pid cs
  | [] => .rfl
  | c :: cs => by
    dsimp only [absChildOutShrOutputs, initSyncResCtxDag]
    exact BI.emp_sep.mpr.trans (BI.sep_mono .rfl (emp_to_absChildOutShrOutputs_syncDag γOf muts A_in pid cs))

private theorem emp_to_absChildOutOutputs_syncDag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γOf : Loan → GName) (muts : List InitMutLeaf)
    (A_in : List RegionAbs) (pid : AbsId) :
    ∀ cs : List AbsId, (emp : IProp GF) ⊢ absChildOutOutputs (initSyncResCtxDag γOf muts A_in) pid cs []
  | [] => .rfl
  | c :: cs => by
    dsimp only [absChildOutOutputs, initSyncResCtxDag]
    simp only [List.length_nil, Nat.le_refl, ↓reduceIte, List.drop_zero]
    exact BI.emp_sep.mpr.trans (BI.sep_mono .rfl (emp_to_absChildOutOutputs_syncDag γOf muts A_in pid cs))

private theorem find?_nestedMuts_eq_some_dag {ms : List InitMutLeaf}
    (hnd : (ms.map InitMutLeaf.ℓ_out).Nodup) {m : InitMutLeaf}
    (hm : m ∈ ms) (hns : isNestedMutSlot m.τ = Bool.true) :
    (ms.filter fun m' => isNestedMutSlot m'.τ).find? (fun m' => m'.ℓ_out == m.ℓ_out) = some m := by
  have hnd_f : ((ms.filter fun m' => isNestedMutSlot m'.τ).map InitMutLeaf.ℓ_out).Nodup :=
    (List.Sublist.map InitMutLeaf.ℓ_out List.filter_sublist).nodup hnd
  have hm_f : m ∈ ms.filter (fun m' => isNestedMutSlot m'.τ) := List.mem_filter.mpr ⟨hm, hns⟩
  generalize ms.filter (fun m' => isNestedMutSlot m'.τ) = xs at hnd_f hm_f
  induction xs with
  | nil => cases hm_f
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd_f
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hm_f with rfl | htl
    · simp
    · have hne : (x.ℓ_out == m.ℓ_out) = Bool.false :=
        beq_false_of_ne fun he => hnd_f.1 (he ▸ List.mem_map_of_mem htl)
      simp [hne, ih hnd_f.2 htl]

private theorem initSync_agree_dag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γOf : Loan → GName} {muts : List InitMutLeaf} {A_in : List RegionAbs}
    (hnd : (muts.map InitMutLeaf.ℓ_out).Nodup) {m : InitMutLeaf}
    (hm : m ∈ muts) (hns : isNestedMutSlot m.τ = Bool.true)
    {v_new v_gb : LLBC.Val} {shr_new shr_gb : ShrList} {hv_gb : DataVal} :
    (initSyncResCtxDag (GF := GF) γOf muts A_in).resBor m.ℓ_ext v_new shr_new -∗
    (initSyncResCtxDag (GF := GF) γOf muts A_in).resLoan m.ℓ_out v_gb shr_gb hv_gb -∗
      ⌜v_new = v_gb ∧ ShrListSnapEqNested shr_new shr_gb⌝ := by
  dsimp only [initSyncResCtxDag]
  rw [find?_nestedMuts_eq_some_dag hnd hm hns]
  iintro H1 H2
  icases (Iris.ghost_map_elem_agree (H := LLBC.Iris.RtStateF) (γOf m.ℓ_ext) (LLBC.Iris.RtLoc.anon 0) .discard .discard
    (LLBC.Val.pair v_new (encodeShrListNested shr_new))
    (LLBC.Val.pair v_gb (encodeShrListNested shr_gb))) $$ [$H1 $H2] with %heq
  injection heq with hv_eq henc
  ipureintro
  exact ⟨hv_eq, shrListSnapEqNested_of_encodeShrListNested_eq henc⟩

private theorem absPendingProjShrInputs_skip_borrows_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps₁ ps₂ : List AbsProj},
      (∀ p ∈ ps₂, p.isPendingProjLoans = Bool.false) →
      absPendingProjShrInputs (GF := GF) γt ctx (ps₁ ++ ps₂) = absPendingProjShrInputs γt ctx ps₁
  | [], ps₂, h => by
    induction ps₂ with
    | nil => rfl
    | cons p _ ih =>
      have hp := h p List.mem_cons_self
      cases p <;> simp [AbsProj.isPendingProjLoans] at hp
      all_goals exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
  | p :: ps₁, ps₂, h => by
    have ih := absPendingProjShrInputs_skip_borrows_dag (γt := γt) (ctx := ctx) (ps₁ := ps₁) (ps₂ := ps₂) h
    cases p <;> simp [absPendingProjShrInputs, ih]

private theorem absPendingProjShrOutputs_skip_loans_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} :
    ∀ {ps₁ ps₂ : List AbsProj},
      (∀ p ∈ ps₁, p.isPendingProjBorrows = Bool.false) →
      absPendingProjShrOutputs (GF := GF) γt M ctx (ps₁ ++ ps₂) = absPendingProjShrOutputs γt M ctx ps₂
  | [], _, _ => rfl
  | p :: ps₁, _, h => by
    have hp := h p List.mem_cons_self
    cases p <;> simp [AbsProj.isPendingProjBorrows] at hp
    all_goals exact absPendingProjShrOutputs_skip_loans_dag (ps₁ := ps₁) (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem absPendingProjInputs_skip_borrows_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal},
      (∀ p ∈ ps₂, p.isPendingProjLoans = Bool.false) →
      absPendingProjInputs (GF := GF) γt ctx (ps₁ ++ ps₂) hvs = absPendingProjInputs γt ctx ps₁ hvs
  | [], ps₂, hvs, h => by
    induction ps₂ with
    | nil => cases hvs <;> rfl
    | cons p _ ih =>
      have hp := h p List.mem_cons_self
      cases p with
      | pendingProjLoans _ _ _ => simp [AbsProj.isPendingProjLoans] at hp
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
        simpa [List.nil_append, absPendingProjInputs] using ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
  | p :: ps₁, ps₂, _, h => by
    have ih : ∀ vs, absPendingProjInputs (GF := GF) γt ctx (ps₁ ++ ps₂) vs =
        absPendingProjInputs γt ctx ps₁ vs := fun vs => absPendingProjInputs_skip_borrows_dag (hvs := vs) h
    cases p <;> simp only [List.cons_append, absPendingProjInputs, ih]

private theorem absPendingProjOutputs_skip_loans_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal},
      (∀ p ∈ ps₁, p.isPendingProjBorrows = Bool.false) →
      absPendingProjOutputs (GF := GF) γt M ctx inTable (ps₁ ++ ps₂) hvs =
        absPendingProjOutputs γt M ctx inTable ps₂ hvs
  | [], _, _, _ => rfl
  | p :: ps₁, _, _, h => by
    have hp := h p List.mem_cons_self
    cases p <;> simp [AbsProj.isPendingProjBorrows] at hp
    all_goals exact absPendingProjOutputs_skip_loans_dag (ps₁ := ps₁) (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem pipePendingShr_transfer_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset}
    {γOf : Loan → GName} {muts : List InitMutLeaf} {A_in : List RegionAbs}
    (hnd : (muts.map InitMutLeaf.ℓ_out).Nodup) (r : RegionVar) :
    ∀ (ms : List InitMutLeaf),
      (∀ m ∈ ms, m ∈ muts ∧ isNestedMutSlot m.τ = Bool.true) →
      absPendingProjShrInputs (GF := GF) γt (initSyncResCtxDag γOf muts A_in)
        (ms.map fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r]) ⊢
      absPendingProjShrOutputs γt M (initSyncResCtxDag γOf muts A_in)
        (ms.map fun m => AbsProj.pendingProjBorrows m.ℓ_out m.τ [r])
  | [], _ => .rfl
  | m :: ms, hm => by
    have hm0 := hm m List.mem_cons_self
    simp only [List.map_cons]
    dsimp only [absPendingProjShrInputs, absPendingProjShrOutputs, pendingProjLoanShrAtom, pendingProjBorrowShrAtom]
    iintro ⟨⟨%v_new, %shr_new, Hres, Hshr⟩, Htl⟩
    isplitr [Htl]
    · iintro %v_gb %shr_gb %hv_gb Hloan
      icases initSync_agree_dag hnd hm0.1 hm0.2 $$ Hres Hloan with ⟨%hv_eq, %hsnap⟩
      subst hv_eq; imodintro
      rw [← ProjResShr_congr_shrListSnapEqNested hsnap]; iexact Hshr
    · iapply (pipePendingShr_transfer_dag hnd r ms fun m' hm' => hm m' (.tail _ hm')); iexact Htl

private theorem pipePendingMut_transfer_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset}
    {γOf : Loan → GName} {muts : List InitMutLeaf} {A_in : List RegionAbs}
    (hnd : (muts.map InitMutLeaf.ℓ_out).Nodup) (r : RegionVar)
    (inTable : List ((SlotKey × DataTy) × DataVal)) :
    ∀ (ms : List InitMutLeaf) (hvs : List DataVal),
      (∀ m ∈ ms, m ∈ muts ∧ isNestedMutSlot m.τ = Bool.true) →
      absPendingProjInputs (GF := GF) γt (initSyncResCtxDag γOf muts A_in)
        (ms.map fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r]) hvs ⊢
      absPendingProjOutputs γt M (initSyncResCtxDag γOf muts A_in) inTable
        (ms.map fun m => AbsProj.pendingProjBorrows m.ℓ_out m.τ [r]) hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ => by simp only [List.map_nil]; dsimp only [absPendingProjInputs]; exact BI.false_elim
  | m :: ms, hvs, hm => by
    have hm0 := hm m List.mem_cons_self
    simp only [List.map_cons]
    dsimp only [absPendingProjInputs, absPendingProjOutputs]
    cases hg : giveBackDataTy? [r] m.τ with
    | none =>
      dsimp only [pendingProjLoanShrAtom, pendingProjBorrowShrAtom]
      iintro ⟨⟨%v_new, %shr_new, Hres, Hshr⟩, Htl⟩
      isplitr [Htl]
      · iintro %v_gb %shr_gb %hv_gb Hloan
        icases initSync_agree_dag hnd hm0.1 hm0.2 $$ Hres Hloan with ⟨%hv_eq, %hsnap⟩
        subst hv_eq; imodintro
        rw [← ProjResShr_congr_shrListSnapEqNested hsnap]; iexact Hshr
      · iapply (pipePendingMut_transfer_dag hnd r inTable ms hvs fun m' hm' => hm m' (.tail _ hm'))
        iexact Htl
    | some _ =>
      cases hvs with
      | nil => exact BI.false_elim
      | cons _ _ =>
        dsimp only [pendingProjLoanAtom, pendingProjBorrowAtom]
        iintro ⟨⟨%v_new, %shr_new, Hres, Hshr, Hmut⟩, Htl⟩
        isplitr [Htl]
        · iintro %v_gb %shr_gb Hloan
          icases initSync_agree_dag hnd hm0.1 hm0.2 $$ Hres Hloan with ⟨%hv_eq, %hsnap⟩
          subst hv_eq; imodintro
          isplitl [Hshr]
          · rw [← ProjResShr_congr_shrListSnapEqNested hsnap]; iexact Hshr
          · iexact Hmut
        · iapply (pipePendingMut_transfer_dag hnd r inTable ms _ fun m' hm' => hm m' (.tail _ hm'))
          iexact Htl

private theorem absProjShrInputs_eq_emp_of_pending_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.true) →
      absProjShrInputs (GF := GF) γt S_sym ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have ih := absProjShrInputs_eq_emp_of_pending_dag (GF := GF) (γt := γt) (S_sym := S_sym) (ps := ps)
      (fun q hq => h q (.tail _ hq))
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp <;>
      simp [absProjShrInputs, ih]

private theorem absProjShrOutputs_eq_emp_of_pending_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.true) →
      absProjShrOutputs (GF := GF) γt S_sym ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have ih := absProjShrOutputs_eq_emp_of_pending_dag (GF := GF) (γt := γt) (S_sym := S_sym) (ps := ps)
      (fun q hq => h q (.tail _ hq))
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp <;>
      simp [absProjShrOutputs, ih]

private theorem absProjMutOutputs_eq_emp_of_pending_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.true) →
      absProjMutOutputs (GF := GF) γt S_sym ps [] = iprop(emp)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have ih := absProjMutOutputs_eq_emp_of_pending_dag (GF := GF) (γt := γt) (S_sym := S_sym) (ps := ps)
      (fun q hq => h q (.tail _ hq))
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp <;>
      simp [absProjMutOutputs, ih]

private theorem initDag_pipe_entry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    {γOf : Loan → GName} {ρ : SemEnv Eff} {id_p : AbsId} {r : RegionVar} {wa : List AbsId}
    (hne_r : r ≠ staticRegion)
    (hback : ρ.getBack id_p = some fun vals => Pure.pure vals)
    (A_in : List RegionAbs := []) (edges : List (AbsId × List DataTy) := []) (noPureShr : Bool := Bool.false) :
    let B_pipe : RegionAbs := {
      absId := id_p, regions := [r], vals := [], projs := P_ext r ++ P_out r, waitsOn := wa,
      edgeOutTys := edges, noPureShr := noPureShr };
    ⊢ OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ (initSyncResCtxDag γOf muts A_in) FracMap.empty FracMap.empty B_pipe := by
  intro B_pipe
  rw [ownAbsEntryNested_of_not_isStatic (isStatic_false_of_regions_singleton_ne rfl hne_r)]
  isplitl []
  · iapply TriplesAddrAgree.of_empty; rintro _ _ _ ⟨_, hz, _⟩; cases hz
  iexists (fun vals => Pure.pure vals), [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []
  · ipureintro; exact ⟨hback, (fun _ h => by simp [FracMap.empty] at h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  isplitl []; · simp [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  dsimp only [InterpAbsNested]
  isplitl []; · ipureintro; intro _; simp [FracMap.empty, B_pipe, RegionAbs.containsTopBorrowShrRes]
  have hp_sub : P_ext r = (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      (fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r]) := hb.pipe_ext_eq r
  have ho_sub : P_out r = (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      (fun m => AbsProj.pendingProjBorrows m.ℓ_out m.τ [r]) := hb.pipe_out_eq r
  have hno_l : ∀ p ∈ P_ext r, p.isPendingProjBorrows = Bool.false := fun p hp => by
    rw [hp_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hno_b : ∀ p ∈ P_out r, p.isPendingProjLoans = Bool.false := fun p hp => by
    rw [ho_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hms : ∀ m ∈ muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r),
      m ∈ muts ∧ isNestedMutSlot m.τ = Bool.true := fun m hm => by
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true] at hm2; exact ⟨hm1, hm2.1⟩
  have hp_pend : ∀ p ∈ P_ext r ++ P_out r, p.isPending = Bool.true := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · rw [hp_sub] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    · rw [ho_sub] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
  isplit
  · iintro _ %ls_in ⟨%hls, _⟩ Hshr _ _ _ Hpend_shr _ _
    imodintro; iexists ls_in
    isplitl []; · ipureintro; exact ⟨hls, fun _ h => by simp [FracMap.empty] at h⟩
    iframe Hshr
    isplitl []
    · dsimp only [B_pipe]; rw [absProjShrOutputs_eq_emp_of_pending_dag hp_pend]; ipureintro; trivial
    · isplitl [Hpend_shr]
      · dsimp only [B_pipe]
        rw [absPendingProjShrOutputs_skip_loans_dag (GF := GF) hno_l]
        irevert Hpend_shr
        have hskip := absPendingProjShrInputs_skip_borrows_dag (hlc := hlc) (GF := GF)
          (γt := γt) (ctx := initSyncResCtxDag (GF := GF) γOf muts A_in) (ps₁ := P_ext r) hno_b
        rw [hskip, hp_sub, ho_sub]
        iapply (pipePendingShr_transfer_dag hb.muts_out_nodup r _ hms)
      · isplitl []; · iapply emp_to_absChildOutShrOutputs_syncDag; ipureintro; trivial
        · simp [extraShrEval]; ipureintro; trivial
  · iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in ⟨%hallLen, %hls, _⟩ Hwp Hmut Hpmut Hpnd _ _ _ _ _ _ Hshr _ _ _
    have hin_0 : B_pipe.numInSlots = 0 := by
      have hp0 : (P_ext r ++ P_out r).filterMap AbsProj.projLoansSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · rw [hp_sub] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
          · rw [ho_sub] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
      simp [B_pipe, RegionAbs.numInSlots, RegionAbs.inSlotData, RegionAbs.loansMutData,
        RegionAbs.projLoansData, hp0]
    have hch_nil : B_pipe.childOutSlotData (initSyncResCtxDag (GF := GF) γOf muts A_in).edgeChildTys = [] := by
      simp [RegionAbs.childOutSlotData, initSyncResCtxDag, List.flatMap_eq_nil_iff]
    have hpnd_len : B_pipe.pendingProjLoansData.length = B_pipe.pendingProjBorrowsData.length := by
      dsimp only [B_pipe, RegionAbs.pendingProjLoansData, RegionAbs.pendingProjBorrowsData]
      rw [List.filterMap_append, List.filterMap_append]
      have h1 : (P_out r).filterMap AbsProj.pendingProjLoansSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rw [ho_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      have h2 : (P_ext r).filterMap AbsProj.pendingProjBorrowsSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rw [hp_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      rw [h1, List.append_nil, h2, List.nil_append, hp_sub, ho_sub, List.filterMap_map, List.filterMap_map]
      clear hin_0 hch_nil hp_sub ho_sub hno_l hno_b hms hp_pend
      induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
      | nil => rfl
      | cons m ms ih =>
        simp only [List.filterMap_cons, Function.comp_def, AbsProj.pendingProjLoansSlotData?,
          AbsProj.pendingProjBorrowsSlotData?] at ih ⊢
        cases giveBackDataTy? [r] m.τ <;> simp [ih]
    have hpe_l : (P_ext r).filterMap AbsProj.projLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p h1 => by rw [hp_sub] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    have hpo_l : (P_out r).filterMap AbsProj.projLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p h2 => by rw [ho_sub] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
    have hpe_b : (P_ext r).filterMap AbsProj.projBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p h1 => by rw [hp_sub] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    have hpo_b : (P_out r).filterMap AbsProj.projBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p h2 => by rw [ho_sub] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
    have hout_len : (B_pipe.allOutSlotData).length = allIns.length := by
      have hall_in : B_pipe.allInSlotData (initSyncResCtxDag (GF := GF) γOf muts A_in).edgeChildTys = B_pipe.pendingProjLoansData := by
        simp [B_pipe, RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData,
          RegionAbs.projLoansData, hch_nil, List.filterMap_append, hpe_l, hpo_l]
      have hall_out : B_pipe.allOutSlotData = B_pipe.pendingProjBorrowsData := by
        simp [B_pipe, RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData,
          RegionAbs.projBorrowsData, List.filterMap_append, hpe_b, hpo_b]
      rw [hall_out, ← hpnd_len, ← hall_in, hallLen]
    have hlm0 : regionAbsLoanMutTys B_pipe = [] := by simp [B_pipe, regionAbsLoanMutTys]
    have hnlm0 : B_pipe.numLoansMut = 0 := by simp [B_pipe, RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI]
    rcases nestedIns with _ | ⟨hd_n, tl_n⟩
    · have hret_eq : LeanDev.ITree.Iris.wpMWithFail (hlc := hlc) (GF := GF) (E := Eff) M Φ_fail
          (Pure.pure allIns) Ψ = iprop(|={M}=> Ψ allIns) := by
        dsimp only [LeanDev.ITree.Iris.wpMWithFail]
        exact LeanDev.ITree.Iris.wpWithFail_ret allIns Ψ
      irevert Hwp; rw [hret_eq]; iintro Hwp; imod Hwp with HΨ; imodintro
      iexists allIns, ls_in
      isplitl []
      · ipureintro; refine ⟨by simp [NestedResCtx.childTys, initSyncResCtxDag, hout_len, list_map_zero_sum_dag], hls, fun _ h => by simp [FracMap.empty] at h⟩
      iframe HΨ
      isplitl []
      · simp [B_pipe, regionAbsBorrowMutTys, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI,
          RegionAbs.borrowsMutI, absMutBorrowOutputsNested]
        ipureintro; trivial
      isplitl []
      · dsimp only [B_pipe]
        have hdrop_nil : (List.drop B_pipe.numBorrowsMut
            (List.take B_pipe.numOutSlots (List.take B_pipe.allOutSlotData.length allIns))) = [] := by
          have hno0 : B_pipe.numOutSlots = 0 := by
            simp [B_pipe, RegionAbs.numOutSlots, RegionAbs.outSlotData, RegionAbs.borrowsMutData,
              RegionAbs.projBorrowsData, List.filterMap_append, hpe_b, hpo_b]
          simp [hno0]
        rw [hdrop_nil, absProjMutOutputs_eq_emp_of_pending_dag hp_pend]
        ipureintro; trivial
      isplitl [Hpnd]
      · dsimp only [B_pipe]
        rw [absPendingProjOutputs_skip_loans_dag (GF := GF) hno_l]
        have hdrop0 : allIns.drop B_pipe.numInSlots = allIns := by simp [hin_0]
        have htake0 : (allIns.drop B_pipe.numInSlots).take B_pipe.pendingProjLoansData.length = allIns := by
          rw [hdrop0, List.take_of_length_le]; rw [hallLen]
          have his_nil : B_pipe.inSlotData = [] := by
            simp [B_pipe, RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
              List.filterMap_append, hpe_l, hpo_l]
          simp [RegionAbs.allInSlotData, hch_nil, his_nil]
        have htake_out : (allIns.take B_pipe.allOutSlotData.length).drop B_pipe.numOutSlots = allIns := by
          have hno0 : B_pipe.numOutSlots = 0 := by
            simp [B_pipe, RegionAbs.numOutSlots, RegionAbs.outSlotData, RegionAbs.borrowsMutData,
              RegionAbs.projBorrowsData, List.filterMap_append, hpe_b, hpo_b]
          rw [hno0, List.drop_zero, List.take_of_length_le (by rw [hout_len]; exact Nat.le_refl _)]
        rw [htake_out]
        irevert Hpnd
        have hskip := absPendingProjInputs_skip_borrows_dag (hlc := hlc) (GF := GF)
          (γt := γt) (ctx := initSyncResCtxDag (GF := GF) γOf muts A_in) (ps₁ := P_ext r) (hvs := allIns) hno_b
        rw [htake0, hskip, hp_sub, ho_sub]
        iapply (pipePendingMut_transfer_dag hb.muts_out_nodup r _ _ _ hms)
      isplitl []
      · rw [hlm0, hnlm0, List.take_zero,
          absNestedLoanResiduals_eq_emp (slots := []) (hvs := []) rfl (fun _ h => by cases h)]
        ipureintro; trivial
      isplitl []; · simp [hout_len]; iapply emp_to_absChildOutOutputs_syncDag; ipureintro; trivial
      isplitl []; · iapply emp_to_absChildOutShrOutputs_syncDag; ipureintro; trivial
      isplitl [Hshr]; · iexact Hshr
      isplitl []; · dsimp only [B_pipe]; rw [absProjShrOutputs_eq_emp_of_pending_dag hp_pend]; ipureintro; trivial
      isplitl []; · simp [extraOutsEval]; ipureintro; trivial
      · simp [extraShrEval]; ipureintro; trivial
    · have hbot : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys B_pipe)
          (List.take B_pipe.numLoansMut allIns) (hd_n :: tl_n) = iprop(⌜False⌝) := by
        rw [hlm0, hnlm0, List.take_zero]; rfl
      irevert Hmut; rw [hbot]; iintro Hfalse; iapply BI.false_elim; iexact Hfalse

private theorem unfoldedValMatch_props_dag {syms : List InitSymLeaf} {shrs : List InitShrLeaf}
    {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal}
    (h : UnfoldedValMatch syms shrs τ v u_pl hv) :
    v.activeLoansMutI = [] ∧
    v.activeBorrowsMutI = [] ∧
    activeBorrowMutTys v = [] ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
    (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
    (∀ ℓ p, ¬ valShrNodes v ℓ p) ∧
    (∀ ℓ_s p ℓ, ¬ valShrTriples v ℓ_s p ℓ) ∧
    absValNoNestedRef v = Bool.true ∧
    (∀ σ τ', valContainsSymWithTy v σ τ' = Bool.true →
      ∃ s ∈ syms, s.σ = σ ∧ s.τ = τ' ∧ DataValHasTy s.hv (eraseTyData s.τ)) := by
  induction h with
  | sym _ _ hm hp _ =>
    refine ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ h => by simp [valShrNodes] at h,
      fun _ _ _ h => by simp [valShrTriples] at h,
      rfl, fun σ τ' hc => ?_⟩
    simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2, h3⟩ := heq
    exact ⟨s, hs, h1, h2, h2 ▸ h3 ▸ hp.valHasType⟩
  | pair _ _ ih₀ ih₁ =>
    exact ⟨by simp [Val.activeLoansMutI, ih₀.1, ih₁.1],
      by simp [Val.activeBorrowsMutI, ih₀.2.1, ih₁.2.1],
      by simp [activeBorrowMutTys, ih₀.2.2.1, ih₁.2.2.1],
      fun ℓ => by simp [Val.containsLoanMut, ih₀.2.2.2.1 ℓ, ih₁.2.2.2.1 ℓ],
      fun ℓ => by simp [Val.findSharedLoan?, ih₀.2.2.2.2.1 ℓ, ih₁.2.2.2.2.1 ℓ],
      fun ℓ p hc => by
        simp only [valShrNodes] at hc
        rcases hc with ⟨_, _, h0⟩ | ⟨_, _, h1⟩
        · exact ih₀.2.2.2.2.2.1 _ _ h0
        · exact ih₁.2.2.2.2.2.1 _ _ h1,
      fun ℓ_s p ℓ hc => by
        simp only [valShrTriples] at hc
        rcases hc with h0 | h1
        · exact ih₀.2.2.2.2.2.2.1 _ _ _ h0
        · exact ih₁.2.2.2.2.2.2.1 _ _ _ h1,
      by simp [absValNoNestedRef, ih₀.2.2.2.2.2.2.2.1, ih₁.2.2.2.2.2.2.2.1],
      fun σ τ' hc => by
        simp only [valContainsSymWithTy, Bool.or_eq_true] at hc
        exact hc.elim (ih₀.2.2.2.2.2.2.2.2 σ τ') (ih₁.2.2.2.2.2.2.2.2 σ τ')⟩
  | borrowShr _ =>
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ h => by simp [valShrNodes] at h,
      fun _ _ _ h => by simp [valShrTriples] at h,
      rfl, fun _ _ h => by simp [valContainsSymWithTy] at h⟩

private theorem absMutLoanInputsDag_to_borrowOutputs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {γOf : Loan → GName}
    {muts : List InitMutLeaf} {A_in : List RegionAbs}
    (hnd : (muts.map InitMutLeaf.ℓ_out).Nodup) :
    ∀ (ms : List InitMutLeaf) (hvs : List DataVal) (nestedIns : List (LLBC.Val × ShrList)),
      (∀ m ∈ ms, L m.ℓ_out = L m.ℓ_ext ∧ (isNestedMutSlot m.τ = Bool.true → m ∈ muts)) →
      ([∗list] m ∈ ms, if isNestedMutSlot m.τ then γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val) else iprop(emp)) -∗
        absMutLoanInputsNested (GF := GF) γt L (ms.map fun m => (m.ℓ_out, m.τ)) hvs nestedIns ={M}=∗
          absMutBorrowOutputsNested γt L (initSyncResCtxDag γOf muts A_in)
              (ms.map fun m => (m.ℓ_ext, m.τ)) hvs ∗
            absNestedLoanResiduals (initSyncResCtxDag γOf muts A_in) (ms.map fun m => (m.ℓ_out, m.τ)) hvs nestedIns
  | [], [], [], _ => by
    iintro _ _; imodintro; simp [absMutBorrowOutputsNested, absNestedLoanResiduals]; ipureintro; trivial
  | [], [], _ :: _, _ => by
    simp only [List.map_nil, absMutLoanInputsNested]; iintro _ Hbot; iapply BI.false_elim; iexact Hbot
  | [], _ :: _, _, _ => by
    simp only [List.map_nil, absMutLoanInputsNested]; iintro _ Hbot; iapply BI.false_elim; iexact Hbot
  | _ :: _, [], _, _ => by
    simp only [List.map_cons, absMutLoanInputsNested]; iintro _ Hbot; iapply BI.false_elim; iexact Hbot
  | m :: ms, hv :: hvs, nestedIns, hm => by
    have hm0 := hm m List.mem_cons_self
    have hm_tl : ∀ m' ∈ ms, L m'.ℓ_out = L m'.ℓ_ext ∧ (isNestedMutSlot m'.τ = Bool.true → m' ∈ muts) :=
      fun m' hm' => hm m' (.tail _ hm')
    by_cases hns : isNestedMutSlot m.τ = Bool.true
    · rcases nestedIns with _ | ⟨⟨v_gb, shr_gb⟩, restIns⟩
      · simp only [List.map_cons, absMutLoanInputsNested, hns, ↓reduceIte]
        iintro _ Hbot; iapply BI.false_elim; iexact Hbot
      · simp only [List.map_cons, absMutLoanInputsNested, hns, ↓reduceIte]
        iintro ⟨Hauth, Hauth_tl⟩ Hmut
        irevert Hauth; simp only [hns, ↓reduceIte]; iintro Hauth
        icases Hmut with ⟨⟨Hloan, Hbag, %Hpure⟩, Hmut_tl⟩
        imod (Iris.ghost_map_insert_persist (H := LLBC.Iris.RtStateF) (LLBC.Iris.RtLoc.anon 0)
            (LLBC.Val.pair v_gb (encodeShrListNested shr_gb))
            (Iris.Std.LawfulPartialMap.get?_empty (M := LLBC.Iris.RtStateF) (LLBC.Iris.RtLoc.anon 0))) $$ Hauth with
          ⟨_, #Hfrag⟩
        ihave Hstep := absMutLoanInputsDag_to_borrowOutputs (A_in := A_in) hnd ms hvs restIns hm_tl $$ Hauth_tl Hmut_tl
        imod Hstep with ⟨Hbor_tl, Hres_tl⟩
        imodintro
        isplitl [Hloan Hbag Hbor_tl]
        · simp only [absMutBorrowOutputsNested, hns, ↓reduceIte]
          isplitr [Hbor_tl]
          · iexists v_gb, shr_gb; rw [← hm0.1]; iframe Hloan Hbag
            isplitl []; · simp [initSyncResCtxDag]; iexact Hfrag
            · ipureintro; exact Hpure
          · iexact Hbor_tl
        · simp only [absNestedLoanResiduals, hns, ↓reduceIte]
          isplitr [Hres_tl]
          · dsimp only [initSyncResCtxDag]
            rw [find?_nestedMuts_eq_some_dag hnd (hm0.2 hns) hns]
            iexact Hfrag
          · iexact Hres_tl
    · have hnf : isNestedMutSlot m.τ = Bool.false := Bool.eq_false_iff.mpr hns
      simp only [List.map_cons, absMutLoanInputsNested, hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨_, Hauth_tl⟩ Hmut
      icases Hmut with ⟨⟨%v_gb, Hloan, %Hplain⟩, Hmut_tl⟩
      ihave Hstep := absMutLoanInputsDag_to_borrowOutputs (A_in := A_in) hnd ms hvs nestedIns hm_tl $$ Hauth_tl Hmut_tl
      imod Hstep with ⟨Hbor_tl, Hres_tl⟩
      imodintro
      isplitl [Hloan Hbor_tl]
      · simp only [absMutBorrowOutputsNested, hnf, Bool.false_eq_true, ↓reduceIte]
        isplitr [Hbor_tl]
        · iexists v_gb; rw [← hm0.1]; iframe Hloan; ipureintro; exact Hplain
        · iexact Hbor_tl
      · simp only [absNestedLoanResiduals, hnf, Bool.false_eq_true, ↓reduceIte]
        iexact Hres_tl

private theorem absProjShrInputs_skip_nonLoans_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₁ ps₂ : List AbsProj}, (∀ p ∈ ps₁, p.isProjLoans = Bool.false) →
      absProjShrInputs (GF := GF) γt S_sym (ps₁ ++ ps₂) = absProjShrInputs γt S_sym ps₂
  | [], _, _ => rfl
  | p :: ps₁, _, h => by
    have hp := h p List.mem_cons_self
    cases p <;> simp [AbsProj.isProjLoans] at hp
    all_goals exact absProjShrInputs_skip_nonLoans_dag (ps₁ := ps₁) (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem absProjShrOutputs_skip_nonBorrows_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₁ ps₂ : List AbsProj}, (∀ p ∈ ps₂, p.isProjBorrows = Bool.false) →
      absProjShrOutputs (GF := GF) γt S_sym (ps₁ ++ ps₂) = absProjShrOutputs γt S_sym ps₁
  | [], ps₂, h => by
    induction ps₂ with
    | nil => rfl
    | cons p _ ih =>
      have hp := h p List.mem_cons_self
      cases p <;> simp [AbsProj.isProjBorrows] at hp
      all_goals exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
  | p :: ps₁, ps₂, h => by
    have ih := absProjShrOutputs_skip_nonBorrows_dag (GF := GF) (γt := γt) (S_sym := S_sym) (ps₁ := ps₁) (ps₂ := ps₂) h
    cases p <;> simp [absProjShrOutputs, ih]

private theorem absProjMutInputs_skip_nonLoans_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal}, (∀ p ∈ ps₁, p.isProjLoans = Bool.false) →
      absProjMutInputs (GF := GF) γt S_sym (ps₁ ++ ps₂) hvs = absProjMutInputs γt S_sym ps₂ hvs
  | [], _, _, _ => rfl
  | p :: ps₁, _, _, h => by
    have hp := h p List.mem_cons_self
    cases p <;> simp [AbsProj.isProjLoans] at hp
    all_goals exact absProjMutInputs_skip_nonLoans_dag (ps₁ := ps₁) (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem absProjMutOutputs_skip_nonBorrows_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal}, (∀ p ∈ ps₂, p.isProjBorrows = Bool.false) →
      absProjMutOutputs (GF := GF) γt S_sym (ps₁ ++ ps₂) hvs = absProjMutOutputs γt S_sym ps₁ hvs
  | [], ps₂, hvs, h => by
    induction ps₂ with
    | nil => cases hvs <;> rfl
    | cons p _ ih =>
      have hp := h p List.mem_cons_self
      cases p with
      | projBorrows _ _ _ => simp [AbsProj.isProjBorrows] at hp
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simpa [List.nil_append, absProjMutOutputs] using ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
  | p :: ps₁, ps₂, _, h => by
    have ih : ∀ vs, absProjMutOutputs (GF := GF) γt S_sym (ps₁ ++ ps₂) vs =
        absProjMutOutputs γt S_sym ps₁ vs := fun vs => absProjMutOutputs_skip_nonBorrows_dag (hvs := vs) h
    cases p <;> simp only [List.cons_append, absProjMutOutputs, ih]

private theorem absProjMutInputs_to_outputs_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    {bs : List InitSymBLeafDag} (hS_eq : ∀ b ∈ bs, S_sym b.σ = S_sym b.σ_ext) (hvs : List DataVal) :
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

private theorem absProjShrInputs_to_outputs_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    {bs : List InitSymBLeafDag} (hS_eq : ∀ b ∈ bs, S_sym b.σ = S_sym b.σ_ext) :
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

private theorem absPendingProjOutputs_eq_emp_of_nonPending_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List AbsProj} {hvs : List DataVal}, (∀ p ∈ ps, p.isPending = Bool.false) →
      hvs = [] → absPendingProjOutputs (GF := GF) γt M ctx inTable ps hvs = iprop(emp)
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, heq => nomatch heq
  | p :: ps, [], h, rfl => by
    have hp := h p List.mem_cons_self
    have ih := absPendingProjOutputs_eq_emp_of_nonPending_dag (GF := GF) (γt := γt) (M := M) (ctx := ctx)
      (inTable := inTable) (ps := ps) (hvs := []) (fun q hq => h q (.tail _ hq)) rfl
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp
    · simp [absPendingProjOutputs, ih]
    · simp [absPendingProjOutputs, ih]

private theorem absPendingProjShrOutputs_eq_emp_of_nonPending_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.false) →
      absPendingProjShrOutputs (GF := GF) γt M ctx ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have ih := absPendingProjShrOutputs_eq_emp_of_nonPending_dag (GF := GF) (γt := γt) (M := M) (ctx := ctx)
      (ps := ps) (fun q hq => h q (.tail _ hq))
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp <;>
      simp [absPendingProjShrOutputs, ih]

private theorem bigSepL_filter_nestedMut_eq_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γOf : Loan → GName) (r : RegionVar)
    (ms : List InitMutLeaf) :
    (([∗list] m ∈ ms.filter (fun m => isNestedMutSlot m.τ && (m.ρ == r)),
      γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val)) : IProp GF) ⊢
    [∗list] m ∈ ms.filter (fun m => m.ρ == r),
      if isNestedMutSlot m.τ then γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val) else iprop(emp) := by
  induction ms with
  | nil => exact .rfl
  | cons m ms ih =>
    by_cases h1 : isNestedMutSlot m.τ = Bool.true <;> by_cases h2 : (m.ρ == r) = Bool.true
    · simp only [List.filter_cons, h1, h2, Bool.and_self, ↓reduceIte]
      iintro ⟨H1, H2⟩; isplitl [H1]; · simp only [h1, ↓reduceIte]; iexact H1
      · iapply ih; iexact H2
    · simp only [List.filter_cons, h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have h1f : isNestedMutSlot m.τ = Bool.false := Bool.eq_false_iff.mpr h1
      simp only [List.filter_cons, h1f, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      iintro Htl; isplitl []; · simp [h1f]; ipureintro; trivial
      · iapply ih; iexact Htl
    · have h1f : isNestedMutSlot m.τ = Bool.false := Bool.eq_false_iff.mpr h1
      simp only [List.filter_cons, h1f, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem shrOutFullFold_isSome_iff_dag {es : List InitShrLeaf} {ℓ : Loan} :
    ((shrOutFullFold es) ℓ).isSome = Bool.true ↔ ∃ e ∈ es, e.ℓ_out = ℓ := by
  induction es with
  | nil => simp [shrOutFullFold, FracMap.empty]
  | cons e es ih =>
    simp only [shrOutFullFold, FracMap.add_apply, FracMap.single_apply]
    by_cases he : e.ℓ_out == ℓ
    · have h1 : e.ℓ_out = ℓ := beq_iff_eq.mp he
      subst h1; simp only [beq_self_eq_true, ↓reduceIte, optQpAdd]
      constructor
      · intro _; exact ⟨e, .head _, rfl⟩
      · intro _; cases ((shrOutFullFold es) e.ℓ_out) <;> rfl
    · have hne : e.ℓ_out ≠ ℓ := fun h => he (beq_iff_eq.mpr h)
      have hbf : (ℓ == e.ℓ_out) = Bool.false := beq_false_of_ne (Ne.symm hne)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, optQpAdd]
      cases hnone : ((shrOutFullFold es) ℓ)
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx_tl
        · exact hne
        · intro heq; have ht := ih.mpr ⟨x, hx_tl, heq⟩; rw [hnone] at ht; cases ht
      · simp only [Option.isSome_some, true_iff]; obtain ⟨x, hx, heq⟩ := ih.mp (by rw [hnone]; rfl)
        exact ⟨x, .tail _ hx, heq⟩

private theorem shrExtFullFold_isSome_iff_dag {es : List InitShrLeaf} {ℓ : Loan} :
    ((shrExtFullFold es) ℓ).isSome = Bool.true ↔ ∃ e ∈ es, e.ρ ≠ staticRegion ∧ e.ℓ_ext = ℓ :=
  shrExtFullFold_isSome_iff_static

private theorem initDag_main_entry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    (hL_mut : ∀ m ∈ muts, m.ρ ≠ staticRegion → L m.ℓ_out = L m.ℓ_ext)
    (hLS_shr : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → L e.ℓ_out = L e.ℓ_ext ∧ S e.ℓ_out = S e.ℓ_ext)
    (hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ = S_sym b.σ_ext)
    {γOf : Loan → GName} {ρ : SemEnv Eff} {id_r : AbsId} {r : RegionVar} {wa : List AbsId}
    (hne_r : r ≠ staticRegion)
    (hback : ρ.getBack id_r = some fun vals => Pure.pure vals)
    (A_in : List RegionAbs := []) (edges : List (AbsId × List DataTy) := []) (noPureShr : Bool := Bool.false) :
    let B_main : RegionAbs := {
      absId := id_r, regions := [r],
      vals := (A_ext r).1 ++ (A_out r).1, projs := (A_ext r).2 ++ (A_out r).2, waitsOn := wa,
      edgeOutTys := edges, noPureShr := noPureShr };
    ([∗list] m ∈ muts.filter (fun m => isNestedMutSlot m.τ && (m.ρ == r)),
      γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val)) ⊢
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ (initSyncResCtxDag γOf muts A_in)
      (shrOutFullFold (paramShrs.flatten.filter fun e => e.ρ == r))
      (shrExtFullFold (paramShrs.flatten.filter fun e => e.ρ == r)) B_main := by
  intro B_main
  have hns_r : ∀ e ∈ paramShrs.flatten.filter (fun e => e.ρ == r), e.ρ ≠ staticRegion := fun e he => by
    obtain ⟨_, hr_e⟩ := List.mem_filter.mp he
    have hr_eq : e.ρ = r := beq_iff_eq.mp hr_e
    exact hr_eq ▸ hne_r
  rw [ownAbsEntryNested_of_not_isStatic (isStatic_false_of_regions_singleton_ne rfl hne_r)]
  iintro HresAuth
  isplitl []
  · iapply TriplesAddrAgree.of_empty; rintro _ _ _ ⟨_, hz, hT⟩
    rcases List.mem_append.mp hz with h1 | h2
    · rcases (hb.ext_mem r _).mp h1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hT
    · rcases (hb.out_mem r _).mp h2 with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1] at hT
          cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, valShrNodes, valShrTriples] at hT
        · have hp := unfoldedValMatch_props_dag hm.2.2.2.2
          rcases hT with ⟨_, hn⟩ | ht
          · exact hp.2.2.2.2.2.1 _ _ hn
          · exact hp.2.2.2.2.2.2.1 _ _ _ ht
      · cases hT
  iexists (fun vals => Pure.pure vals), [], [], iprop(emp), iprop(emp),
    iprop([∗list] m ∈ muts.filter (fun m => isNestedMutSlot m.τ && (m.ρ == r)),
      γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val))
  have hshrs_out_nd : ((paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_out).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_out List.filter_sublist).nodup hb.shrs_out_nodup
  have hshrs_ext_nd : ((paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hb.shrs_ext_nodup
  have he_sub : (A_ext r).2 = (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map
      (fun b => AbsProj.projBorrows b.σ_ext b.τ [r]) := hb.ext_projs_eq r
  have ho_sub : (A_out r).2 = (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map
      (fun b => AbsProj.projLoans b.σ b.τ [r]) := hb.out_projs_eq r
  have hno_l : ∀ p ∈ (A_ext r).2, p.isProjLoans = Bool.false := fun p hp => by
    rw [he_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hno_b : ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false := fun p hp => by
    rw [ho_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hno_pend : ∀ p ∈ (A_ext r).2 ++ (A_out r).2, p.isPending = Bool.false := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · rw [he_sub] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    · rw [ho_sub] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
  have hS_sub : ∀ b ∈ symBs.filter (fun b => b.isOwned && b.τ.containsRegion r),
      S_sym b.σ = S_sym b.σ_ext := fun b hb' => by
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hb'
    simp only [Bool.and_eq_true] at hm2; exact hS_eq b hm1 hm2.1
  have hfq_sub : ∀ ℓ, ((shrOutFullFold (paramShrs.flatten.filter fun e => e.ρ == r)) ℓ).isSome = Bool.true →
      B_main.containsLoanShr ℓ = Bool.true := fun ℓ h => by
    obtain ⟨e, he, rfl⟩ := shrOutFullFold_isSome_iff_dag.mp h
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    simp only [B_main, RegionAbs.containsLoanShr, List.any_eq_true]
    exact ⟨Val.loanShr e.ℓ_out e.v_in,
      List.mem_append.mpr (.inr ((hb.out_mem r _).mpr (.inl ⟨e, he1, beq_iff_eq.mp he2, rfl⟩))),
      by simp [Val.containsLoanShr]⟩
  have hf_ext_cov : ∀ ℓ, ((shrExtFullFold (paramShrs.flatten.filter fun e => e.ρ == r)) ℓ).isSome = Bool.true →
      ℓ ∈ (paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext := fun ℓ h => by
    obtain ⟨e, he, _, rfl⟩ := shrExtFullFold_isSome_iff_dag.mp h
    exact List.mem_map_of_mem he
  have hcb_eq : ∀ ℓ, ((shrExtFullFold (paramShrs.flatten.filter fun e => e.ρ == r)) ℓ).isSome =
      B_main.containsTopBorrowShrRes ℓ := fun ℓ => Bool.eq_iff_iff.mpr ⟨fun h => by
    obtain ⟨e, he, _, rfl⟩ := shrExtFullFold_isSome_iff_dag.mp h
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    simp only [B_main, RegionAbs.containsTopBorrowShrRes, List.any_eq_true]
    exact ⟨Val.borrowShr e.ℓ_ext e.τ,
      List.mem_append.mpr (.inl ((hb.ext_mem r _).mpr (.inl ⟨e, he1, beq_iff_eq.mp he2, rfl⟩))),
      by simp [Val.containsTopBorrowShrRes]⟩,
    fun h => by
      simp only [B_main, RegionAbs.containsTopBorrowShrRes, List.any_eq_true] at h
      obtain ⟨w, hw, hcb⟩ := h
      rcases List.mem_append.mp hw with h1 | h2
      · rcases (hb.ext_mem r _).mp h1 with ⟨e, he1, he2, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [Val.containsTopBorrowShrRes, beq_iff_eq] at hcb
          subst hcb
          exact shrExtFullFold_isSome_iff_dag.mpr
            ⟨e, List.mem_filter.mpr ⟨he1, beq_iff_eq.mpr he2⟩, he2 ▸ hne_r, rfl⟩
        · simp [Val.containsTopBorrowShrRes] at hcb
      · rcases (hb.out_mem r _).mp h2 with ⟨e, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          simp [Val.containsTopBorrowShrRes] at hcb⟩
  isplitl []
  · ipureintro; refine ⟨hback, hfq_sub, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  isplitl []; · simp [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl [HresAuth]; · iexact HresAuth
  dsimp only [InterpAbsNested]
  isplitl []; · ipureintro; exact hcb_eq
  isplit
  · iintro _ %ls_in ⟨%hls, %hcov⟩ Hshr _ _ Hpshr _ _ _
    imodintro; iexists ((paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext)
    isplitl []; · ipureintro; exact ⟨hshrs_ext_nd, hf_ext_cov⟩
    isplitl [Hshr]
    · iapply (shrTokBag_out_to_ext_ns hns_r hshrs_out_nd hshrs_ext_nd
        (fun e he => hLS_shr e (List.mem_filter.mp he).1 (hns_r e he)) hls hcov)
      iexact Hshr
    isplitl [Hpshr]
    · irevert Hpshr; dsimp only [B_main]
      rw [absProjShrInputs_skip_nonLoans_dag (GF := GF) hno_l,
        absProjShrOutputs_skip_nonBorrows_dag (GF := GF) hno_b, he_sub, ho_sub]
      iapply (absProjShrInputs_to_outputs_dag hS_sub)
    isplitl []; · dsimp only [B_main]; rw [absPendingProjShrOutputs_eq_emp_of_nonPending_dag hno_pend]; ipureintro; trivial
    isplitl []; · iapply emp_to_absChildOutShrOutputs_syncDag; ipureintro; trivial
    · simp [extraShrEval]; ipureintro; trivial
  · iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in ⟨%hallLen, %hls, %hcov⟩ Hwp Hmut Hpmut Hpnd _ _ _ Hres _ _ Hshr _ _ Hpshr
    have hmut_tys : regionAbsLoanMutTys B_main =
        (muts.filter fun m => m.ρ == r).map (fun m => (m.ℓ_out, m.τ)) := by
      simp only [B_main, regionAbsLoanMutTys, List.flatMap_append]
      have hl_e : (A_ext r).1.flatMap activeLoanMutTys = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.ext_mem r _).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      rw [hl_e, List.nil_append, hb.mut_out r]
    have hbor_tys : regionAbsBorrowMutTys B_main =
        (muts.filter fun m => m.ρ == r).map (fun m => (m.ℓ_ext, m.τ)) := by
      simp only [B_main, regionAbsBorrowMutTys, List.flatMap_append]
      have hb_o : (A_out r).1.flatMap activeBorrowMutTys = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.out_mem r _).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · have hm := hb.shr_match e he
            cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
            · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, activeBorrowMutTys]
            · exact (unfoldedValMatch_props_dag hm.2.2.2.2).2.2.1
          · rfl
      rw [hb_o, List.append_nil, hb.mut_ext r]
    have hlen_lmd : B_main.loansMutData.length = (muts.filter fun m => m.ρ == r).length := by
      have hl_e : (A_ext r).1.flatMap Val.activeLoansMutData = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.ext_mem r _).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      have hlen_o : ((A_out r).1.flatMap Val.activeLoansMutData).length =
          ((A_out r).1.flatMap activeLoanMutTys).length := by
        have hmem : ∀ w ∈ (A_out r).1, (w.activeLoansMutData).length = (activeLoanMutTys w).length := fun w hw => by
          rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · have hm := hb.shr_match e he
            cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
            · rw [hm.1]; cases htb : e.τ.hasBorrows <;>
                simp [Val.mkSym, htb, Val.activeLoansMutData, activeLoanMutTys]
            · simp [Val.activeLoansMutData, activeLoanMutTys,
                hm.2.2.2.2.valProps.2.2.1, hm.2.2.2.2.valProps.2.2.2.2.2.2]
          · simp [Val.activeLoansMutData, activeLoanMutTys]
        clear hl_e hmut_tys hbor_tys
        generalize (A_out r).1 = ws at hmem
        induction ws with
        | nil => rfl
        | cons w ws ih =>
          simp only [List.flatMap_cons, List.length_append]
          rw [hmem w (.head _), ih fun u hu => hmem u (.tail _ hu)]
      simp only [B_main, RegionAbs.loansMutData, List.flatMap_append, hl_e, List.nil_append]
      rw [hlen_o, hb.mut_out r, List.length_map]
    have hlen_bmd : B_main.borrowsMutData.length = (muts.filter fun m => m.ρ == r).length := by
      have hb_o : (A_out r).1.flatMap Val.activeBorrowsMutData = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.out_mem r _).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · have hm := hb.shr_match e he
            cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
            · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.activeBorrowsMutData]
            · simp [Val.activeBorrowsMutData, hm.2.2.2.2.valProps.2.2.2.1]
          · rfl
      have hlen_e : ((A_ext r).1.flatMap Val.activeBorrowsMutData).length =
          ((A_ext r).1.flatMap activeBorrowMutTys).length := by
        have hmem : ∀ w ∈ (A_ext r).1, (w.activeBorrowsMutData).length = (activeBorrowMutTys w).length := fun w hw => by
          rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
            simp [Val.activeBorrowsMutData, activeBorrowMutTys]
        clear hb_o hmut_tys hbor_tys hlen_lmd
        generalize (A_ext r).1 = ws at hmem
        induction ws with
        | nil => rfl
        | cons w ws ih =>
          simp only [List.flatMap_cons, List.length_append]
          rw [hmem w (.head _), ih fun u hu => hmem u (.tail _ hu)]
      simp only [B_main, RegionAbs.borrowsMutData, List.flatMap_append, hb_o, List.append_nil]
      rw [hlen_e, hb.mut_ext r, List.length_map]
    have hlen_nlm : B_main.numLoansMut = (muts.filter fun m => m.ρ == r).length := by
      have hl_e : (A_ext r).1.flatMap Val.activeLoansMutI = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.ext_mem r _).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      have hlen_o : ((A_out r).1.flatMap Val.activeLoansMutI).length =
          ((A_out r).1.flatMap activeLoanMutTys).length := by
        have hmem : ∀ w ∈ (A_out r).1, (w.activeLoansMutI).length = (activeLoanMutTys w).length := fun w hw => by
          rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · have hm := hb.shr_match e he
            cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
            · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.activeLoansMutI, activeLoanMutTys]
            · simp [Val.activeLoansMutI, activeLoanMutTys,
                (unfoldedValMatch_props_dag hm.2.2.2.2).1, hm.2.2.2.2.valProps.2.2.2.2.2.2]
          · simp [Val.activeLoansMutI, activeLoanMutTys]
        clear hl_e hmut_tys hbor_tys hlen_lmd hlen_bmd
        generalize (A_out r).1 = ws at hmem
        induction ws with
        | nil => rfl
        | cons w ws ih =>
          simp only [List.flatMap_cons, List.length_append]
          rw [hmem w (.head _), ih fun u hu => hmem u (.tail _ hu)]
      simp only [B_main, RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI,
        List.flatMap_append, hl_e, List.nil_append]
      rw [hlen_o, hb.mut_out r, List.length_map]
    have hlen_nbm : B_main.numBorrowsMut = (muts.filter fun m => m.ρ == r).length := by
      have hb_o : (A_out r).1.flatMap Val.activeBorrowsMutI = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.out_mem r _).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · have hm := hb.shr_match e he
            cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
            · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.activeBorrowsMutI]
            · simp [Val.activeBorrowsMutI, (unfoldedValMatch_props_dag hm.2.2.2.2).2.1]
          · rfl
      have hlen_e : ((A_ext r).1.flatMap Val.activeBorrowsMutI).length =
          ((A_ext r).1.flatMap activeBorrowMutTys).length := by
        have hmem : ∀ w ∈ (A_ext r).1, (w.activeBorrowsMutI).length = (activeBorrowMutTys w).length := fun w hw => by
          rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
            simp [Val.activeBorrowsMutI, activeBorrowMutTys]
        clear hb_o hmut_tys hbor_tys hlen_lmd hlen_bmd hlen_nlm
        generalize (A_ext r).1 = ws at hmem
        induction ws with
        | nil => rfl
        | cons w ws ih =>
          simp only [List.flatMap_cons, List.length_append]
          rw [hmem w (.head _), ih fun u hu => hmem u (.tail _ hu)]
      simp only [B_main, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI,
        List.flatMap_append, hb_o, List.append_nil]
      rw [hlen_e, hb.mut_ext r, List.length_map]
    have hlen_proj : B_main.projLoansData.length = B_main.projBorrowsData.length := by
      dsimp only [B_main, RegionAbs.projLoansData, RegionAbs.projBorrowsData]
      rw [List.filterMap_append, List.filterMap_append]
      have h1 : (A_ext r).2.filterMap AbsProj.projLoansSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rw [he_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      have h2 : (A_out r).2.filterMap AbsProj.projBorrowsSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rw [ho_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      rw [h1, List.nil_append, h2, List.append_nil, ho_sub, he_sub, List.filterMap_map, List.filterMap_map]
      clear h1 h2 hlen_lmd hlen_bmd hlen_nlm hlen_nbm hmut_tys hbor_tys
      induction (symBs.filter fun b => b.isOwned && b.τ.containsRegion r) with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.filterMap_cons, Function.comp_def, AbsProj.projLoansSlotData?,
          AbsProj.projBorrowsSlotData?] at ih ⊢
        cases giveBackDataTy? [r] b.τ <;> simp [ih]
    have hpnd_in_nil : B_main.pendingProjLoansData = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        have hnp := hno_pend p hp; cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans,
          AbsProj.isPendingProjBorrows] at hnp <;> rfl
    have hpnd_out_nil : B_main.pendingProjBorrowsData = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        have hnp := hno_pend p hp; cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans,
          AbsProj.isPendingProjBorrows] at hnp <;> rfl
    have hch_nil : B_main.childOutSlotData (initSyncResCtxDag (GF := GF) γOf muts A_in).edgeChildTys = [] := by
      simp [RegionAbs.childOutSlotData, initSyncResCtxDag, List.flatMap_eq_nil_iff]
    have hout_len : B_main.allOutSlotData.length = allIns.length := by
      rw [hallLen]
      simp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, hpnd_out_nil, List.append_nil,
        RegionAbs.allInSlotData, RegionAbs.inSlotData, hpnd_in_nil, hch_nil, List.length_append,
        List.length_map, hlen_lmd, hlen_bmd, hlen_proj]
    have hret_eq : LeanDev.ITree.Iris.wpMWithFail (hlc := hlc) (GF := GF) (E := Eff) M Φ_fail
        (Pure.pure allIns) Ψ = iprop(|={M}=> Ψ allIns) := by
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      exact LeanDev.ITree.Iris.wpWithFail_ret allIns Ψ
    irevert Hwp; rw [hret_eq]; iintro Hwp; imod Hwp with HΨ
    have hdrop_eq : List.take B_main.projLoansData.length (List.drop B_main.numLoansMut allIns) =
        List.drop B_main.numLoansMut allIns := by
      rw [List.take_of_length_le]; rw [List.length_drop, hallLen]
      simp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, hpnd_in_nil, hch_nil, List.append_nil,
        List.length_append, List.length_map, hlen_lmd, hlen_nlm]; omega
    have htake_out_mut : List.take B_main.numBorrowsMut (List.take B_main.allOutSlotData.length allIns) =
        List.take B_main.numLoansMut allIns := by
      rw [hout_len, List.take_length, hlen_nbm, hlen_nlm]
    have hdrop_out_proj : List.drop B_main.numBorrowsMut
        (List.take B_main.numOutSlots (List.take B_main.allOutSlotData.length allIns)) =
        List.drop B_main.numLoansMut allIns := by
      have hno : B_main.numOutSlots = B_main.allOutSlotData.length := by
        simp [RegionAbs.numOutSlots, RegionAbs.allOutSlotData, hpnd_out_nil]
      rw [hno, hout_len, List.take_length, List.take_length, hlen_nbm, hlen_nlm]
    have hpend_out_nil : List.drop B_main.numOutSlots (List.take B_main.allOutSlotData.length allIns) = [] := by
      have hno : B_main.numOutSlots = B_main.allOutSlotData.length := by
        simp [RegionAbs.numOutSlots, RegionAbs.allOutSlotData, hpnd_out_nil]
      rw [hno, hout_len, List.take_length, List.drop_length]
    have hm_rel : ∀ m ∈ muts.filter (fun m => m.ρ == r),
        L m.ℓ_out = L m.ℓ_ext ∧ (isNestedMutSlot m.τ = Bool.true → m ∈ muts) := fun m hm => by
      obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
      have hr_m : m.ρ = r := beq_iff_eq.mp hm2
      exact ⟨hL_mut m hm1 (hr_m ▸ hne_r), fun _ => hm1⟩
    ihave Hres' := (bigSepL_filter_nestedMut_eq_dag (hlc := hlc) (GF := GF) γOf r muts) $$ Hres
    irevert Hmut; rw [hmut_tys]; iintro Hmut
    ihave HmutStep := absMutLoanInputsDag_to_borrowOutputs hb.muts_out_nodup
      (muts.filter fun m => m.ρ == r) (List.take B_main.numLoansMut allIns) nestedIns hm_rel $$
      Hres' Hmut
    imod HmutStep with ⟨Hbm_out, Hres_out⟩
    imodintro
    iexists allIns, ((paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext)
    isplitl []
    · ipureintro; exact ⟨by simp [NestedResCtx.childTys, initSyncResCtxDag, hout_len, list_map_zero_sum_dag], hshrs_ext_nd, hf_ext_cov⟩
    iframe HΨ
    isplitl [Hbm_out]
    · rw [hbor_tys, htake_out_mut]; iexact Hbm_out
    isplitl [Hpmut]
    · rw [hdrop_out_proj]; irevert Hpmut
      rw [hdrop_eq, hlen_nlm]; dsimp only [B_main]
      rw [absProjMutInputs_skip_nonLoans_dag (GF := GF) hno_l,
        absProjMutOutputs_skip_nonBorrows_dag (GF := GF) hno_b, he_sub, ho_sub]
      iapply (absProjMutInputs_to_outputs_dag hS_sub)
    isplitl []
    · rw [hpend_out_nil]; dsimp only [B_main]
      rw [absPendingProjOutputs_eq_emp_of_nonPending_dag hno_pend rfl]; ipureintro; trivial
    isplitl [Hres_out]
    · iexact Hres_out
    isplitl []; · simp [hout_len]; iapply emp_to_absChildOutOutputs_syncDag; ipureintro; trivial
    isplitl []; · iapply emp_to_absChildOutShrOutputs_syncDag; ipureintro; trivial
    isplitl [Hshr]
    · iapply (shrTokBag_out_to_ext_ns hns_r hshrs_out_nd hshrs_ext_nd
        (fun e he => hLS_shr e (List.mem_filter.mp he).1 (hns_r e he)) hls hcov)
      iexact Hshr
    isplitl [Hpshr]
    · irevert Hpshr; dsimp only [B_main]
      rw [absProjShrInputs_skip_nonLoans_dag (GF := GF) hno_l,
        absProjShrOutputs_skip_nonBorrows_dag (GF := GF) hno_b, he_sub, ho_sub]
      iapply (absProjShrInputs_to_outputs_dag hS_sub)
    isplitl []; · simp [extraOutsEval]; ipureintro; trivial
    · simp [extraShrEval]; ipureintro; trivial

private theorem bigSepL_split_filter_dag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {α : Type _} (P : α → IProp GF) (p : α → Bool) :
    ∀ (xs : List α), (([∗list] x ∈ xs, P x) : IProp GF) ⊢
      ([∗list] x ∈ xs.filter p, P x) ∗ ([∗list] x ∈ xs.filter (fun x => !p x), P x)
  | [] => by simp only [List.filter_nil]; exact BI.emp_sep.symm.1
  | x :: xs => by
    have ih := bigSepL_split_filter_dag P p xs
    by_cases hp : p x = Bool.true
    · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hx, Htl⟩; ihave ⟨H1, H2⟩ := ih $$ Htl
      isplitl [Hx H1]
      · isplitl [Hx]
        · iexact Hx
        · iexact H1
      · iexact H2
    · have hpf : p x = Bool.false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      iintro ⟨Hx, Htl⟩; ihave ⟨H1, H2⟩ := ih $$ Htl
      isplitl [H1]; · iexact H1
      · isplitl [Hx]
        · iexact Hx
        · iexact H2

private theorem bigSepL_partition_by_region_dag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (P : InitMutLeaf → IProp GF) :
    ∀ (rs : List RegionVar) (ms : List InitMutLeaf),
      rs.Nodup → (∀ m ∈ ms, m.ρ ∈ rs) →
      (([∗list] m ∈ ms, P m) : IProp GF) ⊢
        [∗list] r ∈ rs, [∗list] m ∈ ms.filter (fun m => m.ρ == r), P m
  | [], [], _, _ => .rfl
  | [], m :: _, _, hm => False.elim (List.not_mem_nil (hm m List.mem_cons_self))
  | r :: rs, ms, hnd, hm => by
    rw [List.nodup_cons] at hnd
    have hm_tl : ∀ m ∈ ms.filter (fun m => !(m.ρ == r)), m.ρ ∈ rs := fun m hmf => by
      obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hmf
      rcases List.mem_cons.mp (hm m hm1) with rfl | hr
      · simp at hm2
      · exact hr
    iintro Hms
    ihave ⟨H1, H2⟩ := bigSepL_split_filter_dag P (fun m => m.ρ == r) ms $$ Hms
    isplitl [H1]; · iexact H1
    · ihave Htl := bigSepL_partition_by_region_dag P rs (ms.filter fun m => !(m.ρ == r)) hnd.2 hm_tl $$ H2
      have heq_sub : ∀ r' ∈ rs, (ms.filter fun m => !(m.ρ == r)).filter (fun m => m.ρ == r') =
          ms.filter (fun m => m.ρ == r') := fun r' hr' => by
        rw [List.filter_filter]; refine List.filter_congr fun m _ => ?_
        by_cases h1 : m.ρ == r' <;> simp [h1]
        rintro rfl; exact hnd.1 (beq_iff_eq.mp h1 ▸ hr')
      clear hm hm_tl
      have hcongr : ∀ rs' : List RegionVar,
          (∀ r' ∈ rs', (ms.filter fun m => !(m.ρ == r)).filter (fun m => m.ρ == r') =
            ms.filter (fun m => m.ρ == r')) →
          (([∗list] r' ∈ rs', [∗list] m ∈ (ms.filter fun m => !(m.ρ == r)).filter (fun m => m.ρ == r'), P m) : IProp GF) ⊢
            [∗list] r' ∈ rs', [∗list] m ∈ ms.filter (fun m => m.ρ == r'), P m := by
        intro rs' hsub; induction rs' with
        | nil => exact .rfl
        | cons r' rs'' ih =>
          iintro ⟨H1, H2⟩; isplitl [H1]
          · rw [hsub r' List.mem_cons_self]; iexact H1
          · iapply (ih fun x hx => hsub x (.tail _ hx)); iexact H2
      iapply (hcongr rs heq_sub); iexact Htl

private theorem lookupDagAbsId_mem_pair_dag {absIds : List AbsId} {rs : List RegionVar}
    (hlen : absIds.length = rs.length) (hnd : rs.Nodup) {r : RegionVar} (hr : r ∈ rs) :
    ∃ id, lookupDagAbsId? (absIds.zip rs) r = some id ∧ (id, r) ∈ absIds.zip rs := by
  induction absIds generalizing rs with
  | nil => cases rs <;> simp at hlen hr
  | cons a absIds ih =>
    cases rs with
    | nil => simp at hlen
    | cons r0 rs =>
      rw [List.nodup_cons] at hnd
      simp only [List.zip_cons_cons, lookupDagAbsId?, List.findSome?_cons]
      by_cases he : r0 == r
      · rw [beq_iff_eq] at he; subst he; exact ⟨a, by simp, List.mem_cons_self⟩
      · have hr' : r ∈ rs := (List.mem_cons.mp hr).resolve_left fun h => he (beq_iff_eq.mpr h.symm)
        obtain ⟨id, h1, h2⟩ := ih (Nat.succ.inj hlen) hnd.2 hr'
        have hf : (r0 == r) = Bool.false := Bool.eq_false_iff.mpr he
        exact ⟨id, by simpa [lookupDagAbsId?, hf] using h1, List.mem_cons_of_mem _ h2⟩

private theorem initRegionOf_mem_dag {absIds : List AbsId} {regions : List RegionVar}
    (hlen : absIds.length = regions.length) (hnd : absIds.Nodup)
    {id : AbsId} {r : RegionVar} (hm : (id, r) ∈ absIds.zip regions) :
    initRegionOf absIds regions id = some r := by
  induction absIds generalizing regions with
  | nil => cases hm
  | cons a absIds ih =>
    cases regions with
    | nil => cases hm
    | cons r0 regions =>
      rw [List.nodup_cons] at hnd
      simp only [initRegionOf, List.zip_cons_cons, List.find?_cons]
      rcases List.mem_cons.mp hm with heq | htl
      · cases heq; simp
      · have hne : a ≠ id := fun h => hnd.1 (h ▸ (List.of_mem_zip htl).1)
        have hf : (a == id) = Bool.false := beq_false_of_ne hne
        simpa [initRegionOf, hf] using ih (Nat.succ.inj hlen) hnd.2 htl

private theorem initRegionOf_none_of_not_mem_dag {absIds : List AbsId} {regions : List RegionVar}
    {id : AbsId} (hnot : id ∉ absIds) :
    initRegionOf absIds regions id = none := by
  unfold initRegionOf
  have hf : (absIds.zip regions).find? (fun p => p.1 == id) = none :=
    List.find?_eq_none.mpr fun p hp he => hnot ((beq_iff_eq.mp he) ▸ (List.of_mem_zip hp).1)
  rw [hf]; rfl

theorem foldAbsFrac_buildDag_eq {shrs : List InitShrLeaf} {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pProjs : RegionVar → List AbsProj}
    {mVals : RegionVar → List Val} {mProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlenAbs : absIds.length = regions.length) (hlenPipe : pipeIds.length = nestedInner.length)
    (hndAll : (absIds ++ pipeIds).Nodup) (hndReg : regions.Nodup) (hndNi : nestedInner.Nodup)
    (hnoStaticReg : regions.contains staticRegion = Bool.false)
    (hshrs_reg : ∀ e ∈ shrs, e.ρ ≠ staticRegion → e.ρ ∈ regions) :
    foldAbsFrac (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives (fun _ => [])
        pProjs mVals mProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr)
      (initFracsOut shrs absIds regions) = shrExtFullFold shrs := by
  have hndA := (List.nodup_append.mp hndAll).1
  have hdisj := (List.nodup_append.mp hndAll).2.2
  have hstep : ∀ rs : List RegionVar, rs.Nodup → (∀ r ∈ rs, r ∈ regions) →
      foldAbsFrac (rs.flatMap fun ρ =>
        let id_main := (lookupDagAbsId? (absIds.zip regions) ρ).getD 0
        let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
          (lookupDagAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
        let outlEdgesOut :=
          (regions.filter (fun r_long => (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)).filterMap
            fun r_long => (lookupDagAbsId? (absIds.zip regions) r_long).map fun id_long => (id_long, outlEdgeTys ρ r_long)
        let mainWaitsOutl := (outlivesChildrenFor regions nestedInner outerOf outlives ρ).filterMap
          (lookupDagAbsId? (absIds.zip regions))
        if nestedInner.contains ρ then
          let id_pipe := (lookupDagAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          let pipeWaits := ((outerOf ρ).filter (fun ρ' => regions.contains ρ')).filterMap
            (lookupDagAbsId? (absIds.zip regions))
          [{ absId := id_pipe, regions := [ρ], vals := [], projs := pProjs ρ,
             waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
           { absId := id_main, regions := [ρ], vals := mVals ρ, projs := mProjs ρ,
             waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
             noPureShr := noPureShr }]
        else
          [{ absId := id_main, regions := [ρ], vals := mVals ρ, projs := mProjs ρ,
             waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
             noPureShr := noPureShr }])
        (initFracsOut shrs absIds regions) =
      shrExtFullFold (shrs.filter fun e => rs.contains e.ρ) := by
    intro rs hnd_rs hrs; induction rs with
    | nil =>
      have hf : shrs.filter (fun _ => Bool.false) = [] :=
        List.filter_eq_nil_iff.mpr fun _ _ => Bool.false_ne_true
      simp only [List.flatMap_nil, foldAbsFrac, List.contains_nil]
      rw [hf]; rfl
    | cons r rs ih =>
      rw [List.nodup_cons] at hnd_rs
      have ih' := ih hnd_rs.2 fun x hx => hrs x (.tail _ hx)
      obtain ⟨id_m, hl_m, hm_m⟩ := lookupDagAbsId_mem_pair_dag hlenAbs hndReg (hrs r List.mem_cons_self)
      have hro : initRegionOf absIds regions id_m = some r := initRegionOf_mem_dag hlenAbs hndA hm_m
      have hfm : initFracsOut shrs absIds regions id_m = shrExtFullFold (shrs.filter fun e => e.ρ == r) := by
        simp [initFracsOut, hro]
      have hsplit : shrExtFullFold (shrs.filter fun e => (r :: rs).contains e.ρ) =
          FracMap.add (shrExtFullFold (shrs.filter fun e => e.ρ == r))
            (shrExtFullFold (shrs.filter fun e => rs.contains e.ρ)) := by
        clear ih ih' hro hfm
        have hpred : (fun e : InitShrLeaf => (r :: rs).contains e.ρ) =
            (fun e : InitShrLeaf => e.ρ == r || rs.contains e.ρ) := by
          funext e; by_cases h1 : e.ρ = r <;> by_cases h2 : e.ρ ∈ rs <;> simp [h1, h2]
        rw [hpred]
        induction shrs with
        | nil => simp [shrExtFullFold]
        | cons e es ihs =>
          have ihs' := ihs fun x hx => hshrs_reg x (.tail _ hx)
          by_cases h1 : e.ρ == r <;> by_cases h2 : rs.contains e.ρ
          · exfalso; exact hnd_rs.1 (beq_iff_eq.mp h1 ▸ List.contains_iff_mem.mp h2)
          · have hne_e : e.ρ ≠ staticRegion :=
              (beq_iff_eq.mp h1).symm ▸ ne_staticRegion_of_mem_regions hnoStaticReg (hrs r List.mem_cons_self)
            simp only [List.filter_cons, h1, h2, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
            rw [shrExtFullFold_cons_of_ne_static hne_e, shrExtFullFold_cons_of_ne_static hne_e,
              FracMap.add_assoc, ihs']
          · have hne_e : e.ρ ≠ staticRegion :=
              ne_staticRegion_of_mem_regions hnoStaticReg (hrs e.ρ (.tail _ (List.contains_iff_mem.mp h2)))
            simp only [List.filter_cons, h1, h2, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
            rw [shrExtFullFold_cons_of_ne_static hne_e, shrExtFullFold_cons_of_ne_static hne_e,
              ihs', ← FracMap.add_assoc, FracMap.add_comm (FracMap.single e.ℓ_ext e.q.toShrFrac),
              FracMap.add_assoc]
          · simp only [List.filter_cons, h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact ihs'
      simp only [List.flatMap_cons]
      rw [foldAbsFrac_append, ih', hsplit]
      by_cases hc : nestedInner.contains r
      · obtain ⟨id_p, hl_p, hm_p⟩ := lookupDagAbsId_mem_pair_dag hlenPipe hndNi (List.contains_iff_mem.mp hc)
        have hp_not : id_p ∉ absIds := fun h => hdisj id_p h id_p (List.of_mem_zip hm_p).1 rfl
        have hfp : initFracsOut shrs absIds regions id_p = FracMap.empty := by
          simp [initFracsOut, initRegionOf_none_of_not_mem_dag hp_not]
        simp only [hc, ↓reduceIte, foldAbsFrac, List.foldr_cons, List.foldr_nil, hl_p, hl_m,
          Option.getD_some, hfp, hfm, FracMap.empty_add, FracMap.add_empty]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, foldAbsFrac, List.foldr_cons, List.foldr_nil,
          hl_m, Option.getD_some, hfm, FracMap.add_empty]
  dsimp only [buildDagAbsList]
  rw [hstep regions hndReg (fun _ h => h)]
  clear hstep
  induction shrs with
  | nil => rfl
  | cons e es ihs =>
    have ihs' := ihs fun x hx => hshrs_reg x (.tail _ hx)
    by_cases hst : e.ρ = staticRegion
    · have hnc : regions.contains e.ρ = Bool.false := hst ▸ hnoStaticReg
      have hbeq : (e.ρ == staticRegion) = Bool.true := beq_iff_eq.mpr hst
      rw [List.filter_cons, hnc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ihs']
      dsimp only [shrExtFullFold]
      simp only [hbeq, ↓reduceIte]
    · have hc : regions.contains e.ρ = Bool.true := List.contains_iff_mem.mpr (hshrs_reg e (.head _) hst)
      have hbeq : (e.ρ == staticRegion) = Bool.false := beq_false_of_ne hst
      rw [List.filter_cons, hc]
      simp only [↓reduceIte]
      dsimp only [shrExtFullFold]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ihs']

private theorem initDagAbsList_own {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {fd : FunDecl}
    {absIds pipeIds : List AbsId}
    {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag fd.params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hndAll : (absIds ++ pipeIds).Nodup) (hndReg : fd.regions.Nodup)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hmut_regs : ∀ m ∈ muts, m.ρ ≠ staticRegion → m.ρ ∈ fd.regions)
    (hmut_nest_ns : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.ρ ≠ staticRegion)
    (hshr_regs : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → e.ρ ∈ fd.regions)
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    (hL_mut : ∀ m ∈ muts, m.ρ ≠ staticRegion → L m.ℓ_out = L m.ℓ_ext)
    (hLS_shr : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → L e.ℓ_out = L e.ℓ_ext ∧ S e.ℓ_out = S e.ℓ_ext)
    (hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ = S_sym b.σ_ext)
    {γOf : Loan → GName} {ρ : SemEnv Eff}
    (noPureShr : Bool := Bool.false)
    (hbacks : ∀ id ∈ (buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds fd.outerRegionsOfInnerDag
        fd.outlives (fun _ => []) (fun r => P_ext r ++ P_out r) (fun r => (A_ext r).1 ++ (A_out r).1)
        (fun r => (A_ext r).2 ++ (A_out r).2) (fun _ => []) (fun _ _ => []) (fun _ _ => []) noPureShr).map RegionAbs.absId,
      ρ.getBack id = some fun vals => Pure.pure vals) :
    let shrs := paramShrs.flatten;
    let A_in := buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds fd.outerRegionsOfInnerDag
      fd.outlives (fun _ => []) (fun r => P_ext r ++ P_out r) (fun r => (A_ext r).1 ++ (A_out r).1)
      (fun r => (A_ext r).2 ++ (A_out r).2) (fun _ => []) (fun _ _ => []) (fun _ _ => []) noPureShr;
    foldAbsFrac A_in (initFracsOut shrs absIds fd.regions) = shrExtFullFold shrs ∧
    (([∗list] m ∈ muts.filter (fun m => isNestedMutSlot m.τ),
        γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val)) ⊢
      OwnAbsListNested (GF := GF) γt E L S S_sym ρ (initSyncResCtxDag γOf muts A_in)
        (initFracsReq shrs absIds fd.regions) (initFracsOut shrs absIds fd.regions) A_in) := by
  intro shrs A_in
  have hndNi : fd.nestedInnerRegionsDag.Nodup := hndReg.filter _
  refine ⟨foldAbsFrac_buildDag_eq hlenAbs hlenPipe hndAll hndReg hndNi hnoStaticReg hshr_regs, ?_⟩
  have hndA := (List.nodup_append.mp hndAll).1
  have hdisj := (List.nodup_append.mp hndAll).2.2
  have hmut_f_regs : ∀ m ∈ muts.filter (fun m => isNestedMutSlot m.τ), m.ρ ∈ fd.regions := fun m hm => by
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
    exact hmut_regs m hm1 (hmut_nest_ns m hm1 hm2)
  have hpart := bigSepL_partition_by_region_dag (fun m => (γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val) : IProp GF))
    fd.regions (muts.filter fun m => isNestedMutSlot m.τ) hndReg hmut_f_regs
  iintro Hauths
  ihave Hparts := hpart $$ Hauths
  have hstep : ∀ rs : List RegionVar, (∀ r ∈ rs, r ∈ fd.regions) →
      (∀ id ∈ (rs.flatMap fun ρ_r =>
        let id_main := (lookupDagAbsId? (absIds.zip fd.regions) ρ_r).getD 0
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (fd.outerRegionsOfInnerDag r_in).contains ρ_r)).filterMap fun r_in =>
          (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
        let outlEdgesOut :=
          (fd.regions.filter (fun r_long => (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ_r)).filterMap
            fun r_long => (lookupDagAbsId? (absIds.zip fd.regions) r_long).map fun id_long => (id_long, ([] : List DataTy))
        let mainWaitsOutl := (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives ρ_r).filterMap
          (lookupDagAbsId? (absIds.zip fd.regions))
        if fd.nestedInnerRegionsDag.contains ρ_r then
          let id_pipe := (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) ρ_r).getD 0
          let pipeWaits := ((fd.outerRegionsOfInnerDag ρ_r).filter (fun ρ' => fd.regions.contains ρ')).filterMap
            (lookupDagAbsId? (absIds.zip fd.regions))
          [{ absId := id_pipe, regions := [ρ_r], vals := [], projs := P_ext ρ_r ++ P_out ρ_r,
             waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := noPureShr },
           { absId := id_main, regions := [ρ_r], vals := (A_ext ρ_r).1 ++ (A_out ρ_r).1,
             projs := (A_ext ρ_r).2 ++ (A_out ρ_r).2,
             waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
             noPureShr := noPureShr }]
        else
          [{ absId := id_main, regions := [ρ_r], vals := (A_ext ρ_r).1 ++ (A_out ρ_r).1,
             projs := (A_ext ρ_r).2 ++ (A_out ρ_r).2,
             waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
             noPureShr := noPureShr }]).map RegionAbs.absId,
        ρ.getBack id = some fun vals => Pure.pure vals) →
      (([∗list] r ∈ rs, [∗list] m ∈ (muts.filter fun m => isNestedMutSlot m.τ).filter (fun m => m.ρ == r),
        γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val)) : IProp GF) ⊢
      OwnAbsListNested (GF := GF) γt E L S S_sym ρ (initSyncResCtxDag γOf muts A_in)
        (initFracsReq shrs absIds fd.regions) (initFracsOut shrs absIds fd.regions)
        (rs.flatMap fun ρ_r =>
          let id_main := (lookupDagAbsId? (absIds.zip fd.regions) ρ_r).getD 0
          let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (fd.outerRegionsOfInnerDag r_in).contains ρ_r)).filterMap fun r_in =>
            (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
          let outlEdgesOut :=
            (fd.regions.filter (fun r_long => (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ_r)).filterMap
              fun r_long => (lookupDagAbsId? (absIds.zip fd.regions) r_long).map fun id_long => (id_long, ([] : List DataTy))
          let mainWaitsOutl := (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives ρ_r).filterMap
            (lookupDagAbsId? (absIds.zip fd.regions))
          if fd.nestedInnerRegionsDag.contains ρ_r then
            let id_pipe := (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) ρ_r).getD 0
            let pipeWaits := ((fd.outerRegionsOfInnerDag ρ_r).filter (fun ρ' => fd.regions.contains ρ')).filterMap
              (lookupDagAbsId? (absIds.zip fd.regions))
            [{ absId := id_pipe, regions := [ρ_r], vals := [], projs := P_ext ρ_r ++ P_out ρ_r,
               waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := noPureShr },
             { absId := id_main, regions := [ρ_r], vals := (A_ext ρ_r).1 ++ (A_out ρ_r).1,
               projs := (A_ext ρ_r).2 ++ (A_out ρ_r).2,
               waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
               noPureShr := noPureShr }]
          else
            [{ absId := id_main, regions := [ρ_r], vals := (A_ext ρ_r).1 ++ (A_out ρ_r).1,
               projs := (A_ext ρ_r).2 ++ (A_out ρ_r).2,
               waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
               noPureShr := noPureShr }]) := by
    intro rs hrs hbk
    induction rs with
    | nil => simp [OwnAbsListNested]
    | cons r rs ih =>
      have hr0 := hrs r List.mem_cons_self
      have hne_r : r ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStaticReg hr0
      obtain ⟨id_m, hl_m, hm_m⟩ := lookupDagAbsId_mem_pair_dag hlenAbs hndReg hr0
      have hro : initRegionOf absIds fd.regions id_m = some r := initRegionOf_mem_dag hlenAbs hndA hm_m
      have hreq_m : initFracsReq shrs absIds fd.regions id_m = shrOutFullFold (shrs.filter fun e => e.ρ == r) := by
        simp [initFracsReq, hro]
      have hout_m : initFracsOut shrs absIds fd.regions id_m = shrExtFullFold (shrs.filter fun e => e.ρ == r) := by
        simp [initFracsOut, hro]
      iintro ⟨Hr, Hrs⟩
      ihave htl := ih (fun x hx => hrs x (.tail _ hx)) (fun id hid => hbk id (by
        simp only [List.flatMap_cons, List.map_append, List.mem_append]; exact .inr hid)) $$ Hrs
      have hfilt_eq : (muts.filter fun m => isNestedMutSlot m.τ).filter (fun m => m.ρ == r) =
          muts.filter (fun m => isNestedMutSlot m.τ && (m.ρ == r)) := by
        rw [List.filter_filter]; exact List.filter_congr fun m _ => Bool.and_comm _ _
      rw [hfilt_eq] at *
      simp only [List.flatMap_cons]
      by_cases hc : fd.nestedInnerRegionsDag.contains r
      · obtain ⟨id_p, hl_p, hm_p⟩ := lookupDagAbsId_mem_pair_dag hlenPipe hndNi (List.contains_iff_mem.mp hc)
        have hp_not : id_p ∉ absIds := fun h => hdisj id_p h id_p (List.of_mem_zip hm_p).1 rfl
        have hreq_p : initFracsReq shrs absIds fd.regions id_p = FracMap.empty := by
          simp [initFracsReq, initRegionOf_none_of_not_mem_dag hp_not]
        have hout_p : initFracsOut shrs absIds fd.regions id_p = FracMap.empty := by
          simp [initFracsOut, initRegionOf_none_of_not_mem_dag hp_not]
        have hb_p : ρ.getBack id_p = some fun vals => Pure.pure vals :=
          hbk id_p (List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨r, List.mem_cons_self, by
            simp only [hc, ↓reduceIte, hl_p, Option.getD_some, List.mem_cons]; exact .inl rfl⟩, rfl⟩)
        have hb_m : ρ.getBack id_m = some fun vals => Pure.pure vals :=
          hbk id_m (List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨r, List.mem_cons_self, by
            simp only [hc, ↓reduceIte, hl_m, Option.getD_some, List.mem_cons]; exact .inr (.inl rfl)⟩, rfl⟩)
        simp only [hc, ↓reduceIte, hl_p, hl_m, Option.getD_some, List.cons_append, List.nil_append]
        dsimp only [OwnAbsListNested]
        isplitl []
        · rw [hreq_p, hout_p]; iapply (initDag_pipe_entry hb hne_r hb_p A_in [(id_m, [])] noPureShr)
        · isplitl [Hr]
          · rw [hreq_m, hout_m]; iapply (initDag_main_entry hb hL_mut hLS_shr hS_eq hne_r hb_m A_in _ noPureShr); iexact Hr
          · iexact htl
      · have hb_m : ρ.getBack id_m = some fun vals => Pure.pure vals :=
          hbk id_m (List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨r, List.mem_cons_self, by
            simp only [hc, Bool.false_eq_true, ↓reduceIte, hl_m, Option.getD_some, List.mem_singleton]; rfl⟩, rfl⟩)
        simp only [hc, Bool.false_eq_true, ↓reduceIte, hl_m, Option.getD_some, List.cons_append,
          List.nil_append]
        dsimp only [OwnAbsListNested]
        isplitl [Hr]
        · rw [hreq_m, hout_m]; iapply (initDag_main_entry hb hL_mut hLS_shr hS_eq hne_r hb_m A_in _ noPureShr); iexact Hr
        · iexact htl
  ihave Hres := (hstep fd.regions (fun _ h => h) (by dsimp only [A_in, buildDagAbsList] at hbacks; exact hbacks)) $$ Hparts
  have h_eq :
      OwnAbsListNested (GF := GF) γt E L S S_sym ρ (initSyncResCtxDag γOf muts A_in)
        (initFracsReq shrs absIds fd.regions) (initFracsOut shrs absIds fd.regions)
        (fd.regions.flatMap fun ρ_r =>
          let id_main := (lookupDagAbsId? (absIds.zip fd.regions) ρ_r).getD 0
          let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (fd.outerRegionsOfInnerDag r_in).contains ρ_r)).filterMap fun r_in =>
            (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
          let outlEdgesOut :=
            (fd.regions.filter (fun r_long => (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ_r)).filterMap
              fun r_long => (lookupDagAbsId? (absIds.zip fd.regions) r_long).map fun id_long => (id_long, ([] : List DataTy))
          let mainWaitsOutl := (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives ρ_r).filterMap
            (lookupDagAbsId? (absIds.zip fd.regions))
          if fd.nestedInnerRegionsDag.contains ρ_r then
            let id_pipe := (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) ρ_r).getD 0
            let pipeWaits := ((fd.outerRegionsOfInnerDag ρ_r).filter (fun ρ' => fd.regions.contains ρ')).filterMap
              (lookupDagAbsId? (absIds.zip fd.regions))
            [{ absId := id_pipe, regions := [ρ_r], vals := [], projs := P_ext ρ_r ++ P_out ρ_r,
               waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := noPureShr },
             { absId := id_main, regions := [ρ_r], vals := (A_ext ρ_r).1 ++ (A_out ρ_r).1,
               projs := (A_ext ρ_r).2 ++ (A_out ρ_r).2,
               waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
               noPureShr := noPureShr }]
          else
            [{ absId := id_main, regions := [ρ_r], vals := (A_ext ρ_r).1 ++ (A_out ρ_r).1,
               projs := (A_ext ρ_r).2 ++ (A_out ρ_r).2,
               waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
               noPureShr := noPureShr }]) =
      OwnAbsListNested (GF := GF) γt E L S S_sym ρ (initSyncResCtxDag γOf muts A_in)
        (initFracsReq shrs absIds fd.regions) (initFracsOut shrs absIds fd.regions) A_in := rfl
  irevert Hres; rw [h_eq]; iintro Hres'; iexact Hres'

private theorem buildDagAbsList_syncCtx {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γOf : Loan → GName) (muts : List InitMutLeaf)
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {pProjs : RegionVar → List AbsProj} {mVals : RegionVar → List Val} {mProjs : RegionVar → List AbsProj}
    {noPureShr : Bool}
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hnodupReg : fd.regions.Nodup) :
    let A_in := buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds fd.outerRegionsOfInnerDag
      fd.outlives (fun _ => []) pProjs mVals mProjs (fun _ => []) (fun _ _ => []) (fun _ _ => []) noPureShr
    (A_in.map RegionAbs.absId).Nodup →
    ∀ P ∈ A_in,
      ((initSyncResCtxDag (GF := GF) γOf muts A_in).consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ (initSyncResCtxDag (GF := GF) γOf muts A_in).consumers P.absId ↔
        ∃ C ∈ A_in, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, (initSyncResCtxDag (GF := GF) γOf muts A_in).edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      (initSyncResCtxDag (GF := GF) γOf muts A_in).consumers P.absId = P.consumers := by
  intro A_in hnd_all P hP
  have hndNi : fd.nestedInnerRegionsDag.Nodup := hnodupReg.filter _
  have hsub : ∀ ρ ∈ fd.nestedInnerRegionsDag, ρ ∈ fd.regions := fun ρ h => (List.mem_filter.mp h).1
  have hcons_eq : (initSyncResCtxDag (GF := GF) γOf muts A_in).consumers P.absId = P.consumers := by
    dsimp only [initSyncResCtxDag]
    rw [list_find?_unique_key RegionAbs.absId hnd_all hP]
  have hmatch := buildDagAbsList_consumers_match_waitsOn
    (outerOf := fd.outerRegionsOfInnerDag) (outlives := fd.outlives)
    (pipeVals := fun _ => []) (pipeProjs := pProjs) (mainVals := mVals) (mainProjs := mProjs)
    (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
    (noPureShr := noPureShr) hlenAbs hlenPipe hnodupAll hnodupReg hndNi hsub
  have hedge_nil : ∀ cid, P.edgeOutTysFor cid = [] := fun cid => by
    have hmem_nil : ∀ p ∈ P.edgeOutTys, p.2 = [] := fun p hp => by
      rcases buildDagAbsList_mem_cases hP with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · simp only [List.mem_singleton] at hp; rw [hp]
      · simp only [List.mem_append, List.mem_filterMap] at hp
        rcases hp with ⟨_, _, hmap⟩ | ⟨_, _, hmap⟩
        · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hmap; exact (congrArg Prod.snd he).symm
        · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hmap; exact (congrArg Prod.snd he).symm
    dsimp only [RegionAbs.edgeOutTysFor]
    cases hf : P.edgeOutTys.find? (fun p => p.1 == cid) with
    | none => rfl
    | some q => exact hmem_nil q (List.mem_of_find?_eq_some hf)
  refine ⟨?_, fun cid => ⟨fun hc => hmatch.1 P hP cid (hcons_eq ▸ hc), ?_⟩, fun cid => ?_, hcons_eq⟩
  · rw [hcons_eq]; exact buildDagAbsList_consumers_nodup hlenAbs hlenPipe hnodupAll hnodupReg hndNi hP
  · rintro ⟨C, hC, rfl, hw⟩
    obtain ⟨P', hP', hPid, hCmem⟩ := hmatch.2.1 C hC P.absId hw
    have heqP : P' = P := by
      have hf1 := list_find?_unique_key RegionAbs.absId hnd_all hP
      have hf2 := list_find?_unique_key RegionAbs.absId hnd_all hP'
      rw [hPid] at hf2; exact Option.some.inj (hf2.symm.trans hf1)
    rw [hcons_eq, ← heqP]; exact hCmem
  · dsimp only [initSyncResCtxDag]; rw [hedge_nil cid]

private theorem vars_initSymsEnv_dag {Eff : LeanDev.ITree.Effect.{0}} (paramVals : List Val)
    (arg_hvs : List DataVal) (As : List RegionAbs) (ρ : SemEnv Eff) :
    (initSymsEnv paramVals arg_hvs As ρ).vars =
      (paramVals.zip arg_hvs).foldl
        (fun acc x => bindValSymsData (Val.expandShrLoans As x.1) x.2 acc) ρ.vars := by
  dsimp only [initSymsEnv]
  generalize paramVals.zip arg_hvs = pairs
  induction pairs generalizing ρ with
  | nil => rfl
  | cons _ _ ih => dsimp only [List.foldl_cons]; rw [ih]; rfl

theorem initSymDag_rho0_props {params : List (Var × Ty)} {Eff : LeanDev.ITree.Effect.{0}}
    {fd : FunDecl}
    {A_ext A_out : RegionVar → List Val × List AbsProj} {P_ext P_out : RegionVar → List AbsProj}
    {paramVals : List Val} {As : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    (hnd_p : (fd.params.map Prod.fst).Nodup) (hh_len : arg_hvs.length = fd.params.length)
    (hnd_As : (As.map RegionAbs.absId).Nodup)
    (hexp : ∀ e ∈ paramShrs.flatten,
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in) :
    have ρ₀ := initSymEnv (E := Eff) fd (As.map RegionAbs.absId) paramVals As arg_hvs
    (∀ s ∈ syms, ρ₀.getVar (.sym s.σ) = some s.hv) ∧
      (∀ A ∈ As, A.isStatic = Bool.false → ρ₀.getBack A.absId = some fun vals => Pure.pure vals) ∧
      (∀ A ∈ As, A.isStatic = Bool.true → ρ₀.getBack A.absId = some fun _ => Pure.pure []) ∧
      List.Forall₂ (fun x hv => ρ₀.getVar (.prog x) = some hv) (fd.params.map Prod.fst) arg_hvs := by
  have hbind := hb.bind_syms As (initParamsEnv (E := Eff) (fd.params.map Prod.fst) arg_hvs).vars hexp
  refine ⟨fun s hs => ?_,
    fun A hA hns => getBack_initSymEnv_nonStatic_of_nodup fd paramVals As arg_hvs hnd_As hA hns,
    fun A hA hst => getBack_initSymEnv_static_of_nodup fd paramVals As arg_hvs hnd_As hA hst, ?_⟩
  · dsimp only [initSymEnv]
    change (initAbsEnv (As.map RegionAbs.absId) As (initSymsEnv paramVals arg_hvs As
      (initParamsEnv (fd.params.map Prod.fst) arg_hvs))).vars.lookup? (.sym s.σ) = some s.hv
    have hvars_abs : ∀ (ids : List AbsId) (ρ : SemEnv Eff), (initAbsEnv ids As ρ).vars = ρ.vars := fun ids ρ => by
      dsimp only [initAbsEnv]
      induction ids generalizing ρ with
      | nil => rfl
      | cons _ _ ih => exact ih _
    rw [hvars_abs, vars_initSymsEnv_dag]
    exact hbind.1 s hs
  · have hstep_fa : ∀ (xs : List Var) (dvs : List DataVal),
        dvs.length = xs.length →
        (∀ (j : Nat) x dv, xs[j]? = some x → dvs[j]? = some dv →
          (initSymEnv (E := Eff) fd (As.map RegionAbs.absId) paramVals As arg_hvs).getVar (.prog x) = some dv) →
        List.Forall₂ (fun x hv =>
          (initSymEnv (E := Eff) fd (As.map RegionAbs.absId) paramVals As arg_hvs).getVar (.prog x) = some hv) xs dvs := by
      intro xs; induction xs with
      | nil => intro dvs hlen _; cases dvs with | nil => exact .nil | cons _ _ => simp at hlen
      | cons x xs ih =>
        intro dvs hlen hget
        cases dvs with
        | nil => simp at hlen
        | cons dv dvs =>
          refine .cons (hget 0 x dv rfl rfl) (ih dvs (Nat.succ.inj hlen) fun j x' dv' hx hd => ?_)
          exact hget (j + 1) x' dv' (by simpa using hx) (by simpa using hd)
    exact hstep_fa (fd.params.map Prod.fst) arg_hvs (by simp [hh_len]) fun j x dv hx hd => by
      have hx' : ∃ τ, fd.params[j]? = some (x, τ) := by
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨⟨x', τ⟩, hfj, hxeq⟩ := hx; subst hxeq; exact ⟨τ, hfj⟩
      obtain ⟨τ, hfj⟩ := hx'
      exact getVar_initSymEnv_prog fd (As.map RegionAbs.absId) paramVals As arg_hvs hnd_p hfj hd

private theorem projOutputDag_valLiveAgree_expandShrLoans {Ω : State} {τ : Ty} {v_param : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal} (As : List RegionAbs)
    (hout : ProjOutputDag Ω τ v_param A_out P_out) (htm : TyMatchesLLBCDag τ v_llbc hv)
    (hshr_ok : ∀ r ℓ u, Val.loanShr ℓ u ∈ (A_out r).1 →
      (∃ A ∈ As, ∃ z ∈ A.vals, z.containsLoanShr ℓ = Bool.true) ∧
      (∀ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w → w = u)) :
    ValLiveAgreeData (Val.expandShrLoans As v_param) hv hv := by
  induction hout generalizing v_llbc hv with
  | symbolic _ _ => rw [Val.expandShrLoans_sym]; exact .sym _ _ hv
  | pair h₀ h₁ _ ih₀ ih₁ =>
    obtain ⟨_, _, _, _, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    rw [Val.expandShrLoans_pair]
    exact .pair
      (ih₀ hm₀ (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_left _ hm)))
      (ih₁ hm₁ (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_right _ hm)))
  | shared hfl hfs hfln hnrr hntr =>
    exact projOutput_valLiveAgree_expandShrLoans_ns As (.shared hfl hfs hfln hnrr hntr)
      (tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut (by simpa [Ty.flatMut] using hfl) htm) hshr_ok
  | sharedUnfold hbor hunf hfl hinner hdisj _ =>
    have hpo := (projOutputDag_to_projOutput_of_canUnfoldShared hinner hunf).1
    have hfl_in := Ty.canUnfoldShared_flatMut hunf
    exact projOutput_valLiveAgree_expandShrLoans_ns As
      (.sharedUnfold hbor hunf hfl hpo ⟨hdisj.1, hdisj.2.1⟩)
      (tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut (by simpa [Ty.flatMut] using hfl_in) htm) hshr_ok
  | «mut» _ _ _ => rw [Val.expandShrLoans_borrowMut, Val.expandShrLoans_sym]; exact .borrowMut _ (.sym _ _ hv)
  | refMutNested _ _ _ _ _ _ =>
    rw [Val.expandShrLoans_borrowMut, Val.expandShrLoans_symB]; exact .borrowMut _ (.symB _ _ hv)
  | symProj _ _ _ _ _ => rw [Val.expandShrLoans_symB]; exact .symB _ _ hv

private theorem projOutputDagList_valLiveAgree_expandShrLoans {Ω : State} {τs : List Ty}
    {vs : List Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {llbcs : List LLBC.Val} {hvs : List DataVal} (As : List RegionAbs)
    (hout : ProjOutputDagList Ω τs vs A_out P_out)
    (hlen_l : llbcs.length = τs.length) (hlen_h : hvs.length = τs.length)
    (htm : List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) τs (llbcs.zip hvs))
    (hshr_ok : ∀ r ℓ u, Val.loanShr ℓ u ∈ (A_out r).1 →
      (∃ A ∈ As, ∃ z ∈ A.vals, z.containsLoanShr ℓ = Bool.true) ∧
      (∀ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w → w = u)) :
    List.Forall₂ (fun v hv => ValLiveAgreeData (Val.expandShrLoans As v) hv hv) vs hvs := by
  induction hout generalizing llbcs hvs with
  | nil =>
    cases hvs with | nil => exact .nil | cons _ _ => simp at hlen_h
  | cons hh _ _ ih =>
    cases llbcs with
    | nil => simp at hlen_l
    | cons l ls =>
      cases hvs with
      | nil => simp at hlen_h
      | cons d ds =>
        simp only [List.zip_cons_cons] at htm
        cases htm with
        | cons htm₀ htm_tl =>
          exact .cons
            (projOutputDag_valLiveAgree_expandShrLoans As hh htm₀
              (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_left _ hm)))
            (ih (Nat.succ.inj hlen_l) (Nat.succ.inj hlen_h) htm_tl
              (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_right _ hm)))

private theorem projOutputDagList_val_no_props {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputDagList Ω τs vs A P) :
    ∀ v ∈ vs, ∀ ℓ, v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false ∧
      v.findSharedLoan? ℓ = none := by
  have hpo : ∀ {Ω : State} {τ : Ty} {v : Val}
      {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P → ∀ ℓ,
        v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false ∧ v.findSharedLoan? ℓ = none := by
    intro Ω τ v A P h0; induction h0 with
    | symbolic _ _ | symProj _ _ _ _ _ | «mut» _ _ _ | refMutNested _ _ _ _ _ _
    | shared _ _ _ _ _ | sharedUnfold _ _ _ _ _ =>
      intro _; simp [Val.containsLoanShr, Val.containsLoanMut, Val.findSharedLoan?]
    | pair _ _ _ ih₀ ih₁ =>
      intro ℓ; obtain ⟨a₀, b₀, c₀⟩ := ih₀ ℓ; obtain ⟨a₁, b₁, c₁⟩ := ih₁ ℓ
      simp [Val.containsLoanShr, Val.containsLoanMut, Val.findSharedLoan?, a₀, a₁, b₀, b₁, c₀, c₁]
  induction h with
  | nil => intro _ hv; simp at hv
  | cons hh _ _ ih =>
    intro v hv ℓ; rcases List.mem_cons.mp hv with rfl | hv_tl
    · exact hpo hh ℓ
    · exact ih v hv_tl ℓ

private theorem foldEnvFrac_set_of_none_aux_dag {Ω : State} (fracs : Ident → FracMap)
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

private theorem bindVars_ownIdEntries_dag {hlc : HasLC} {GF : BundledGFunctors}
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
      rw [hfe', foldEnvFrac_set_of_none_aux_dag fracsEnv (shrParamFracFold sh₀) hx_none,
        shrParamFracFold_append]
      rw [← FracMap.add_assoc, FracMap.add_comm (shrParamFracFold shs.flatten) (shrParamFracFold sh₀),
        FracMap.add_assoc]
    · simp only [List.zip_cons_cons, State.bindVars]
      rw [hfle']
      have := foldEnvFrac_set_of_none_aux_dag (v := v₀) (fun _ => FracMap.empty) FracMap.empty hx_none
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

private theorem initSymState_eq_pushAbs_first_dag (fd : FunDecl) (paramVals : List Val)
    (A_in : List RegionAbs) :
    fd.initSymState paramVals A_in =
      ((((State.empty.pushAbsList A_in).bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars
        fd.locals).set (.var fd.retVar) (.bot fd.retTy)) := by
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
  rw [show ∀ (Ω : State) (id : Ident) (v : Val), (Ω.set id v).pushAbsList A_in = (Ω.pushAbsList A_in).set id v from fun _ _ _ => rfl,
    push_bb, push_bv]

private theorem bindVars_apply_of_mem_nodup_dag (Ω : State) :
    ∀ {ps : List (Var × Val)}, (ps.map Prod.fst).Nodup →
      ∀ p ∈ ps, (Ω.bindVars ps) (.var p.1) = some p.2
  | [], _, _, hp => nomatch hp
  | (x, v) :: ps, hnd, p, hp => by
    obtain ⟨hx_not, hnd_ps⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with rfl | htl
    · rw [State.bindVars, State.bindVars_apply_of_not_mem _ _ fun r hr heq => by
        injection heq with h'; exact hx_not (h' ▸ List.mem_map_of_mem hr)]
      exact State.set_self _ _ _
    · exact bindVars_apply_of_mem_nodup_dag (Ω.set (.var x) v) hnd_ps p htl

private theorem symRawShrBagOf_of_shared_nil_dag {hlc : HasLC} {GF : BundledGFunctors}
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
    · iapply symRawShrBagOf_of_shared_nil_dag (hlc := hlc) (GF := GF) (γt := γt) (S_sym := S_sym)
        fun s hs => h s (.tail _ hs)

private theorem valAllSymBs_count_le_dag (σ : SymId) : ∀ v : Val, (valAllSymBs v).count σ ≤ v.countSym σ
  | .symB σ' _ => by
    simp only [valAllSymBs, Val.countSym, List.count_singleton]
    by_cases h : σ == σ'
    · rw [beq_iff_eq.mp h]; simp
    · have hne : σ' ≠ σ := fun heq => h (beq_iff_eq.mpr heq.symm)
      have hne' : (σ' == σ) = Bool.false := beq_false_of_ne hne
      simp [hne', h]
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => by
    simp [valAllSymBs, Val.countSym]
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valAllSymBs_count_le_dag σ v
  | .pair v₀ v₁ => by
    simp only [valAllSymBs, Val.countSym, List.count_append]
    have h0 := valAllSymBs_count_le_dag σ v₀; have h1 := valAllSymBs_count_le_dag σ v₁; omega

private theorem flatMap_valAllSymBs_count_le_dag (σ : SymId) :
    ∀ vs : List Val, (vs.flatMap valAllSymBs).count σ ≤ listSumCnt (Val.countSym σ) vs
  | [] => Nat.le_refl 0
  | v :: vs => by
    simp only [List.flatMap_cons, List.count_append, listSumCnt, List.map_cons, List.sum_cons]
    have h0 := valAllSymBs_count_le_dag σ v
    have h1 := flatMap_valAllSymBs_count_le_dag σ vs
    dsimp only [listSumCnt] at h1; omega

private theorem abs_valAllSymBs_count_le_dag (σ : SymId) :
    ∀ As : List RegionAbs, (As.flatMap fun A => A.vals.flatMap valAllSymBs).count σ ≤ absSumCnt (Val.countSym σ) As
  | [] => Nat.le_refl 0
  | A :: As => by
    simp only [List.flatMap_cons, List.count_append, absSumCnt, List.map_cons, List.sum_cons]
    have h0 := flatMap_valAllSymBs_count_le_dag σ A.vals
    have h1 := abs_valAllSymBs_count_le_dag σ As
    dsimp only [absSumCnt] at h1; omega

private theorem stateEnvSymBs_bindVars_perm_dag (Ω : State) :
    ∀ ps : List (Var × Val), (ps.map Prod.fst).Nodup → (∀ p ∈ ps, Ω (.var p.1) = none) →
      (stateEnvSymBs (Ω.bindVars ps).env).Perm ((ps.map Prod.snd).flatMap valAllSymBs ++ stateEnvSymBs Ω.env)
  | [], _, _ => .refl _
  | (x, v) :: ps, hnd, hnone => by
    obtain ⟨hx_not, hnd_ps⟩ := List.nodup_cons.mp hnd
    have hnone_ps : ∀ q ∈ ps, (Ω.set (.var x) v) (.var q.1) = none := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun heq => by
        injection heq with h'; exact hx_not (List.mem_map.mpr ⟨q, hq, h'⟩)
      rw [State.set_ne _ _ hne]; exact hnone q (.tail _ hq)
    have h1 := stateEnvSymBs_bindVars_perm_dag (Ω.set (.var x) v) ps hnd_ps hnone_ps
    have h2 : (stateEnvSymBs (Ω.set (.var x) v).env).Perm (valAllSymBs v ++ stateEnvSymBs Ω.env) :=
      stateEnvSymBs_insert (env := Ω.env) (id := .var x) (v := v) (hnone (x, v) (.head _))
    refine h1.trans ((List.Perm.append_left _ h2).trans ?_)
    simp only [List.map_cons, List.flatMap_cons]
    rw [List.perm_iff_count]; intro σ; simp only [List.count_append]; omega

private theorem nodup_of_count_le_one_dag {α : Type _} [DecidableEq α] :
    ∀ {l : List α}, (∀ x, l.count x ≤ 1) → l.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    have hx := h x; rw [List.count_cons_self] at hx
    have h0 : xs.count x = 0 := by omega
    rw [List.nodup_cons]
    exact ⟨List.count_eq_zero.mp h0, nodup_of_count_le_one_dag fun y => by
      have hy := h y; rw [List.count_cons] at hy; split at hy <;> omega⟩

theorem initSymDag_ownStateNested_from_abs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd : FunDecl} {paramVals : List Val} {A_in : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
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
      (symBs.map InitSymBLeafDag.σ))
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
  obtain ⟨fe_p, hfe_p, _, Henv_own⟩ := bindVars_ownIdEntries_dag (GF := GF) (γt := γt)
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
    have h1 := stateEnvSymBs_bindVars_perm_dag (State.empty.pushAbsList A_in)
      ((fd.params.map Prod.fst).zip paramVals) hps_nd (fun p _ => rfl)
    have h2 : stateEnvSymBs (State.empty.pushAbsList A_in).env = [] := rfl
    rw [h2, List.append_nil, hps_snd] at h1; exact h1
  have hsb_nd : (stateValSymBs Ω_p).Nodup := by
    refine nodup_of_count_le_one_dag fun σ => ?_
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
      rw [initSymState_eq_pushAbs_first_dag]
      rw [State.set_ne _ _ hne_r, State.bindBotVars_apply_of_not_mem _ _ fun q hq h => hnl q hq h.symm]
      exact bindVars_apply_of_mem_nodup_dag (State.empty.pushAbsList A_in) hps_nd p hp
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
    have hc1 := flatMap_valAllSymBs_count_le_dag σ paramVals
    have hc2 := abs_valAllSymBs_count_le_dag σ (fd.initSymState paramVals A_in).abs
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
        some e.q.toShrFrac := fun e he hne_e => by
    have hf_e : shrs.find? (fun x => x.ρ != staticRegion && x.ℓ_ext == e.ℓ_ext) = some e := by
      dsimp only [shrs]
      simp only [list_find?_filter_key_unique (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext
        hshrs_ext_nd he, bne_iff_ne.mpr hne_e, ↓reduceIte]
    have hf_o : shrs.find? (fun x => x.ℓ_out == e.ℓ_ext) = none :=
      List.find?_eq_none.mpr fun x hx hc => hdisj_eo e he x hx (beq_iff_eq.mp hc).symm
    rw [FracMap.add_apply, FracMap.add_apply, shrPoolFracFold_apply hshrs_out_nd,
      shrParamFracFold_apply hshrs_out_nd, shrExtFullFold_apply_static hshrs_ext_nd, hf_e, hf_o]; simp [optQpAdd]
  have hfind_shr_mem : ∀ {xs : List InitShrLeaf} (key : InitShrLeaf → Loan) {ℓ : Loan} {x : InitShrLeaf},
      xs.find? (fun e => key e == ℓ) = some x → x ∈ xs ∧ key x = ℓ := by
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
        obtain ⟨he, hne_b, rfl⟩ :=
          list_find?_filter_some_inv (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hf
        have hne_e : e.ρ ≠ staticRegion := bne_iff_ne.mp hne_b
        obtain ⟨A, hA, hmem_b, _⟩ := habs_shr_ext e he hne_e
        refine ⟨.inr ⟨A, hΩp_abs ▸ hA, List.any_eq_true.mpr
            ⟨.borrowShr e.ℓ_ext e.τ, hmem_b, by simp [Val.containsBorrowShrRes]⟩⟩,
          fun hc => by obtain ⟨e', he', heq⟩ := hcls_mem hc; exact hdisj_eo e he e' he' heq.symm,
          hft_ext e he hne_e⟩
    · intro ℓ hs
      rw [FracMap.add_apply, FracMap.add_apply, shrPoolFracFold_apply hshrs_out_nd,
        shrParamFracFold_apply hshrs_out_nd, shrExtFullFold_apply_static hshrs_ext_nd] at hs
      cases hfo : shrs.find? (fun e => e.ℓ_out == ℓ) with
      | some e => obtain ⟨he, rfl⟩ := hfind_shr_mem InitShrLeaf.ℓ_out hfo; rw [(hmap_s e he).2.1]; rfl
      | none =>
        cases hfe : shrs.find? (fun e => e.ρ != staticRegion && e.ℓ_ext == ℓ) with
        | some e =>
          obtain ⟨he, hne_b, rfl⟩ :=
            list_find?_filter_some_inv (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hfe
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
        | some x => rw [h] at hqt; simp at hqt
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
        obtain ⟨hm, hne_b, rfl⟩ :=
          list_find?_filter_some_inv (fun x : InitMutLeaf => x.ρ != staticRegion) InitMutLeaf.ℓ_ext hfm
        have hne_m : m.ρ ≠ staticRegion := bne_iff_ne.mp hne_b
        obtain ⟨A, hA, hmem_b, hno⟩ := habs_mut_ext m hm hne_m
        refine ⟨.inr ⟨A, hΩp_abs ▸ hA, (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr
            ⟨Val.borrowMut m.ℓ_ext (.ignored m.τ), hmem_b, by simp [Val.containsLoan]⟩))⟩,
          ?_, ?_, ((hmap_m m hm).2 hne_m).1⟩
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
          obtain ⟨he, hne_b, rfl⟩ :=
            list_find?_filter_some_inv (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hfs
          have hne_e : e.ρ ≠ staticRegion := bne_iff_ne.mp hne_b
          obtain ⟨A, hA, hmem_b, hno⟩ := habs_shr_ext e he hne_e
          refine ⟨.inr ⟨A, hΩp_abs ▸ hA, (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr
              ⟨Val.borrowShr e.ℓ_ext e.τ, hmem_b, by simp [Val.containsLoan]⟩))⟩,
            ?_, ?_, ((hmap_s e he).2.2 hne_e).1⟩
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
        obtain ⟨he, hne_b, rfl⟩ :=
          list_find?_filter_some_inv (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hf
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
    · rw [hΩp_abs]; iapply symRawShrBagOf_of_shared_nil_dag hA_symB_ex

private theorem isStage1aFlatSig_false_of_dag {fd : FunDecl}
    (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = [])) :
    fd.isStage1aFlatSig = Bool.false := by
  cases htr : fd.isStage1aFlatSig with
  | false => rfl
  | true =>
    simp only [FunDecl.isStage1aFlatSig, Bool.and_eq_true, List.isEmpty_iff] at htr
    exact absurd htr hdag

theorem InitSymDag.nestedReorgBaseWF {Eff : LeanDev.ITree.Effect.{0}}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs} {staticId : AbsId}
    (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false)
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hnodupAbs : (absIds ++ pipeIds).Nodup)
    (hext : InitExternDagList State.empty (fd.params.map Prod.snd) A_ext P_ext)
    (hparams : ProjOutputDagList State.empty (fd.params.map Prod.snd) paramVals A_out_params P_out_params)
    (hdisjExtParams : ∀ ℓ, (AbsMapDag.containsLoan A_ext ℓ ∨ PipeProjMapDag.containsLoan P_ext ℓ) →
      (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧
        ¬ AbsMapDag.containsLoan A_out_params ℓ ∧ ¬ PipeProjMapDag.containsLoan P_out_params ℓ)
    (hdisjExtParamsSym : ∀ σ, (AbsMapDag.containsSym A_ext σ ∨ PipeProjMapDag.containsSym P_ext σ) →
      (paramVals.any (fun v => v.containsSym σ)) = Bool.false ∧
        ¬ AbsMapDag.containsSym A_out_params σ ∧ ¬ PipeProjMapDag.containsSym P_out_params σ)
    (hA_in : A_in = buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
      fd.outerRegionsOfInnerDag fd.outlives (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    (hnodupRegions : fd.regions.Nodup)
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true)
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    (hregs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions)
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag fd.params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    {ρ₀ : SemEnv Eff}
    (hsym_ρ : ∀ s ∈ syms, ρ₀.getVar (.sym s.σ) = some s.hv)
    (hwt : ∀ id v, (fd.initSymState paramVals A_in).get? id = some v → EnvSymWTAt ρ₀.vars v) :
    NestedReorgBaseWF (fd.initSymState paramVals A_in) ρ₀ := by
  have hinit : InitSymDag fd absIds A_ext paramVals (fd.initSymState paramVals A_in) :=
    .mk hdag hself hlenAbs hlenPipe hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars hnodupRegions hwsDag hstaticDisj hnoStaticReg hparamShape
  obtain ⟨hpwf, hu₀, hlsc⟩ := InitSymDag.partialWF_and_loanShr hinit
  obtain ⟨henv_bor₀, hshr_bor₀⟩ := InitSymDag.borrowsHaveLoan hinit hregs
  have habs_sym_out : ∀ {r : RegionVar} {w : Val} {σ : SymId} {τ : Ty},
      w ∈ (A_out_params r).1 → valContainsSymWithTy w σ τ = Bool.true →
      ∃ hv, ρ₀.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
    intro r w σ τ hw_o hcw
    rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · have hm_e := hb.shr_match e he
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm_e
      · rw [hm_e.1] at hcw
        obtain ⟨s, hs_m, hs_eq⟩ := List.mem_map.mp hm_e.2.2.2.2.1
        simp only [Prod.mk.injEq] at hs_eq
        obtain ⟨hs1, _, hs3⟩ := hs_eq
        have hσ_eq : e.σ = σ ∧ e.τ = τ := by
          cases htb : e.τ.hasBorrows <;>
            simpa [Val.mkSym, htb, valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] using hcw
        refine ⟨e.hv, hσ_eq.1 ▸ hs1 ▸ hs3 ▸ hsym_ρ s hs_m, ?_⟩
        rw [← hσ_eq.2]
        cases htb : e.τ.hasBorrows
        · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hm_e; exact hm_e.2.2.2.2.2.valHasType
        · simp only [htb, ↓reduceIte] at hm_e; exact hm_e.2.2.2.2.2.1.valHasType
      · obtain ⟨s, hs_m, hs1, hs2, hty⟩ :=
          (unfoldedValMatch_props_dag hm_e.2.2.2.2).2.2.2.2.2.2.2.2 σ τ hcw
        exact ⟨s.hv, hs1 ▸ hsym_ρ s hs_m, hs2 ▸ hty⟩
    · simp [valContainsSymWithTy] at hcw
  have habs_sym : ∀ σ τ, (∃ A ∈ (fd.initSymState paramVals A_in).abs, ∃ w ∈ A.vals,
      valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ₀.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
    rintro σ τ ⟨A, hA, w, hw, hcw⟩
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildDagAbsList_mem_cases hAm with ⟨_, _, _, rfl⟩ | ⟨r, _, rfl⟩
      · cases hw
      · rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [valContainsSymWithTy] at hcw
        · exact habs_sym_out hw_o hcw
    · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
      exact habs_sym_out hw hcw
  exact
    { wf := hpwf
      uniqueLoanShr := hu₀
      loanShrClean := hlsc
      envBorrowsHaveLoan := henv_bor₀
      sharedLoansBorrowsHaveLoan := hshr_bor₀
      symWT := fun σ τ hcon => by
        rcases hcon with ⟨id, v, hg, hwc⟩ | hA
        · exact hwt id v hg σ τ hwc
        · exact habs_sym σ τ hA
      projWF := InitSymDag.stateProjWF hdag hself hlenAbs hlenPipe hnodupAbs hext hparams
        hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hwsDag
        hstaticDisj hnoStaticReg hparamShape hb
      waitsOnWF := InitSymDag.waitsOnWF hinit
      pendingProjWF := InitSymDag.pendingProjWF hinit hregs
      pendingProjSlotWF := InitSymDag.pendingProjSlotWF hinit
      absNoNestedRef := InitSymDag.absNoNestedRef hext hA_in hnodupRegions hb
      staticRegionsWF := InitSymDag.staticRegionsWF hinit }

private theorem initExternDag_vals_mem_allRegions {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternDag Ω τ A P → ∀ {r : RegionVar} {w : Val}, w ∈ (A r).1 → r ∈ τ.allRegions
  | _, _, _, .symbolic _, _, _, hw => by cases hw
  | _, _, _, .pair h₀ h₁ _ _, r, w, hw =>
    (List.mem_append.mp hw).elim
      (fun h => List.mem_append_left _ (initExternDag_vals_mem_allRegions h₀ h))
      (fun h => List.mem_append_right _ (initExternDag_vals_mem_allRegions h₁ h))
  | _, _, _, .shared (ρ := ρ') _ _, r, w, hw
  | _, _, _, .sharedOpaque (ρ := ρ') _ _ _ _ _, r, w, hw
  | _, _, _, .mut (ρ := ρ') _ _, r, w, hw => by
    dsimp only at hw; by_cases hr : r == ρ' <;> simp [hr] at hw
    rw [beq_iff_eq.mp hr]; exact List.mem_cons_self
  | _, _, _, .sharedUnfold (ρ := ρ') _ _ _ hin _, r, w, hw => by
    rcases List.mem_append.mp hw with h0 | h1
    · by_cases hr : r == ρ' <;> simp [hr] at h0
      rw [beq_iff_eq.mp hr]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (initExternDag_vals_mem_allRegions hin h1)
  | _, _, _, .refMutNested (ρ' := ρ') _ _ _ _ _ _, r, w, hw => by
    dsimp only at hw; by_cases hr : r == ρ' <;> simp [hr] at hw
    rw [beq_iff_eq.mp hr]; exact List.mem_cons_self
  | _, _, _, .symProj _ _ _ _ _, r, w, hw => by
    dsimp only at hw; split at hw <;> simp at hw

private theorem initExternDagList_vals_mem_allRegions {Ω : State} :
    ∀ {τs : List Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternDagList Ω τs A P → ∀ {r : RegionVar} {w : Val},
        w ∈ (A r).1 → ∃ τ ∈ τs, r ∈ τ.allRegions
  | _, _, _, .nil, _, _, hw => by cases hw
  | _, _, _, .cons hh ht _ _, r, w, hw =>
    (List.mem_append.mp hw).elim
      (fun h0 => ⟨_, .head _, initExternDag_vals_mem_allRegions hh h0⟩)
      (fun h1 => let ⟨τ, hτ, hr⟩ := initExternDagList_vals_mem_allRegions ht h1; ⟨τ, .tail _ hτ, hr⟩)

private theorem initExternDag_borrowMut_hasBorrows_ne_static {Ω : State} {τ : Ty}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : InitExternDag Ω τ A P) (hs : τ.staticShapeOk = Bool.true)
    {r : RegionVar} {ℓ : Loan} {τ_in : Ty}
    (hw : Val.borrowMut ℓ (.ignored τ_in) ∈ (A r).1)
    (hbor : τ_in.hasBorrows = Bool.true) : r ≠ staticRegion := by
  induction h with
  | symbolic _ => cases hw
  | shared _ _ | sharedOpaque _ _ _ _ _ | symProj _ _ _ _ _ =>
    dsimp only at hw; split at hw <;> simp at hw
  | «mut» hnb _ =>
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton, Val.borrowMut.injEq, Val.ignored.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw; rw [hnb] at hbor; cases hbor
    · cases hw
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    exact (List.mem_append.mp hw).elim (fun h₀ => ih₀ hs.1 h₀) (fun h₁ => ih₁ hs.2 h₁)
  | sharedUnfold hb_in _ _ _ _ ih =>
    have hs_in := (Ty.ref_hasBorrows_staticShapeOk hb_in (.inl hs)).2.2
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · split at hw₀ <;> simp at hw₀
    · exact ih hs_in hw₁
  | refMutNested hb_in _ _ _ _ _ =>
    have hns := (Ty.ref_hasBorrows_staticShapeOk hb_in (.inr hs)).1
    dsimp only at hw; split at hw
    · rename_i heq
      intro hst; subst hst
      rw [hns] at heq; cases heq
    · cases hw

private theorem initExternDagList_borrowMut_hasBorrows_ne_static {Ω : State} {τs : List Ty}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : InitExternDagList Ω τs A P) (hs : τs.all Ty.staticShapeOk = Bool.true)
    {r : RegionVar} {ℓ : Loan} {τ_in : Ty}
    (hw : Val.borrowMut ℓ (.ignored τ_in) ∈ (A r).1)
    (hbor : τ_in.hasBorrows = Bool.true) : r ≠ staticRegion := by
  induction h with
  | nil => cases hw
  | cons hh _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    exact (List.mem_append.mp hw).elim
      (fun h₀ => initExternDag_borrowMut_hasBorrows_ne_static hh hs.1 h₀ hbor)
      (fun h₁ => ih hs.2 h₁)

theorem initSymDag_entry_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect.{0}} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {fd : SafeFunDecl} {f_sem : FnSem Eff}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = fd.toSymbolicFunDecl) (hfind_sem : fnEnv i.fnName = some f_sem)
    {absIds pipeIds : List AbsId} {staticId : AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs}
    {e_body : ContITree Eff (FnOutcome Eff)}
    (hdag : ¬ (fd.toSymbolicFunDecl.nestedInnerRegionsDag = [] ∧ fd.toSymbolicFunDecl.outlives = []))
    (hnot1b : fd.toSymbolicFunDecl.isStage1bNested2Sig = Bool.false)
    (hself : hasSelfNestedMut fd.toSymbolicFunDecl.params fd.toSymbolicFunDecl.retTy = Bool.false)
    (hlenAbs : absIds.length = fd.toSymbolicFunDecl.regions.length)
    (hlenPipe : pipeIds.length = fd.toSymbolicFunDecl.nestedInnerRegionsDag.length)
    (hnodupAbs : (absIds ++ pipeIds).Nodup)
    (hext : InitExternDagList State.empty (List.map Prod.snd fd.toSymbolicFunDecl.params) A_ext P_ext)
    (hparams : ProjOutputDagList State.empty (List.map Prod.snd fd.toSymbolicFunDecl.params)
      paramVals A_out_params P_out_params)
    (hdisjExtParams : ∀ ℓ, (AbsMapDag.containsLoan A_ext ℓ ∨ PipeProjMapDag.containsLoan P_ext ℓ) →
      (paramVals.any fun v => Val.containsLoan ℓ v) = Bool.false ∧
        ¬ AbsMapDag.containsLoan A_out_params ℓ ∧ ¬ PipeProjMapDag.containsLoan P_out_params ℓ)
    (hdisjExtParamsSym : ∀ σ, (AbsMapDag.containsSym A_ext σ ∨ PipeProjMapDag.containsSym P_ext σ) →
      (paramVals.any fun v => Val.containsSym σ v) = Bool.false ∧
        ¬ AbsMapDag.containsSym A_out_params σ ∧ ¬ PipeProjMapDag.containsSym P_out_params σ)
    (hA_in : A_in = buildDagAbsList fd.toSymbolicFunDecl.regions
      fd.toSymbolicFunDecl.nestedInnerRegionsDag absIds pipeIds
      fd.toSymbolicFunDecl.outerRegionsOfInnerDag fd.toSymbolicFunDecl.outlives
      (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fun _ _ => [])
        (fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hnodupVars : (fd.toSymbolicFunDecl.retVar ::
      (List.map Prod.fst fd.toSymbolicFunDecl.params ++
        List.map Prod.fst fd.toSymbolicFunDecl.locals)).Nodup)
    (hnodupRegions : fd.toSymbolicFunDecl.regions.Nodup)
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hnoStaticReg : fd.toSymbolicFunDecl.regions.contains staticRegion = Bool.false)
    (hparamShape : (List.map Prod.snd fd.toSymbolicFunDecl.params).all Ty.staticShapeOk = Bool.true)
    (hregs : ∀ p ∈ fd.toSymbolicFunDecl.params, ∀ ρ ∈ p.2.nonStaticRegions,
      ρ ∈ fd.toSymbolicFunDecl.regions)
    (hsem_eq : ∀ args : EraseTuple (List.map Prod.snd fd.toSymbolicFunDecl.params),
      f_sem (toDataTuple (List.map Prod.snd fd.toSymbolicFunDecl.params) args) =
        initSymWrapITree fd.toSymbolicFunDecl (A_in.map RegionAbs.absId) paramVals A_in e_body
          (toDataTuple (List.map Prod.snd fd.toSymbolicFunDecl.params) args))
    {calleeEnv : PL.Iris.VarEnv} {paramBlocks localBlocks' : List PL.BlockId}
    {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = i.arg_pls.length)
    (hl_len : localBlocks'.length = (PL.compileFunDecl fd.decl).locals.length)
    (henv : ∀ x : PL.Var, calleeEnv x = PL.lookupVarBlock
      ((PL.compileFunDecl fd.decl).params.zip paramBlocks ++
        ((PL.compileFunDecl fd.decl).retVar, retBlock) ::
          (List.map Prod.fst (PL.compileFunDecl fd.decl).locals).zip localBlocks') x) :
    have fd_sym := fd.toSymbolicFunDecl;
    have Ω₀ := fd_sym.initSymState paramVals A_in;
    ⊢ funSpecPreBodyNested γt E fnEnv i -∗
        retBlock ↦sz fd.decl.retTy.sizeof -∗
          { blockId := retBlock } ↦na_slice List.replicate fd.decl.retTy.sizeof PL.Cell.bot -∗
            PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
              localBlocks'.zip (List.map (fun p => List.replicate p.snd PL.Cell.bot)
                (PL.compileFunDecl fd.decl).locals)) -∗
              LLBC.Iris.LUpd γt E
                iprop(∃ muts paramShrs syms symBs ctx ρ₀,
                  ⌜InitParamsBundleDag fd_sym.params A_ext P_ext paramVals A_out_params P_out_params
                      i.arg_llbcs i.arg_hvs i.shrArgs muts paramShrs syms symBs ∧
                    (∀ ℓ, (AbsMapDag.containsLoan A_ext ℓ ∨ PipeProjMapDag.containsLoan P_ext ℓ) →
                      ¬ AbsMapDag.containsLoan A_out_params ℓ ∧ ¬ PipeProjMapDag.containsLoan P_out_params ℓ) ∧
                    (∀ σ, (AbsMapDag.containsSym A_ext σ ∨ PipeProjMapDag.containsSym P_ext σ) →
                      ¬ AbsMapDag.containsSym A_out_params σ ∧ ¬ PipeProjMapDag.containsSym P_out_params σ) ∧
                    (∀ (r : RegionVar) (S_sym' : SymCtx),
                      (∀ b ∈ symBs, b.isOwned = true → S_sym' b.σ_ext = some b.real) →
                      ∀ hvs, hvs.length = (List.flatMap (fun q =>
                        llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2)
                        (fd_sym.params.zip i.arg_llbcs)).length →
                      absProjMutOutputs (hlc := hlc) (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
                        concreteProjMut γt r (List.flatMap (fun q =>
                          llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2)
                          (fd_sym.params.zip i.arg_llbcs)) hvs) ∧
                    (∀ (r : RegionVar) (S_sym' : SymCtx),
                      (∀ b ∈ symBs, b.isOwned = true → S_sym' b.σ_ext = some b.real) →
                      absProjShrOutputs (hlc := hlc) (GF := GF) γt S_sym' (A_ext r).2 ⊢
                        rawShrTokBag γt (shrTokAt r (List.flatMap InitSymBLeafDag.shrArgs symBs)) ∗
                          concreteProjShr γt r (List.flatMap (fun q =>
                            adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2)
                            (fd_sym.params.zip i.arg_llbcs))) ∧
                    EnvMatchesBMap (entryBMap fd_sym paramBlocks localBlocks' retBlock) calleeEnv ∧
                    NestedReorgBaseWF Ω₀ ρ₀ ∧
                    ctx.remAbs = (fun _ _ _ => iprop(emp)) ∧
                    ctx.remAbsShr = (fun _ _ => iprop(emp)) ∧
                    ctx.edgeChildTys = (fun _ _ => []) ∧
                    ctx.loanChildSlot? = (fun _ => none) ∧
                    UniversalNestedCtxWF ctx⌝ ∗
                  OwnStateNestedBaseFrameAt γt E
                    (entryBMap fd_sym paramBlocks localBlocks' retBlock)
                    (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten)
                    (initShrExt paramShrs.flatten) ctx Ω₀ ρ₀ (initExtSymCtxDag symBs) ∗
                  LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (e_body ρ₀) i.Ψ_itree) := by
  intro fd_sym Ω₀
  iintro Hpre Hret_sz Hret_sl Hblks
  irevert Hpre; dsimp only [funSpecPreBodyNested]
  iintro ⟨%f_sem', %⟨hfn_eq, hll, hlh, hwf_raw, htm_raw, hsm_raw⟩, Hown_vals, Hshr_bag, Hwp_sem⟩
  have hf_eq : f_sem' = f_sem := Option.some.inj (hfn_eq.symm.trans hfind_sem)
  subst hf_eq
  rw [hi_fd] at hll hlh hwf_raw htm_raw hsm_raw
  have hfl_sig : fd.toSymbolicFunDecl.isStage1aFlatSig = Bool.false := isStage1aFlatSig_false_of_dag hdag
  simp only [hfl_sig, hnot1b, Bool.false_eq_true, ↓reduceIte] at hwf_raw htm_raw hsm_raw
  have hwsDag : wellShapedDagSig fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy fd_sym.outlives = Bool.true :=
    hwf_raw
  have htm : List.Forall₂ (fun p v_hv => TyMatchesLLBCDag p.2 v_hv.1 v_hv.2)
      fd_sym.params (i.arg_llbcs.zip i.arg_hvs) := htm_raw
  have hsm : ShrTokMatch i.shrArgs ((fd_sym.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
      fun q => llbcShrLeavesDag q.1.2 q.2.1 q.2.2) := hsm_raw
  have hfacts := wellShapedDagSig_params_facts hdag hwsDag hparamShape hregs
  obtain ⟨muts, paramShrs, syms, symBs, hb, hconcMut, hconcShr, halloc⟩ :=
    InitParamsBundleDag.exists_of_projOutputDagList (GF := GF) (γt := γt)
      hext hparams hll hlh hfacts htm hsm
  have hdisjExt : ∀ ℓ, AbsMapDag.containsLoan A_ext ℓ → ¬ AbsMapDag.containsLoan A_out_params ℓ :=
    fun ℓ h => (hdisjExtParams ℓ (.inl h)).2.1
  obtain ⟨hmap_m, hmap_s⟩ := initParamsBundleDag_maps_agree hb hdisjExt
  have hinit : InitSymDag fd_sym absIds A_ext paramVals Ω₀ :=
    .mk hdag hself hlenAbs hlenPipe hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars hnodupRegions hwsDag hstaticDisj hnoStaticReg hparamShape
  obtain ⟨hpwf, hu₀, _⟩ := InitSymDag.partialWF_and_loanShr hinit
  have hA_in_nd : (A_in.map RegionAbs.absId).Nodup := by
    simpa only [Ω₀, State.AllUniqueAbs, FunDecl.initSymState_abs] using hpwf.allUniqueAbs
  have htm_snd : List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2)
      (fd_sym.params.map Prod.snd) (i.arg_llbcs.zip i.arg_hvs) := by
    generalize fd_sym.params = ps at htm ⊢
    generalize i.arg_llbcs.zip i.arg_hvs = zs at htm ⊢
    induction htm with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih
  have hhasTy := forall₂_dataValHasTy_of_tyMatchesLLBCDag hll hlh htm hsm
  have hhasTy' : List.Forall₂ (fun τ dv => DataValHasTy dv (eraseTyData τ))
      (fd_sym.params.map Prod.snd) i.arg_hvs := hhasTy
  obtain ⟨args_t, hargs_t⟩ := exists_toDataTuple_of_forall2_hasTy hhasTy'
  have hmut_regs : ∀ m ∈ muts, m.ρ ≠ staticRegion → m.ρ ∈ fd_sym.regions := fun m hm hne_m => by
    have hme := (hb.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩)
    obtain ⟨τ, hτ, hr⟩ := initExternDagList_vals_mem_allRegions hext hme
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact mem_regions_of_allRegions_ne_static (hregs p hp) hr hne_m
  have hmut_nest_ns : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.ρ ≠ staticRegion := fun m hm hnest => by
    have hme := (hb.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩)
    exact initExternDagList_borrowMut_hasBorrows_ne_static hext hparamShape hme (Bool.and_eq_true_iff.mp hnest).1
  have hshr_regs : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → e.ρ ∈ fd_sym.regions := fun e he hne_e => by
    have hee := (hb.ext_mem e.ρ (.borrowShr e.ℓ_ext e.τ)).mpr (.inl ⟨e, he, rfl, rfl⟩)
    obtain ⟨τ, hτ, hr⟩ := initExternDagList_vals_mem_allRegions hext hee
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact mem_regions_of_allRegions_ne_static (hregs p hp) hr hne_e
  let shrs := paramShrs.flatten
  let L := initLoanMap muts shrs
  let S := initShrCtxStatic shrs
  let S_sym := initSymCtxDag symBs
  let A_in_main := buildDagAbsList fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds
    fd_sym.outerRegionsOfInnerDag fd_sym.outlives (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
    (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
    (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee)
  let ρ₀ := initSymEnv (E := Eff) fd_sym (A_in.map RegionAbs.absId) paramVals A_in i.arg_hvs
  have hS_param : ∀ b ∈ symBs, S_sym b.σ = some b.real := fun b hb_m =>
    initSymCtxDag_apply_param hb.symBs_nodup hb_m
  have hS_ext : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real := fun b hb_m hb_own => by
    refine initSymCtxDag_apply_ext hb.symBs_ext_nodup (fun b₁ hb₁ hb₁_own b₂ hb₂ heq => ?_) hb_m hb_own
    obtain ⟨r₀, hr₀⟩ := Ty.exists_containsRegion_of_hasBorrows b₁.hasBorrows
    have hpb : AbsProj.projBorrows b₁.σ_ext b₁.τ [r₀] ∈ (A_ext r₀).2 := by
      rw [hb.ext_projs_eq r₀]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hb₁, by simp [hb₁_own, hr₀]⟩)
    have hsym_ext : AbsMapDag.containsSym A_ext b₁.σ_ext :=
      ⟨r₀, .inr ⟨_, hpb, by simp [AbsProj.containsSym]⟩⟩
    obtain ⟨hno_v, hno_a, _⟩ := hdisjExtParamsSym b₁.σ_ext (.inl hsym_ext)
    obtain ⟨s₂, hs₂_m, hs₂_eq⟩ := List.mem_map.mp (hb.symB_sub_syms b₂ hb₂)
    have hs₂_σ : s₂.σ = b₂.σ := congrArg Prod.fst hs₂_eq
    rcases hb.sym_occurs s₂ hs₂_m with hval | ⟨r₂, hA₂⟩
    · obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp hval
      have hf := List.any_eq_false.mp hno_v v hv
      rw [hs₂_σ, ← heq] at hcv; simp [hcv] at hf
    · exact hno_a ⟨r₂, by rwa [hs₂_σ, ← heq] at hA₂⟩
  have hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ = S_sym b.σ_ext := fun b hb_m hb_own =>
    (hS_param b hb_m).trans (hS_ext b hb_m hb_own).symm
  have habs_fsl_out_val : ∀ {r : RegionVar} {v w : Val} {ℓ : Loan},
      v ∈ (A_out_params r).1 → Val.findSharedLoan? ℓ v = some w →
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = e.v_in := by
    intro r v w ℓ hv_o hfv
    rcases (hb.out_mem r v).mp hv_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp only [Val.findSharedLoan?] at hfv
      split at hfv
      · rename_i heq; cases hfv; exact ⟨e, he, beq_iff_eq.mp heq, rfl⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1] at hfv; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.findSharedLoan?] at hfv
        · rw [(unfoldedValMatch_props_dag hm.2.2.2.2).2.2.2.2.1 ℓ] at hfv; cases hfv
    · simp [Val.findSharedLoan?] at hfv
  have habs_fsl_inv : ∀ ℓ w, A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = e.v_in := fun ℓ w hf => by
    obtain ⟨l₁, A, l₂, hA_eq, hfA, _⟩ := List.findSome?_eq_some_iff.mp hf
    have hA : A ∈ A_in := hA_eq ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨v₁, v, v₂, hv_eq, hfv, _⟩ := List.findSome?_eq_some_iff.mp hfA
    have hv : v ∈ A.vals := hv_eq ▸ List.mem_append_right _ List.mem_cons_self
    rw [hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildDagAbsList_mem_cases hAm with ⟨_, _, _, rfl⟩ | ⟨r, _, rfl⟩
      · cases hv
      · rcases List.mem_append.mp hv with hv_e | hv_o
        · rcases (hb.ext_mem r v).mp hv_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.findSharedLoan?] at hfv
        · exact habs_fsl_out_val hv_o hfv
    · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hv
      exact habs_fsl_out_val hv hfv
  have habs_fsl_out : ∀ e ∈ shrs,
      A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in := by
    intro e he
    have hw_out : Val.loanShr e.ℓ_out e.v_in ∈ (A_out_params e.ρ).1 :=
      (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
    have hex_A : ∃ A ∈ A_in, Val.loanShr e.ℓ_out e.v_in ∈ A.vals := by
      by_cases hst : e.ρ = staticRegion
      · rw [hst] at hw_out
        exact ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out_params staticRegion).1, projs := [] },
          hA_in ▸ List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hw_out), hw_out⟩
      · have hr := hshr_regs e he hst
        have hmA := buildDagAbsList_mem_main (nestedInner := fd_sym.nestedInnerRegionsDag) (absIds := absIds) (pipeIds := pipeIds)
          (outerOf := fd_sym.outerRegionsOfInnerDag) (outlives := fd_sym.outlives)
          (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
          (mainVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
          (mainProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
          (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
          (noPureShr := fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) hr
        exact ⟨_, hA_in ▸ List.mem_append_left _ hmA, List.mem_append_right _ hw_out⟩
    obtain ⟨A_e, hmA', hvo⟩ := hex_A
    have hne_none : A_e.vals.findSome? (Val.findSharedLoan? e.ℓ_out) ≠ none := by
      intro hn
      have hnone := List.findSome?_eq_none_iff.mp hn _ hvo
      simp [Val.findSharedLoan?] at hnone
    obtain ⟨wA, hwA⟩ := Option.ne_none_iff_exists'.mp hne_none
    have hne_all : A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) ≠ none := by
      intro hn
      have hnone := List.findSome?_eq_none_iff.mp hn _ hmA'
      rw [hwA] at hnone; cases hnone
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne_all
    obtain ⟨e', he', heq_l, rfl⟩ := habs_fsl_inv e.ℓ_out w hw
    have hee : e' = e := by
      have hnd := hb.shrs_out_nodup
      have h1 := find?_eq_some_dag InitShrLeaf.ℓ_out shrs hnd he
      have h2 := find?_eq_some_dag InitShrLeaf.ℓ_out shrs hnd he'
      rw [heq_l] at h2; exact Option.some.inj (h2.symm.trans h1)
    subst hee; exact hw
  have hnd_p : (fd_sym.params.map Prod.fst).Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp hnodupVars).2).1
  obtain ⟨hsym_ρ, hbacks_ρ_ns, hbacks_ρ_st, hpar_ρ⟩ := initSymDag_rho0_props (Eff := Eff)
    hb hnd_p hlh hA_in_nd habs_fsl_out
  have hag : List.Forall₂ (fun v_param dv_param => ValLiveAgreeData (Val.expandShrLoans A_in v_param) dv_param dv_param)
      paramVals i.arg_hvs :=
    projOutputDagList_valLiveAgree_expandShrLoans A_in hparams
      (by simpa [hparams.length_eq] using hll) (by simpa [hparams.length_eq] using hlh)
      htm_snd
      (fun r ℓ u hm => by
        rcases (hb.out_mem r _).mp hm with ⟨e, he, _, heq⟩ | ⟨_, _, _, heq⟩
        · cases heq
          refine ⟨?_, fun w hw => ?_⟩
          · have hw_out : Val.loanShr e.ℓ_out e.v_in ∈ (A_out_params e.ρ).1 :=
              (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
            by_cases hst : e.ρ = staticRegion
            · rw [hst] at hw_out
              exact ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out_params staticRegion).1, projs := [] },
                hA_in ▸ List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hw_out),
                .loanShr e.ℓ_out e.v_in, hw_out, by simp [Val.containsLoanShr]⟩
            · have hr := hshr_regs e he hst
              have hmA := buildDagAbsList_mem_main (nestedInner := fd_sym.nestedInnerRegionsDag) (absIds := absIds) (pipeIds := pipeIds)
                (outerOf := fd_sym.outerRegionsOfInnerDag) (outlives := fd_sym.outlives)
                (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
                (mainVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
                (mainProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
                (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
                (noPureShr := fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) hr
              exact ⟨_, hA_in ▸ List.mem_append_left _ hmA, .loanShr e.ℓ_out e.v_in,
                List.mem_append_right _ hw_out, by simp [Val.containsLoanShr]⟩
          · obtain ⟨e', he', heq_l, rfl⟩ := habs_fsl_inv e.ℓ_out w hw
            have hee : e' = e := by
              have hnd := hb.shrs_out_nodup
              have h1 := find?_eq_some_dag InitShrLeaf.ℓ_out shrs hnd he
              have h2 := find?_eq_some_dag InitShrLeaf.ℓ_out shrs hnd he'
              rw [heq_l] at h2; exact Option.some.inj (h2.symm.trans h1)
            rw [hee]
        · cases heq)
  have hsem_body : f_sem' i.arg_hvs = e_body ρ₀ := by
    rw [← hargs_t, hsem_eq args_t, hargs_t, initSymWrapITree_eq _ _ _ _ _ _ hag]
  have hval_no_props := projOutputDagList_val_no_props hparams
  have hval_no_ls : ∀ v ∈ paramVals, ∀ ℓ, v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false :=
    fun v hv ℓ => ⟨(hval_no_props v hv ℓ).1, (hval_no_props v hv ℓ).2.1⟩
  have hval_no_fsl : ∀ v ∈ paramVals, ∀ ℓ, v.findSharedLoan? ℓ = none :=
    fun v hv ℓ => (hval_no_props v hv ℓ).2.2
  have habs_ls_out : ∀ {r : RegionVar} {w : Val} {ℓ : Loan},
      w ∈ (A_out_params r).1 → w.containsLoanShr ℓ = Bool.true → ∃ e ∈ shrs, e.ℓ_out = ℓ := by
    intro r w ℓ hw_o hcw
    rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp only [Val.containsLoanShr, Bool.or_eq_true] at hcw
      rcases hcw with heq | hsub
      · exact ⟨e, he, (beq_iff_eq.mp heq).symm⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1] at hsub; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.containsLoanShr] at hsub
        · rw [hm.2.2.2.2.valProps.1 ℓ] at hsub; cases hsub
    · simp [Val.containsLoanShr] at hcw
  have habs_ls_mem : ∀ A ∈ A_in, ∀ ℓ, A.containsLoanShr ℓ = Bool.true → ∃ e ∈ shrs, e.ℓ_out = ℓ := by
    intro A hA ℓ hcls
    rw [hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildDagAbsList_mem_cases hAm with ⟨_, _, _, rfl⟩ | ⟨r, _, rfl⟩
      · simp only [RegionAbs.containsLoanShr, List.any_nil] at hcls; cases hcls
      · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcls
        obtain ⟨w, hw, hcw⟩ := hcls
        rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsLoanShr] at hcw
        · exact habs_ls_out hw_o hcw
    · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcls
      rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
      exact habs_ls_out hw hcw
  have habs_no_loan_of_ext : ∀ {ℓ : Loan}, ¬ AbsMapDag.containsLoan A_out_params ℓ →
      ∀ B ∈ A_in, B.containsLoanShr ℓ = Bool.false ∧ B.containsLoanMut ℓ = Bool.false := by
    intro ℓ hdm B hB
    have hno_out : ∀ {r : RegionVar} {w : Val}, w ∈ (A_out_params r).1 →
        w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false := fun {r w} hw =>
      And.intro
        (Bool.eq_false_iff.mpr fun h => hdm ⟨r, .inl ⟨w, hw, Val.containsLoan_of_containsLoanShr h⟩⟩)
        (Bool.eq_false_iff.mpr fun h => hdm ⟨r, .inl ⟨w, hw, Val.containsLoan_of_containsLoanMut h⟩⟩)
    rw [hA_in] at hB
    rcases List.mem_append.mp hB with hBm | hBs
    · rcases buildDagAbsList_mem_cases hBm with ⟨_, _, _, rfl⟩ | ⟨r, _, rfl⟩
      · simp [RegionAbs.containsLoanShr, RegionAbs.containsLoanMut]
      · have hno_ext : ∀ w ∈ (A_ext r).1, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false :=
          fun w hw => by rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsLoanShr, Val.containsLoanMut]
        simp only [RegionAbs.containsLoanShr, RegionAbs.containsLoanMut, List.any_append, Bool.or_eq_false_iff, List.any_eq_false]
        exact ⟨⟨fun w hw => by rw [(hno_ext w hw).1]; simp, fun w hw => by rw [(hno_out hw).1]; simp⟩,
               ⟨fun w hw => by rw [(hno_ext w hw).2]; simp, fun w hw => by rw [(hno_out hw).2]; simp⟩⟩
    · have hvb := (mem_mkStaticOutAbs_absId hBs).2.2.1
      simp only [RegionAbs.containsLoanShr, RegionAbs.containsLoanMut, hvb, List.any_eq_false]
      exact ⟨fun w hw => by rw [(hno_out hw).1]; simp, fun w hw => by rw [(hno_out hw).2]; simp⟩
  have habs_mut_ext : ∀ m ∈ muts, m.ρ ≠ staticRegion → ∃ A ∈ A_in, Val.borrowMut m.ℓ_ext (Val.ignored m.τ) ∈ A.vals ∧
      ∀ B ∈ A_in, B.containsLoanShr m.ℓ_ext = Bool.false ∧ B.containsLoanMut m.ℓ_ext = Bool.false := by
    intro m hm hne_m
    have hmA := buildDagAbsList_mem_main (nestedInner := fd_sym.nestedInnerRegionsDag) (absIds := absIds) (pipeIds := pipeIds)
      (outerOf := fd_sym.outerRegionsOfInnerDag) (outlives := fd_sym.outlives)
      (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
      (mainVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (mainProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
      (noPureShr := fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) (hmut_regs m hm hne_m)
    have hme := (hb.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩)
    exact ⟨_, hA_in ▸ List.mem_append_left _ hmA, List.mem_append_left _ hme,
      habs_no_loan_of_ext (hdisjExtParams m.ℓ_ext (.inl ⟨m.ρ, .inl ⟨_, hme, by simp [Val.containsLoan]⟩⟩)).2.1⟩
  have habs_shr_ext : ∀ e ∈ shrs, e.ρ ≠ staticRegion → ∃ A ∈ A_in, Val.borrowShr e.ℓ_ext e.τ ∈ A.vals ∧
      ∀ B ∈ A_in, B.containsLoanShr e.ℓ_ext = Bool.false ∧ B.containsLoanMut e.ℓ_ext = Bool.false := by
    intro e he hne_e
    have hmA := buildDagAbsList_mem_main (nestedInner := fd_sym.nestedInnerRegionsDag) (absIds := absIds) (pipeIds := pipeIds)
      (outerOf := fd_sym.outerRegionsOfInnerDag) (outlives := fd_sym.outlives)
      (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
      (mainVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (mainProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
      (noPureShr := fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) (hshr_regs e he hne_e)
    have hee := (hb.ext_mem e.ρ (.borrowShr e.ℓ_ext e.τ)).mpr (.inl ⟨e, he, rfl, rfl⟩)
    exact ⟨_, hA_in ▸ List.mem_append_left _ hmA, List.mem_append_left _ hee,
      habs_no_loan_of_ext (hdisjExtParams e.ℓ_ext (.inl ⟨e.ρ, .inl ⟨_, hee, by simp [Val.containsLoan]⟩⟩)).2.1⟩
  have hprojs_some : ∀ A ∈ A_in, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    have hb_ok : ∀ b : InitSymBLeafDag, b.τ.hasShrBorrows = Bool.false →
        ShrSpineOK b.τ b.real.lv = Bool.true := fun b hno => by
      have hwf := b.real_wf
      cases hreal : b.real with
      | owned lv shrOrig =>
        rw [hreal] at hwf; exact ShrSpineOK_of_SymTyMatchesOwn hwf.1 hno
      | shared u_pl shrOrig =>
        rw [hreal] at hwf; exact ShrSpineOK_of_SymTyMatchesShr hwf.2.2.2.1 hno
    intro A hA p hp_m hp_np
    rw [hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildDagAbsList_mem_cases hAm with ⟨r, _, _, rfl⟩ | ⟨r, _, rfl⟩
      · rcases List.mem_append.mp hp_m with h1 | h2
        · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp_np
        · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp_np
      · rcases List.mem_append.mp hp_m with h_e | h_o
        · rw [hb.ext_projs_eq r] at h_e; obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp h_e
          have hb_mem := (List.mem_filter.mp hb_f).1
          have hb_own : b.isOwned = Bool.true := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hb_f).2).1
          exact ⟨b.real, hS_ext b hb_mem hb_own, hb_ok b⟩
        · rw [hb.out_projs_eq r] at h_o; obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp h_o
          exact ⟨b.real, hS_param b (List.mem_filter.mp hb_f).1, hb_ok b⟩
    · rw [(mem_mkStaticOutAbs_absId hAs).2.2.2] at hp_m; cases hp_m
  have hA_symB_out : ∀ {r : RegionVar} {w : Val} {σ : SymId},
      w ∈ (A_out_params r).1 → σ ∈ valAllSymBs w → ∃ u, S_sym σ = some (.shared u []) := by
    intro r w σ hw_o hσw
    rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · have hm_e := hb.shr_match e he
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm_e
      · rw [hm_e.1] at hσw
        cases htb : e.τ.hasBorrows
        · simp [Val.mkSym, htb, valAllSymBs] at hσw
        · simp only [Val.mkSym, htb, ↓reduceIte, valAllSymBs, List.mem_singleton] at hσw; subst hσw
          simp only [htb, ↓reduceIte] at hm_e
          obtain ⟨_, _, _, _, _, _, _, b, hb_m, hb_σ, _, _, hb_real⟩ := hm_e
          exact ⟨e.u_pl, hb_σ ▸ hb_real ▸ hS_param b hb_m⟩
      · simp [valAllSymBs, hm_e.2.2.2.2.valProps.2.2.2.2.1] at hσw
    · simp [valAllSymBs] at hσw
  have hA_symB_ex : ∀ σ ∈ A_in.flatMap (fun A => A.vals.flatMap valAllSymBs),
      ∃ u, S_sym σ = some (.shared u []) := by
    intro σ hσ
    rw [List.mem_flatMap] at hσ; obtain ⟨A, hA, hσA⟩ := hσ
    rw [List.mem_flatMap] at hσA; obtain ⟨w, hw, hσw⟩ := hσA
    rw [hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildDagAbsList_mem_cases hAm with ⟨_, _, _, rfl⟩ | ⟨r, _, rfl⟩
      · simp at hw
      · rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [valAllSymBs] at hσw
        · exact hA_symB_out hw_o hσw
    · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
      exact hA_symB_out hw hσw
  have hdisj_eo : ∀ e ∈ shrs, ∀ e' ∈ shrs, e.ℓ_ext ≠ e'.ℓ_out :=
    (initParamsBundleDag_disj_ext_out hb hdisjExt).2.1
  have hfrac_req : ∀ ℓ (A : RegionAbs), A ∈ A_in → A.containsLoanShr ℓ = Bool.true →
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
        list_find?_filter_eq_none_of_find?_none _ _
          (List.find?_eq_none.mpr fun x hx hbc => hdisj_eo x hx e he (beq_iff_eq.mp hbc))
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
  have hnd_filt : ((muts.filter fun m => isNestedMutSlot m.τ).map InitMutLeaf.ℓ_ext).Nodup :=
    (List.filter_sublist.map _).nodup hb.muts_ext_nodup
  have hndNi : fd_sym.nestedInnerRegionsDag.Nodup := hnodupRegions.filter _
  have hinitReg_static : initRegionOf absIds fd_sym.regions staticId = none :=
    initRegionOf_none_of_not_mem_dag fun hm => hstaticDisj (List.mem_append_left _ hm)
  have hfold_out : foldAbsFrac A_in (initFracsOut shrs absIds fd_sym.regions) = shrExtFullFold shrs := by
    rw [hA_in, foldAbsFrac_append_mkStaticOutAbs fun B hB ℓ => by
      rw [(mem_mkStaticOutAbs_absId hB).1]
      dsimp only [initFracsOut]; rw [hinitReg_static]; rfl]
    exact foldAbsFrac_buildDag_eq hlenAbs hlenPipe hnodupAbs hnodupRegions hndNi hnoStaticReg hshr_regs
  have hb_len' : paramBlocks.length = fd_sym.params.length := by
    dsimp only [fd_sym]; rw [← hi_fd]; exact hb_len.trans i.hlen_pls
  have hb_len_pls : paramBlocks.length = i.arg_pls.length := hb_len
  have hl_len_pls : i.arg_llbcs.length = i.arg_pls.length :=
    hll.trans (hi_fd ▸ i.hlen_pls.symm)
  have hl_len' : localBlocks'.length = fd.decl.locals.length := by
    simpa [PL.compileFunDecl] using hl_len
  have hcomp_l : (PL.compileFunDecl fd.decl).locals = fd.decl.locals.map (fun p => (p.1, p.2.sizeof)) := rfl
  have hmap_l : List.map (fun p => List.replicate p.snd PL.Cell.bot) (PL.compileFunDecl fd.decl).locals =
      List.map (fun p => List.replicate p.snd.sizeof PL.Cell.bot) fd.decl.locals := by
    rw [hcomp_l, List.map_map]; rfl
  have hownState_from_abs := fun (ctx : NestedResCtx GF) => initSymDag_ownStateNested_from_abs (hlc := hlc) (GF := GF) (Eff := Eff)
    (γt := γt) (E := E) (fd := fd_sym) (paramVals := paramVals) (A_in := A_in)
    (arg_llbcs := i.arg_llbcs) (arg_hvs := i.arg_hvs) (shrArgs := i.shrArgs)
    (muts := muts) (paramShrs := paramShrs) (syms := syms) (symBs := symBs)
    (ctx := ctx) (S_sym := S_sym) (ρ₀ := ρ₀)
    (fracsAbsReq := initFracsReq shrs absIds fd_sym.regions)
    (fracsAbsOut := initFracsOut shrs absIds fd_sym.regions)
    (paramBlocks := paramBlocks)
    hA_in_nd
    (by simpa only [Ω₀, FunDecl.initSymState] using hu₀)
    (by simpa only [Ω₀, FunDecl.initSymState] using hpwf.uniqueSym)
    hnodupVars (by simpa only [List.length_map] using hparams.length_eq) hb_len' hb.len_shrs
    hll hlh hsym_ρ hpar_ρ hS_param hprojs_some
    hb.shrs_out_nodup hb.shrs_ext_nodup hdisj_eo
    (fun m hm => ⟨(hmap_m m hm).1, fun hne => ⟨(hmap_m m hm).2.1, (hmap_m m hm).2.2.1 hne⟩⟩)
    (fun e he => ⟨(hmap_s e he).1, (hmap_s e he).2.2.2.2.1, fun hne =>
      ⟨(hmap_s e he).2.1, (hmap_s e he).2.2.1 hne,
       (hmap_s e he).2.2.2.2.2.1 hne, (hmap_s e he).2.2.2.2.2.2.1 hne⟩⟩)
    hb.shr_match hval_no_ls hval_no_fsl habs_ls_mem habs_fsl_inv habs_fsl_out
    habs_mut_ext habs_shr_ext hfrac_req hfold_out (hb.valAllSymBs_perm A_in habs_fsl_out) hA_symB_ex
    (halloc L S S_sym ρ₀.vars
      (fun m hm => (hmap_m m hm).1)
      (fun e he => ⟨(hmap_s e he).1, (hmap_s e he).2.2.2.2.1⟩)
      hsym_ρ hS_param)
  have hnd_vars_bmap : ((PL.compileFunDecl fd.decl).params ++
      (PL.compileFunDecl fd.decl).retVar :: (PL.compileFunDecl fd.decl).locals.map Prod.fst).Nodup := by
    have hp := (List.Perm.nodup_iff List.perm_middle.symm).mp hnodupVars
    simpa [PL.compileFunDecl, PL.compileVarDecl, SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl, toSymbolicVarTy,
      List.map_map, Function.comp_def] using hp
  have hbmap_eq : EnvMatchesBMap (entryBMap fd_sym paramBlocks localBlocks' retBlock) calleeEnv :=
    bMap_entry_matches_calleeEnv_ns hnd_vars_bmap
      (by simpa [fd_sym, SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl] using hb_len') hl_len' henv
  have hnr_wf_base : (∀ id v, Ω₀.get? id = some v → EnvSymWTAt ρ₀.vars v) →
      NestedReorgBaseWF Ω₀ ρ₀ :=
    InitSymDag.nestedReorgBaseWF hdag hself hlenAbs hlenPipe hnodupAbs hext hparams
      hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hwsDag
      hstaticDisj hnoStaticReg hparamShape hregs hb hsym_ρ
  have hA_main_nd : (A_in_main.map RegionAbs.absId).Nodup := by
    have hnd := hA_in_nd
    rw [hA_in, List.map_append, List.nodup_append] at hnd
    exact hnd.1
  have hlk_in_abs : ∀ {ρ_x id_x}, lookupDagAbsId? (absIds.zip fd_sym.regions) ρ_x = some id_x →
      id_x ∈ absIds := fun hlk => by
    obtain ⟨idx, hidx, _, rfl⟩ := (lookupDagAbsId?_some_iff hlenAbs hnodupRegions).mp hlk
    exact List.getElem_mem (hlenAbs ▸ hidx)
  have hwaits_disj_main : ∀ C ∈ A_in_main, staticId ∉ C.waitsOn := by
    intro C hC hmem_w
    dsimp only [A_in_main, buildDagAbsList] at hC
    obtain ⟨r', _, hmem'⟩ := List.mem_flatMap.mp hC
    split at hmem'
    · rename_i hni'
      rcases List.mem_cons.mp hmem' with rfl | hmem2
      · obtain ⟨_, _, hlk⟩ := List.mem_filterMap.mp hmem_w
        exact hstaticDisj (List.mem_append_left _ (hlk_in_abs hlk))
      · rcases List.mem_cons.mp hmem2 with rfl | hnil
        · rcases List.mem_cons.mp hmem_w with heq_p | houtl
          · obtain ⟨id_p', hl_p', hm_p'⟩ := lookupDagAbsId_mem_pair_dag hlenPipe hndNi (List.contains_iff_mem.mp hni')
            rw [hl_p', Option.getD_some] at heq_p
            exact hstaticDisj (List.mem_append_right _ (heq_p ▸ (List.of_mem_zip hm_p').1))
          · obtain ⟨_, _, hlk⟩ := List.mem_filterMap.mp houtl
            exact hstaticDisj (List.mem_append_left _ (hlk_in_abs hlk))
        · cases hnil
    · rcases List.mem_cons.mp hmem' with rfl | hnil
      · obtain ⟨_, _, hlk⟩ := List.mem_filterMap.mp hmem_w
        exact hstaticDisj (List.mem_append_left _ (hlk_in_abs hlk))
      · cases hnil
  unfold LLBC.Iris.LUpd
  iintro Hth
  imod (allocSyncGhostMaps (hlc := hlc) (GF := GF) hnd_filt) with Hghost_ex
  icases Hghost_ex with ⟨%γOf, Hghost⟩
  obtain ⟨hu_p, fe_p, Hown_p_rule⟩ := hownState_from_abs (initSyncResCtxDag γOf muts A_in_main)
    (by
      rw [hA_in]
      refine consumers_wf_append_mkStaticOutAbs hwaits_disj_main ?_ (fun _ => rfl) ?_
      · dsimp only [initSyncResCtxDag]
        have hfn : A_in_main.find? (fun P => P.absId == staticId) = none :=
          List.find?_eq_none.mpr fun P hP hc => by
            have hPid := beq_iff_eq.mp hc
            rcases buildDagAbsList_mem_cases hP with ⟨r_p, _, hni_p, rfl⟩ | ⟨r_m, hr_m, rfl⟩
            · obtain ⟨id_p, hm_p, hl_p⟩ := lookupDagAbsId?_mem hlenPipe hndNi hni_p
              dsimp only at hPid; rw [hl_p, Option.getD_some] at hPid
              exact hstaticDisj (List.mem_append_right _ (hPid ▸ hm_p))
            · obtain ⟨id_m, hm_m, hl_m⟩ := lookupDagAbsId?_mem hlenAbs hnodupRegions hr_m
              dsimp only at hPid; rw [hl_m, Option.getD_some] at hPid
              exact hstaticDisj (List.mem_append_left _ (hPid ▸ hm_m))
        rw [hfn]
      · exact buildDagAbsList_syncCtx (GF := GF) γOf muts
          (pProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
          (mVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
          (mProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
          (noPureShr := fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee)
          hlenAbs hlenPipe hnodupAbs hnodupRegions hA_main_nd)
  have hmap_sep : ∀ (l : List InitMutLeaf) (P : Loan → IProp GF),
      ([∗list] ℓ ∈ l.map InitMutLeaf.ℓ_ext, P ℓ) ⊢ [∗list] m ∈ l, P m.ℓ_ext := fun l P => by
    induction l with
    | nil => exact .rfl
    | cons _ _ ih =>
      rw [List.map_cons]; iintro ⟨H1, H2⟩; isplitl [H1]; · iexact H1
      · iapply ih; iexact H2
  ihave Hghost' := hmap_sep _ _ $$ Hghost
  ihave Habs_own_main := (initDagAbsList_own (hlc := hlc) (GF := GF) (Eff := Eff) (γt := γt) (E := E) (γOf := γOf)
    hb hlenAbs hlenPipe hnodupAbs hnodupRegions hnoStaticReg hmut_regs hmut_nest_ns hshr_regs
    (fun m hm _ => (hmap_m m hm).1.trans (hmap_m m hm).2.1.symm)
    (fun e he hne => ⟨(hmap_s e he).1.trans (hmap_s e he).2.1.symm,
      (hmap_s e he).2.2.2.2.1.trans ((hmap_s e he).2.2.2.2.2.1 hne).symm⟩)
    hS_eq (noPureShr := fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee)
    (fun id hid => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hid
      exact hbacks_ρ_ns B (hA_in ▸ List.mem_append_left _ hB)
        (isStatic_false_of_mem_buildDagAbsList hnoStaticReg hB))).2 $$ Hghost'
  have hstat_noNested : ∀ w ∈ (A_out_params staticRegion).1, valNoNestedLoanShr w = Bool.true := by
    have hno_ls : ∀ (u : Val), (∀ ℓ, u.containsLoanShr ℓ = Bool.false) → valHasNoLoanShr u = Bool.true := by
      intro u; induction u with
      | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ | loanMut _ _ =>
        intro _; rfl
      | left a _ ih | right a _ ih | borrowMut _ a ih => intro h; exact ih h
      | pair a b iha ihb =>
        intro h; simp only [valHasNoLoanShr, Bool.and_eq_true]
        exact ⟨iha fun ℓ => (Bool.or_eq_false_iff.mp (h ℓ)).1, ihb fun ℓ => (Bool.or_eq_false_iff.mp (h ℓ)).2⟩
      | loanShr ℓ₀ _ _ => intro h; have h0 := h ℓ₀; simp [Val.containsLoanShr] at h0
    intro w hw
    rcases (hb.out_mem staticRegion w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · have hm := hb.shr_match e he
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
      · rw [hm.1]; cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, valNoNestedLoanShr, valHasNoLoanShr]
      · exact hno_ls e.v_in hm.2.2.2.2.valProps.1
    · rfl
  ihave Habs_own_app := (ownAbsListNested_append_mkStaticOutAbs (ρ := ρ₀)
    (hparams.staticRegion_spec hparamShape).2.2 hstat_noNested
    (fun B hB => ⟨fun _ => .ret [], hbacks_ρ_st B (hA_in ▸ List.mem_append_right _ hB)
      (mkStaticOutAbs_staticWF (hparams.staticRegion_spec hparamShape).2.2 B hB).1⟩)
    (fun ℓ => by dsimp only [initFracsReq]; rw [hinitReg_static]; rfl)
    (fun ℓ => by dsimp only [initFracsOut]; rw [hinitReg_static]; rfl)) $$ Habs_own_main
  have hA_own_eq : OwnAbsListNested (GF := GF) γt E L S S_sym ρ₀ (initSyncResCtxDag γOf muts A_in_main)
      (initFracsReq shrs absIds fd_sym.regions) (initFracsOut shrs absIds fd_sym.regions)
      (A_in_main ++ mkStaticOutAbs staticId (A_out_params staticRegion).1) =
    OwnAbsListNested (GF := GF) γt E L S S_sym ρ₀ (initSyncResCtxDag γOf muts A_in_main)
      (initFracsReq shrs absIds fd_sym.regions) (initFracsOut shrs absIds fd_sym.regions) A_in :=
    congrArg (OwnAbsListNested (GF := GF) γt E L S S_sym ρ₀ (initSyncResCtxDag γOf muts A_in_main)
      (initFracsReq shrs absIds fd_sym.regions) (initFracsOut shrs absIds fd_sym.regions)) hA_in.symm
  irevert Habs_own_app; rw [hA_own_eq]; iintro Habs_own
  ihave Hblks_sp := (PL.Iris.ownBlocks_append _ _).mp $$ Hblks
  icases Hblks_sp with ⟨Hblks_p, Hblks_l⟩
  have hrp := register_param_blocks_ns (GF := GF) (γt := γt) (E := E) hb_len_pls hl_len_pls
  dsimp only [LLBC.Iris.LUpd] at hrp
  imod hrp $$ Hblks_p Hown_vals Hth with ⟨Hth, Hvar_p⟩
  irevert Hblks_l; rw [hmap_l]; iintro Hblks_l
  have hrb := register_bot_blocks_ns (GF := GF) (γt := γt) (E := E) hl_len'
  dsimp only [LLBC.Iris.LUpd] at hrb
  imod hrb $$ Hblks_l Hth with ⟨Hth, Hvar_l⟩
  have hrr := LLBC.Iris.llbcThread_register_block_bot (GF := GF) (γt := γt) (E := E) (bi := retBlock) (τ := fd.decl.retTy)
  dsimp only [LLBC.Iris.LUpd] at hrr
  imod hrr $$ Hret_sz Hret_sl Hth with ⟨Hth, Hvar_r⟩
  ihave Hst_p := Hown_p_rule $$ Hvar_p Hshr_bag Habs_own
  irevert Hvar_r; rw [← toLLBCTy_toSymbolicTy_eq_ns fd.decl.retTy]; iintro Hvar_r
  ihave Hvar_r' := (by exact .rfl : (retBlock ↦var[γt] LLBC.Val.bot (toLLBCTy (toSymbolicTy fd.decl.retTy)) : IProp GF) ⊢
    retBlock ↦var[γt] LLBC.Val.bot (toLLBCTy (toSymbolicFunDecl fd.decl).retTy)) $$ Hvar_r
  have hnodupVars_decl : ((toSymbolicFunDecl fd.decl).retVar ::
      ((toSymbolicFunDecl fd.decl).params.map Prod.fst ++ (toSymbolicFunDecl fd.decl).locals.map Prod.fst)).Nodup :=
    hnodupVars
  have hu_p_decl : ((State.empty.pushAbsList A_in).bindVars
      (((toSymbolicFunDecl fd.decl).params.map Prod.fst).zip paramVals)).UniqueLoanShr :=
    hu_p
  have hpin_decl : ExtSymCtxPin (initExtSymCtxDag symBs) (initSymCtxDag symBs)
      ((toSymbolicFunDecl fd.decl).initSymState paramVals A_in) :=
    InitSymDag.extSymCtxPin hext hdisjExtParamsSym hA_in hnodupVars hnodupRegions hparamShape hregs hb
  have hst_p_rw : OwnStateNested (GF := GF) γt E (initLoanMap muts paramShrs.flatten)
      (initShrCtxStatic paramShrs.flatten) S_sym (fun x => none)
      (bindBMap (fun x => none) ((List.map Prod.fst fd_sym.params).zip paramBlocks))
      (initSyncResCtxDag γOf muts A_in_main) fe_p (fun x => FracMap.empty)
      (initFracsReq shrs absIds fd_sym.regions) (initFracsOut shrs absIds fd_sym.regions)
      (shrPoolFracFold paramShrs.flatten) (shrExtFullFold paramShrs.flatten)
      (List.map InitShrLeaf.ℓ_out paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
      ((State.empty.pushAbsList A_in).bindVars ((List.map Prod.fst fd_sym.params).zip paramVals)) ρ₀ =
      OwnStateNested (GF := GF) γt E (initLoanMap muts paramShrs.flatten)
        (initShrCtxStatic paramShrs.flatten) S_sym (fun x => none)
        (bindBMap (fun x => none) ((List.map Prod.fst (toSymbolicFunDecl fd.decl).params).zip paramBlocks))
        (initSyncResCtxDag γOf muts A_in_main) fe_p (fun x => FracMap.empty)
        (initFracsReq shrs absIds (toSymbolicFunDecl fd.decl).regions)
        (initFracsOut shrs absIds (toSymbolicFunDecl fd.decl).regions)
        (shrPoolFracFold paramShrs.flatten) (shrExtFullFold paramShrs.flatten)
        (List.map InitShrLeaf.ℓ_out paramShrs.flatten)
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
        ((State.empty.pushAbsList A_in).bindVars
          ((List.map Prod.fst (toSymbolicFunDecl fd.decl).params).zip paramVals)) ρ₀ := rfl
  irevert Hst_p; rw [hst_p_rw]; iintro Hst_p
  ihave Hbase_decl := initSym_register_locals_ret (retBlock := retBlock) hnodupVars_decl hl_len' hu_p_decl hpin_decl $$ Hst_p Hvar_l Hvar_r'
  have hbase_rw : OwnStateNestedBaseFrameAt (GF := GF) (Eff := Eff) γt E
      (entryBMap (toSymbolicFunDecl fd.decl) paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten)
      (initShrExt paramShrs.flatten) (initSyncResCtxDag γOf muts A_in_main)
      ((toSymbolicFunDecl fd.decl).initSymState paramVals A_in) ρ₀ (initExtSymCtxDag symBs) =
      OwnStateNestedBaseFrameAt (GF := GF) (Eff := Eff) γt E
        (entryBMap fd_sym paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten)
        (initShrExt paramShrs.flatten) (initSyncResCtxDag γOf muts A_in_main) Ω₀ ρ₀ (initExtSymCtxDag symBs) := rfl
  irevert Hbase_decl; rw [hbase_rw]; iintro Hbase
  ihave ⟨%hwt, Hbase⟩ := ownStateNestedBaseFrameAt_extract_envSymWT $$ Hbase
  imodintro
  isplitl [Hth]; · iexact Hth
  iexists muts, paramShrs, syms, symBs, (initSyncResCtxDag γOf muts A_in_main), ρ₀
  isplitl []
  · ipureintro
    refine ⟨hb, fun ℓ h => ⟨(hdisjExtParams ℓ h).2.1, (hdisjExtParams ℓ h).2.2⟩,
      fun σ h => ⟨(hdisjExtParamsSym σ h).2.1, (hdisjExtParamsSym σ h).2.2⟩,
      fun r S_sym' hS hlen => hconcMut r S_sym' hS hlen,
      fun r S_sym' hS => hconcShr r S_sym' hS,
      hbmap_eq, hnr_wf_base hwt, rfl, rfl, rfl, rfl, initSyncResCtxDag_universalWF γOf muts A_in_main⟩
  · isplitl [Hbase]; · iexact Hbase
    · rw [← hsem_body]; iexact Hwp_sem

end DagEntrySound
