import LeanDev.LLBCSharp.IrisWP.FnSoundNested

/-!
# Stage 1b `InitSym.mkNested` Entry, Exit Extraction, & Top-Level Nested Soundness (`FnSoundNestedExit`)

Companion to `FnSoundNested` completing:
1. `InitSym.mkNested` pure bundles (`InitParamBundleNested`, `InitParamsBundleNested`) and
   WF lemmas (`partialWF_and_loanShr_of_mkNested`, `stateProjWF_of_mkNested`,
   `extSymCtxPin_of_mkNested`).
2. `InitSym.mkNested` entry soundness (`initNestedAbsList_own`, `initSym_mkNested_entry_sound`)
   bridging outer `main_{ρ'}` and inner `(pipe_ρ, main_ρ)` via `allocSyncGhostMaps`.
3. Stage 1a `FinalSym.mk` and Stage 1b `FinalSym.mkNested` exit extraction to `funSpecPostNested`.
4. Top-level parameterized soundness (`fn_body_sound_sym_nested_gen`,
   `fn_body_sound_sym_flat_in_nested_gen`) and Stage 1a compatibility lemmas.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: `InitSym.mkNested` Leaf Bundles & State Well-Formedness -/

section InitNestedBundles

theorem initExtern_hasNestedMut_false {Ω : State} {τ : Ty} {A : RegionVar → List Val × List AbsProj}
    (hext : InitExtern Ω τ A) (hnsum : τ.noNestedMutInSum = Bool.true) :
    τ.hasNestedMut = Bool.false := by
  induction hext with
  | symbolic hnb => exact hasNestedMut_eq_false_of_hasBorrows_false hnb
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum
    simp [Ty.hasNestedMut, ih₀ hnsum.1, ih₁ hnsum.2]
  | shared hnb _ => simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_hasBorrows_false hnb]
  | sharedOpaque _ hflat _ _ _ =>
    exact hasNestedMut_eq_false_of_flatMut_noSum hflat hnsum
  | sharedUnfold _ hunf _ _ _ _ =>
    exact hasNestedMut_eq_false_of_flatMut_noSum (Ty.canUnfoldShared_flatMut hunf) hnsum
  | «mut» hnb _ =>
    simp [Ty.hasNestedMut, hnb, hasNestedMut_eq_false_of_hasBorrows_false hnb]
  | symProj _ hflat _ _ _ => exact hasNestedMut_eq_false_of_flatMut_noSum hflat hnsum

private theorem llbcShrLeaves_eq_nil_of_hasRef_false :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      τ.hasRef = Bool.false → llbcShrLeaves τ v_llbc hv = []
  | .bool, v_llbc, hv, _ | .int, v_llbc, hv, _ | .unit, v_llbc, hv, _
  | .rawPtr _, v_llbc, hv, _ | .unsafeCell _, v_llbc, hv, _ | .adt _, v_llbc, hv, _ => by
    cases v_llbc <;> cases hv <;> rfl
  | .ref _ _, _, _, h => by simp [Ty.hasRef] at h
  | .refMut _ τ_in, v_llbc, hv, h => by
    simp only [Ty.hasRef] at h
    cases v_llbc <;> simp [llbcShrLeaves, h]
  | .pair τ₀ τ₁, v_llbc, hv, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v_llbc <;> cases hv <;>
      simp [llbcShrLeaves, llbcShrLeaves_eq_nil_of_hasRef_false h.1,
        llbcShrLeaves_eq_nil_of_hasRef_false h.2]
  | .sum τ₀ τ₁, v_llbc, hv, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v_llbc <;> cases hv <;>
      simp [llbcShrLeaves, llbcShrLeaves_eq_nil_of_hasRef_false h.1,
        llbcShrLeaves_eq_nil_of_hasRef_false h.2]

theorem llbcShrLeavesNested_eq_of_tyMatchesLLBC {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC τ v_llbc hv) :
    llbcShrLeavesNested τ v_llbc hv = llbcShrLeaves τ v_llbc hv := by
  induction htm with
  | @plain τ' v' hv' hnb _ =>
    rw [llbcShrLeavesNested_eq_nil_of_hasBorrows_false hnb,
      llbcShrLeaves_eq_nil_of_hasRef_false (Ty.hasRef_eq_false_of_hasBorrows_false hnb)]
  | pair _ _ ih₀ ih₁ => simp [llbcShrLeavesNested, llbcShrLeaves, ih₀, ih₁]
  | left _ _ ih => simp [llbcShrLeavesNested, llbcShrLeaves, ih]
  | right _ _ ih => simp [llbcShrLeavesNested, llbcShrLeaves, ih]
  | adt _ _ _ _ | shr _ | shrProj _ _ _ => rfl
  | «mut» hnb _ =>
    simp [llbcShrLeavesNested, llbcShrLeaves, hnb, Ty.hasRef_eq_false_of_hasBorrows_false hnb]
  | @mutProj _ τ_in _ v_in hv' hbor hflat _ =>
    dsimp only [llbcShrLeavesNested, llbcShrLeaves]
    simp only [hbor, hflat, Bool.and_self, ↓reduceIte]
    cases hr : τ_in.hasRef
    · simp [llbcShrLeaves_eq_nil_of_hasRef_false hr]
    · simp

theorem llbcShrLeavesNested_eq_of_hasNestedMut_false
    {τ : Ty} (_h : τ.hasNestedMut = Bool.false) {v_llbc : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC τ v_llbc hv) :
    llbcShrLeavesNested τ v_llbc hv = llbcShrLeaves τ v_llbc hv :=
  llbcShrLeavesNested_eq_of_tyMatchesLLBC htm

theorem initExtern_llbcShrLeavesNested_eq {Ω : State} {τ : Ty} {A : RegionVar → List Val × List AbsProj}
    (hext : InitExtern Ω τ A) (hnsum : τ.noNestedMutInSum = Bool.true)
    {v_llbc : LLBC.Val} {hv : DataVal} (htm : TyMatchesLLBC τ v_llbc hv) :
    llbcShrLeavesNested τ v_llbc hv = llbcShrLeaves τ v_llbc hv :=
  llbcShrLeavesNested_eq_of_hasNestedMut_false (initExtern_hasNestedMut_false hext hnsum) htm

/-- Single-parameter Stage 1b leaf bundle pairing `InitExternNested` with `ProjOutputNested`.
    `muts` carries both plain (`m.τ.hasBorrows = false`) and nested (`isNestedMutSlot m.τ = true`)
    mutable leaves in AST traversal order. -/
structure InitParamBundleNested (τ : Ty)
    (A_ext : RegionVar → List Val × List AbsProj) (P_ext : RegionVar → List AbsProj)
    (v_param : Val) (A_out : RegionVar → List Val × List AbsProj) (P_out : RegionVar → List AbsProj)
    (v_llbc : LLBC.Val) (hv : DataVal)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List InitMutLeaf) (shrs : List InitShrLeaf)
    (syms : List InitSymLeaf) (symBs : List InitSymBLeaf) : Prop where
  shrArgs_perm : shrArgs.Perm
    ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap InitSymBLeaf.shrArgs)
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
    (m.τ.hasBorrows = Bool.true ∧ m.τ.flatMut = Bool.true ∧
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
  symBs_nodup : (symBs.map InitSymBLeaf.σ).Nodup
  symBs_ext_nodup : ((symBs.filter InitSymBLeaf.isOwned).map InitSymBLeaf.σ_ext).Nodup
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
    (valAllSymBs (v_param.expandShrLoans As)).Perm (symBs.map InitSymBLeaf.σ)
  projBorrows_len : ∀ r, ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length =
    (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedParamMutSlotsAt r τ v_llbc).length

private theorem projOutput_shr_mem_exit {Ω : State} {τ : Ty} {v_param : Val}
    {A_out : RegionVar → List Val × List AbsProj}
    (hp : ProjOutput Ω τ v_param A_out) :
    ∀ ℓ, v_param.containsBorrowShrRes ℓ = Bool.true →
      ∃ r w, w ∈ (A_out r).1 ∧ w.containsLoanShr ℓ = Bool.true := by
  induction hp with
  | symbolic _ _ | «mut» _ _ _ | symProj _ _ _ _ _ =>
    intro ℓ hc; simp [Val.containsBorrowShrRes] at hc
  | pair _ _ _ ih₀ ih₁ =>
    intro ℓ hc; simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
    rcases hc with h0 | h1
    · obtain ⟨r, w, hw, hwc⟩ := ih₀ ℓ h0; exact ⟨r, w, List.mem_append_left _ hw, hwc⟩
    · obtain ⟨r, w, hw, hwc⟩ := ih₁ ℓ h1; exact ⟨r, w, List.mem_append_right _ hw, hwc⟩
  | @shared ρ τ₀ σ _ _ _ _ _ _ =>
    intro ℓ hc; simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc; subst hc
    exact ⟨ρ, .loanShr ℓ (Val.mkSym σ τ₀), by simp, by
      cases τ₀.hasBorrows <;> simp [Val.mkSym, Val.containsLoanShr]⟩
  | @sharedUnfold ρ _ _ v_in _ _ _ _ _ _ _ =>
    intro ℓ hc; simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc; subst hc
    exact ⟨ρ, .loanShr ℓ v_in, by simp, by simp [Val.containsLoanShr]⟩

private theorem initParamBundleNested_of_base {Ω_o : State} {τ : Ty} {A_ext : RegionVar → List Val × List AbsProj}
    {v_param : Val} {A_out : RegionVar → List Val × List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {shrs : List InitShrLeaf}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hp : ProjOutput Ω_o τ v_param A_out)
    (hb : InitParamBundle τ A_ext v_param A_out v_llbc hv shrArgs muts shrs syms symBs)
    (hnn : τ.hasNestedMut = Bool.false) :
    InitParamBundleNested τ A_ext (fun _ => []) v_param A_out (fun _ => []) v_llbc hv shrArgs
      muts shrs syms symBs where
  shrArgs_perm := hb.shrArgs_perm
  shr_match := hb.shr_match
  sym_ty := hb.sym_ty
  symB_sub_syms := hb.symB_sub_syms
  mut_nested_props := fun m hm => .inl (hb.mut_noBor m hm)
  mut_out := hb.mut_out
  mut_ext := hb.mut_ext
  mut_llbc := hb.mut_llbc
  out_mem := hb.out_mem
  ext_mem := hb.ext_mem
  out_projs_eq := hb.out_projs_eq
  ext_projs_eq := hb.ext_projs_eq
  pipe_ext_eq := fun _ => by
    symm; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro m hm hc; have := hb.mut_noBor m hm
    simp only [isNestedMutSlot, this, Bool.false_and] at hc
    exact Bool.noConfusion hc
  pipe_out_eq := fun _ => by
    symm; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro m hm hc; have := hb.mut_noBor m hm
    simp only [isNestedMutSlot, this, Bool.false_and] at hc
    exact Bool.noConfusion hc
  val_syms := hb.val_syms
  sym_occurs := hb.sym_occurs
  muts_out_nodup := hb.muts_out_nodup
  shrs_out_nodup := hb.shrs_out_nodup
  shrs_ext_nodup := hb.shrs_ext_nodup
  muts_ext_nodup := hb.muts_ext_nodup
  out_mut_shr_disj := hb.out_mut_shr_disj
  ext_mut_shr_disj := hb.ext_mut_shr_disj
  syms_nodup := hb.syms_nodup
  symBs_nodup := hb.symBs_nodup
  symBs_ext_nodup := hb.symBs_ext_nodup
  shr_mem := fun ℓ hc => by
    obtain ⟨r, w, hw, hwc⟩ := projOutput_shr_mem_exit hp ℓ hc
    rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
    · have hfl : e.v_in.containsLoanShr ℓ = Bool.false := by
        have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1]; cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoanShr]
        · exact hm.2.2.2.2.valProps.1 ℓ
      simp only [Val.containsLoanShr, hfl, Bool.or_false, beq_iff_eq] at hwc
      exact ⟨e, he, hwc.symm⟩
    · simp [Val.containsLoanShr] at hwc
  bind_syms := hb.bind_syms
  valAllSymBs_perm := hb.valAllSymBs_perm
  projBorrows_len := fun r => by
    rw [llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false (r := r) (v := v_llbc) hnn,
      List.append_nil]
    exact hb.projBorrows_len r

private theorem InitParamBundleNested.of_pair {Ω_o : State} {τ₀ τ₁ : Ty}
    {A₀_e A₁_e : RegionVar → List Val × List AbsProj} {P₀_e P₁_e : RegionVar → List AbsProj}
    {v₀ v₁ : Val} {A₀_o A₁_o : RegionVar → List Val × List AbsProj} {P₀_o P₁_o : RegionVar → List AbsProj}
    {v_llbc₀ v_llbc₁ : LLBC.Val} {hv₀ hv₁ : DataVal}
    {shrArgs₀ shrArgs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List InitMutLeaf} {sh₀ sh₁ : List InitShrLeaf}
    {sy₀ sy₁ : List InitSymLeaf} {sb₀ sb₁ : List InitSymBLeaf}
    (_ho₀ : ProjOutputNested Ω_o τ₀ v₀ A₀_o P₀_o) (_ho₁ : ProjOutputNested Ω_o τ₁ v₁ A₁_o P₁_o)
    (hdisj_e_loan : DisjAbsNestedLoan A₀_e P₀_e A₁_e P₁_e)
    (hdisj_e_sym : DisjAbsNestedSym A₀_e P₀_e A₁_e P₁_e)
    (hdisj_o : DisjProjOutputNested v₀ A₀_o P₀_o v₁ A₁_o P₁_o)
    (hb₀ : InitParamBundleNested τ₀ A₀_e P₀_e v₀ A₀_o P₀_o v_llbc₀ hv₀ shrArgs₀ m₀ sh₀ sy₀ sb₀)
    (hb₁ : InitParamBundleNested τ₁ A₁_e P₁_e v₁ A₁_o P₁_o v_llbc₁ hv₁ shrArgs₁ m₁ sh₁ sy₁ sb₁) :
    InitParamBundleNested (.pair τ₀ τ₁)
      (fun ρ => ((A₀_e ρ).1 ++ (A₁_e ρ).1, (A₀_e ρ).2 ++ (A₁_e ρ).2))
      (fun ρ => P₀_e ρ ++ P₁_e ρ)
      (.pair v₀ v₁)
      (fun ρ => ((A₀_o ρ).1 ++ (A₁_o ρ).1, (A₀_o ρ).2 ++ (A₁_o ρ).2))
      (fun ρ => P₀_o ρ ++ P₁_o ρ)
      (.pair v_llbc₀ v_llbc₁) (.pair hv₀ hv₁) (shrArgs₀ ++ shrArgs₁)
      (m₀ ++ m₁) (sh₀ ++ sh₁) (sy₀ ++ sy₁) (sb₀ ++ sb₁) := by
  have hm₀_out : ∀ m ∈ m₀, AbsMap.containsLoan A₀_o m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb₀.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have hm₁_out : ∀ m ∈ m₁, AbsMap.containsLoan A₁_o m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb₁.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have hm₀_ext : ∀ m ∈ m₀, AbsMap.containsLoan A₀_e m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ),
      (hb₀.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hm₁_ext : ∀ m ∈ m₁, AbsMap.containsLoan A₁_e m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ),
      (hb₁.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he₀_out : ∀ e ∈ sh₀, AbsMap.containsLoan A₀_o e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in, (hb₀.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have he₁_out : ∀ e ∈ sh₁, AbsMap.containsLoan A₁_o e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in, (hb₁.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have he₀_ext : ∀ e ∈ sh₀, AbsMap.containsLoan A₀_e e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ, (hb₀.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have he₁_ext : ∀ e ∈ sh₁, AbsMap.containsLoan A₁_e e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ, (hb₁.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have hdisj_o_loan : ∀ ℓ, (AbsMap.containsLoan A₀_o ℓ ∨ PipeProjMap.containsLoan P₀_o ℓ ∨ v₀.containsLoan ℓ = Bool.true) →
      ¬ (AbsMap.containsLoan A₁_o ℓ ∨ PipeProjMap.containsLoan P₁_o ℓ ∨ v₁.containsLoan ℓ = Bool.true) := fun ℓ hc0 hc1 => by
    have h0 : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀_o ℓ ∨ PipeProjMap.containsLoan P₀_o ℓ := by
      rcases hc0 with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl h
    have hd := hdisj_o.2 ℓ h0
    rcases hc1 with h | h | h
    · exact hd.2.1 h
    · exact hd.2.2 h
    · exact absurd h (by simp [hd.1])
  have hsy₀_occ : ∀ s ∈ sy₀, v₀.containsSym s.σ = Bool.true ∨ AbsMap.containsSym A₀_o s.σ ∨ PipeProjMap.containsSym P₀_o s.σ :=
    fun s hs => (hb₀.sym_occurs s hs).imp id Or.inl
  have hsy₁_occ : ∀ s ∈ sy₁, v₁.containsSym s.σ = Bool.true ∨ AbsMap.containsSym A₁_o s.σ ∨ PipeProjMap.containsSym P₁_o s.σ :=
    fun s hs => (hb₁.sym_occurs s hs).imp id Or.inl
  have hsy_disj : ∀ s₀ ∈ sy₀, ∀ s₁ ∈ sy₁, s₀.σ ≠ s₁.σ := fun s₀ hs0 s₁ hs1 heq => by
    have hd := hdisj_o.1 s₀.σ
    rcases hsy₀_occ s₀ hs0 with hv0 | ha0
    · have hc1 := hd (.inl hv0)
      rcases hsy₁_occ s₁ hs1 with hv1 | ha1 | hp1
      · exact absurd (heq ▸ hv1) (by simp [hc1.1])
      · exact hc1.2.1 (heq ▸ ha1)
      · exact hc1.2.2 (heq ▸ hp1)
    · have h0 : AbsMap.containsSym A₀_o s₀.σ ∨ PipeProjMap.containsSym P₀_o s₀.σ := ha0
      have hc1 := hd (.inr h0)
      rcases hsy₁_occ s₁ hs1 with hv1 | ha1 | hp1
      · exact absurd (heq ▸ hv1) (by simp [hc1.1])
      · exact hc1.2.1 (heq ▸ ha1)
      · exact hc1.2.2 (heq ▸ hp1)
  have hsb_disj : ∀ b₀ ∈ sb₀, ∀ b₁ ∈ sb₁, b₀.σ ≠ b₁.σ := fun b0 hb0 b1 hb1 heq => by
    obtain ⟨s₀, hs0, heq0⟩ := List.mem_map.mp (hb₀.symB_sub_syms b0 hb0)
    obtain ⟨s₁, hs1, heq1⟩ := List.mem_map.mp (hb₁.symB_sub_syms b1 hb1)
    injection heq0 with h0 _; injection heq1 with h1 _
    exact hsy_disj s₀ hs0 s₁ hs1 (h0.trans (heq.trans h1.symm))
  refine
    { shrArgs_perm := by
        rw [List.map_append, List.flatMap_append]
        have hp := hb₀.shrArgs_perm.append hb₁.shrArgs_perm
        have hmid :
            (((sh₀.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ sb₀.flatMap InitSymBLeaf.shrArgs) ++
             ((sh₁.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ sb₁.flatMap InitSymBLeaf.shrArgs)).Perm
            ((sh₀.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
             (sh₁.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
             (sb₀.flatMap InitSymBLeaf.shrArgs ++ sb₁.flatMap InitSymBLeaf.shrArgs)) := by
          simp only [List.append_assoc]
          refine List.Perm.append_left _ ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
        exact hp.trans hmid
      shr_match := fun e he => by
        rcases List.mem_append.mp he with h0 | h1
        · have hm := hb₀.shr_match e h0
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          · obtain ⟨h1, h2, h3, h4, hs_m, hrest⟩ := hm
            refine ⟨h1, h2, h3, h4, by rw [List.map_append]; exact List.mem_append_left _ hs_m, ?_⟩
            cases hbor : e.τ.hasBorrows
            · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hrest ⊢; exact hrest
            · simp only [hbor, ↓reduceIte] at hrest ⊢
              obtain ⟨hsym, hnt, b, hb_m, hb_rest⟩ := hrest
              exact ⟨hsym, hnt, b, List.mem_append_left _ hb_m, hb_rest⟩
          · obtain ⟨h1, h2, h3, h4, huv⟩ := hm
            refine ⟨h1, h2, h3, h4, UnfoldedValMatch.mono ?_ ?_ huv⟩
            · intro x hx; exact List.mem_append_left _ hx
            · intro x hx; rw [List.map_append]; exact List.mem_append_left _ hx
        · have hm := hb₁.shr_match e h1
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          · obtain ⟨h1, h2, h3, h4, hs_m, hrest⟩ := hm
            refine ⟨h1, h2, h3, h4, by rw [List.map_append]; exact List.mem_append_right _ hs_m, ?_⟩
            cases hbor : e.τ.hasBorrows
            · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hrest ⊢; exact hrest
            · simp only [hbor, ↓reduceIte] at hrest ⊢
              obtain ⟨hsym, hnt, b, hb_m, hb_rest⟩ := hrest
              exact ⟨hsym, hnt, b, List.mem_append_right _ hb_m, hb_rest⟩
          · obtain ⟨h1, h2, h3, h4, huv⟩ := hm
            refine ⟨h1, h2, h3, h4, UnfoldedValMatch.mono ?_ ?_ huv⟩
            · intro x hx; exact List.mem_append_right _ hx
            · intro x hx; rw [List.map_append]; exact List.mem_append_right _ hx
      sym_ty := fun s hs => (List.mem_append.mp hs).elim (hb₀.sym_ty s) (hb₁.sym_ty s)
      symB_sub_syms := fun b hb => by
        rw [List.map_append]
        exact (List.mem_append.mp hb).elim
          (fun h => List.mem_append_left _ (hb₀.symB_sub_syms b h))
          (fun h => List.mem_append_right _ (hb₁.symB_sub_syms b h))
      mut_nested_props := fun m hm =>
        (List.mem_append.mp hm).elim (hb₀.mut_nested_props m) (hb₁.mut_nested_props m)
      mut_out := fun r => by
        simp only [List.flatMap_append, hb₀.mut_out r, hb₁.mut_out r, List.filter_append, List.map_append]
      mut_ext := fun r => by
        simp only [List.flatMap_append, hb₀.mut_ext r, hb₁.mut_ext r, List.filter_append, List.map_append]
      mut_llbc := fun r => by
        simp only [llbcLoansAt, hb₀.mut_llbc r, hb₁.mut_llbc r, List.filter_append, List.map_append]
      out_mem := fun r w => by
        simp only [List.mem_append, hb₀.out_mem r w, hb₁.out_mem r w]
        constructor
        · rintro ((⟨e, he, h⟩ | ⟨m, hm, h⟩) | (⟨e, he, h⟩ | ⟨m, hm, h⟩))
          · exact .inl ⟨e, .inl he, h⟩
          · exact .inr ⟨m, .inl hm, h⟩
          · exact .inl ⟨e, .inr he, h⟩
          · exact .inr ⟨m, .inr hm, h⟩
        · rintro (⟨e, he | he, h⟩ | ⟨m, hm | hm, h⟩)
          · exact .inl (.inl ⟨e, he, h⟩)
          · exact .inr (.inl ⟨e, he, h⟩)
          · exact .inl (.inr ⟨m, hm, h⟩)
          · exact .inr (.inr ⟨m, hm, h⟩)
      ext_mem := fun r w => by
        simp only [List.mem_append, hb₀.ext_mem r w, hb₁.ext_mem r w]
        constructor
        · rintro ((⟨e, he, h⟩ | ⟨m, hm, h⟩) | (⟨e, he, h⟩ | ⟨m, hm, h⟩))
          · exact .inl ⟨e, .inl he, h⟩
          · exact .inr ⟨m, .inl hm, h⟩
          · exact .inl ⟨e, .inr he, h⟩
          · exact .inr ⟨m, .inr hm, h⟩
        · rintro (⟨e, he | he, h⟩ | ⟨m, hm | hm, h⟩)
          · exact .inl (.inl ⟨e, he, h⟩)
          · exact .inr (.inl ⟨e, he, h⟩)
          · exact .inl (.inr ⟨m, hm, h⟩)
          · exact .inr (.inr ⟨m, hm, h⟩)
      out_projs_eq := fun r => by simp [hb₀.out_projs_eq r, hb₁.out_projs_eq r, List.filter_append]
      ext_projs_eq := fun r => by simp [hb₀.ext_projs_eq r, hb₁.ext_projs_eq r, List.filter_append]
      pipe_ext_eq := fun r => by simp [hb₀.pipe_ext_eq r, hb₁.pipe_ext_eq r, List.filter_append]
      pipe_out_eq := fun r => by simp [hb₀.pipe_out_eq r, hb₁.pipe_out_eq r, List.filter_append]
      val_syms := fun σ τ' h => by
        simp only [valAllSymTys, List.mem_append] at h
        rcases h with h0 | h1
        · obtain ⟨s, hs, eqs⟩ := hb₀.val_syms σ τ' h0; exact ⟨s, List.mem_append_left _ hs, eqs⟩
        · obtain ⟨s, hs, eqs⟩ := hb₁.val_syms σ τ' h1; exact ⟨s, List.mem_append_right _ hs, eqs⟩
      sym_occurs := fun s hs => by
        rcases List.mem_append.mp hs with h0 | h1
        · exact (hb₀.sym_occurs s h0).imp (fun hv => by simp [Val.containsSym, hv])
            fun ⟨ρ, h⟩ => ⟨ρ, h.elim (fun h' => .inl ⟨h'.choose, List.mem_append_left _ h'.choose_spec.1, h'.choose_spec.2⟩)
              (fun h' => .inr ⟨h'.choose, List.mem_append_left _ h'.choose_spec.1, h'.choose_spec.2⟩)⟩
        · exact (hb₁.sym_occurs s h1).imp (fun hv => by simp [Val.containsSym, hv])
            fun ⟨ρ, h⟩ => ⟨ρ, h.elim (fun h' => .inl ⟨h'.choose, List.mem_append_right _ h'.choose_spec.1, h'.choose_spec.2⟩)
              (fun h' => .inr ⟨h'.choose, List.mem_append_right _ h'.choose_spec.1, h'.choose_spec.2⟩)⟩
      muts_out_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.muts_out_nodup, hb₁.muts_out_nodup, fun ℓ h0 _ h1 heq => ?_⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h0; obtain ⟨m', hm', heq'⟩ := List.mem_map.mp h1
        exact hdisj_o_loan _ (.inl (hm₀_out m hm)) (.inl (heq ▸ heq' ▸ hm₁_out m' hm'))
      shrs_out_nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.shrs_out_nodup, hb₁.shrs_out_nodup, fun ℓ h0 _ h1 heq => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h0; obtain ⟨e', he', heq'⟩ := List.mem_map.mp h1
        exact hdisj_o_loan _ (.inl (he₀_out e he)) (.inl (heq ▸ heq' ▸ he₁_out e' he'))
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
        · exact hdisj_o_loan _ (.inl (hm₀_out m hm0)) (.inl (heq ▸ he₁_out e he1))
        · exact hdisj_o_loan _ (.inl (he₀_out e he0)) (.inl (heq ▸ hm₁_out m hm1))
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
        have hc0 : AbsMap.containsSym A₀_e b0.σ_ext :=
          ⟨r0, .inr ⟨.projBorrows b0.σ_ext b0.τ [r0],
            by rw [hb₀.ext_projs_eq r0]; exact List.mem_map.mpr ⟨b0, List.mem_filter.mpr ⟨hb0', by simp [hown0, hcr0]⟩, rfl⟩,
            by simp [AbsProj.containsSym]⟩⟩
        have hc1 : AbsMap.containsSym A₁_e b0.σ_ext :=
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
          llbcMutProjSlotsAt, llbcNestedParamMutSlotsAt]
        omega }

private theorem InitParamBundleNested.of_refMutNested {Ω_e : State} {ρ' : RegionVar} {τ_in : Ty} {ℓ_out : Loan} {σ : SymId}
    {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hext : InitExternNested Ω_e (.refMut ρ' τ_in) A_ext P_ext)
    (hbor : τ_in.hasBorrows = Bool.true) (hflat : τ_in.flatMut = Bool.true)
    (hnoSelf : τ_in.containsRegion ρ' = Bool.false) (hnoRefInRef : τ_in.noRefInRef = Bool.true)
    (hnsum : (Ty.refMut ρ' τ_in).noNestedMutInSum = Bool.true)
    (htm : TyMatchesLLBC (.refMut ρ' τ_in) v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeavesNested (.refMut ρ' τ_in) v_llbc hv)) :
    ∃ (ℓ_ext : Loan) (σ_ext : SymId) (ℓ_pl : LLBC.Loan) (v_in_llbc : LLBC.Val)
      (hsym_own : SymTyMatchesOwn τ_in v_in_llbc hv)
      (hsm_in : ShrTokMatch shrArgs (llbcShrLeaves τ_in v_in_llbc hv)),
      let shrOrig := shrArgs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
      let b : InitSymBLeaf :=
        ⟨σ, σ_ext, τ_in, hv, .owned v_in_llbc shrOrig, shrArgs, true, hnoRefInRef, hflat, hbor,
          ⟨hsym_own, hsm_in.to_symShrTokMatch hflat, hsm_in, rfl, rfl⟩⟩
      let m : InitMutLeaf := ⟨ρ', ℓ_out, ℓ_ext, ℓ_pl, τ_in⟩
      v_llbc = .borrowMut ℓ_pl v_in_llbc ∧
      (∀ ρ_x, A_ext ρ_x = (if ρ_x == ρ' then [.borrowMut ℓ_ext (.ignored τ_in)] else [],
                           if τ_in.containsRegion ρ_x then [.projBorrows σ_ext τ_in [ρ_x]] else [])) ∧
      (∀ ρ_x, P_ext ρ_x = if τ_in.containsRegion ρ_x then [.pendingProjLoans ℓ_ext τ_in [ρ_x]] else []) ∧
      InitParamBundleNested (.refMut ρ' τ_in) A_ext P_ext (.borrowMut ℓ_out (.symB σ τ_in))
        (fun ρ => (if ρ == ρ' then [.loanMut ℓ_out τ_in] else [],
                   if τ_in.containsRegion ρ then [.projLoans σ τ_in [ρ]] else []))
        (fun ρ => if τ_in.containsRegion ρ then [.pendingProjBorrows ℓ_out τ_in [ρ]] else [])
        (.borrowMut ℓ_pl v_in_llbc) hv shrArgs [m] [] [⟨σ, τ_in, hv⟩] [b] := by
  cases hext with
  | base he =>
    have hc : (Ty.refMut ρ' τ_in).hasNestedMut = Bool.false :=
      initExtern_hasNestedMut_false he hnsum
    simp [Ty.hasNestedMut, hbor, hflat] at hc
  | @refMutNested _ _ ℓ_ext σ_ext _ _ _ _ _ _ =>
    cases htm with
    | plain hnb _ => simp [Ty.hasBorrows] at hnb
    | «mut» hnb _ => rw [hnb] at hbor; cases hbor
    | @mutProj _ _ ℓ_pl v_in _ _ _ hsym_own =>
      simp only [llbcShrLeavesNested, hbor, Bool.true_and, hflat, ↓reduceIte] at hsm
      refine ⟨ℓ_ext, σ_ext, ℓ_pl, v_in, hsym_own, hsm, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
      exact
        {
          shrArgs_perm := by simp
          shr_match := by nofun
          sym_ty := fun s hs => by
            simp only [List.mem_singleton] at hs; subst hs; exact hsym_own.valHasType
          symB_sub_syms := fun b hb => by
            simp only [List.mem_singleton] at hb; subst hb; simp
          mut_nested_props := fun m hm => by
            simp only [List.mem_singleton] at hm; subst hm
            exact .inr ⟨hbor, hflat, hnoRefInRef, hnoSelf⟩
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
            cases hcr : τ_in.containsRegion r <;>
              simp [isNestedMutSlot, hbor, Ty.flatMut_imp_nestedMutShapeOk hflat, hcr]
          pipe_out_eq := fun r => by
            cases hcr : τ_in.containsRegion r <;>
              simp [isNestedMutSlot, hbor, Ty.flatMut_imp_nestedMutShapeOk hflat, hcr]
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
            · simp only [List.mem_singleton] at hs; subst hs
              simp [bindValSymsData, DataEnv.lookup?_set]
            · have hne : y ≠ .sym σ := hy _ (.head _)
              simp [bindValSymsData, DataEnv.lookup?_set, hne]
          valAllSymBs_perm := fun _ _ => by simp [valAllSymBs]
          projBorrows_len := fun r => by
            dsimp only [llbcMutProjSlotsAt, llbcNestedParamMutSlotsAt]
            by_cases hcr : τ_in.containsRegion r = Bool.true
            · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by
                subst h; rw [hnoSelf] at hcr; cases hcr
              simp only [hcr, ↓reduceIte, List.filterMap_cons, AbsProj.projBorrowsSlotData?,
                List.filterMap_nil, hne, hbor, hflat, Bool.and_self, List.nil_append]
              cases giveBackDataTy? [r] τ_in <;> simp
            · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
              simp [hcf, hbor, hflat] }

private theorem llbcShrLeaves_containsRegion_exit {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} :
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

private theorem shrTokAt_eq_nil_of_containsRegion_false_exit {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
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
      llbcShrLeaves_containsRegion_exit
    clear heq h1 hx
    suffices hgen : ∀ (n : Nat) (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
        (leaves : List (RegionVar × LLBC.Loan × Ty × DataVal)),
        xs.length ≤ n →
        ShrTokMatch xs leaves →
        (∀ l ∈ leaves, τ.containsRegion l.1 = Bool.true ∧
          (∀ r', l.2.2.1.containsRegion r' = Bool.true → τ.containsRegion r' = Bool.true)) →
        ∀ y ∈ xs, τ.containsRegion y.1 = Bool.true from
      hgen shrArgs.length shrArgs (llbcShrLeaves τ v_llbc hv) (Nat.le_refl _) hsm hys
    intro n
    refine Nat.strongRecOn n (fun n ih_n => ?_)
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
              have hmem : y ∈ xs_sub ∨ y ∈ xs_after := by
                rw [← List.mem_append, happ.1]; exact hy'
              rcases hmem with hy_sub | hy_after
              · have hsub_hys : ∀ l' ∈ llbcShrLeaves τ' u_pl hv',
                    τ.containsRegion l'.1 = Bool.true ∧
                    (∀ r', l'.2.2.1.containsRegion r' = Bool.true → τ.containsRegion r' = Bool.true) := by
                  intro l' hl'
                  have hsub' := llbcShrLeaves_containsRegion_exit l' hl'
                  have hpar := (hys _ (.head _)).2
                  exact ⟨hpar _ hsub'.1, fun r' hr' => hpar _ (hsub'.2 r' hr')⟩
                have hlt : xs_sub.length < n := by
                  have hle : xs_sub.length ≤ rest.length := by rw [← happ.1]; simp
                  simp at hlen; omega
                exact ih_n xs_sub.length hlt xs_sub (llbcShrLeaves τ' u_pl hv') (Nat.le_refl _)
                  htail.1 hsub_hys y hy_sub
              · exact ih_n xs_after.length (by simp at hlen; have := happ.2; omega)
                  xs_after leaves' (Nat.le_refl _) htail.2 htl y hy_after
  rw [← h1, hall x hx] at hcf; cases hcf

private theorem initExtern_eq_nil_of_hasBorrows_false {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj},
      InitExtern Ω τ A → τ.hasBorrows = Bool.false → ∀ r, A r = ([], [])
  | _, _, .symbolic _, _, _ => rfl
  | _, _, .pair h₀ h₁ _ _, hnb, r => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [initExtern_eq_nil_of_hasBorrows_false h₀ hnb.1 r,
          initExtern_eq_nil_of_hasBorrows_false h₁ hnb.2 r]
  | _, _, .shared _ _, hnb, _ => by simp [Ty.hasBorrows] at hnb
  | _, _, .sharedOpaque _ _ _ _ _, hnb, _ => by simp [Ty.hasBorrows] at hnb
  | _, _, .sharedUnfold _ _ _ _ _, hnb, _ => by simp [Ty.hasBorrows] at hnb
  | _, _, .mut _ _, hnb, _ => by simp [Ty.hasBorrows] at hnb
  | _, _, .symProj hbor _ _ _ _, hnb, _ => by rw [hbor] at hnb; cases hnb

private theorem initExternNested_eq_nil_of_hasBorrows_false {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternNested Ω τ A P → τ.hasBorrows = Bool.false →
        (∀ r, A r = ([], [])) ∧ (∀ r, P r = [])
  | _, _, _, .base h, hnb => ⟨initExtern_eq_nil_of_hasBorrows_false h hnb, fun _ => rfl⟩
  | _, _, _, .pair h₀ h₁ _ _, hnb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    have r₀ := initExternNested_eq_nil_of_hasBorrows_false h₀ hnb.1
    have r₁ := initExternNested_eq_nil_of_hasBorrows_false h₁ hnb.2
    exact ⟨fun r => by simp [r₀.1 r, r₁.1 r], fun r => by simp [r₀.2 r, r₁.2 r]⟩
  | _, _, _, .refMutNested _ _ _ _ _ _, hnb => by simp [Ty.hasBorrows] at hnb

private theorem initExtern_split_pair {Ω : State} {τ₀ τ₁ : Ty}
    {A : RegionVar → List Val × List AbsProj} (he : InitExtern Ω (.pair τ₀ τ₁) A) :
    ∃ A₀ A₁, InitExtern Ω τ₀ A₀ ∧ InitExtern Ω τ₁ A₁ ∧
      DisjAbsLoan A₀ A₁ ∧ DisjAbsSym A₀ A₁ ∧
      (∀ r, A r = ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2)) := by
  cases he with
  | symbolic hnb =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    refine ⟨fun _ => ([], []), fun _ => ([], []), .symbolic hnb.1, .symbolic hnb.2,
      fun _ h => ?_, fun _ h => ?_, fun _ => rfl⟩
    · obtain ⟨ρ, h'⟩ := h; simp at h'
    · obtain ⟨ρ, h'⟩ := h; simp at h'
  | pair h₀ h₁ hdl hds => exact ⟨_, _, h₀, h₁, hdl, hds, fun _ => rfl⟩
  | symProj _ _ _ hhead _ => simp [Ty.isSymProjHead] at hhead

private theorem exists_of_projOutputNested_pair_combine {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {Ω_o : State} {τ₀ τ₁ : Ty}
    {A₀_e A₁_e A₀_o A₁_o : RegionVar → List Val × List AbsProj}
    {P₀_e P₁_e P₀_o P₁_o : RegionVar → List AbsProj}
    {v₀ v₁ : Val} {v₀_l v₁_l : LLBC.Val} {hv₀ hv₁ : DataVal}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List InitMutLeaf} {sh₀ sh₁ : List InitShrLeaf}
    {sy₀ sy₁ : List InitSymLeaf} {sb₀ sb₁ : List InitSymBLeaf}
    (ho₀ : ProjOutputNested Ω_o τ₀ v₀ A₀_o P₀_o)
    (ho₁ : ProjOutputNested Ω_o τ₁ v₁ A₁_o P₁_o)
    (hdisj_e_l : DisjAbsNestedLoan A₀_e P₀_e A₁_e P₁_e)
    (hdisj_e_s : DisjAbsNestedSym A₀_e P₀_e A₁_e P₁_e)
    (hdisj_o : DisjProjOutputNested v₀ A₀_o P₀_o v₁ A₁_o P₁_o)
    (hb₀ : InitParamBundleNested τ₀ A₀_e P₀_e v₀ A₀_o P₀_o v₀_l hv₀ xs₀ m₀ sh₀ sy₀ sb₀)
    (hb₁ : InitParamBundleNested τ₁ A₁_e P₁_e v₁ A₁_o P₁_o v₁_l hv₁ xs₁ m₁ sh₁ sy₁ sb₁)
    (hpm₀ : ∀ r (S_sym' : SymCtx), (∀ b ∈ sb₀, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      (llbcMutProjSlotsAt r τ₀ v₀_l = [] ∨ llbcNestedParamMutSlotsAt r τ₀ v₀_l = []) →
      ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcNestedParamMutSlotsAt r τ₀ v₀_l).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A₀_e r).2 hvs ⊢
          concreteProjMut γt r (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcNestedParamMutSlotsAt r τ₀ v₀_l) hvs)
    (hpm₁ : ∀ r (S_sym' : SymCtx), (∀ b ∈ sb₁, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      (llbcMutProjSlotsAt r τ₁ v₁_l = [] ∨ llbcNestedParamMutSlotsAt r τ₁ v₁_l = []) →
      ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ₁ v₁_l ++ llbcNestedParamMutSlotsAt r τ₁ v₁_l).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A₁_e r).2 hvs ⊢
          concreteProjMut γt r (llbcMutProjSlotsAt r τ₁ v₁_l ++ llbcNestedParamMutSlotsAt r τ₁ v₁_l) hvs)
    (hps₀ : ∀ r (S_sym' : SymCtx), (∀ b ∈ sb₀, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A₀_e r).2 ⊢
        rawShrTokBag γt (shrTokAt r (sb₀.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r (adtShrSlotsAt r τ₀ v₀_l ++ llbcNestedAdtShrSlotsAt r τ₀ v₀_l))
    (hps₁ : ∀ r (S_sym' : SymCtx), (∀ b ∈ sb₁, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A₁_e r).2 ⊢
        rawShrTokBag γt (shrTokAt r (sb₁.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r (adtShrSlotsAt r τ₁ v₁_l ++ llbcNestedAdtShrSlotsAt r τ₁ v₁_l))
    (halloc₀ : ∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
      (∀ m ∈ m₀, L m.ℓ_out = m.ℓ_pl) →
      (∀ e ∈ sh₀, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
      (∀ s ∈ sy₀, ρ.lookup? (.sym s.σ) = some s.hv) →
      (∀ b ∈ sb₀, S_sym' b.σ = some b.real) →
      rawShrTokBag (GF := GF) γt (xs₀.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        OwnValLoanFrac γt L S ρ (shrParamFracFold sh₀) FracMap.empty v₀ v₀_l hv₀ S_sym' ∗
        ([∗list] e ∈ sh₀, optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
        symRawShrBagOf γt S_sym' (valAllSymBs v₀))
    (halloc₁ : ∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
      (∀ m ∈ m₁, L m.ℓ_out = m.ℓ_pl) →
      (∀ e ∈ sh₁, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
      (∀ s ∈ sy₁, ρ.lookup? (.sym s.σ) = some s.hv) →
      (∀ b ∈ sb₁, S_sym' b.σ = some b.real) →
      rawShrTokBag (GF := GF) γt (xs₁.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        OwnValLoanFrac γt L S ρ (shrParamFracFold sh₁) FracMap.empty v₁ v₁_l hv₁ S_sym' ∗
        ([∗list] e ∈ sh₁, optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
        symRawShrBagOf γt S_sym' (valAllSymBs v₁)) :
    ∃ (muts : List InitMutLeaf) (shrs : List InitShrLeaf)
      (syms : List InitSymLeaf) (symBs : List InitSymBLeaf),
      InitParamBundleNested (.pair τ₀ τ₁)
        (fun ρ => ((A₀_e ρ).1 ++ (A₁_e ρ).1, (A₀_e ρ).2 ++ (A₁_e ρ).2))
        (fun ρ => P₀_e ρ ++ P₁_e ρ)
        (.pair v₀ v₁)
        (fun ρ => ((A₀_o ρ).1 ++ (A₁_o ρ).1, (A₀_o ρ).2 ++ (A₁_o ρ).2))
        (fun ρ => P₀_o ρ ++ P₁_o ρ)
        (.pair v₀_l v₁_l) (.pair hv₀ hv₁) (xs₀ ++ xs₁) muts shrs syms symBs ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        (llbcMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l) = [] ∨
         llbcNestedParamMutSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l) = []) →
        ∀ hvs, hvs.length =
            (llbcMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l) ++
             llbcNestedParamMutSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l)).length →
          absProjMutOutputs (GF := GF) γt S_sym' ((A₀_e r).2 ++ (A₁_e r).2) hvs ⊢
            concreteProjMut γt r
              (llbcMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l) ++
               llbcNestedParamMutSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l)) hvs) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        absProjShrOutputs (GF := GF) γt S_sym' ((A₀_e r).2 ++ (A₁_e r).2) ⊢
          rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
            concreteProjShr γt r
              (adtShrSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l) ++
               llbcNestedAdtShrSlotsAt r (.pair τ₀ τ₁) (.pair v₀_l v₁_l))) ∧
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
    InitParamBundleNested.of_pair ho₀ ho₁ hdisj_e_l hdisj_e_s hdisj_o hb₀ hb₁,
    fun r S_sym' hSb hdual hvs hlen => ?_,
    fun r S_sym' hSb => ?_,
    fun L S S_sym' ρ hL hLS hρ hSb => ?_⟩
  · rcases hdual with hmut_nil | hnest_nil
    · dsimp only [llbcMutProjSlotsAt, llbcNestedParamMutSlotsAt] at hmut_nil hlen ⊢
      obtain ⟨hm0, hm1⟩ := List.append_eq_nil_iff.mp hmut_nil
      have hlen0 := hb₀.projBorrows_len r
      have hlen1 := hb₁.projBorrows_len r
      rw [hm0, List.nil_append] at hlen0
      rw [hm1, List.nil_append] at hlen1
      rw [hm0, hm1, List.nil_append, List.nil_append] at hlen ⊢
      exact absProjMutOutputs_append_ent_concreteProjMut hlen0
        (by simpa [hm0] using hpm₀ r S_sym' (fun b hb ho => hSb b (List.mem_append_left _ hb) ho) (.inl hm0))
        (by simpa [hm1] using hpm₁ r S_sym' (fun b hb ho => hSb b (List.mem_append_right _ hb) ho) (.inl hm1))
        hvs hlen
    · dsimp only [llbcMutProjSlotsAt, llbcNestedParamMutSlotsAt] at hnest_nil hlen ⊢
      obtain ⟨hn0, hn1⟩ := List.append_eq_nil_iff.mp hnest_nil
      have hlen0 := hb₀.projBorrows_len r
      have hlen1 := hb₁.projBorrows_len r
      rw [hn0, List.append_nil] at hlen0
      rw [hn1, List.append_nil] at hlen1
      rw [hn0, hn1, List.append_nil, List.append_nil] at hlen ⊢
      exact absProjMutOutputs_append_ent_concreteProjMut hlen0
        (by simpa [hn0] using hpm₀ r S_sym' (fun b hb ho => hSb b (List.mem_append_left _ hb) ho) (.inr hn0))
        (by simpa [hn1] using hpm₁ r S_sym' (fun b hb ho => hSb b (List.mem_append_right _ hb) ho) (.inr hn1))
        hvs hlen
  · dsimp only [adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
    rw [List.flatMap_append, show shrTokAt r (sb₀.flatMap InitSymBLeaf.shrArgs ++ sb₁.flatMap InitSymBLeaf.shrArgs) =
      shrTokAt r (sb₀.flatMap InitSymBLeaf.shrArgs) ++ shrTokAt r (sb₁.flatMap InitSymBLeaf.shrArgs) from by simp [shrTokAt]]
    iintro H
    icases (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H with ⟨H₀, H₁⟩
    icases (hps₀ r S_sym' fun b hb ho => hSb b (List.mem_append_left _ hb) ho) $$ H₀ with ⟨Hs₀, Hc₀⟩
    icases (hps₁ r S_sym' fun b hb ho => hSb b (List.mem_append_right _ hb) ho) $$ H₁ with ⟨Hs₁, Hc₁⟩
    icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
      (adtShrSlotsAt r τ₀ v₀_l) (llbcNestedAdtShrSlotsAt r τ₀ v₀_l)).mp $$ Hc₀ with ⟨Ha₀, Hn₀⟩
    icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
      (adtShrSlotsAt r τ₁ v₁_l) (llbcNestedAdtShrSlotsAt r τ₁ v₁_l)).mp $$ Hc₁ with ⟨Ha₁, Hn₁⟩
    isplitl [Hs₀ Hs₁]
    · iapply (rawShrTokBag_append _ _).mpr; iframe Hs₀ Hs₁
    · iapply (concreteProjShr_append _ _).mpr
      isplitl [Ha₀ Ha₁]
      · iapply (concreteProjShr_append _ _).mpr; iframe Ha₀ Ha₁
      · iapply (concreteProjShr_append _ _).mpr; iframe Hn₀ Hn₁
  · rw [List.map_append]; iintro Hraw
    icases (rawShrTokBag_append (γt := γt) _ _).mp $$ Hraw with ⟨Hr₀, Hr₁⟩
    icases halloc₀ L S S_sym' ρ (fun m hm => hL m (List.mem_append_left _ hm))
      (fun e he => hLS e (List.mem_append_left _ he))
      (fun s hs => hρ s (List.mem_append_left _ hs))
      (fun b hb => hSb b (List.mem_append_left _ hb)) $$ Hr₀ with ⟨Hv₀, Htok₀, Hsb₀⟩
    icases halloc₁ L S S_sym' ρ (fun m hm => hL m (List.mem_append_right _ hm))
      (fun e he => hLS e (List.mem_append_right _ he))
      (fun s hs => hρ s (List.mem_append_right _ hs))
      (fun b hb => hSb b (List.mem_append_right _ hb)) $$ Hr₁ with ⟨Hv₁, Htok₁, Hsb₁⟩
    isplitl [Hv₀ Hv₁]
    · dsimp only [OwnValLoanFrac]
      iexists v₀_l, v₁_l, hv₀, hv₁, shrParamFracFold sh₀, shrParamFracFold sh₁, FracMap.empty, FracMap.empty
      isplitl []; · ipureintro; exact ⟨rfl, rfl, shrParamFracFold_append sh₀ sh₁, (FracMap.empty_add _).symm⟩
      · iframe Hv₀ Hv₁
    · isplitl [Htok₀ Htok₁]
      · iapply BI.BigSepL.bigSepL_append.mpr; iframe Htok₀ Htok₁
      · dsimp only [valAllSymBs]; iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb₀ Hsb₁

private theorem InitParamBundleNested.exists_of_projOutputNested {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {Ω_e Ω_o : State} {τ : Ty} {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    {v_param : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hext : InitExternNested Ω_e τ A_ext P_ext)
    (hout : ProjOutputNested Ω_o τ v_param A_out P_out)
    (hnsum : τ.noNestedMutInSum = Bool.true)
    (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeavesNested τ v_llbc hv)) :
    ∃ (muts : List InitMutLeaf) (shrs : List InitShrLeaf)
      (syms : List InitSymLeaf) (symBs : List InitSymBLeaf),
      InitParamBundleNested τ A_ext P_ext v_param A_out P_out v_llbc hv shrArgs muts shrs syms symBs ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        (llbcMutProjSlotsAt r τ v_llbc = [] ∨ llbcNestedParamMutSlotsAt r τ v_llbc = []) →
        ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedParamMutSlotsAt r τ v_llbc).length →
          absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
            concreteProjMut γt r (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedParamMutSlotsAt r τ v_llbc) hvs) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
          rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
            concreteProjShr γt r (adtShrSlotsAt r τ v_llbc ++ llbcNestedAdtShrSlotsAt r τ v_llbc)) ∧
      (∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
        (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ shrs, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv) →
        (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        rawShrTokBag (GF := GF) γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
          OwnValLoanFrac γt L S ρ (shrParamFracFold shrs) FracMap.empty v_param v_llbc hv S_sym' ∗
          ([∗list] e ∈ shrs, optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
          symRawShrBagOf γt S_sym' (valAllSymBs v_param)) := by
  suffices hmain : ∀ (n : Nat) {Ω_e Ω_o : State} {τ : Ty} {A_ext : RegionVar → List Val × List AbsProj}
      {P_ext : RegionVar → List AbsProj} {v_param : Val} {A_out : RegionVar → List Val × List AbsProj}
      {P_out : RegionVar → List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal}
      {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)},
      sizeOf τ ≤ n →
      InitExternNested Ω_e τ A_ext P_ext →
      ProjOutputNested Ω_o τ v_param A_out P_out →
      τ.noNestedMutInSum = Bool.true →
      TyMatchesLLBC τ v_llbc hv →
      ShrTokMatch shrArgs (llbcShrLeavesNested τ v_llbc hv) →
      ∃ (muts : List InitMutLeaf) (shrs : List InitShrLeaf)
        (syms : List InitSymLeaf) (symBs : List InitSymBLeaf),
        InitParamBundleNested τ A_ext P_ext v_param A_out P_out v_llbc hv shrArgs muts shrs syms symBs ∧
        (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
          (llbcMutProjSlotsAt r τ v_llbc = [] ∨ llbcNestedParamMutSlotsAt r τ v_llbc = []) →
          ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedParamMutSlotsAt r τ v_llbc).length →
            absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
              concreteProjMut γt r (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedParamMutSlotsAt r τ v_llbc) hvs) ∧
        (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
          absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
            rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
              concreteProjShr γt r (adtShrSlotsAt r τ v_llbc ++ llbcNestedAdtShrSlotsAt r τ v_llbc)) ∧
        (∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
          (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
          (∀ e ∈ shrs, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
          (∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv) →
          (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
          rawShrTokBag (GF := GF) γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
            OwnValLoanFrac γt L S ρ (shrParamFracFold shrs) FracMap.empty v_param v_llbc hv S_sym' ∗
            ([∗list] e ∈ shrs, optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
            symRawShrBagOf γt S_sym' (valAllSymBs v_param)) from
    hmain (sizeOf τ) (Nat.le_refl _) hext hout hnsum htm hsm
  intro n
  induction n using Nat.strongRecOn with | _ n ih =>
  intro Ω_e Ω_o τ A_ext P_ext v_param A_out P_out v_llbc hv shrArgs hsz hext hout hnsum htm hsm
  cases hout with
  | @base τ _ _ hp =>
    cases hext with
    | refMutNested hbor hflat _ _ _ _ =>
      cases hp <;> simp_all [Ty.hasBorrows, Ty.isSymProjHead]
    | base he =>
      have hnn : τ.hasNestedMut = Bool.false := initExtern_hasNestedMut_false he hnsum
      have hsm' : ShrTokMatch shrArgs (llbcShrLeaves τ v_llbc hv) := by
        rw [← initExtern_llbcShrLeavesNested_eq he hnsum htm]; exact hsm
      obtain ⟨muts, shrs, syms, symBs, hb, hpm, hps, halloc⟩ :=
        InitParamBundle.exists_of_projOutput (GF := GF) (γt := γt) he hp htm hsm'
      refine ⟨muts, shrs, syms, symBs, initParamBundleNested_of_base hp hb hnn,
        fun r S_sym' hSb _ hvs hlen => ?_,
        fun r S_sym' hSb => ?_, halloc⟩
      · rw [llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false (r := r) (v := v_llbc) hnn,
          List.append_nil] at hlen ⊢
        exact hpm r S_sym' hSb hvs hlen
      · rw [llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false (r := r) (v := v_llbc) hnn,
          List.append_nil]
        exact hps r S_sym' hSb
    | @pair τ₀ τ₁ A₀_e A₁_e P₀_e P₁_e he₀ he₁ hdisj_e_l hdisj_e_s =>
      cases hp with
      | symbolic hnb hfresh =>
        have hnil := initExternNested_eq_nil_of_hasBorrows_false
          (.pair he₀ he₁ hdisj_e_l hdisj_e_s) hnb
        have hAe_eq : (fun ρ => ((A₀_e ρ).1 ++ (A₁_e ρ).1, (A₀_e ρ).2 ++ (A₁_e ρ).2)) =
            fun _ => ([], []) := funext hnil.1
        have hPe_eq : (fun ρ => P₀_e ρ ++ P₁_e ρ) = fun _ => [] := funext hnil.2
        rw [hAe_eq, hPe_eq]
        have he : InitExtern Ω_e (.pair τ₀ τ₁) (fun _ => ([], [])) := .symbolic hnb
        have hnn : (Ty.pair τ₀ τ₁).hasNestedMut = Bool.false := initExtern_hasNestedMut_false he hnsum
        have hsm' : ShrTokMatch shrArgs (llbcShrLeaves (.pair τ₀ τ₁) v_llbc hv) := by
          rw [← initExtern_llbcShrLeavesNested_eq he hnsum htm]; exact hsm
        obtain ⟨muts, shrs, syms, symBs, hb, hpm, hps, halloc⟩ :=
          InitParamBundle.exists_of_projOutput (GF := GF) (γt := γt) he (.symbolic hnb hfresh) htm hsm'
        refine ⟨muts, shrs, syms, symBs, initParamBundleNested_of_base (.symbolic hnb hfresh) hb hnn,
          fun r S_sym' hSb _ hvs hlen => ?_,
          fun r S_sym' hSb => ?_, halloc⟩
        · rw [llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false (r := r) (v := v_llbc) hnn,
            List.append_nil] at hlen ⊢
          exact hpm r S_sym' hSb hvs hlen
        · rw [llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false (r := r) (v := v_llbc) hnn,
            List.append_nil]
          exact hps r S_sym' hSb
      | @pair _ _ v₀ v₁ A₀_o A₁_o hp₀ hp₁ hdisj_o =>
        obtain ⟨v₀_l, v₁_l, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
        simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum
        simp only [llbcShrLeavesNested] at hsm
        obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
        have ho₀ := ProjOutputNested.base hp₀
        have ho₁ := ProjOutputNested.base hp₁
        have hsz₀ : sizeOf τ₀ < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
        have hsz₁ : sizeOf τ₁ < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
        obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hpm₀, hps₀, halloc₀⟩ :=
          ih (sizeOf τ₀) hsz₀ (Nat.le_refl _) he₀ ho₀ hnsum.1 hm₀ hsm₀
        obtain ⟨m₁, sh₁, sy₁, sb₁, hb₁, hpm₁, hps₁, halloc₁⟩ :=
          ih (sizeOf τ₁) hsz₁ (Nat.le_refl _) he₁ ho₁ hnsum.2 hm₁ hsm₁
        have hdisj_on : DisjProjOutputNested v₀ A₀_o (fun _ => []) v₁ A₁_o (fun _ => []) := by
          simpa [DisjProjOutputNested, DisjProjOutput, PipeProjMap.containsSym, PipeProjMap.containsLoan]
            using hdisj_o
        exact exists_of_projOutputNested_pair_combine
          ho₀ ho₁ hdisj_e_l hdisj_e_s hdisj_on hb₀ hb₁ hpm₀ hpm₁ hps₀ hps₁ halloc₀ halloc₁
      | symProj _ _ _ hhead _ => simp [Ty.isSymProjHead] at hhead
  | @pair τ₀ τ₁ v₀ v₁ A₀_o A₁_o P₀_o P₁_o ho₀ ho₁ hdisj_o =>
    obtain ⟨v₀_l, v₁_l, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum
    simp only [llbcShrLeavesNested] at hsm
    obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
    have hsz₀ : sizeOf τ₀ < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
    have hsz₁ : sizeOf τ₁ < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
    cases hext with
    | @pair _ _ A₀_e A₁_e P₀_e P₁_e he₀ he₁ hdisj_e_l hdisj_e_s =>
      obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hpm₀, hps₀, halloc₀⟩ :=
        ih (sizeOf τ₀) hsz₀ (Nat.le_refl _) he₀ ho₀ hnsum.1 hm₀ hsm₀
      obtain ⟨m₁, sh₁, sy₁, sb₁, hb₁, hpm₁, hps₁, halloc₁⟩ :=
        ih (sizeOf τ₁) hsz₁ (Nat.le_refl _) he₁ ho₁ hnsum.2 hm₁ hsm₁
      exact exists_of_projOutputNested_pair_combine
        ho₀ ho₁ hdisj_e_l hdisj_e_s hdisj_o hb₀ hb₁ hpm₀ hpm₁ hps₀ hps₁ halloc₀ halloc₁
    | base he =>
      obtain ⟨A₀_e, A₁_e, he₀, he₁, hdisj_e_l, hdisj_e_s, hA_eq⟩ := initExtern_split_pair he
      have hAe_eq : A_ext = fun ρ => ((A₀_e ρ).1 ++ (A₁_e ρ).1, (A₀_e ρ).2 ++ (A₁_e ρ).2) :=
        funext hA_eq
      subst hAe_eq
      have hdisj_e_ln : DisjAbsNestedLoan A₀_e (fun _ => []) A₁_e (fun _ => []) := by
        intro ℓ h
        rcases h with hA | ⟨_, _, hP, _⟩
        · exact ⟨hdisj_e_l ℓ hA, fun ⟨_, _, hP, _⟩ => by cases hP⟩
        · cases hP
      have hdisj_e_sn : DisjAbsNestedSym A₀_e (fun _ => []) A₁_e (fun _ => []) := by
        intro σ h
        rcases h with hA | ⟨_, _, hP, _⟩
        · exact ⟨hdisj_e_s σ hA, fun ⟨_, _, hP, _⟩ => by cases hP⟩
        · cases hP
      obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hpm₀, hps₀, halloc₀⟩ :=
        ih (sizeOf τ₀) hsz₀ (Nat.le_refl _) (.base he₀) ho₀ hnsum.1 hm₀ hsm₀
      obtain ⟨m₁, sh₁, sy₁, sb₁, hb₁, hpm₁, hps₁, halloc₁⟩ :=
        ih (sizeOf τ₁) hsz₁ (Nat.le_refl _) (.base he₁) ho₁ hnsum.2 hm₁ hsm₁
      exact exists_of_projOutputNested_pair_combine
        ho₀ ho₁ hdisj_e_ln hdisj_e_sn hdisj_o hb₀ hb₁ hpm₀ hpm₁ hps₀ hps₁ halloc₀ halloc₁
  | @refMutNested ρ' τ_in ℓ_out σ hbor hflat hnoSelf _ _ hnoRefInRef =>
    obtain ⟨ℓ_ext, σ_ext, ℓ_pl, v_in, hsym_own, _, heq, hAe_eq, hPe_eq, hb⟩ :=
      InitParamBundleNested.of_refMutNested (Ω_e := Ω_e)
        hext hbor hflat hnoSelf hnoRefInRef hnsum htm hsm
    subst heq
    have htm_in := hsym_own.to_tyMatchesLLBC_of_flatMut hflat
    refine ⟨[⟨ρ', ℓ_out, ℓ_ext, ℓ_pl, τ_in⟩], [], [⟨σ, τ_in, hv⟩], [_], hb,
      fun r S_sym' hSb _ hvs hlen => ?_,
      fun r S_sym' hSb => ?_,
      fun L S S_sym' ρ hL _ hρ hSb => ?_⟩
    · have hSb0 := hSb _ (.head _) rfl
      rw [hb.ext_projs_eq r]
      dsimp only [llbcMutProjSlotsAt, llbcNestedParamMutSlotsAt] at hlen ⊢
      by_cases hcr : τ_in.containsRegion r = Bool.true
      · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by
          subst h; rw [hnoSelf] at hcr; cases hcr
        simp only [List.filter_cons, hcr, ↓reduceIte, List.map_cons,
          List.filter_nil, List.map_nil, hne, hbor, hflat, Bool.and_self, List.nil_append] at hlen ⊢
        cases hgb : giveBackDataTy? [r] τ_in with
        | none =>
          simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.length_nil] at hlen ⊢
          cases hvs with
          | nil => dsimp only [absProjMutOutputs, concreteProjMut]; rw [hgb]; iintro _; ipureintro; trivial
          | cons _ _ => simp at hlen
        | some _ =>
          simp only [hgb, Option.isSome_some, ↓reduceIte, List.length_cons, List.length_nil] at hlen ⊢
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
        adtShrSlotsAt, llbcNestedAdtShrSlotsAt, List.nil_append]
      simp only [llbcShrLeavesNested, hbor, Bool.true_and, hflat, ↓reduceIte] at hsm
      by_cases hcr : τ_in.containsRegion r = Bool.true
      · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by
          subst h; rw [hnoSelf] at hcr; cases hcr
        simp only [hcr, ↓reduceIte, List.map_cons, absProjShrOutputs, projShrAtom, hne, hbor, hflat, Bool.and_self]
        rw [hSb0]; dsimp only [SymReal.shrOrig, SymReal.lv]
        iintro ⟨Hres, _⟩
        iapply (projResShr_iff_rawShrTokBag_concreteProjShr (γt := γt) (r := r) htm_in hflat hsm).mp
        iexact Hres
      · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil,
          absProjShrOutputs, Bool.and_false]
        rw [shrTokAt_eq_nil_of_containsRegion_false_exit hsm hcf]
        dsimp only [rawShrTokBag, concreteProjShr]
        iintro _; isplitl [] <;> (ipureintro; trivial)
    · have hSb0 := hSb _ (.head _)
      let shrOrig := shrArgs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
      simp only [llbcShrLeavesNested, hbor, Bool.true_and, hflat, ↓reduceIte] at hsm
      have hsz_in : v_in.sizeof = τ_in.sizeof := hsym_own.sizeof_eq
      iintro Hraw
      isplitl []
      · dsimp only [OwnValLoanFrac, shrParamFracFold, List.foldr_nil]
        iexists v_in
        isplitl []; · ipureintro; exact congrArg (LLBC.Val.borrowMut · v_in) (hL _ (.head _)).symm
        · iexists shrOrig; ipureintro
          exact ⟨hρ _ (.head _), hSb0, hsym_own, hsm.to_symShrTokMatch hflat, hsz_in, rfl, rfl⟩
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

/-- List-level decomposition across `params : List (Var × Ty)` for Stage 1b `InitSym.mkNested`. -/
structure InitParamsBundleNested (params : List (Var × Ty))
    (A_ext : RegionVar → List Val × List AbsProj) (P_ext : RegionVar → List AbsProj)
    (paramVals : List Val)
    (A_out : RegionVar → List Val × List AbsProj) (P_out : RegionVar → List AbsProj)
    (arg_llbcs : List LLBC.Val) (arg_hvs : List DataVal)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List InitMutLeaf) (paramShrs : List (List InitShrLeaf))
    (syms : List InitSymLeaf) (symBs : List InitSymBLeaf) : Prop where
  len_shrs : paramShrs.length = params.length
  shrArgs_perm : shrArgs.Perm
    ((paramShrs.flatten.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap InitSymBLeaf.shrArgs)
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
    (m.τ.hasBorrows = Bool.true ∧ m.τ.flatMut = Bool.true ∧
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
    (paramVals.any (fun v => v.containsSym s.σ)) = Bool.true ∨ AbsMap.containsSym A_out s.σ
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
  symBs_nodup : (symBs.map InitSymBLeaf.σ).Nodup
  symBs_ext_nodup : ((symBs.filter InitSymBLeaf.isOwned).map InitSymBLeaf.σ_ext).Nodup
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
    (paramVals.flatMap fun v => valAllSymBs (v.expandShrLoans As)).Perm (symBs.map InitSymBLeaf.σ)
  projBorrows_len : ∀ r, ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length =
    ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2).length

private theorem InitParamsBundleNested.of_cons {p : Var × Ty} {ps : List (Var × Ty)}
    {A₀_e A₁_e : RegionVar → List Val × List AbsProj} {P₀_e P₁_e : RegionVar → List AbsProj}
    {v₀ : Val} {vs : List Val}
    {A₀ A₁ : RegionVar → List Val × List AbsProj} {P₀ P₁ : RegionVar → List AbsProj}
    {l₀ : LLBC.Val} {ls : List LLBC.Val}
    {hv₀ : DataVal} {hvs : List DataVal}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List InitMutLeaf} {sh₀ : List InitShrLeaf} {psh₁ : List (List InitShrLeaf)}
    {sy₀ sy₁ : List InitSymLeaf} {sb₀ sb₁ : List InitSymBLeaf}
    (hdisj_e : DisjAbsNestedLoan A₀_e P₀_e A₁_e P₁_e)
    (hdisj_es : DisjAbsNestedSym A₀_e P₀_e A₁_e P₁_e)
    (hdisj_o : DisjProjOutputNestedList v₀ A₀ P₀ vs A₁ P₁)
    (hb₀ : InitParamBundleNested p.2 A₀_e P₀_e v₀ A₀ P₀ l₀ hv₀ xs₀ m₀ sh₀ sy₀ sb₀)
    (hb₁ : InitParamsBundleNested ps A₁_e P₁_e vs A₁ P₁ ls hvs xs₁ m₁ psh₁ sy₁ sb₁) :
    InitParamsBundleNested (p :: ps)
      (fun r => ((A₀_e r).1 ++ (A₁_e r).1, (A₀_e r).2 ++ (A₁_e r).2))
      (fun r => P₀_e r ++ P₁_e r)
      (v₀ :: vs)
      (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r)
      (l₀ :: ls) (hv₀ :: hvs) (xs₀ ++ xs₁) (m₀ ++ m₁) (sh₀ :: psh₁) (sy₀ ++ sy₁) (sb₀ ++ sb₁) := by
  have hso₀ : ∀ e ∈ sh₀, AbsMap.containsLoan A₀ e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in,
      (hb₀.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hmo₀ : ∀ m ∈ m₀, AbsMap.containsLoan A₀ m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ,
      (hb₀.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hse₀ : ∀ e ∈ sh₀, AbsMap.containsLoan A₀_e e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ,
      (hb₀.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hme₀ : ∀ m ∈ m₀, AbsMap.containsLoan A₀_e m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ),
      (hb₀.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hso₁ : ∀ e ∈ psh₁.flatten, AbsMap.containsLoan A₁ e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in,
      (hb₁.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hmo₁ : ∀ m ∈ m₁, AbsMap.containsLoan A₁ m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ,
      (hb₁.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hse₁ : ∀ e ∈ psh₁.flatten, AbsMap.containsLoan A₁_e e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ,
      (hb₁.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hme₁ : ∀ m ∈ m₁, AbsMap.containsLoan A₁_e m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ),
      (hb₁.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hsy_disj : ∀ s₀ ∈ sy₀, ∀ s₁ ∈ sy₁, s₀.σ ≠ s₁.σ := fun s₀ hs₀ s₁ hs₁ heq => by
    have hd := hdisj_o.1 s₀.σ (hb₀.sym_occurs s₀ hs₀ |>.imp id .inl)
    rcases hb₁.sym_occurs s₁ hs₁ with hc | ha
    · rw [← heq, hd.1] at hc; cases hc
    · exact hd.2.1 (heq ▸ ha)
  refine ⟨by simp [hb₁.len_shrs], ?_, ?_,
    fun s hs => (List.mem_append.mp hs).elim (hb₀.sym_ty s) (hb₁.sym_ty s),
    fun b hb => (List.mem_append.mp hb).elim
      (fun h => by rw [List.map_append]; exact List.mem_append_left _ (hb₀.symB_sub_syms b h))
      (fun h => by rw [List.map_append]; exact List.mem_append_right _ (hb₁.symB_sub_syms b h)),
    fun m hm => (List.mem_append.mp hm).elim (hb₀.mut_nested_props m) (hb₁.mut_nested_props m),
    fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
    fun r => by simp [List.filter_append, hb₀.mut_ext r, hb₁.mut_ext r],
    fun r => by simp [List.zip_cons_cons, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun As ρ hexp => ?_, fun As hexp => ?_, fun r => ?_⟩
  · simp only [List.flatten_cons, List.map_append, List.flatMap_append]
    refine (List.Perm.append hb₀.shrArgs_perm hb₁.shrArgs_perm).trans ?_
    simp only [List.append_assoc]
    exact .append .rfl (List.perm_append_comm.trans
      (by simp only [List.append_assoc]; exact .append .rfl List.perm_append_comm))
  · intro e he
    rw [List.flatten_cons, List.mem_append] at he
    rcases he with h | h
    · have hm := hb₀.shr_match e h
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      · obtain ⟨hv, hf, hnr, hsz, hmem, hm'⟩ := hm
        refine ⟨hv, hf, hnr, hsz, by rw [List.map_append]; exact List.mem_append_left _ hmem, ?_⟩
        cases htb : e.τ.hasBorrows
        · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hm' ⊢; exact hm'
        · simp only [htb, ↓reduceIte] at hm' ⊢
          obtain ⟨hs, htr, b, hb, hb_rest⟩ := hm'
          exact ⟨hs, htr, b, List.mem_append_left _ hb, hb_rest⟩
      · obtain ⟨h1, h2, h3, h4, huv⟩ := hm
        refine ⟨h1, h2, h3, h4, UnfoldedValMatch.mono ?_ ?_ huv⟩
        · intro x hx; exact List.mem_append_left _ hx
        · intro x hx; rw [List.flatten_cons, List.map_append]; exact List.mem_append_left _ hx
    · have hm := hb₁.shr_match e h
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      · obtain ⟨hv, hf, hnr, hsz, hmem, hm'⟩ := hm
        refine ⟨hv, hf, hnr, hsz, by rw [List.map_append]; exact List.mem_append_right _ hmem, ?_⟩
        cases htb : e.τ.hasBorrows
        · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hm' ⊢; exact hm'
        · simp only [htb, ↓reduceIte] at hm' ⊢
          obtain ⟨hs, htr, b, hb, hb_rest⟩ := hm'
          exact ⟨hs, htr, b, List.mem_append_right _ hb, hb_rest⟩
      · obtain ⟨h1, h2, h3, h4, huv⟩ := hm
        refine ⟨h1, h2, h3, h4, UnfoldedValMatch.mono ?_ ?_ huv⟩
        · intro x hx; exact List.mem_append_right _ hx
        · intro x hx; rw [List.flatten_cons, List.map_append]; exact List.mem_append_right _ hx
  · intro r w; rw [List.mem_append, List.flatten_cons, hb₀.out_mem r w, hb₁.out_mem r w]
    constructor
    · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
      · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
      · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
    · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
      · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
  · intro r w; rw [List.mem_append, List.flatten_cons, hb₀.ext_mem r w, hb₁.ext_mem r w]
    constructor
    · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
      · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
      · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
    · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
      · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
  · intro r; simp [List.filter_append, List.map_append, hb₀.out_projs_eq r, hb₁.out_projs_eq r]
  · intro r; simp [List.filter_append, List.map_append, hb₀.ext_projs_eq r, hb₁.ext_projs_eq r]
  · intro r; simp [List.filter_append, List.map_append, hb₀.pipe_ext_eq r, hb₁.pipe_ext_eq r]
  · intro r; simp [List.filter_append, List.map_append, hb₀.pipe_out_eq r, hb₁.pipe_out_eq r]
  · intro v hv σ τ' h_m
    rcases List.mem_cons.mp hv with rfl | hv_tl
    · obtain ⟨s, hs, h1, h2⟩ := hb₀.val_syms σ τ' h_m; exact ⟨s, List.mem_append_left _ hs, h1, h2⟩
    · obtain ⟨s, hs, h1, h2⟩ := hb₁.val_syms v hv_tl σ τ' h_m; exact ⟨s, List.mem_append_right _ hs, h1, h2⟩
  · intro s hs; rcases List.mem_append.mp hs with h₀ | h₁
    · exact (hb₀.sym_occurs s h₀).elim (fun hc => .inl (by simp [hc]))
        (fun ⟨r, hr⟩ => .inr ⟨r, hr.elim
          (fun ⟨w, hw, hc⟩ => .inl ⟨w, List.mem_append_left _ hw, hc⟩)
          (fun ⟨p, hp, hc⟩ => .inr ⟨p, List.mem_append_left _ hp, hc⟩)⟩)
    · exact (hb₁.sym_occurs s h₁).elim (fun hc => .inl (by simp [hc]))
        (fun ⟨r, hr⟩ => .inr ⟨r, hr.elim
          (fun ⟨w, hw, hc⟩ => .inl ⟨w, List.mem_append_right _ hw, hc⟩)
          (fun ⟨p, hp, hc⟩ => .inr ⟨p, List.mem_append_right _ hp, hc⟩)⟩)
  · intro k hk hk_v ℓ hbor
    cases k with
    | zero => exact hb₀.shr_mem ℓ hbor
    | succ k' => exact hb₁.param_shr_mem (Nat.succ_lt_succ_iff.mp hk) (Nat.succ_lt_succ_iff.mp hk_v) hbor
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_out_nodup, hb₁.muts_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (.inl (hmo₀ a ha_m)))).2.1 (heq ▸ hmo₁ b hb_m)
  · simp only [List.flatten_cons, List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_out_nodup, hb₁.shrs_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (.inl (hso₀ a ha_m)))).2.1 (heq ▸ hso₁ b hb_m)
  · simp only [List.flatten_cons, List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_ext_nodup, hb₁.shrs_ext_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_e a.ℓ_ext (.inl (hse₀ a ha_m))).1 (heq ▸ hse₁ b hb_m)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_ext_nodup, hb₁.muts_ext_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_e a.ℓ_ext (.inl (hme₀ a ha_m))).1 (heq ▸ hme₁ b hb_m)
  · intro m hm e he heq
    simp only [List.flatten_cons] at he
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.out_mut_shr_disj m hm₀ e he₀ heq
    · exact (hdisj_o.2 m.ℓ_out (.inr (.inl (hmo₀ m hm₀)))).2.1 (heq ▸ hso₁ e he₁)
    · exact (hdisj_o.2 e.ℓ_out (.inr (.inl (hso₀ e he₀)))).2.1 (heq.symm ▸ hmo₁ m hm₁)
    · exact hb₁.out_mut_shr_disj m hm₁ e he₁ heq
  · intro m hm e he heq
    simp only [List.flatten_cons] at he
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.ext_mut_shr_disj m hm₀ e he₀ heq
    · exact (hdisj_e m.ℓ_ext (.inl (hme₀ m hm₀))).1 (heq ▸ hse₁ e he₁)
    · exact (hdisj_e e.ℓ_ext (.inl (hse₀ e he₀))).1 (heq.symm ▸ hme₁ m hm₁)
    · exact hb₁.ext_mut_shr_disj m hm₁ e he₁ heq
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.syms_nodup, hb₁.syms_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hsy_disj a ha_m b hb_m heq
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.symBs_nodup, hb₁.symBs_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    obtain ⟨sa, hsa_m, hsa_eq⟩ := List.mem_map.mp (hb₀.symB_sub_syms a ha_m)
    obtain ⟨sb, hsb_m, hsb_eq⟩ := List.mem_map.mp (hb₁.symB_sub_syms b hb_m)
    exact hsy_disj sa hsa_m sb hsb_m
      ((congrArg Prod.fst hsa_eq).trans (heq.trans (congrArg Prod.fst hsb_eq).symm))
  · rw [List.filter_append, List.map_append, List.nodup_append]
    refine ⟨hb₀.symBs_ext_nodup, hb₁.symBs_ext_nodup, fun _ ha _ hb heq => ?_⟩
    subst heq
    obtain ⟨a, ha_f, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, hb_f, heq_ext⟩ := List.mem_map.mp hb
    obtain ⟨ha_m, ha_own⟩ := List.mem_filter.mp ha_f
    obtain ⟨hb_m, hb_own⟩ := List.mem_filter.mp hb_f
    obtain ⟨ra, hra⟩ := Ty.exists_containsRegion_of_hasBorrows a.hasBorrows
    obtain ⟨rb, hrb⟩ := Ty.exists_containsRegion_of_hasBorrows b.hasBorrows
    have hc_a : AbsMap.containsSym A₀_e a.σ_ext :=
      ⟨ra, .inr ⟨.projBorrows a.σ_ext a.τ [ra],
        by rw [hb₀.ext_projs_eq ra]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha_m, by simp [ha_own, hra]⟩, rfl⟩,
        by simp [AbsProj.containsSym]⟩⟩
    have hc_b : AbsMap.containsSym A₁_e a.σ_ext :=
      ⟨rb, .inr ⟨.projBorrows b.σ_ext b.τ [rb],
        by rw [hb₁.ext_projs_eq rb]; exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb_m, by simp [hb_own, hrb]⟩, rfl⟩,
        by simp [AbsProj.containsSym, heq_ext]⟩⟩
    exact (hdisj_es a.σ_ext (.inl hc_a)).1 hc_b
  · simp only [List.zip_cons_cons, List.foldl_cons]
    have hb_s₀ := hb₀.bind_syms As ρ (fun e he => hexp e (by simp [List.flatten_cons, he]))
    have hb_s₁ := hb₁.bind_syms As (bindValSymsData (v₀.expandShrLoans As) hv₀ ρ)
      (fun e he => hexp e (by simp [List.flatten_cons, he]))
    refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · rcases List.mem_append.mp hs with hs₀ | hs₁
      · rw [hb_s₁.2 (.sym s.σ) (fun s₁ hs₁ h => hsy_disj s hs₀ s₁ hs₁ (VarKey.sym.inj h))]
        exact hb_s₀.1 s hs₀
      · exact hb_s₁.1 s hs₁
    · rw [hb_s₁.2 y (fun s₁ hs₁ => hy s₁ (List.mem_append_right _ hs₁)),
        hb_s₀.2 y (fun s₀ hs₀ => hy s₀ (List.mem_append_left _ hs₀))]
  · simp only [List.flatMap_cons, List.map_append]
    exact List.Perm.append
      (hb₀.valAllSymBs_perm As (fun e he => hexp e (by simp [List.flatten_cons, he])))
      (hb₁.valAllSymBs_perm As (fun e he => hexp e (by simp [List.flatten_cons, he])))
  · simp [List.filterMap_append, List.zip_cons_cons, List.flatMap_cons,
      hb₀.projBorrows_len r, hb₁.projBorrows_len r]; omega

private theorem llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil {r : RegionVar} :
    ∀ (τ : Ty) (v : LLBC.Val), τ.nestedMutInnerDataTysAt r = [] → llbcNestedParamMutSlotsAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.nestedMutInnerDataTysAt, List.append_eq_nil_iff] at h
      simp [llbcNestedParamMutSlotsAt,
        llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil τ₀ v₀ h.1,
        llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil τ₁ v₁ h.2]
    | _ => rfl
  | .refMut ρ' τ_in, v, h => by
    cases v with
    | borrowMut _ v_in =>
      dsimp only [Ty.nestedMutInnerDataTysAt] at h
      dsimp only [llbcNestedParamMutSlotsAt]
      split at h <;> rename_i hc
      · simp only [hc, ↓reduceIte]
        cases hgb : giveBackDataTy? [r] τ_in <;> simp_all
      · simp [hc]
    | _ => rfl
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .adt _, _, _ | .sum _ _, _, _ | .ref _ _, _, _ => rfl

private theorem nestedMutInnerDataTysAt_eq_nil_of_not_mem_collect {r : RegionVar} :
    ∀ {τ : Ty}, (∀ ρ', ρ' ∉ τ.collectNestedOuterRegions r) → τ.nestedMutInnerDataTysAt r = []
  | .pair τ₀ τ₁, h => by
    have h0 : ∀ ρ', ρ' ∉ τ₀.collectNestedOuterRegions r := fun ρ' hmem =>
      h ρ' (by simp only [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append]; exact .inl hmem)
    have h1 : ∀ ρ', ρ' ∉ τ₁.collectNestedOuterRegions r := fun ρ' hmem =>
      h ρ' (by simp only [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append]; exact .inr hmem)
    simp [Ty.nestedMutInnerDataTysAt,
      nestedMutInnerDataTysAt_eq_nil_of_not_mem_collect h0,
      nestedMutInnerDataTysAt_eq_nil_of_not_mem_collect h1]
  | .refMut ρ' τ_in, h => by
    dsimp only [Ty.nestedMutInnerDataTysAt]
    by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · exfalso; apply h ρ'
      simp only [Ty.collectNestedOuterRegions, hc, ↓reduceIte, List.mem_eraseDups]
      exact .head _
    · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hc
      simp [hcf]
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _
  | .adt _, _ | .sum _ _, _ | .ref _ _, _ => rfl

private theorem nestedMutInnerDataTysAt_eq_nil_of_containsRegion_false {r : RegionVar} :
    ∀ {τ : Ty}, τ.containsRegion r = Bool.false → τ.nestedMutInnerDataTysAt r = []
  | .pair τ₀ τ₁, h => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [Ty.nestedMutInnerDataTysAt,
      nestedMutInnerDataTysAt_eq_nil_of_containsRegion_false h.1,
      nestedMutInnerDataTysAt_eq_nil_of_containsRegion_false h.2]
  | .refMut _ τ_in, h => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [Ty.nestedMutInnerDataTysAt, h.2]
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _
  | .adt _, _ | .sum _ _, _ | .ref _ _, _ => rfl

theorem wellShapedNested2Sig_params_facts {regions : List RegionVar}
    {params : List (Var × Ty)} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions (params.map Prod.snd) retTy ≠ [])
    (hws : wellShapedNested2Sig regions (params.map Prod.snd) retTy = Bool.true)
    (hparam_shape : ∀ p ∈ params, p.2.staticShapeOk = Bool.true)
    (hparam_regs : ∀ p ∈ params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ regions) :
    (∀ p ∈ params, p.2.noNestedMutInSum = Bool.true) ∧
    retTy.noNestedMutInSum = Bool.true ∧
    (∀ r : RegionVar,
      (∀ p ∈ params, p.2.mayEmitDirectMutProj r = Bool.false) ∨
      (∀ p ∈ params, p.2.nestedMutInnerDataTysAt r = [])) := by
  refine ⟨fun p hp => LLBCSharp.wellShapedNested2Sig_params_noNestedMutInSum hne hws p.2 (List.mem_map_of_mem hp),
    LLBCSharp.wellShapedNested2Sig_ret_noNestedMutInSum hne hws, fun r => ?_⟩
  by_cases hr_ni : r ∈ nestedInnerRegionsOf regions (params.map Prod.snd) retTy
  · rcases LLBCSharp.wellShapedNested2Sig_param_directMut hne hws hr_ni with h_nest | h_dir
    · rw [List.isEmpty_iff, List.flatMap_eq_nil_iff] at h_nest
      exact .inr fun p hp => h_nest p.2 (List.mem_map_of_mem hp)
    · exact .inl fun p hp => h_dir p.2 (List.mem_map_of_mem hp)
  · refine .inr fun p hp => ?_
    by_cases hr_reg : r ∈ regions
    · rw [nestedInnerRegionsOf_eq] at hr_ni
      simp only [List.mem_filter, not_and] at hr_ni
      have h_is_f := hr_ni hr_reg
      refine nestedMutInnerDataTysAt_eq_nil_of_not_mem_collect fun ρ' hmem => h_is_f ?_
      dsimp only [isNestedInnerRegion]
      have hmem_o : ρ' ∈ outerRegionsOfInner params retTy r := by
        simp only [outerRegionsOfInner, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
        exact .inl ⟨p, hp, hmem⟩
      cases ho : outerRegionsOfInner params retTy r with
      | nil => rw [ho] at hmem_o; cases hmem_o
      | cons _ _ => rfl
    · by_cases hst : r = staticRegion
      · subst hst
        exact nestedMutInnerDataTysAt_staticRegion_eq_nil (hparam_shape p hp)
      · exact nestedMutInnerDataTysAt_eq_nil_of_containsRegion_false
          (Bool.eq_false_iff.mpr fun hcr =>
            hr_reg (mem_regions_of_allRegions_ne_static (hparam_regs p hp)
              (Ty.mem_allRegions_of_containsRegion hcr) hst))

theorem InitParamsBundleNested.exists_of_projOutputNestedList {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω_e Ω_o : State}
    {params : List (Var × Ty)} {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    {paramVals : List Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hext : InitExternNestedList Ω_e (params.map Prod.snd) A_ext P_ext)
    (hout : ProjOutputNestedList Ω_o (params.map Prod.snd) paramVals A_out P_out)
    (hlen_l : arg_llbcs.length = params.length)
    (hlen_h : arg_hvs.length = params.length)
    (hnoSum : ∀ p ∈ params, p.2.noNestedMutInSum = Bool.true)
    (hnoDual : ∀ r : RegionVar,
      (∀ p ∈ params, p.2.mayEmitDirectMutProj r = Bool.false) ∨
      (∀ p ∈ params, p.2.nestedMutInnerDataTysAt r = []))
    (htm : List.Forall₂ (fun (p : Var × Ty) (q : LLBC.Val × DataVal) => TyMatchesLLBC p.2 q.1 q.2)
      params (arg_llbcs.zip arg_hvs))
    (hsm : ShrTokMatch shrArgs
      ((params.zip (arg_llbcs.zip arg_hvs)).flatMap fun q => llbcShrLeavesNested q.1.2 q.2.1 q.2.2)) :
    ∃ (muts : List InitMutLeaf) (paramShrs : List (List InitShrLeaf))
      (syms : List InitSymLeaf) (symBs : List InitSymBLeaf),
      InitParamsBundleNested params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
        muts paramShrs syms symBs ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        ∀ hvs, hvs.length = ((params.zip arg_llbcs).flatMap fun q =>
          llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2).length →
          absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
            concreteProjMut γt r ((params.zip arg_llbcs).flatMap fun q =>
              llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2) hvs) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
          rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
            concreteProjShr γt r ((params.zip arg_llbcs).flatMap fun q =>
              adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)) ∧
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
          symRawShrBagOf γt S_sym' (paramVals.flatMap valAllSymBs)) := by
  induction params generalizing A_ext P_ext A_out P_out paramVals arg_llbcs arg_hvs shrArgs with
  | nil =>
    cases hext; cases hout
    simp only [List.length_nil, List.length_eq_zero_iff] at hlen_l hlen_h
    subst hlen_l hlen_h
    simp only [List.zip_nil_left, List.flatMap_nil, ShrTokMatch.nil_iff] at hsm
    subst hsm
    refine ⟨[], [], [], [], ?_, fun r S_sym' _ hvs hlen => ?_, fun r S_sym' _ => ?_,
      fun L S S_sym' ρ _ _ _ _ => ?_⟩
    · exact {
        len_shrs := rfl
        shrArgs_perm := .nil
        shr_match := by nofun
        sym_ty := by nofun
        symB_sub_syms := by nofun
        mut_nested_props := by nofun
        mut_out := fun _ => rfl
        mut_ext := fun _ => rfl
        mut_llbc := fun _ => rfl
        out_mem := fun _ _ => by simp
        ext_mem := fun _ _ => by simp
        out_projs_eq := fun _ => rfl
        ext_projs_eq := fun _ => rfl
        pipe_ext_eq := fun _ => rfl
        pipe_out_eq := fun _ => rfl
        val_syms := by nofun
        sym_occurs := by nofun
        param_shr_mem := fun hk => nomatch hk
        muts_out_nodup := .nil
        shrs_out_nodup := .nil
        shrs_ext_nodup := .nil
        muts_ext_nodup := .nil
        out_mut_shr_disj := by nofun
        ext_mut_shr_disj := by nofun
        syms_nodup := .nil
        symBs_nodup := .nil
        symBs_ext_nodup := .nil
        bind_syms := fun _ _ _ => ⟨by nofun, fun _ _ => rfl⟩
        valAllSymBs_perm := fun _ _ => .nil
        projBorrows_len := fun _ => rfl }
    · simp only [List.zip_nil_left, List.flatMap_nil] at hlen ⊢
      cases hvs with
      | nil => dsimp only [absProjMutOutputs, concreteProjMut]; iintro _; ipureintro; trivial
      | cons _ _ => simp at hlen
    · simp only [List.zip_nil_left, List.flatMap_nil, absProjShrOutputs, shrTokAt,
        List.filter_nil, List.map_nil, rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · simp only [List.zip_nil_left, List.flatten_nil, List.flatMap_nil]
      iintro _
      isplitl []
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      · isplitl []
        · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
        · dsimp only [symRawShrBagOf]; ipureintro; trivial
  | cons p ps ih =>
    cases arg_llbcs with | nil => simp at hlen_l | cons l₀ ls =>
    cases arg_hvs with | nil => simp at hlen_h | cons hv₀ hvs =>
    cases hext with | @cons _ _ A₀_e A₁_e P₀_e P₁_e he₀ he₁ hdisj_e hdisj_es =>
    cases hout with | @cons _ _ v₀ vs A₀ A₁ P₀ P₁ ho₀ ho₁ hdisj_o =>
    cases htm with | cons htm₀ htm₁ =>
    simp only [List.zip_cons_cons, List.flatMap_cons] at hsm
    obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
    have hnoDual_tail : ∀ r : RegionVar,
        (∀ q ∈ ps, q.2.mayEmitDirectMutProj r = Bool.false) ∨
        (∀ q ∈ ps, q.2.nestedMutInnerDataTysAt r = []) := fun r =>
      (hnoDual r).imp (fun h q hq => h q (.tail _ hq)) (fun h q hq => h q (.tail _ hq))
    obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hpm₀, hps₀, halloc₀⟩ :=
      InitParamBundleNested.exists_of_projOutputNested (GF := GF) (γt := γt)
        he₀ ho₀ (hnoSum p (.head _)) htm₀ hsm₀
    obtain ⟨m₁, psh₁, sy₁, sb₁, hb₁, hpm₁, hps₁, halloc₁⟩ :=
      ih he₁ ho₁ (Nat.succ.inj hlen_l) (Nat.succ.inj hlen_h)
        (fun q hq => hnoSum q (.tail _ hq)) hnoDual_tail htm₁ hsm₁
    refine ⟨m₀ ++ m₁, sh₀ :: psh₁, sy₀ ++ sy₁, sb₀ ++ sb₁,
      InitParamsBundleNested.of_cons hdisj_e hdisj_es hdisj_o hb₀ hb₁,
      fun r S_sym' hSb hvs hlen => ?_,
      fun r S_sym' hSb => ?_,
      fun L S S_sym' ρ hL hLS hρ hSb => ?_⟩
    · dsimp only [List.zip_cons_cons, List.flatMap_cons] at hlen ⊢
      have hdual₀ : llbcMutProjSlotsAt r p.2 l₀ = [] ∨ llbcNestedParamMutSlotsAt r p.2 l₀ = [] := by
        rcases hnoDual r with h_dir | h_nest
        · exact .inl (llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (h_dir p (.head _)))
        · exact .inr (llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil p.2 l₀ (h_nest p (.head _)))
      exact absProjMutOutputs_append_ent_concreteProjMut (hb₀.projBorrows_len r)
        (hpm₀ r S_sym' (fun b hb ho => hSb b (List.mem_append_left _ hb) ho) hdual₀)
        (hpm₁ r S_sym' fun b hb ho => hSb b (List.mem_append_right _ hb) ho) hvs hlen
    · simp only [List.zip_cons_cons, List.flatMap_cons]
      rw [List.flatMap_append, show shrTokAt r (sb₀.flatMap InitSymBLeaf.shrArgs ++ sb₁.flatMap InitSymBLeaf.shrArgs) =
        shrTokAt r (sb₀.flatMap InitSymBLeaf.shrArgs) ++ shrTokAt r (sb₁.flatMap InitSymBLeaf.shrArgs) from by simp [shrTokAt]]
      iintro H
      icases (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H with ⟨H₀, H₁⟩
      icases (hps₀ r S_sym' fun b hb ho => hSb b (List.mem_append_left _ hb) ho) $$ H₀ with ⟨Hs₀, Hp₀⟩
      icases (hps₁ r S_sym' fun b hb ho => hSb b (List.mem_append_right _ hb) ho) $$ H₁ with ⟨Hs₁, Hp₁⟩
      isplitl [Hs₀ Hs₁]
      · iapply (rawShrTokBag_append _ _).mpr; iframe Hs₀ Hs₁
      · iapply (concreteProjShr_append _ _).mpr; iframe Hp₀ Hp₁
    · rw [List.map_append]; iintro Hraw
      icases (rawShrTokBag_append (γt := γt) _ _).mp $$ Hraw with ⟨Hr₀, Hr₁⟩
      icases halloc₀ L S S_sym' ρ (fun m hm => hL m (List.mem_append_left _ hm))
        (fun e he => hLS e (List.mem_append_left _ he))
        (fun s hs => hρ s (List.mem_append_left _ hs))
        (fun b hb => hSb b (List.mem_append_left _ hb)) $$ Hr₀ with ⟨Hv₀, Htok₀, Hsb₀⟩
      icases halloc₁ L S S_sym' ρ (fun m hm => hL m (List.mem_append_right _ hm))
        (fun e he => hLS e (List.mem_append_right _ he))
        (fun s hs => hρ s (List.mem_append_right _ hs))
        (fun b hb => hSb b (List.mem_append_right _ hb)) $$ Hr₁ with ⟨Hv₁, Htok₁, Hsb₁⟩
      isplitl [Hv₀ Hv₁]
      · simp only [List.zip_cons_cons]; iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hv₀ Hv₁
      · isplitl [Htok₀ Htok₁]
        · rw [List.flatten_cons]; iapply BI.BigSepL.bigSepL_append.mpr; iframe Htok₀ Htok₁
        · rw [List.flatMap_cons]; iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb₀ Hsb₁

end InitNestedBundles

section InitNestedWF

theorem list_sum_add_ns {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem listSumCnt_mem_le_ns {f : Val → Nat} {ys : List Val} {z : Val} (hz : z ∈ ys) :
    f z ≤ listSumCnt f ys := by
  induction ys with
  | nil => cases hz
  | cons y ys ih =>
    change f z ≤ f y + listSumCnt f ys
    rcases List.mem_cons.mp hz with rfl | htl
    · omega
    · have := ih htl; omega

theorem absSumCnt_mem_le_ns {f : Val → Nat} {As : List RegionAbs} {B : RegionAbs} (hB : B ∈ As) :
    listSumCnt f B.vals ≤ absSumCnt f As := by
  induction As with
  | nil => cases hB
  | cons C Cs ih =>
    change listSumCnt f B.vals ≤ listSumCnt f C.vals + absSumCnt f Cs
    rcases List.mem_cons.mp hB with rfl | htl
    · omega
    · have := ih htl; omega

private theorem list_sum_ite_eq_zero_ns {rs : List RegionVar} {ρ₀ : RegionVar} {f : Val → Nat} {w : Val}
    (hf : f w = 0) :
    (rs.map fun r => listSumCnt f (if r == ρ₀ then [w] else [])).sum = 0 :=
  list_sum_eq_zero_iff.mpr fun _ hn => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
    by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, hf]

private theorem list_sum_ite_le_one_ns {rs : List RegionVar} (hnd : rs.Nodup) {ρ₀ : RegionVar}
    {f : Val → Nat} {w : Val} (hf : f w ≤ 1) :
    (rs.map fun r => listSumCnt f (if r == ρ₀ then [w] else [])).sum ≤ 1 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hr : r == ρ₀
    · have heq : r = ρ₀ := beq_iff_eq.mp hr; subst heq
      have h0 : (rs.map fun r' => listSumCnt f (if r' == r then [w] else [])).sum = 0 :=
        list_sum_eq_zero_iff.mpr fun _ hn => by
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hn
          have hne : (r' == r) = Bool.false := beq_false_of_ne fun h => hnd.1 (h ▸ hr')
          simp [hne, listSumCnt]
      rw [h0]; simp [listSumCnt]; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, listSumCnt, List.map_nil, List.sum_nil,
        Nat.zero_add]
      exact ih hnd.2

private theorem countSym_eq_zero_of_containsSym_false {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.false) : v.countSym σ = 0 :=
  Nat.eq_zero_of_le_zero (Nat.not_lt.mp fun hp => by
    have hc := Val.containsSym_iff_countSym_pos.mpr hp
    rw [hc] at h; cases h)

private theorem list_sum_ite_fst_eq_zero_ns {rs : List RegionVar} {ρ₀ : RegionVar} {f : Val → Nat} {w : Val}
    (hf : f w = 0) :
    (rs.map fun r => listSumCnt f (if r == ρ₀ then ([w], ([] : List AbsProj)) else ([], [])).1).sum = 0 :=
  list_sum_eq_zero_iff.mpr fun _ hn => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
    by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, hf]

private theorem list_sum_ite_fst_le_one_ns {rs : List RegionVar} (hnd : rs.Nodup) {ρ₀ : RegionVar}
    {f : Val → Nat} {w : Val} (hf : f w ≤ 1) :
    (rs.map fun r => listSumCnt f (if r == ρ₀ then ([w], ([] : List AbsProj)) else ([], [])).1).sum ≤ 1 := by
  have heq : (rs.map fun r => listSumCnt f (if r == ρ₀ then ([w], ([] : List AbsProj)) else ([], [])).1) =
      rs.map fun r => listSumCnt f (if r == ρ₀ then [w] else []) :=
    List.map_congr_left fun r _ => by by_cases hr : r == ρ₀ <;> simp [hr]
  rw [heq]; exact list_sum_ite_le_one_ns hnd hf

private theorem buildNestedAbsList_absSumCnt (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId) (outerOf : RegionVar → List RegionVar)
    (pProjs : RegionVar → List AbsProj)
    (mVals : RegionVar → List Val) (mProjs : RegionVar → List AbsProj) (f : Val → Nat)
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} :
    absSumCnt f (buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      (fun _ => []) pProjs mVals mProjs pipeChildTys outerEdgeTys noPureShr) =
    (regions.map fun r => listSumCnt f (mVals r)).sum := by
  dsimp only [buildNestedAbsList, absSumCnt]
  rw [List.map_flatMap]
  generalize absIds.zip regions = pairs
  induction regions with
  | nil => simp
  | cons ρ rs ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    split <;> simp [listSumCnt]

theorem buildNestedAbsList_mem_cases {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId} {outerOf : RegionVar → List RegionVar}
    {pProjs : RegionVar → List AbsProj}
    {mVals : RegionVar → List Val} {mProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {A : RegionAbs}
    (hA : A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      (fun _ => []) pProjs mVals mProjs pipeChildTys outerEdgeTys noPureShr) :
    (∃ ρ ∈ nestedInner, ρ ∈ regions ∧ A.regions = [ρ] ∧ A.vals = [] ∧ A.projs = pProjs ρ) ∨
    (∃ ρ ∈ regions, A.regions = [ρ] ∧ A.vals = mVals ρ ∧ A.projs = mProjs ρ) := by
  dsimp only [buildNestedAbsList] at hA
  obtain ⟨ρ, hρ, hm⟩ := List.mem_flatMap.mp hA
  split at hm
  · rename_i hni
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .inl ⟨ρ, List.contains_iff_mem.mp hni, hρ, rfl, rfl, rfl⟩
    · exact .inr ⟨ρ, hρ, rfl, rfl, rfl⟩
  · simp only [List.mem_singleton] at hm; subst hm
    exact .inr ⟨ρ, hρ, rfl, rfl, rfl⟩

private theorem projOutput_canTakeImmBor_and_outerLoanShr {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v A) :
    v.canTakeImmBor = Bool.true ∧ v.outerLoanShr?.isNone = Bool.true := by
  induction h with
  | symbolic _ _ | symProj _ _ _ _ _ | shared _ _ _ _ _ | sharedUnfold _ _ _ _ _ | «mut» _ _ _ =>
    simp [Val.canTakeImmBor, Val.outerLoanShr?]
  | pair _ _ _ ih₀ ih₁ =>
    simp [Val.canTakeImmBor, Val.outerLoanShr?, ih₀.1, ih₁.1]

private theorem projOutput_countBorrowMut_eq_zero_of_canUnfoldShared {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v A)
    (hunf : τ.canUnfoldShared = Bool.true) (ℓ : Loan) : v.countBorrowMut ℓ = 0 := by
  induction h with
  | symbolic _ _ | symProj _ _ _ _ _ | shared _ _ _ _ _ | sharedUnfold _ _ _ _ _ => rfl
  | «mut» _ _ _ => simp [Ty.canUnfoldShared] at hunf
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp [Val.countBorrowMut, ih₀ hunf.1, ih₁ hunf.2]

private theorem projOutput_pair_wf_counts_aux {regions : List RegionVar}
    {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val × List AbsProj}
    (hsym_disj : ∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ) →
      v₁.containsSym σ = Bool.false ∧ ¬ AbsMap.containsSym A₁ σ)
    (hloan_disj : ∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ) →
      v₁.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₁ ℓ)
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
    have hz_As : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMap.containsSym A σ →
        (regions.map fun r => listSumCnt (Val.countSym σ) (A r).1).sum = 0 := fun hnot =>
      list_sum_eq_zero_iff.mpr fun _ hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact countSym_eq_zero_of_containsSym_false (Bool.eq_false_iff.mpr fun h => hnot ⟨r, .inl ⟨w, hw, h⟩⟩)
    by_cases hc : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ
    · have hd := hsym_disj σ hc
      have h0_v := countSym_eq_zero_of_containsSym_false hd.1
      have h0_A := hz_As hd.2
      have := hsym₀ σ; omega
    · have hv0 := countSym_eq_zero_of_containsSym_false (Bool.eq_false_iff.mpr fun h => hc (.inl h))
      have hA0 := hz_As (fun h => hc (.inr h))
      have := hsym₁ σ; omega
  · obtain ⟨hlm₀, hls₀, hbm₀, hmix₀, τ₀_c, hbb₀, hbbA₀, hbl₀⟩ := hl₀ ℓ
    obtain ⟨hlm₁, hls₁, hbm₁, hmix₁, τ₁_c, hbb₁, hbbA₁, hbl₁⟩ := hl₁ ℓ
    have hz_A : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMap.containsLoan A ℓ →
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
    by_cases hc : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ
    · have hd := hloan_disj ℓ hc
      have hv1 := hz_v hd.1
      have hA1_lm := hz_A hd.2 (Val.countLoanMut ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
      have hA1_ls := hz_A hd.2 (Val.countLoanShr ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
      have hA1_bb := hz_A hd.2 (Val.badBorrowShrResTy ℓ τ₀_c) fun w hw => by
        have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₀_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
      have hA1_bl := hz_A hd.2 (Val.badLoanShrTy ℓ τ₀_c) fun w hw => by
        have := Val.badLoanShrTy_le_countLoanShr ℓ τ₀_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.1; omega
      refine ⟨by rw [hsumA, hA1_lm]; omega, by rw [hsumA, hA1_ls]; omega,
        by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ ≤ 1; rw [hv1.1]; omega,
        fun hp => ?_, τ₀_c, by change v₀.badBorrowShrResTy ℓ τ₀_c + v₁.badBorrowShrResTy ℓ τ₀_c = 0; rw [hbb₀, hv1.2 τ₀_c],
        by rw [hsumA, hbbA₀, hA1_bb], by rw [hsumA, hbl₀, hA1_bl]⟩
      rw [hsumA, hA1_ls, Nat.add_zero] at hp
      exact ⟨by rw [hsumA, (hmix₀ hp).1, hA1_lm], by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ = 0; rw [(hmix₀ hp).2, hv1.1]⟩
    · have hv0 := hz_v (Bool.eq_false_iff.mpr fun h => hc (.inl h))
      have hnA0 : ¬ AbsMap.containsLoan A₀ ℓ := fun h => hc (.inr h)
      have hA0_lm := hz_A hnA0 (Val.countLoanMut ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
      have hA0_ls := hz_A hnA0 (Val.countLoanShr ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
      have hA0_bb := hz_A hnA0 (Val.badBorrowShrResTy ℓ τ₁_c) fun w hw => by
        have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₁_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
      have hA0_bl := hz_A hnA0 (Val.badLoanShrTy ℓ τ₁_c) fun w hw => by
        have := Val.badLoanShrTy_le_countLoanShr ℓ τ₁_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.1; omega
      refine ⟨by rw [hsumA, hA0_lm]; omega, by rw [hsumA, hA0_ls]; omega,
        by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ ≤ 1; rw [hv0.1]; omega,
        fun hp => ?_, τ₁_c, by change v₀.badBorrowShrResTy ℓ τ₁_c + v₁.badBorrowShrResTy ℓ τ₁_c = 0; rw [hv0.2 τ₁_c, hbb₁],
        by rw [hsumA, hA0_bb, hbbA₁], by rw [hsumA, hA0_bl, hbl₁]⟩
      rw [hsumA, hA0_ls, Nat.zero_add] at hp
      exact ⟨by rw [hsumA, hA0_lm, (hmix₁ hp).1], by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ = 0; rw [hv0.1, (hmix₁ hp).2]⟩

private theorem projOutputNested_wf_counts {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputNested Ω τ v A P → ∀ {regions : List RegionVar}, regions.Nodup →
      (v.noStackedLoanShr = Bool.true ∧ v.isEnvVal = Bool.true ∧ v.badLoanShrClean = 0 ∧
        (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
        (∀ ℓ, v.countLoanShr ℓ = 0 ∧ v.countLoanMut ℓ = 0 ∧
          (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A r).1).sum = 0)) ∧
      (∀ σ, v.countSym σ + (regions.map fun r => listSumCnt (Val.countSym σ) (A r).1).sum ≤ 1) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1).sum ≤ 1 ∧
        (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1).sum ≤ 1 ∧
        v.countBorrowMut ℓ ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1).sum →
          (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1).sum = 0 ∧
          v.countBorrowMut ℓ = 0) ∧
        ∃ τ_c, v.badBorrowShrResTy ℓ τ_c = 0 ∧
          (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A r).1).sum = 0 ∧
          (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A r).1).sum = 0) := by
  intro τ v A P h regions hnd
  have hz0 : ∀ f : Val → Nat, (regions.map fun _ => listSumCnt f ([] : List Val)).sum = 0 :=
    fun f => list_sum_eq_zero_iff.mpr fun _ hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
  induction h with
  | base hp =>
    induction hp with
    | symbolic _ _ =>
      refine ⟨⟨rfl, rfl, rfl, (by nofun), fun _ => ⟨rfl, rfl, hz0 _⟩⟩,
        fun σ => by rw [hz0]; simp only [Val.countSym, Nat.add_zero]; split <;> omega,
        fun ℓ => ⟨by rw [hz0]; omega, by rw [hz0]; omega, by simp [Val.countBorrowMut],
          fun hp => by rw [hz0] at hp; omega, .unit, rfl, hz0 _, hz0 _⟩⟩
    | @symProj τ₀ σ₀ _ _ _ _ _ =>
      have hite : ∀ f : Val → Nat, (regions.map fun r => listSumCnt f
          ((if τ₀.containsRegion r then ([], [AbsProj.projLoans σ₀ τ₀ [r]]) else ([], [])).1)).sum = 0 :=
        fun f => list_sum_eq_zero_iff.mpr fun _ hn => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn; cases τ₀.containsRegion r <;> rfl
      refine ⟨⟨rfl, rfl, rfl, fun r w hw => by cases hcr : τ₀.containsRegion r <;> simp [hcr] at hw,
        fun _ => ⟨rfl, rfl, hite _⟩⟩,
        fun σ => by rw [hite]; by_cases h : σ == σ₀ <;> simp [Val.countSym, h],
        fun ℓ => ⟨by rw [hite]; omega, by rw [hite]; omega, by simp [Val.countBorrowMut],
          fun hp => by rw [hite] at hp; omega, .unit, rfl, hite _, hite _⟩⟩
    | @«mut» ρ₀ τ₀ σ₀ ℓ₀ _ _ _ =>
      refine ⟨⟨rfl, rfl, rfl, fun r w hw => by by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
        fun ℓ => ⟨rfl, rfl, list_sum_ite_eq_zero_ns rfl⟩⟩,
        fun σ => by rw [list_sum_ite_eq_zero_ns (f := Val.countSym σ) rfl]; by_cases h : σ == σ₀ <;> simp [Val.countSym, h],
        fun ℓ => ⟨list_sum_ite_le_one_ns hnd (by by_cases hl : ℓ == ℓ₀ <;> simp [Val.countLoanMut, hl]),
          by rw [list_sum_ite_eq_zero_ns (f := Val.countLoanShr ℓ) rfl]; omega,
          by by_cases hl : ℓ == ℓ₀ <;> simp [Val.countBorrowMut, hl],
          fun hp => by rw [list_sum_ite_eq_zero_ns (f := Val.countLoanShr ℓ) rfl] at hp; omega,
          .unit, by simp [Val.badBorrowShrResTy],
          list_sum_ite_eq_zero_ns (f := Val.badBorrowShrResTy ℓ .unit) rfl,
          list_sum_ite_eq_zero_ns (f := Val.badLoanShrTy ℓ .unit) rfl⟩⟩
    | @shared ρ₀ τ₀ σ₀ ℓ₀ _ _ _ _ _ =>
      have hmk_clean : (Val.mkSym σ₀ τ₀).badLoanShrClean = 0 := by cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.badLoanShrClean]
      have hmk_ns : (Val.mkSym σ₀ τ₀).noStackedLoanShr = Bool.true := by cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.noStackedLoanShr]
      have hmk_clm : ∀ ℓ, (Val.mkSym σ₀ τ₀).countLoanMut ℓ = 0 := fun ℓ => by cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.countLoanMut]
      have hmk_cbm : ∀ ℓ, (Val.mkSym σ₀ τ₀).countBorrowMut ℓ = 0 := fun ℓ => by cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.countBorrowMut]
      have hmk_cls : ∀ ℓ, (Val.mkSym σ₀ τ₀).countLoanShr ℓ = 0 := fun ℓ => by cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.countLoanShr]
      have hmk_sym : ∀ σ, (Val.mkSym σ₀ τ₀).countSym σ ≤ 1 := fun σ => by
        cases htb : τ₀.hasBorrows <;> by_cases hs : σ == σ₀ <;> simp [Val.mkSym, htb, Val.countSym, hs]
      have hmk_bb : ∀ ℓ τ_r, (Val.mkSym σ₀ τ₀).badBorrowShrResTy ℓ τ_r = 0 := fun ℓ τ_r => by
        cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.badBorrowShrResTy]
      have hmk_bl : ∀ ℓ τ_r, (Val.mkSym σ₀ τ₀).badLoanShrTy ℓ τ_r = 0 := fun ℓ τ_r => by
        cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.badLoanShrTy]
      have hmk_ty : (Val.mkSym σ₀ τ₀).ty = τ₀ := by cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.ty]
      refine ⟨⟨rfl, rfl, rfl, fun r w hw => by
          by_cases hr : r == ρ₀
          · simp only [hr, ↓reduceIte, List.mem_singleton] at hw; subst hw
            cases htb : τ₀.hasBorrows <;>
              simp [Val.mkSym, htb, Val.noStackedLoanShr, Val.outerLoanShr?, Val.badInShared, Val.badLoanShrClean]
          · simp [hr] at hw,
        fun ℓ => ⟨rfl, rfl, list_sum_ite_eq_zero_ns (by simp [Val.countBorrowMut, hmk_cbm])⟩⟩,
        fun σ => by
          simp only [Val.countSym, Nat.zero_add]
          exact list_sum_ite_le_one_ns hnd (by simp [Val.countSym, hmk_sym σ]),
        fun ℓ => ⟨by rw [list_sum_ite_eq_zero_ns (by simp [Val.countLoanMut, hmk_clm])]; omega,
          list_sum_ite_le_one_ns hnd (by by_cases hl : ℓ == ℓ₀ <;> simp [Val.countLoanShr, hl, hmk_cls]),
          by simp [Val.countBorrowMut],
          fun _ => ⟨list_sum_ite_eq_zero_ns (by simp [Val.countLoanMut, hmk_clm]), by simp [Val.countBorrowMut]⟩,
          τ₀, by by_cases hl : ℓ == ℓ₀ <;> simp [Val.badBorrowShrResTy, hl, EqUpToRegions.refl],
          list_sum_ite_eq_zero_ns (by simp [Val.badBorrowShrResTy, hmk_bb]),
          list_sum_ite_eq_zero_ns (by by_cases hl : ℓ == ℓ₀ <;> simp [Val.badLoanShrTy, hl, hmk_ty, EqUpToRegions.refl, hmk_bl])⟩⟩
    | @sharedUnfold ρ₀ τ₀ ℓ₀ v_in A_in hbor hunf hfreshLoan hinner hdisjLoan ih =>
      obtain ⟨⟨hns_in, hev_in, hcl_in, hAw_in, hz_in⟩, hsym_in, hl_in⟩ := ih
      obtain ⟨himm_in, houter_in⟩ := projOutput_canTakeImmBor_and_outerLoanShr hinner
      have hls_ns : (Val.loanShr ℓ₀ v_in).noStackedLoanShr = Bool.true := by
        simp [Val.noStackedLoanShr, houter_in, hns_in]
      have hls_cl : (Val.loanShr ℓ₀ v_in).badLoanShrClean = 0 := by
        simp [Val.badLoanShrClean, Val.badInShared_eq_zero_iff_canTakeImmBor.mpr himm_in, hcl_in]
      have hty_in : EqUpToRegions v_in.ty τ₀ := ProjOutput.ty_eqUpToRegions hinner
      have hsumA : ∀ f : Val → Nat,
          (regions.map fun r => listSumCnt f ((if r == ρ₀ then [.loanShr ℓ₀ v_in] else []) ++ (A_in r).1)).sum =
          (regions.map fun r => listSumCnt f (if r == ρ₀ then [.loanShr ℓ₀ v_in] else [])).sum +
          (regions.map fun r => listSumCnt f (A_in r).1).sum := fun f => by
        simp only [fun r => listSumCnt_append f (if r == ρ₀ then [.loanShr ℓ₀ v_in] else []) (A_in r).1, list_sum_add_ns]
      have hite_le : ∀ {f : Val → Nat}, f (.loanShr ℓ₀ v_in) ≤ 1 →
          (regions.map fun r => listSumCnt f (if r == ρ₀ then [.loanShr ℓ₀ v_in] else [])).sum ≤ 1 := fun hf =>
        list_sum_ite_le_one_ns hnd (by simpa [listSumCnt] using hf)
      have hite_eq0 : ∀ {f : Val → Nat}, f (.loanShr ℓ₀ v_in) = 0 →
          (regions.map fun r => listSumCnt f (if r == ρ₀ then [.loanShr ℓ₀ v_in] else [])).sum = 0 := fun hf =>
        list_sum_ite_eq_zero_ns (by simpa [listSumCnt] using hf)
      have hz_A : ∀ {ℓ : Loan}, ¬ AbsMap.containsLoan A_in ℓ →
          ∀ f : Val → Nat, (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
          (regions.map fun r => listSumCnt f (A_in r).1).sum = 0 := fun hnot f hf =>
        list_sum_eq_zero_iff.mpr fun _ hn => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
          exact list_sum_eq_zero_iff.mpr fun _ hm => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
            exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, .inl ⟨w, hw, hc⟩⟩)
      refine ⟨⟨rfl, rfl, rfl, fun r w hw => ?_, fun ℓ => ⟨rfl, rfl, ?_⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
      · rcases List.mem_append.mp hw with hw_hd | hw_tl
        · by_cases hr : r == ρ₀
          · simp only [hr, ↓reduceIte, List.mem_singleton] at hw_hd; subst hw_hd
            exact ⟨hls_ns, hls_cl⟩
          · simp [hr] at hw_hd
        · exact hAw_in r w hw_tl
      · have hcbm : (Val.loanShr ℓ₀ v_in).countBorrowMut ℓ = 0 :=
          projOutput_countBorrowMut_eq_zero_of_canUnfoldShared hinner hunf ℓ
        rw [hsumA, hite_eq0 hcbm, (hz_in ℓ).2.2]
      · simp only [Val.countSym, Nat.zero_add, hsumA]
        by_cases hvs : v_in.countSym σ = 0
        · have h1 : (Val.loanShr ℓ₀ v_in).countSym σ = 0 := by simpa [Val.countSym] using hvs
          rw [hite_eq0 h1]; have := hsym_in σ; omega
        · have := hsym_in σ
          have h1 : (Val.loanShr ℓ₀ v_in).countSym σ ≤ 1 := by simp [Val.countSym]; omega
          have := hite_le h1; omega
      · have hlm : (regions.map fun r => listSumCnt (Val.countLoanMut ℓ)
            ((if r == ρ₀ then [.loanShr ℓ₀ v_in] else []) ++ (A_in r).1)).sum ≤ 1 := by
          rw [hsumA, hite_eq0 (by simp [Val.countLoanMut, (hz_in ℓ).2.1])]; have := (hl_in ℓ).1; omega
        have hls_le : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ)
            ((if r == ρ₀ then [.loanShr ℓ₀ v_in] else []) ++ (A_in r).1)).sum ≤ 1 := by
          rw [hsumA]
          by_cases hℓ : ℓ == ℓ₀
          · have hℓ' : ℓ = ℓ₀ := beq_iff_eq.mp hℓ
            subst hℓ'
            have hA_ls := hz_A hdisjLoan.2 (Val.countLoanShr ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
            have h1 := hite_le (f := Val.countLoanShr ℓ) (by simp [Val.countLoanShr, (hz_in ℓ).1])
            omega
          · have h1 := hite_eq0 (f := Val.countLoanShr ℓ) (by simp [Val.countLoanShr, hℓ, (hz_in ℓ).1])
            have := (hl_in ℓ).2.1; omega
        refine ⟨hlm, hls_le, by simp [Val.countBorrowMut], fun hp => ?_, ?_⟩
        · refine ⟨?_, by simp [Val.countBorrowMut]⟩
          rw [hsumA, hite_eq0 (by simp [Val.countLoanMut, (hz_in ℓ).2.1]), Nat.zero_add]
          by_cases hℓ : ℓ == ℓ₀
          · have hℓ' : ℓ = ℓ₀ := beq_iff_eq.mp hℓ
            subst hℓ'
            exact hz_A hdisjLoan.2 (Val.countLoanMut ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
          · rw [hsumA, hite_eq0 (by simp [Val.countLoanShr, hℓ, (hz_in ℓ).1]), Nat.zero_add] at hp
            exact ((hl_in ℓ).2.2.2.1 hp).1
        · by_cases hℓ : ℓ == ℓ₀
          · have hℓ' : ℓ = ℓ₀ := beq_iff_eq.mp hℓ
            subst hℓ'
            have hbb_in : v_in.badBorrowShrResTy ℓ τ₀ = 0 := by
              have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₀ v_in
              have := (val_counts_zero_of_containsLoan_false hdisjLoan.1).2.2.2; omega
            have hbl_in' : v_in.badLoanShrTy ℓ τ₀ = 0 := by
              have := Val.badLoanShrTy_le_countLoanShr ℓ τ₀ v_in
              have := (hz_in ℓ).1; omega
            have hA_bb := hz_A hdisjLoan.2 (Val.badBorrowShrResTy ℓ τ₀) fun w hw => by
              have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₀ w
              have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
            have hA_bl := hz_A hdisjLoan.2 (Val.badLoanShrTy ℓ τ₀) fun w hw => by
              have := Val.badLoanShrTy_le_countLoanShr ℓ τ₀ w
              have := (val_counts_zero_of_containsLoan_false hw).2.1; omega
            refine ⟨τ₀, by simp [Val.badBorrowShrResTy, EqUpToRegions.refl], ?_, ?_⟩
            · rw [hsumA, hite_eq0 (by simp [Val.badBorrowShrResTy, hbb_in]), hA_bb]
            · rw [hsumA, hite_eq0 (by simp [Val.badLoanShrTy, hty_in, hbl_in']), hA_bl]
          · obtain ⟨_, _, _, _, τ_c, hbb_in, hbbA_in, hbl_in⟩ := hl_in ℓ
            have hbl_ls : v_in.badLoanShrTy ℓ τ_c = 0 := by
              have := Val.badLoanShrTy_le_countLoanShr ℓ τ_c v_in
              have := (hz_in ℓ).1; omega
            refine ⟨τ_c, by simp [Val.badBorrowShrResTy, hℓ], ?_, ?_⟩
            · rw [hsumA, hite_eq0 (by simp [Val.badBorrowShrResTy, hbb_in]), hbbA_in]
            · rw [hsumA, hite_eq0 (by simp [Val.badLoanShrTy, hℓ, hbl_ls]), hbl_in]
    | @pair _ _ _ _ _ _ _ _ hdisj ih₀ ih₁ =>
      exact projOutput_pair_wf_counts_aux hdisj.1 hdisj.2 ih₀ ih₁
  | @pair _ _ _ _ _ _ _ _ _ _ hdisj ih₀ ih₁ =>
    exact projOutput_pair_wf_counts_aux
      (fun σ hc => ⟨(hdisj.1 σ (hc.imp id .inl)).1, (hdisj.1 σ (hc.imp id .inl)).2.1⟩)
      (fun ℓ hc => ⟨(hdisj.2 ℓ (hc.imp id .inl)).1, (hdisj.2 ℓ (hc.imp id .inl)).2.1⟩)
      ih₀ ih₁
  | @refMutNested ρ' τ_in ℓ₀ σ₀ _ _ _ _ _ _ =>
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => by by_cases hr : r == ρ' <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
      fun ℓ => ⟨rfl, rfl, list_sum_ite_eq_zero_ns rfl⟩⟩,
      fun σ => by rw [list_sum_ite_eq_zero_ns (f := Val.countSym σ) rfl]; by_cases h : σ == σ₀ <;> simp [Val.countSym, h],
      fun ℓ => ⟨list_sum_ite_le_one_ns hnd (by by_cases hl : ℓ == ℓ₀ <;> simp [Val.countLoanMut, hl]),
        by rw [list_sum_ite_eq_zero_ns (f := Val.countLoanShr ℓ) rfl]; omega,
        by by_cases hl : ℓ == ℓ₀ <;> simp [Val.countBorrowMut, hl],
        fun hp => by rw [list_sum_ite_eq_zero_ns (f := Val.countLoanShr ℓ) rfl] at hp; omega,
        .unit, by simp [Val.badBorrowShrResTy],
        list_sum_ite_eq_zero_ns (f := Val.badBorrowShrResTy ℓ .unit) rfl,
        list_sum_ite_eq_zero_ns (f := Val.badLoanShrTy ℓ .unit) rfl⟩⟩

private theorem projOutputNestedList_wf_counts {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputNestedList Ω τs vs A P) {regions : List RegionVar} (hnd : regions.Nodup) :
    ((∀ v ∈ vs, v.noStackedLoanShr = Bool.true ∧ v.isEnvVal = Bool.true ∧ v.badLoanShrClean = 0) ∧
      (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ ℓ, listSumCnt (Val.countLoanShr ℓ) vs = 0 ∧ listSumCnt (Val.countLoanMut ℓ) vs = 0 ∧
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
        (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A r).1).sum = 0) := by
  induction h with
  | nil =>
    have hz0 : ∀ f : Val → Nat, (regions.map fun _ => listSumCnt f ([] : List Val)).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun _ hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
    refine ⟨⟨by nofun, by nofun, fun _ => ⟨rfl, rfl, hz0 _⟩⟩, fun _ => by rw [hz0]; simp [listSumCnt], fun _ => ?_⟩
    exact ⟨by rw [hz0]; omega, by rw [hz0]; omega, by simp [listSumCnt],
      fun hp => by rw [hz0] at hp; omega, .unit, rfl, hz0 _, hz0 _⟩
  | @cons τ₀ τs₀ v₀ vs₁ A₀ A₁ P₀ P₁ h₀ _ hdisj ih₁ =>
    obtain ⟨⟨hns₀, hev₀, hcl₀, hAw₀, hz₀⟩, hsym₀, hl₀⟩ := projOutputNested_wf_counts h₀ hnd
    obtain ⟨⟨hv₁_all, hAw₁, hz₁⟩, hsym₁, hl₁⟩ := ih₁
    have hsumA : ∀ f : Val → Nat,
        (regions.map fun r => listSumCnt f ((A₀ r).1 ++ (A₁ r).1)).sum =
        (regions.map fun r => listSumCnt f (A₀ r).1).sum + (regions.map fun r => listSumCnt f (A₁ r).1).sum :=
      fun f => by simp only [fun r => listSumCnt_append f (A₀ r).1 (A₁ r).1, list_sum_add_ns]
    have hsumV : ∀ f : Val → Nat, listSumCnt f (v₀ :: vs₁) = f v₀ + listSumCnt f vs₁ :=
      fun f => by simp [listSumCnt]
    refine ⟨⟨fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ ⟨hns₀, hev₀, hcl₀⟩) (hv₁_all v),
      fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
      fun ℓ => ⟨by rw [hsumV, (hz₀ ℓ).1, (hz₁ ℓ).1], by rw [hsumV, (hz₀ ℓ).2.1, (hz₁ ℓ).2.1],
        by rw [hsumA, (hz₀ ℓ).2.2, (hz₁ ℓ).2.2]⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
    · rw [hsumV, hsumA]
      have hz_As : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMap.containsSym A σ →
          (regions.map fun r => listSumCnt (Val.countSym σ) (A r).1).sum = 0 := fun hnot =>
        list_sum_eq_zero_iff.mpr fun _ hn => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
          exact list_sum_eq_zero_iff.mpr fun _ hm => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
            exact countSym_eq_zero_of_containsSym_false (Bool.eq_false_iff.mpr fun h => hnot ⟨r, .inl ⟨w, hw, h⟩⟩)
      by_cases hc : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ
      · have hd := hdisj.1 σ (hc.imp id .inl)
        have hv1 : listSumCnt (Val.countSym σ) vs₁ = 0 := list_sum_eq_zero_iff.mpr fun _ hn => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
          exact countSym_eq_zero_of_containsSym_false (Bool.eq_false_iff.mpr fun h => by
            have := List.any_eq_false.mp hd.1 w hw; simp [h] at this)
        have hA1 := hz_As hd.2.1; have := hsym₀ σ; omega
      · have hv0 := countSym_eq_zero_of_containsSym_false (Bool.eq_false_iff.mpr fun h => hc (.inl h))
        have hA0 := hz_As (fun h => hc (.inr h)); have := hsym₁ σ; omega
    · obtain ⟨hlm₀, hls₀, hbm₀, hmix₀, τ₀_c, hbb₀, hbbA₀, hbl₀⟩ := hl₀ ℓ
      obtain ⟨hlm₁, hls₁, hbm₁, hmix₁, τ₁_c, hbb₁, hbbA₁, hbl₁⟩ := hl₁ ℓ
      have hz_A : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMap.containsLoan A ℓ →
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
      have hz_vs : (vs₁.any fun v => v.containsLoan ℓ) = Bool.false →
          ∀ f : Val → Nat, (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) → listSumCnt f vs₁ = 0 :=
        fun hnot f hf => list_sum_eq_zero_iff.mpr fun _ hn => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
          exact hf w (Bool.eq_false_iff.mpr fun hc => by have h := List.any_eq_false.mp hnot w hw; simp [hc] at h)
      by_cases hc : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ
      · have hd := hdisj.2 ℓ (hc.imp id .inl)
        have hvs_bm := hz_vs hd.1 (Val.countBorrowMut ℓ) fun _ hw => (hz_v hw).1
        have hvs_bb := hz_vs hd.1 (Val.badBorrowShrResTy ℓ τ₀_c) fun _ hw => (hz_v hw).2 τ₀_c
        have hA1_lm := hz_A hd.2.1 (Val.countLoanMut ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
        have hA1_ls := hz_A hd.2.1 (Val.countLoanShr ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
        have hA1_bb := hz_A hd.2.1 (Val.badBorrowShrResTy ℓ τ₀_c) fun w hw => by
          have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₀_c w
          have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
        have hA1_bl := hz_A hd.2.1 (Val.badLoanShrTy ℓ τ₀_c) fun w hw => by
          have := Val.badLoanShrTy_le_countLoanShr ℓ τ₀_c w
          have := (val_counts_zero_of_containsLoan_false hw).2.1; omega
        refine ⟨by rw [hsumA, hA1_lm]; omega, by rw [hsumA, hA1_ls]; omega,
          by rw [hsumV, hvs_bm]; omega, fun hp => ?_,
          τ₀_c, by rw [hsumV, hbb₀, hvs_bb], by rw [hsumA, hbbA₀, hA1_bb], by rw [hsumA, hbl₀, hA1_bl]⟩
        rw [hsumA, hA1_ls, Nat.add_zero] at hp
        exact ⟨by rw [hsumA, (hmix₀ hp).1, hA1_lm], by rw [hsumV, (hmix₀ hp).2, hvs_bm]⟩
      · have hv0 := hz_v (Bool.eq_false_iff.mpr fun h => hc (.inl h))
        have hnA0 : ¬ AbsMap.containsLoan A₀ ℓ := fun h => hc (.inr h)
        have hA0_lm := hz_A hnA0 (Val.countLoanMut ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
        have hA0_ls := hz_A hnA0 (Val.countLoanShr ℓ) fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
        have hA0_bb := hz_A hnA0 (Val.badBorrowShrResTy ℓ τ₁_c) fun w hw => by
          have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₁_c w
          have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
        have hA0_bl := hz_A hnA0 (Val.badLoanShrTy ℓ τ₁_c) fun w hw => by
          have := Val.badLoanShrTy_le_countLoanShr ℓ τ₁_c w
          have := (val_counts_zero_of_containsLoan_false hw).2.1; omega
        refine ⟨by rw [hsumA, hA0_lm]; omega, by rw [hsumA, hA0_ls]; omega,
          by rw [hsumV, hv0.1]; omega, fun hp => ?_,
          τ₁_c, by rw [hsumV, hv0.2 τ₁_c, hbb₁], by rw [hsumA, hA0_bb, hbbA₁], by rw [hsumA, hA0_bl, hbl₁]⟩
        rw [hsumA, hA0_ls, Nat.zero_add] at hp
        exact ⟨by rw [hsumA, hA0_lm, (hmix₁ hp).1], by rw [hsumV, hv0.1, (hmix₁ hp).2]⟩

private theorem initExtern_pair_wf_counts_aux {regions : List RegionVar}
    {A₀ A₁ : RegionVar → List Val × List AbsProj}
    (hdisj : DisjAbsLoan A₀ A₁)
    (hc₀ : (∀ r w, w ∈ (A₀ r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A₀ r).1).sum = 0) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum = 0 ∧
        (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum = 0 ∧
        (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A₀ r).1).sum ≤ 1 ∧
        ∃ τ_e, (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_e) (A₀ r).1).sum = 0))
    (hc₁ : (∀ r w, w ∈ (A₁ r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A₁ r).1).sum = 0) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum = 0 ∧
        (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum = 0 ∧
        (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A₁ r).1).sum ≤ 1 ∧
        ∃ τ_e, (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_e) (A₁ r).1).sum = 0)) :
    (∀ r w, w ∈ (A₀ r).1 ++ (A₁ r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
    (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) ((A₀ r).1 ++ (A₁ r).1)).sum = 0) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum = 0 ∧
      (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum = 0 ∧
      (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1 ∧
      ∃ τ_e, (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_e) ((A₀ r).1 ++ (A₁ r).1)).sum = 0) := by
  obtain ⟨hAw₀, hsym₀, hl₀⟩ := hc₀
  obtain ⟨hAw₁, hsym₁, hl₁⟩ := hc₁
  have hsumA : ∀ f : Val → Nat,
      (regions.map fun r => listSumCnt f ((A₀ r).1 ++ (A₁ r).1)).sum =
      (regions.map fun r => listSumCnt f (A₀ r).1).sum + (regions.map fun r => listSumCnt f (A₁ r).1).sum :=
    fun f => by simp only [fun r => listSumCnt_append f (A₀ r).1 (A₁ r).1, list_sum_add_ns]
  refine ⟨fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
    fun σ => by rw [hsumA, hsym₀ σ, hsym₁ σ], fun ℓ => ?_⟩
  obtain ⟨hlm₀, hls₀, hbm₀, τ₀_e, hbb₀⟩ := hl₀ ℓ
  obtain ⟨hlm₁, hls₁, hbm₁, τ₁_e, hbb₁⟩ := hl₁ ℓ
  have hz_abs : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMap.containsLoan A ℓ →
      ∀ f : Val → Nat, (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
      (regions.map fun r => listSumCnt f (A r).1).sum = 0 := fun hnot f hf =>
    list_sum_eq_zero_iff.mpr fun _ hn => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
      exact list_sum_eq_zero_iff.mpr fun _ hm => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, .inl ⟨w, hw, hc⟩⟩)
  have hz_bm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countBorrowMut ℓ = 0 :=
    fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1
  have hz_bb : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badBorrowShrResTy ℓ τ_r = 0 := fun τ_r w hw => by
    have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w
    have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
  by_cases hc₀ : AbsMap.containsLoan A₀ ℓ
  · have hA₁_nl := hdisj ℓ hc₀
    exact ⟨by rw [hsumA, hlm₀, hlm₁], by rw [hsumA, hls₀, hls₁],
      by rw [hsumA, hz_abs hA₁_nl _ hz_bm]; omega, τ₀_e, by rw [hsumA, hbb₀, hz_abs hA₁_nl _ (hz_bb τ₀_e)]⟩
  · exact ⟨by rw [hsumA, hlm₀, hlm₁], by rw [hsumA, hls₀, hls₁],
      by rw [hsumA, hz_abs hc₀ _ hz_bm]; omega, τ₁_e, by rw [hsumA, hz_abs hc₀ _ (hz_bb τ₁_e), hbb₁]⟩

private theorem initExternNested_wf_counts {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternNested Ω τ A P → ∀ {regions : List RegionVar}, regions.Nodup →
      (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A r).1).sum = 0) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1).sum = 0 ∧
        (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1).sum = 0 ∧
        (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A r).1).sum ≤ 1 ∧
        ∃ τ_e, (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_e) (A r).1).sum = 0) := by
  intro τ A P h regions hnd
  have hz0 : ∀ f : Val → Nat, (regions.map fun _ => listSumCnt f ([] : List Val)).sum = 0 :=
    fun f => list_sum_eq_zero_iff.mpr fun _ hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
  induction h with
  | base he =>
    induction he with
    | symbolic _ =>
      exact ⟨by nofun, fun _ => hz0 _, fun _ => ⟨hz0 _, hz0 _, by rw [hz0]; omega, .unit, hz0 _⟩⟩
    | @symProj τ₀ σ_ext _ _ _ _ _ =>
      have hite : ∀ f : Val → Nat, (regions.map fun r => listSumCnt f
          ((if τ₀.containsRegion r then ([], [AbsProj.projBorrows σ_ext τ₀ [r]]) else ([], [])).1)).sum = 0 :=
        fun f => list_sum_eq_zero_iff.mpr fun _ hn => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn; cases τ₀.containsRegion r <;> rfl
      exact ⟨fun r w hw => by cases hcr : τ₀.containsRegion r <;> simp [hcr] at hw,
        fun _ => hite _, fun _ => ⟨hite _, hite _, by rw [hite]; omega, .unit, hite _⟩⟩
    | @shared ρ₀ τ₀ ℓ₀ _ _ | @sharedOpaque ρ₀ τ₀ ℓ₀ _ _ _ _ _ =>
      refine ⟨fun r w hw => by by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
        fun _ => list_sum_ite_fst_eq_zero_ns rfl, fun ℓ => ⟨list_sum_ite_fst_eq_zero_ns rfl, list_sum_ite_fst_eq_zero_ns rfl,
          by rw [list_sum_ite_fst_eq_zero_ns rfl]; omega, τ₀,
          list_sum_ite_fst_eq_zero_ns (by by_cases hl : ℓ == ℓ₀ <;> simp [Val.badBorrowShrResTy, hl, EqUpToRegions.refl])⟩⟩
    | @sharedUnfold ρ₀ τ₀ ℓ₀ A_in _ _ _ _ hdisjLoan ih =>
      let A₀ : RegionVar → List Val × List AbsProj := fun r => (if r == ρ₀ then [Val.borrowShr ℓ₀ τ₀] else [], [])
      have h0 : (∀ r w, w ∈ (A₀ r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
          (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A₀ r).1).sum = 0) ∧
          (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum = 0 ∧
            (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum = 0 ∧
            (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A₀ r).1).sum ≤ 1 ∧
            ∃ τ_e, (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_e) (A₀ r).1).sum = 0) :=
        ⟨fun r w hw => by dsimp only [A₀] at hw; by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
          fun _ => list_sum_ite_eq_zero_ns rfl, fun ℓ => ⟨list_sum_ite_eq_zero_ns rfl, list_sum_ite_eq_zero_ns rfl,
            by rw [list_sum_ite_eq_zero_ns (f := Val.countBorrowMut ℓ) rfl]; omega, τ₀,
            list_sum_ite_eq_zero_ns (by by_cases hl : ℓ == ℓ₀ <;> simp [Val.badBorrowShrResTy, hl, EqUpToRegions.refl])⟩⟩
      have hdisj : DisjAbsLoan A₀ A_in := by
        intro ℓ hc
        obtain ⟨r, ⟨w, hw, hwc⟩ | ⟨p, hp, _⟩⟩ := hc
        · dsimp only [A₀] at hw
          by_cases hr : r == ρ₀
          · simp only [hr, ↓reduceIte, List.mem_singleton] at hw; subst hw
            simp only [Val.containsLoan, beq_iff_eq] at hwc; subst hwc; exact hdisjLoan
          · simp [hr] at hw
        · cases hp
      exact initExtern_pair_wf_counts_aux hdisj h0 ih
    | @«mut» ρ₀ τ₀ ℓ₀ _ _ =>
      refine ⟨fun r w hw => by by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
        fun _ => list_sum_ite_fst_eq_zero_ns rfl, fun ℓ => ⟨list_sum_ite_fst_eq_zero_ns rfl, list_sum_ite_fst_eq_zero_ns rfl,
          list_sum_ite_fst_le_one_ns hnd (by by_cases hl : ℓ == ℓ₀ <;> simp [Val.countBorrowMut, hl]), .unit,
          list_sum_ite_fst_eq_zero_ns (by simp [Val.badBorrowShrResTy])⟩⟩
    | @pair _ _ _ _ _ _ hdisj _ ih₀ ih₁ =>
      exact initExtern_pair_wf_counts_aux hdisj ih₀ ih₁
  | @pair _ _ _ _ _ _ _ _ hdisj _ ih₀ ih₁ =>
    exact initExtern_pair_wf_counts_aux (fun ℓ h => (hdisj ℓ (.inl h)).1) ih₀ ih₁
  | @refMutNested ρ' τ_in ℓ₀ _ _ _ _ _ _ _ =>
    refine ⟨fun r w hw => by by_cases hr : r == ρ' <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
      fun _ => list_sum_ite_eq_zero_ns rfl, fun ℓ => ⟨list_sum_ite_eq_zero_ns rfl, list_sum_ite_eq_zero_ns rfl,
        list_sum_ite_le_one_ns hnd (by by_cases hl : ℓ == ℓ₀ <;> simp [Val.countBorrowMut, hl]), .unit,
        list_sum_ite_eq_zero_ns (by simp [Val.badBorrowShrResTy])⟩⟩

private theorem initExternNestedList_wf_counts {Ω : State} {τs : List Ty}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : InitExternNestedList Ω τs A P) {regions : List RegionVar} (hnd : regions.Nodup) :
    (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
    (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A r).1).sum = 0) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1).sum = 0 ∧
      (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1).sum = 0 ∧
      (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A r).1).sum ≤ 1 ∧
      ∃ τ_e, (regions.map fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_e) (A r).1).sum = 0) := by
  induction h with
  | nil =>
    have hz0 : ∀ f : Val → Nat, (regions.map fun _ => listSumCnt f ([] : List Val)).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun _ hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
    exact ⟨by nofun, fun _ => hz0 _, fun _ => ⟨hz0 _, hz0 _, by rw [hz0]; omega, .unit, hz0 _⟩⟩
  | @cons τ₀ τs₀ A₀ A₁ P₀ P₁ h₀ _ hdisj _ ih₁ =>
    exact initExtern_pair_wf_counts_aux (fun ℓ h => (hdisj ℓ (.inl h)).1)
      (initExternNested_wf_counts h₀ hnd) ih₁

theorem projOutputNestedList_symB_facts {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputNestedList Ω τs vs A P) :
    (∀ v ∈ vs, ∀ σ τ, valContainsSymBWithTy v σ τ = Bool.true → τ.noRefInRef = Bool.true) ∧
    (∀ r w σ τ, w ∈ (A r).1 → valContainsSymBWithTy w σ τ = Bool.true → τ.noRefInRef = Bool.true) ∧
    (∀ r σ τ R, AbsProj.projLoans σ τ R ∈ (A r).2 →
      ∃ v ∈ vs, valContainsSymBWithTy v σ τ = Bool.true) := by
  have go1 : ∀ {τ' v' A' P'}, ProjOutputNested Ω τ' v' A' P' →
      (∀ σ τ, valContainsSymBWithTy v' σ τ = Bool.true → τ.noRefInRef = Bool.true) ∧
      (∀ r w σ τ, w ∈ (A' r).1 → valContainsSymBWithTy w σ τ = Bool.true → τ.noRefInRef = Bool.true) ∧
      (∀ r σ τ R, AbsProj.projLoans σ τ R ∈ (A' r).2 → valContainsSymBWithTy v' σ τ = Bool.true) := by
    intro τ' v' A' P' hp
    induction hp with
    | base h_b =>
      induction h_b with
      | symbolic _ _ | «mut» _ _ _ =>
        exact ⟨fun _ _ hc => by simp [valContainsSymBWithTy] at hc,
          fun r w _ _ hw hc => by dsimp only at hw; (try split at hw) <;> simp_all [valContainsSymBWithTy],
          fun r _ _ _ hp => by dsimp only at hp; (try split at hp) <;> cases hp⟩
      | @shared ρ₀ τ₀ σ₀ _ _ _ _ hnr _ =>
        refine ⟨fun _ _ hc => by simp [valContainsSymBWithTy] at hc, fun r w σ τ hw hc => ?_,
          fun r _ _ _ hp => by by_cases hr : r == ρ₀ <;> simp at hp⟩
        by_cases hr : r == ρ₀
        · simp only [hr, ↓reduceIte, List.mem_singleton] at hw; subst hw
          cases htb : τ₀.hasBorrows
          · simp [valContainsSymBWithTy, Val.mkSym, htb] at hc
          · simp only [valContainsSymBWithTy, Val.mkSym, htb, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
            exact hc.2 ▸ hnr
        · simp [hr] at hw
      | @sharedUnfold ρ₀ _ ℓ₀ v_in A_in _ hunf _ hinner _ ih =>
        have hp_nil := ProjOutput.projs_eq_nil_of_canUnfoldShared hinner hunf
        refine ⟨fun _ _ hc => by simp [valContainsSymBWithTy] at hc, fun r w σ τ hw hc => ?_,
          fun r _ _ _ hp => by rw [hp_nil r] at hp; cases hp⟩
        rcases List.mem_append.mp hw with hw0 | hw1
        · by_cases hr : r == ρ₀
          · simp only [hr, ↓reduceIte, List.mem_singleton] at hw0; subst hw0
            exact ih.1 σ τ (by simpa [valContainsSymBWithTy] using hc)
          · simp [hr] at hw0
        · exact ih.2.1 r w σ τ hw1 hc
      | @symProj τ₀ σ₀ _ _ _ _ hnr =>
        refine ⟨fun σ τ hc => ?_, fun r w _ _ hw _ => by cases hcr : τ₀.containsRegion r <;> simp [hcr] at hw,
          fun r σ τ R hp => ?_⟩
        · simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2 ▸ hnr
        · cases hcr : τ₀.containsRegion r <;> simp only [hcr, Bool.false_eq_true, ↓reduceIte,
            List.mem_singleton, List.not_mem_nil] at hp
          cases hp; simp [valContainsSymBWithTy]
      | pair _ _ _ ih₀ ih₁ =>
        exact ⟨fun σ τ hc => (Bool.or_eq_true _ _ ▸ hc).elim (ih₀.1 σ τ) (ih₁.1 σ τ),
          fun r w σ τ hw hc => (List.mem_append.mp hw).elim (fun h => ih₀.2.1 r w σ τ h hc) (fun h => ih₁.2.1 r w σ τ h hc),
          fun r σ τ R hp => (List.mem_append.mp hp).elim
            (fun h => by simp [valContainsSymBWithTy, ih₀.2.2 r σ τ R h])
            (fun h => by simp [valContainsSymBWithTy, ih₁.2.2 r σ τ R h])⟩
    | pair _ _ _ ih₀ ih₁ =>
      exact ⟨fun σ τ hc => (Bool.or_eq_true _ _ ▸ hc).elim (ih₀.1 σ τ) (ih₁.1 σ τ),
        fun r w σ τ hw hc => (List.mem_append.mp hw).elim (fun h => ih₀.2.1 r w σ τ h hc) (fun h => ih₁.2.1 r w σ τ h hc),
        fun r σ τ R hp => (List.mem_append.mp hp).elim
          (fun h => by simp [valContainsSymBWithTy, ih₀.2.2 r σ τ R h])
          (fun h => by simp [valContainsSymBWithTy, ih₁.2.2 r σ τ R h])⟩
    | @refMutNested ρ' τ_in _ σ _ _ _ _ _ hnr =>
      refine ⟨fun σ' τ hc => ?_, fun r w _ _ hw hc => by by_cases hr : r == ρ' <;> simp_all [valContainsSymBWithTy],
        fun r σ' τ R hp => ?_⟩
      · simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2 ▸ hnr
      · cases hcr : τ_in.containsRegion r <;> simp only [hcr, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton, List.not_mem_nil] at hp
        cases hp; simp [valContainsSymBWithTy]
  induction h with
  | nil => exact ⟨by nofun, by nofun, by nofun⟩
  | cons h₀ _ _ ih =>
    have g := go1 h₀
    exact ⟨fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ g.1) (ih.1 v),
      fun r w σ τ hw hc => (List.mem_append.mp hw).elim (fun h => g.2.1 r w σ τ h hc) (fun h => ih.2.1 r w σ τ h hc),
      fun r σ τ R hp => (List.mem_append.mp hp).elim
        (fun h => ⟨_, .head _, g.2.2 r σ τ R h⟩)
        (fun h => let ⟨v, hv, hc⟩ := ih.2.2 r σ τ R h; ⟨v, .tail _ hv, hc⟩)⟩

theorem initExternNestedList_projBorrows_mem_allRegions {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    (hext : InitExternNestedList Ω τs A_ext P_ext) {r : RegionVar} {σ : SymId} {τ' : Ty} {R : List RegionVar}
    (hp : AbsProj.projBorrows σ τ' R ∈ (A_ext r).2) : ∃ τ ∈ τs, r ∈ τ.allRegions := by
  have go1 : ∀ {τ₀ A₀ P₀}, InitExternNested Ω τ₀ A₀ P₀ →
      AbsProj.projBorrows σ τ' R ∈ (A₀ r).2 → r ∈ τ₀.allRegions := by
    intro τ₀ A₀ P₀ h hpb
    induction h with
    | base hb =>
      induction hb with
      | symbolic _ => cases hpb
      | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ =>
        dsimp only at hpb; split at hpb <;> cases hpb
      | @sharedUnfold ρ₀ _ _ _ _ _ _ _ _ ih => exact List.mem_cons_of_mem ρ₀ (ih hpb)
      | @symProj τ₁ _ _ _ _ _ _ =>
        dsimp only at hpb
        cases hcr : τ₁.containsRegion r <;> simp [hcr] at hpb
        exact Ty.mem_allRegions_of_containsRegion hcr
      | pair _ _ _ _ ih₀ ih₁ =>
        exact (List.mem_append.mp hpb).elim (fun h => List.mem_append_left _ (ih₀ h))
          (fun h => List.mem_append_right _ (ih₁ h))
    | pair _ _ _ _ ih₀ ih₁ =>
      exact (List.mem_append.mp hpb).elim (fun h => List.mem_append_left _ (ih₀ h))
        (fun h => List.mem_append_right _ (ih₁ h))
    | @refMutNested ρ' τ_in _ _ _ _ _ _ _ _ =>
      dsimp only at hpb
      cases hcr : τ_in.containsRegion r <;> simp [hcr] at hpb
      simp only [Ty.allRegions]; exact .tail _ (Ty.mem_allRegions_of_containsRegion hcr)
  induction hext with
  | nil => cases hp
  | cons h₀ _ _ _ ih =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ⟨_, .head _, go1 h₀ hp₀⟩
    · obtain ⟨τ, hτ, hr⟩ := ih hp₁; exact ⟨τ, .tail _ hτ, hr⟩

theorem buildNestedAbsList_mem_main {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId} {outerOf : RegionVar → List RegionVar}
    {pProjs : RegionVar → List AbsProj}
    {mVals : RegionVar → List Val} {mProjs : RegionVar → List AbsProj}
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false)
    {ρ : RegionVar} (hρ : ρ ∈ regions) :
    ∃ id_m wa edges,
      { absId := id_m, regions := [ρ], vals := mVals ρ, projs := mProjs ρ, waitsOn := wa,
        edgeOutTys := edges, noPureShr := noPureShr : RegionAbs } ∈
        buildNestedAbsList regions nestedInner absIds pipeIds outerOf (fun _ => []) pProjs mVals mProjs
          pipeChildTys outerEdgeTys noPureShr := by
  dsimp only [buildNestedAbsList]
  by_cases hni : ρ ∈ nestedInner
  · exact ⟨(lookupRegionAbsId? (absIds.zip regions) ρ).getD 0,
      [(lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0], [],
      List.mem_flatMap.mpr ⟨ρ, hρ, by simp [hni]⟩⟩
  · exact ⟨(lookupRegionAbsId? (absIds.zip regions) ρ).getD 0, [],
      (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
        (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in),
      List.mem_flatMap.mpr ⟨ρ, hρ, by simp [hni]⟩⟩

private theorem zip_nodup_cnt_le_ns {cnt : Val → Nat} {xs : List Var} {vs : List Val}
    (hnd : xs.Nodup) :
    ∀ {x₁ x₂ : Var} {v₁ v₂ : Val},
      (x₁, v₁) ∈ xs.zip vs → (x₂, v₂) ∈ xs.zip vs →
      cnt v₁ ≤ listSumCnt cnt vs ∧ (x₁ ≠ x₂ → cnt v₁ + cnt v₂ ≤ listSumCnt cnt vs) := by
  induction xs generalizing vs with
  | nil => intro x₁ x₂ v₁ v₂ hm₁; simp at hm₁
  | cons y ys ih =>
    cases vs with
    | nil => intro x₁ x₂ v₁ v₂ hm₁; simp at hm₁
    | cons u us =>
      rw [List.nodup_cons] at hnd
      intro x₁ x₂ v₁ v₂ hm₁ hm₂
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm₁ hm₂
      have hsum : listSumCnt cnt (u :: us) = cnt u + listSumCnt cnt us := by
        dsimp only [listSumCnt]; simp [List.map_cons, List.sum_cons]
      rw [hsum]
      rcases hm₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases hm₂ with ⟨rfl, rfl⟩ | h₂
      · exact ⟨by omega, fun hne => absurd rfl hne⟩
      · have hle₂ := (ih hnd.2 h₂ h₂).1; exact ⟨by omega, fun _ => by omega⟩
      · have hle₁ := (ih hnd.2 h₁ h₁).1; exact ⟨by omega, fun _ => by omega⟩
      · have := ih hnd.2 h₁ h₂; exact ⟨by omega, fun hne => by have := this.2 hne; omega⟩

private theorem initSymState_env_lookup_cases_ns {fd : FunDecl} {paramVals : List Val} {A_in : List RegionAbs}
    (_hnd : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    {id : Ident} {v : Val} (hg : (fd.initSymState paramVals A_in) id = some v) :
    (∃ τ, v = .bot τ) ∨ ∃ x, id = .var x ∧ (x, v) ∈ (fd.params.map Prod.fst).zip paramVals := by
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

private theorem amo_and_zero_helpers_ns {fd : FunDecl} {paramVals : List Val} {A_in : List RegionAbs}
    (hnd_vars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup) :
    (∀ cnt : Val → Nat, (∀ τ, cnt (.bot τ) = 0) →
      listSumCnt cnt paramVals + absSumCnt cnt (fd.initSymState paramVals A_in).abs ≤ 1 →
      AtMostOneOf cnt (fd.initSymState paramVals A_in)) ∧
    (∀ cnt : Val → Nat, (∀ τ, cnt (.bot τ) = 0) →
      listSumCnt cnt paramVals = 0 → absSumCnt cnt (fd.initSymState paramVals A_in).abs = 0 →
      IsZeroOf cnt (fd.initSymState paramVals A_in)) := by
  have hnd_p : (fd.params.map Prod.fst).Nodup := by
    simp only [List.nodup_cons, List.nodup_append] at hnd_vars; exact hnd_vars.2.1
  refine ⟨fun cnt hbot hsum => ⟨?_, ?_, by omega, ?_⟩, fun cnt hbot hvp habs => ⟨?_, habs⟩⟩
  · intro id v hg
    rcases initSymState_env_lookup_cases_ns hnd_vars hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · rw [hbot]; omega
    · have := (zip_nodup_cnt_le_ns (cnt := cnt) hnd_p hm hm).1; omega
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    rcases initSymState_env_lookup_cases_ns hnd_vars h₁ with ⟨τ, rfl⟩ | ⟨x₁, rfl, hm₁⟩
    · rw [hbot] at hp₁; omega
    · rcases initSymState_env_lookup_cases_ns hnd_vars h₂ with ⟨τ, rfl⟩ | ⟨x₂, rfl, hm₂⟩
      · exact hbot τ
      · have := (zip_nodup_cnt_le_ns (cnt := cnt) hnd_p hm₁ hm₂).2 (fun h => hne (congrArg Ident.var h)); omega
  · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
    rcases initSymState_env_lookup_cases_ns hnd_vars hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · rw [hbot] at hp; omega
    · have := (zip_nodup_cnt_le_ns (cnt := cnt) hnd_p hm hm).1; omega
  · intro id v hg
    rcases initSymState_env_lookup_cases_ns hnd_vars hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · exact hbot τ
    · have := (zip_nodup_cnt_le_ns (cnt := cnt) hnd_p hm hm).1; omega

theorem InitSym.outlives_eq_nil {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSym fd absIds A_ext paramVals Ω₀) :
    fd.outlives = [] := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ _ _ hout _ _ _ => exact hout
  | mkNested _ _ _ _ _ _ _ _ _ _ _ _ _ hout _ _ _ => exact hout

theorem InitSym.partialWF_and_loanShr_of_mkNested {fd : FunDecl} {absIds pipeIds : List AbsId}
    {staticId : AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs}
    (_hne : fd.nestedInnerRegions ≠ []) (_hself : hasSelfNestedMut fd.params fd.retTy = Bool.false)
    (hlenAbs : absIds.length = fd.regions.length) (hlenPipe : pipeIds.length = fd.nestedInnerRegions.length)
    (hnodupAbs : (absIds ++ pipeIds).Nodup)
    (hext : InitExternNestedList State.empty (fd.params.map Prod.snd) A_ext P_ext)
    (hparams : ProjOutputNestedList State.empty (fd.params.map Prod.snd) paramVals A_out_params P_out_params)
    (hdisjExtParams : ∀ ℓ, (AbsMap.containsLoan A_ext ℓ ∨ PipeProjMap.containsLoan P_ext ℓ) →
      (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧
        ¬ AbsMap.containsLoan A_out_params ℓ ∧ ¬ PipeProjMap.containsLoan P_out_params ℓ)
    (_hdisjExtParamsSym : ∀ σ, (AbsMap.containsSym A_ext σ ∨ PipeProjMap.containsSym P_ext σ) →
      (paramVals.any (fun v => v.containsSym σ)) = Bool.false ∧
        ¬ AbsMap.containsSym A_out_params σ ∧ ¬ PipeProjMap.containsSym P_out_params σ)
    (hA_in : A_in = buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
      fd.outerRegionsOfInner (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    (hnodupRegions : fd.regions.Nodup)
    (_hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false) :
    PartialStateWF (fd.initSymState paramVals A_in) ∧
      (fd.initSymState paramVals A_in).UniqueLoanShr ∧
      (fd.initSymState paramVals A_in).LoanShrClean := by
  have hnd_all : (staticRegion :: fd.regions).Nodup :=
    nodup_static_cons_regions hnodupRegions hnoStaticReg
  obtain ⟨amo, zero⟩ := amo_and_zero_helpers_ns (A_in := A_in) hnodupVars
  obtain ⟨⟨hv_all, hAp_w, hz_p⟩, hsym_p, hl_p⟩ := projOutputNestedList_wf_counts hparams hnd_all
  obtain ⟨hAe_w, hsym_e, hl_e⟩ := initExternNestedList_wf_counts hext hnodupRegions
  have habs_cnt : ∀ cnt : Val → Nat,
      absSumCnt cnt (fd.initSymState paramVals A_in).abs =
      (fd.regions.map fun r => listSumCnt cnt (A_ext r).1).sum +
      ((staticRegion :: fd.regions).map fun r => listSumCnt cnt (A_out_params r).1).sum := by
    intro cnt
    rw [FunDecl.initSymState_abs, hA_in, absSumCnt_append, absSumCnt_mkStaticOutAbs_static,
      buildNestedAbsList_absSumCnt]
    simp only [fun r => listSumCnt_append cnt (A_ext r).1 (A_out_params r).1, list_sum_add_ns,
      List.map_cons, List.sum_cons]
    omega
  have hz_abs_rs : ∀ (rs : List RegionVar) {A : RegionVar → List Val × List AbsProj} {ℓ : Loan},
      ¬ AbsMap.containsLoan A ℓ →
      ∀ f : Val → Nat, (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
      (rs.map fun r => listSumCnt f (A r).1).sum = 0 := fun rs {_ _} hnot f hf =>
    list_sum_eq_zero_iff.mpr fun _ hn => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
      exact list_sum_eq_zero_iff.mpr fun _ hm => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, .inl ⟨w, hw, hc⟩⟩)
  have hz_vs : ∀ {ℓ : Loan}, (paramVals.any fun v => v.containsLoan ℓ) = Bool.false →
      ∀ f : Val → Nat, (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) → listSumCnt f paramVals = 0 :=
    fun hnot f hf => list_sum_eq_zero_iff.mpr fun _ hn => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
      exact hf w (Bool.eq_false_iff.mpr fun hc => by have h := List.any_eq_false.mp hnot w hw; simp [hc] at h)
  have hall : (fd.initSymState paramVals A_in).AllUniqueAbs := by
    unfold State.AllUniqueAbs
    rw [FunDecl.initSymState_abs, hA_in]
    refine nodup_absId_append_mkStaticOutAbs ?_ ?_
    · exact (buildNestedAbsList_nodup_absId fd.regions fd.nestedInnerRegions absIds pipeIds
        fd.outerRegionsOfInner (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
        (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
        hnodupRegions (fun _ h => (List.mem_filter.mp h).1) (hnodupRegions.filter _)
        hlenAbs hlenPipe hnodupAbs (fun _ => []) (fun _ _ => [])
        (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)).1
    · intro A hA heq
      have hmemA := buildNestedAbsList_absId_mem (pipeChildTys := fun _ => [])
        (outerEdgeTys := fun _ _ => [])
        (noPureShr := fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
        hlenAbs hlenPipe hnodupAbs hnodupRegions (hnodupRegions.filter _) hA
      exact hstaticDisj (heq ▸ hmemA)
  refine ⟨⟨hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- NoMixedLoans
    intro ℓ hshr
    have ls_pos : ∀ u : Val, u.containsLoanShr ℓ = Bool.true → 1 ≤ u.countLoanShr ℓ := by
      intro u hu; induction u with
      | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        simp [Val.containsLoanShr] at hu
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
        simpa [Val.containsLoanShr, Val.countLoanShr] using ih hu
      | pair _ _ ih₀ ih₁ =>
        simp only [Val.containsLoanShr, Val.countLoanShr, Bool.or_eq_true] at hu ⊢
        exact hu.elim (fun h => Nat.le_trans (ih₀ h) (Nat.le_add_right _ _)) (fun h => Nat.le_trans (ih₁ h) (Nat.le_add_left _ _))
      | loanShr ℓ' u ih =>
        simp only [Val.containsLoanShr, Val.countLoanShr, Bool.or_eq_true] at hu ⊢
        exact hu.elim (fun h => by simp [h]) (fun h => Nat.le_trans (ih h) (Nat.le_add_left _ _))
    have hpos : 1 ≤ ((staticRegion :: fd.regions).map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out_params r).1).sum := by
      have h1 : 1 ≤ listSumCnt (Val.countLoanShr ℓ) paramVals +
          absSumCnt (Val.countLoanShr ℓ) (fd.initSymState paramVals A_in).abs := by
        rcases hshr with ⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩
        · rcases initSymState_env_lookup_cases_ns hnodupVars hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
          · simp [Val.containsLoanShr] at hc
          · have hle := (zip_nodup_cnt_le_ns (cnt := Val.countLoanShr ℓ) (by
              have h := hnodupVars; simp only [List.nodup_cons, List.nodup_append] at h; exact h.2.1) hm hm).1
            have := ls_pos v hc; omega
        · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
          have := ls_pos w hwc
          have := listSumCnt_mem_le_ns (f := Val.countLoanShr ℓ) hw
          have := absSumCnt_mem_le_ns (f := Val.countLoanShr ℓ) hA; omega
      rw [(hz_p ℓ).1, habs_cnt, (hl_e ℓ).2.1] at h1; omega
    have hne_ext : ¬ AbsMap.containsLoan A_ext ℓ := fun hc_ext => by
      have h0 := hz_abs_rs (staticRegion :: fd.regions) (hdisjExtParams ℓ (.inl hc_ext)).2.1 (Val.countLoanShr ℓ)
        (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1)
      omega
    obtain ⟨hlm_z, hbm_z⟩ := (hl_p ℓ).2.2.2.1 hpos
    have hbe_z := hz_abs_rs fd.regions hne_ext (Val.countBorrowMut ℓ) (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1)
    have hz_lm := zero _ (fun _ => rfl) (hz_p ℓ).2.1 (by rw [habs_cnt, (hl_e ℓ).1, hlm_z])
    have hz_bm := zero _ (fun _ => rfl) hbm_z (by rw [habs_cnt, hbe_z, (hz_p ℓ).2.2])
    refine ⟨?_, ?_⟩
    · rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
      · have := Val.containsLoanMut_iff_countLoanMut_pos.mp hc; have := hz_lm.1 id v hg; omega
      · have h1 := RegionAbs.containsLoanMut_iff_countLoanMut_pos.mp hc
        change 1 ≤ listSumCnt (Val.countLoanMut ℓ) A.vals at h1
        have := absSumCnt_mem_le_ns (f := Val.countLoanMut ℓ) hA; have := hz_lm.2; omega
    · rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
      · have := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hc; have := hz_bm.1 id v hg; omega
      · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
        have := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hwc
        have := listSumCnt_mem_le_ns (f := Val.countBorrowMut ℓ) hw
        have := absSumCnt_mem_le_ns (f := Val.countBorrowMut ℓ) hA
        have := hz_bm.2; omega
  · intro σ; rw [atMostOneSym_iff]
    exact amo _ (fun _ => rfl) (by rw [habs_cnt, hsym_e σ]; have := hsym_p σ; omega)
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact amo _ (fun _ => rfl) (by rw [(hz_p ℓ).2.1, habs_cnt, (hl_e ℓ).1]; have := (hl_p ℓ).1; omega)
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    refine amo _ (fun _ => rfl) ?_
    rw [habs_cnt, (hz_p ℓ).2.2, Nat.add_zero]
    by_cases hc_e : AbsMap.containsLoan A_ext ℓ
    · rw [hz_vs (hdisjExtParams ℓ (.inl hc_e)).1 _ (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1), Nat.zero_add]
      exact (hl_e ℓ).2.2.1
    · rw [hz_abs_rs fd.regions hc_e _ (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1), Nat.add_zero]
      exact (hl_p ℓ).2.2.1
  · refine ⟨fun id v hg => ?_, fun A hA w hw => ?_⟩
    · rcases initSymState_env_lookup_cases_ns hnodupVars hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
      · rfl
      · exact (hv_all v (List.of_mem_zip hm).2).1
    · rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · rcases buildNestedAbsList_mem_cases hAm with ⟨_, _, _, _, he, _⟩ | ⟨r, _, _, hv, _⟩
        · rw [he] at hw; cases hw
        · rw [hv] at hw; exact (List.mem_append.mp hw).elim (fun h => (hAe_w r w h).1) (fun h => (hAp_w r w h).1)
      · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
        exact (hAp_w staticRegion w hw).1
  · intro id v hg
    rcases initSymState_env_lookup_cases_ns hnodupVars hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
    · rfl
    · exact (hv_all v (List.of_mem_zip hm).2).2.1
  · intro ℓ
    obtain ⟨_, _, _, _, τ_c, hbb_p, hbbA_p, hbl_p⟩ := hl_p ℓ
    obtain ⟨hlm_e, hls_e, _, τ_e, hbb_e⟩ := hl_e ℓ
    have hbl_e_any : ∀ τ_r, (fd.regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_r) (A_ext r).1).sum = 0 :=
      fun τ_r => list_sum_eq_zero_iff.mpr fun _ hn => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          have := Val.badLoanShrTy_le_countLoanShr ℓ τ_r w
          have hrz : listSumCnt (Val.countLoanShr ℓ) (A_ext r).1 = 0 :=
            list_sum_eq_zero_iff.mp hls_e _ (List.mem_map_of_mem hr)
          have := list_sum_eq_zero_iff.mp hrz _ (List.mem_map_of_mem hw); omega
    have hbl_v_any : ∀ τ_r, listSumCnt (Val.badLoanShrTy ℓ τ_r) paramVals = 0 := fun τ_r =>
      list_sum_eq_zero_iff.mpr fun _ hn => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
        have := Val.badLoanShrTy_le_countLoanShr ℓ τ_r w
        have := list_sum_eq_zero_iff.mp (hz_p ℓ).1 _ (List.mem_map_of_mem hw); omega
    by_cases hc_e : AbsMap.containsLoan A_ext ℓ
    · obtain ⟨hvs_nl, hAp_nl, _⟩ := hdisjExtParams ℓ (.inl hc_e)
      refine ⟨τ_e, zero _ (fun _ => rfl) (hbl_v_any τ_e) ?_, zero _ (fun _ => rfl) ?_ ?_⟩
      · rw [habs_cnt, hbl_e_any τ_e, hz_abs_rs (staticRegion :: fd.regions) hAp_nl _ (fun w hw => by
          have := Val.badLoanShrTy_le_countLoanShr ℓ τ_e w
          have := (val_counts_zero_of_containsLoan_false hw).2.1; omega)]
      · exact hz_vs hvs_nl _ (fun w hw => by
          have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_e w
          have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega)
      · rw [habs_cnt, hbb_e, hz_abs_rs (staticRegion :: fd.regions) hAp_nl _ (fun w hw => by
          have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_e w
          have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega)]
    · refine ⟨τ_c, zero _ (fun _ => rfl) (hbl_v_any τ_c) (by rw [habs_cnt, hbl_e_any τ_c, hbl_p]),
        zero _ (fun _ => rfl) hbb_p ?_⟩
      rw [habs_cnt, hz_abs_rs fd.regions hc_e (Val.badBorrowShrResTy ℓ τ_c) (fun w hw => by
        have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_c w
        have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega), hbbA_p]
  · intro ℓ
    exact amo _ (fun _ => rfl) (by rw [(hz_p ℓ).1, habs_cnt, (hl_e ℓ).2.1]; have := (hl_p ℓ).2.1; omega)
  · refine zero _ (fun _ => rfl)
      (list_sum_eq_zero_iff.mpr fun _ hn => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn; exact (hv_all w hw).2.2) ?_
    rw [habs_cnt]
    have h1 : (fd.regions.map fun r => listSumCnt Val.badLoanShrClean (A_ext r).1).sum = 0 :=
      list_sum_eq_zero_iff.mpr fun _ hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact (hAe_w r w hw).2
    have h2 : ((staticRegion :: fd.regions).map fun r => listSumCnt Val.badLoanShrClean (A_out_params r).1).sum = 0 :=
      list_sum_eq_zero_iff.mpr fun _ hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact (hAp_w r w hw).2
    rw [h1, h2]
end InitNestedWF
end LeanDev.LLBCSharp.IrisWP
