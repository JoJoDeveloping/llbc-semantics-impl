import LeanDev.LinkedProg
import LeanDev.LinkedProgNested

/-!
# Lifting Stage 1a `ExternFun` & `ExternFnBodySound` to Stage 1b `LinkedProgNested`

Provides zero-reproof lifting of any flat Stage 1a external function (`ef.isFlatWF = Bool.true`)
and its Stage 1a `ExternFnBodySound` proof into Stage 1b `ExternFunNested` /
`ExternFnBodySoundNested`:
1. `ExternFun.toNested` and `ExternFun.toNested_wellFormed` (under `ef.WellFormed` and
   `ef.isFlatWF = Bool.true`).
2. `LinkedProgNested.toFlatSubProg`: builds a flat `LinkedProg Eff` sharing `lp.adtEnv`
   definitionally, supporting both singleton subprograms (`safeFuns := []`, for leaf externs)
   and callback-containing flat subprograms (`safeFuns := lp.safeFuns`, e.g. `spawn_unit`).
3. `externFnBodySound_toNested_of_sub` and `externFnBodySound_toNested_leaf`: lifts any
   `ExternFnBodySound` on a flat subprogram to `ExternFnBodySoundNested` on `lp`.
-/

namespace LeanDev

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode

/-! ## 1. `ExternFun.toNested` & `WellFormed` -/

/-- Lift a Stage 1a `ExternFun Eff` to a Stage 1b `ExternFunNested Eff` with identical
    signature, `PL` declaration, and ITree semantic stub. -/
def ExternFun.toNested {Eff : LeanDev.ITree.Effect} (ef : ExternFun Eff) :
    ExternFunNested Eff :=
  { sig := ef.sig
    plDecl := ef.plDecl
    fSem := ef.fSem }

@[simp] theorem ExternFun.toNested_sig {Eff : LeanDev.ITree.Effect} (ef : ExternFun Eff) :
    ef.toNested.sig = ef.sig := rfl

@[simp] theorem ExternFun.toNested_plDecl {Eff : LeanDev.ITree.Effect} (ef : ExternFun Eff) :
    ef.toNested.plDecl = ef.plDecl := rfl

@[simp] theorem ExternFun.toNested_fSem {Eff : LeanDev.ITree.Effect} (ef : ExternFun Eff) :
    ef.toNested.fSem = ef.fSem := rfl

theorem ExternFun.nestedInnerRegions_nil_of_isFlatWF {Eff : LeanDev.ITree.Effect}
    {ef : ExternFun Eff} (hflat : ef.isFlatWF = Bool.true) :
    ef.sig.toSymbolicStub.nestedInnerRegions = [] := by
  dsimp only [ExternFun.isFlatWF] at hflat
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hflat
  exact hflat.1.1.1

theorem ExternFun.isStage1aFlatSig_of_isFlatWF {Eff : LeanDev.ITree.Effect}
    {ef : ExternFun Eff} (hflat : ef.isFlatWF = Bool.true) :
    ef.sig.toSymbolicStub.isStage1aFlatSig = Bool.true := by
  dsimp only [ExternFun.isFlatWF] at hflat
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hflat
  exact LLBCSharp.IrisWP.isStage1aFlatSig_of_nestedInnerRegions_nil
    hflat.1.1.1 hflat.1.1.2 hflat.1.2 hflat.2

theorem ExternFun.toNested_toSymbolicStub_of_isStage1aFlatSig {Eff : LeanDev.ITree.Effect}
    {ef : ExternFun Eff} (hflat1a : ef.sig.toSymbolicStub.isStage1aFlatSig = Bool.true) :
    ef.toNested.toSymbolicStub = ef.sig.toSymbolicStub := by
  dsimp only [LLBCSharp.FunDecl.isStage1aFlatSig, LLBCSharp.FunDecl.nestedInnerRegionsDag,
    LLBC.FunSig.toSymbolicStub] at hflat1a
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.map_map] at hflat1a
  obtain ⟨hni_dag, hout⟩ := hflat1a
  have hrem : LLBCSharp.inferRemSlotTysFunSig ef.sig = [] := by
    dsimp only [LLBCSharp.inferRemSlotTysFunSig, LLBCSharp.inferRemSlotTysSig]
    rw [show ef.sig.params.map (LLBCSharp.toSymbolicTy ∘ Prod.snd) =
        List.map (Prod.snd ∘ fun (x, τ) => (x, LLBCSharp.toSymbolicTy τ)) ef.sig.params from rfl,
      hni_dag]
    rfl
  have hremE : LLBCSharp.inferRemEdgeSlotTysFunSig ef.sig = [] := by
    dsimp only [LLBCSharp.inferRemEdgeSlotTysFunSig, LLBCSharp.inferRemEdgeSlotTysSig]
    rw [hout]; rfl
  dsimp only [ExternFun.toNested, ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig]
  rw [hrem, hremE]; rfl

private theorem nestedInnerRegionsOf_eq_nestedInnerRegions (fd : LLBCSharp.FunDecl) :
    LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy =
      fd.nestedInnerRegions := by
  dsimp only [LLBCSharp.nestedInnerRegionsOf, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner]
  congr 1; funext ρ; simp only [List.flatMap_map]

theorem ExternFun.funDeclNestedSigWF_of_isFlatWF {Eff : LeanDev.ITree.Effect}
    {ef : ExternFun Eff} (hflat : ef.isFlatWF = Bool.true) :
    funDeclNestedSigWF ef.toNested.toSymbolicStub = Bool.true := by
  have hnest : ef.sig.toSymbolicStub.nestedInnerRegions = [] :=
    ef.nestedInnerRegions_nil_of_isFlatWF hflat
  have hws2 : LLBCSharp.wellShapedNested2Sig ef.sig.toSymbolicStub.regions
      (ef.sig.toSymbolicStub.params.map Prod.snd) ef.sig.toSymbolicStub.retTy = Bool.true :=
    LLBCSharp.IrisWP.wellShapedNested2Sig_of_nestedInnerRegions_nil ef.sig.toSymbolicStub hnest
  have hni_empty : (LLBCSharp.nestedInnerRegionsOf ef.sig.toSymbolicStub.regions
      (ef.sig.toSymbolicStub.params.map Prod.snd) ef.sig.toSymbolicStub.retTy).isEmpty = Bool.true := by
    rw [nestedInnerRegionsOf_eq_nestedInnerRegions, hnest]; rfl
  rw [ef.toNested_toSymbolicStub_of_isStage1aFlatSig (ef.isStage1aFlatSig_of_isFlatWF hflat)]
  dsimp only [ExternFun.isFlatWF] at hflat
  simp only [Bool.and_eq_true] at hflat
  dsimp only [funDeclNestedSigWF]
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨⟨⟨⟨hflat.1.1.2, hws2⟩, hflat.1.2⟩, Or.inl hni_empty⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem ExternFun.toNested_wellFormed {Eff : LeanDev.ITree.Effect} {ef : ExternFun Eff}
    (hwf : ef.WellFormed) (hflat : ef.isFlatWF = Bool.true) :
    ef.toNested.WellFormed :=
  ⟨hwf.1, hwf.2, ef.funDeclNestedSigWF_of_isFlatWF hflat⟩

/-! ## 2. Flat Subprogram Construction & `ExternFnBodySound` Lifting -/

/-- Build a flat `LinkedProg Eff` sharing `lp.adtEnv` and `lp.adtEnv_wf` definitionally. -/
def LinkedProgNested.toFlatSubProg {Eff : LeanDev.ITree.Effect}
    (lp : LinkedProgNested Eff) (externs : List (ExternFun Eff))
    (safeFuns : LLBC.Prog := lp.safeFuns.toLLBCProg)
    (safeFnEnv : LLBCSharp.FnEnv Eff := lp.fnEnv) : LinkedProg Eff :=
  { externFuns := externs
    safeFuns := safeFuns
    safeFnEnv := safeFnEnv
    adtEnv := lp.adtEnv
    adtEnv_wf := lp.adtEnv_wf }

private theorem ownPLProg_of_subset {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {p₁ p₂ : PL.Prog} (hsub : ∀ d ∈ p₁, d ∈ p₂) :
    LLBC.Iris.ownPLProg (GF := GF) p₂ ⊢ LLBC.Iris.ownPLProg (GF := GF) p₁ := by
  induction p₁ with
  | nil =>
    rw [LLBC.Iris.ownPLProg_nil]
    iintro _; ipureintro; trivial
  | cons d rest ih =>
    rw [LLBC.Iris.ownPLProg_cons]
    iintro #H₂
    isplit
    · iapply (LLBC.Iris.ownPLProg_lookup p₂ (hsub d (List.mem_cons_self ..)))
      iexact H₂
    · iapply (ih fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      iexact H₂

private theorem funSpecPre_changeProg {hlc : HasLC} (γt : LLBC.ThreadId) (E : CoPset)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog₁ prog₂ : LLBCSharp.Prog} {fnEnv₁ fnEnv₂ : LLBCSharp.FnEnv Eff}
    (i₁ : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog₁)
    (i₂ : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog₂)
    (hfd_eq : i₁.fd = i₂.fd)
    (hpls : i₁.arg_pls = i₂.arg_pls)
    (hllbcs : i₁.arg_llbcs = i₂.arg_llbcs)
    (hhvs : i₁.arg_hvs = i₂.arg_hvs)
    (hshr : i₁.shrArgs = i₂.shrArgs)
    (hfail : i₁.Φ_fail = i₂.Φ_fail)
    (hpsi : i₁.Ψ_itree = i₂.Ψ_itree)
    (hfnEnv : fnEnv₁ i₁.fnName = fnEnv₂ i₂.fnName) :
    LLBCSharp.IrisWP.funSpecPre γt E fnEnv₁ i₁ =
      LLBCSharp.IrisWP.funSpecPre γt E fnEnv₂ i₂ := by
  unfold LLBCSharp.IrisWP.funSpecPre
  rw [hfd_eq, hllbcs, hhvs, hshr, hfail, hpsi, hpls, hfnEnv]

private theorem funSpecPost_changeProg {hlc : HasLC} (γt : LLBC.ThreadId) (E : CoPset)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog₁ prog₂ : LLBCSharp.Prog}
    (i₁ : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog₁)
    (i₂ : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog₂)
    (hfd_eq : i₁.fd = i₂.fd)
    (hllbcs : i₁.arg_llbcs = i₂.arg_llbcs)
    (hshr : i₁.shrArgs = i₂.shrArgs)
    (hfail : i₁.Φ_fail = i₂.Φ_fail)
    (hpsi : i₁.Ψ_itree = i₂.Ψ_itree) :
    LLBCSharp.IrisWP.funSpecPost γt E i₁ = LLBCSharp.IrisWP.funSpecPost γt E i₂ := by
  funext w
  unfold LLBCSharp.IrisWP.funSpecPost
  cases w with
  | val vs_ret => rw [hfd_eq, hllbcs, hshr, hpsi]
  | eff e =>
    cases e with
    | panic => rw [hfd_eq, hllbcs, hshr, hpsi]
    | abort => rw [hfail]
    | ret | brk _ | cont _ => rfl

/-- Lift `ExternFnBodySound` on a flat subprogram `lp_sub := lp.toFlatSubProg externs safes fnEnv`
    (sharing `lp.adtEnv` definitionally) to `ExternFnBodySoundNested` on `lp` for `ef.toNested`. -/
theorem externFnBodySound_toNested_of_sub {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect}
    {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {lp : LinkedProgNested Eff}
    {externs : List (ExternFun Eff)} {safes : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv Eff}
    {ef : ExternFun Eff}
    (hsub_pl : ∀ d ∈ (lp.toFlatSubProg externs safes fnEnv).toPLProg, d ∈ lp.toPLProg)
    (hflat_sym : ∀ fn fd_s,
      (lp.toFlatSubProg externs safes fnEnv).toSymbolicProg.findFun? fn = some fd_s →
        lp.toSymbolicProg.findFun? fn = some fd_s ∧
        (lp.toFlatSubProg externs safes fnEnv).fnEnv fn = lp.fnEnv fn ∧
        fd_s.isStage1aFlatSig = Bool.true)
    (hef_sub_sym : (lp.toFlatSubProg externs safes fnEnv).toSymbolicProg.findFun? ef.sig.name =
      some ef.sig.toSymbolicStub)
    (hef_sub_sem : (lp.toFlatSubProg externs safes fnEnv).fnEnv ef.sig.name = lp.fnEnv ef.sig.name)
    (hef_flat : ef.sig.toSymbolicStub.isStage1aFlatSig = Bool.true)
    (hsound : ExternFnBodySound st MSpecs (lp.toFlatSubProg externs safes fnEnv) ef) :
    ExternFnBodySoundNested st MSpecs lp ef.toNested := by
  let lp_sub := lp.toFlatSubProg externs safes fnEnv
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  intro γt E hsub
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  intro i hi_fn hi_fd
  rw [ef.toNested_toSymbolicStub_of_isStage1aFlatSig hef_flat] at hi_fd
  iintro #Hprog #HAll Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  ihave #Hprog_sub : LLBC.Iris.ownPLProg lp_sub.toPLProg $$ []
  · iapply (ownPLProg_of_subset hsub_pl) $$ Hprog
  ihave #HAll_sub : □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
      @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
        lp_sub.toSymbolicProg lp_sub.fnEnv) $$ []
  · iintro !> %γt' %E' %hsub'
    letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt' }
    unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.LAllFnSpecs
    iintro %j₀ Hpre_j₀
    obtain ⟨hj_nest, hj_sem, hj_flat⟩ := hflat_sym j₀.fnName j₀.fd j₀.hfd
    let j : LLBCSharp.IrisWP.FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg :=
      ⟨j₀.fnName, j₀.fd, hj_nest, j₀.arg_pls, j₀.arg_llbcs, j₀.arg_hvs, j₀.shrArgs,
        j₀.hlen_pls, j₀.Φ_fail, j₀.Ψ_itree⟩
    have hpre_eq := LLBCSharp.IrisWP.funSpecPreNested_eq_funSpecPre γt' E' lp.fnEnv j hj_flat
    have hpost_eq := LLBCSharp.IrisWP.funSpecPostNested_eq_funSpecPost γt' E' j hj_flat
    have hpre_chg := funSpecPre_changeProg γt' E' (fnEnv₁ := lp_sub.fnEnv) (fnEnv₂ := lp.fnEnv)
      j₀ ⟨j.fnName, j.fd, hj_nest, j.arg_pls, j.arg_llbcs, j.arg_hvs, j.shrArgs,
        j.hlen_pls, j.Φ_fail, j.Ψ_itree⟩
      rfl rfl rfl rfl rfl rfl rfl hj_sem
    have hpost_chg := funSpecPost_changeProg γt' E'
      j₀ ⟨j.fnName, j.fd, hj_nest, j.arg_pls, j.arg_llbcs, j.arg_hvs, j.shrArgs,
        j.hlen_pls, j.Φ_fail, j.Ψ_itree⟩
      rfl rfl rfl rfl rfl
    irevert Hpre_j₀
    rw [hpre_chg, ← hpre_eq, hpost_chg, ← hpost_eq,
      show PL.Iris.Expr.call (LLBCSharp.IrisWP.funSpecFn j₀)
          (PL.Iris.EctxItem.valExprs (LLBCSharp.IrisWP.funSpecArgs j₀)) =
        PL.Iris.Expr.call (LLBCSharp.IrisWP.funSpecFnNested j)
          (PL.Iris.EctxItem.valExprs (LLBCSharp.IrisWP.funSpecArgsNested j)) from rfl]
    iintro Hpre_j
    ihave HAll_γt := HAll $$ %γt' %E' %hsub'
    unfold LLBCSharp.IrisWP.ProgFnSpecsNested LLBC.Iris.LAllFnSpecs
    iapply HAll_γt $$ %j Hpre_j
  let i₀ : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp_sub.toSymbolicProg :=
    ⟨i.fnName, i.fd, (by rw [hi_fn, hi_fd]; exact hef_sub_sym),
      i.arg_pls, i.arg_llbcs, i.arg_hvs, i.shrArgs, i.hlen_pls, i.Φ_fail, i.Ψ_itree⟩
  have hflat_i : i.fd.isStage1aFlatSig = Bool.true := by
    rw [hi_fd]; exact hef_flat
  have hpre_rw : LLBCSharp.IrisWP.funSpecPreBodyNested γt E lp.fnEnv i ⊢
      LLBCSharp.IrisWP.funSpecPreBody γt E lp_sub.fnEnv i₀ := by
    unfold LLBCSharp.IrisWP.funSpecPreBodyNested LLBCSharp.IrisWP.funSpecPreBody
    simp only [hflat_i, ↓reduceIte]
    iintro ⟨%f_sem, %⟨hfn, hl1, hl2, _, htm, hshr⟩, Hargs, Htoks, Hwp⟩
    iexists f_sem
    isplitl []
    · ipureintro
      refine ⟨?_, hl1, hl2, htm, hshr⟩
      change lp_sub.fnEnv i.fnName = some f_sem
      rw [hi_fn, show lp_sub.fnEnv ef.toNested.sig.name = lp.fnEnv ef.toNested.sig.name from hef_sub_sem, ← hi_fn]
      exact hfn
    · iframe Hargs Htoks Hwp
  ihave Hpre₀ := hpre_rw $$ Hpre
  have hpost_eq := LLBCSharp.IrisWP.funSpecPostNested_eq_funSpecPost γt E i hflat_i
  have hpost_chg := funSpecPost_changeProg γt E
    ⟨i.fnName, i.fd, i.hfd, i.arg_pls, i.arg_llbcs, i.arg_hvs, i.shrArgs,
      i.hlen_pls, i.Φ_fail, i.Ψ_itree⟩ i₀ rfl rfl rfl rfl rfl
  dsimp only [ExternFun.toNested_plDecl]
  rw [hpost_eq, hpost_chg]
  have hsound' :
      ⊢@{IProp GF}
        LLBC.Iris.ownPLProg lp_sub.toPLProg -∗
        □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
            @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
              lp_sub.toSymbolicProg lp_sub.fnEnv) -∗
        @LLBCSharp.IrisWP.funSpecPreBody hlc γt E GF _ Eff { mspecs := MSpecs γt }
          lp_sub.toSymbolicProg lp_sub.fnEnv i₀ -∗
        ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
          ⌜paramBlocks.length = i₀.arg_pls.length ∧
            localBlocks'.length = ef.plDecl.locals.length ∧
            (∀ x, calleeEnv x =
              PL.lookupVarBlock
                (ef.plDecl.params.zip paramBlocks ++
                  (ef.plDecl.retVar, retBlock) ::
                    (ef.plDecl.locals.map Prod.fst).zip localBlocks') x)⌝ -∗
          (retBlock ↦sz ef.plDecl.retSz) -∗
          (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
          PL.Iris.ownBlocks (paramBlocks.zip i₀.arg_pls ++
            localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
          LLBC.Iris.LWP γt
            (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
              (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
            st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
              lp_sub.toSymbolicProg i₀) :=
    hsound γt E hsub i₀ hi_fn hi_fd
  iapply hsound' $$ Hprog_sub HAll_sub Hpre₀
    %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks

/-- Convenience specialization of `externFnBodySound_toNested_of_sub` for leaf externs
    (those whose `ExternFnBodySound` proof does not invoke `ProgFnSpecs` or `ownPLProg`
    on other functions, so a singleton subprogram `[ef]` suffices). -/
theorem externFnBodySound_toNested_leaf {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect}
    {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {lp : LinkedProgNested Eff} {ef : ExternFun Eff}
    (hflat : ef.isFlatWF = Bool.true)
    (hmem_pl : ef.plDecl ∈ lp.toPLProg)
    (hef_nest_sym : lp.toSymbolicProg.findFun? ef.sig.name = some ef.sig.toSymbolicStub)
    (hef_nest_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsound : ExternFnBodySound st MSpecs (lp.toFlatSubProg [ef] [] (fun _ => none)) ef) :
    ExternFnBodySoundNested st MSpecs lp ef.toNested := by
  have hef_flat := ef.isStage1aFlatSig_of_isFlatWF hflat
  refine externFnBodySound_toNested_of_sub (lp := lp) (externs := [ef]) (safes := [])
    (fnEnv := fun _ => none) (ef := ef) ?_ ?_ ?_ ?_ hef_flat hsound
  · intro d hd
    simp only [LinkedProgNested.toFlatSubProg, LinkedProg.toPLProg, PL.compileProg,
      List.map_nil, List.map_cons, List.nil_append, List.mem_singleton] at hd
    exact hd ▸ hmem_pl
  · intro fn fd_s hf
    simp only [LinkedProgNested.toFlatSubProg, LinkedProg.toSymbolicProg, LLBCSharp.toSymbolicProg,
      List.map_nil, List.map_cons, List.nil_append, LLBCSharp.Prog.findFun?, List.find?_cons,
      LLBC.FunSig.toSymbolicStub_name] at hf
    cases hbe : (ef.sig.name == fn)
    · simp [hbe] at hf
    · simp only [hbe, Option.some.injEq] at hf
      have hfn : ef.sig.name = fn := beq_iff_eq.mp hbe
      subst hfn hf
      refine ⟨hef_nest_sym, ?_, hef_flat⟩
      change (LinkedProgNested.toFlatSubProg lp [ef] [] (fun _ => none)).fnEnv ef.sig.name = _
      simp only [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, List.find?_cons, beq_self_eq_true]
      exact hef_nest_sem.symm
  · simp only [LinkedProgNested.toFlatSubProg, LinkedProg.toSymbolicProg, LLBCSharp.toSymbolicProg,
      List.map_nil, List.map_cons, List.nil_append, LLBCSharp.Prog.findFun?, List.find?_cons,
      LLBC.FunSig.toSymbolicStub_name, beq_self_eq_true]
  · simp only [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, List.find?_cons, beq_self_eq_true]
    exact hef_nest_sem.symm

private theorem find?_sym_extern_of_mem {Eff : LeanDev.ITree.Effect}
    {efs : List (ExternFunNested Eff)}
    (hnodup : (efs.map (fun ef => ef.sig.name)).Nodup)
    {ef : ExternFunNested Eff} (hmem : ef ∈ efs) :
    (efs.map (·.toSymbolicStub)).find? (fun d => d.name == ef.sig.name) =
      some ef.toSymbolicStub := by
  induction efs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, List.find?_cons, ExternFunNested.toSymbolicStub_name]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : hd.sig.name ≠ ef.sig.name := fun h => hnodup.1 (h ▸ List.mem_map_of_mem htl)
      simp only [beq_false_of_ne hne]
      exact ih hnodup.2 htl

/-- One-liner specialization of `externFnBodySound_toNested_leaf` deriving `hmem_pl`,
    `hef_nest_sym`, and `hef_nest_sem` from `hnodup : (lp.allSigs.map (·.name)).Nodup`
    and `hmem : ef.toNested ∈ lp.externFuns`. -/
theorem externFnBodySound_toNested_leaf_of_mem {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect}
    {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {lp : LinkedProgNested Eff} {ef : ExternFun Eff}
    (hflat : ef.isFlatWF = Bool.true)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : ef.toNested ∈ lp.externFuns)
    (hsound : ExternFnBodySound st MSpecs (lp.toFlatSubProg [ef] [] (fun _ => none)) ef) :
    ExternFnBodySoundNested st MSpecs lp ef.toNested := by
  have hmem_pl : ef.plDecl ∈ lp.toPLProg := by
    change ef.toNested.plDecl ∈ lp.toPLProg
    exact List.mem_append_right _ (List.mem_map_of_mem hmem)
  have hnd_all : (lp.safeFuns.map (fun s => s.decl.name) ++
      lp.externFuns.map (fun e => e.sig.name)).Nodup := by
    simpa [LinkedProgNested.allSigs, List.map_append, List.map_map, Function.comp_def] using hnodup
  have hnd_ext : (lp.externFuns.map (fun e => e.sig.name)).Nodup :=
    (List.nodup_append.mp hnd_all).2.1
  have hdisj : ∀ a ∈ lp.safeFuns.map (fun s => s.decl.name),
      ∀ b ∈ lp.externFuns.map (fun e => e.sig.name), a ≠ b :=
    (List.nodup_append.mp hnd_all).2.2
  have hef_nest_sem : lp.fnEnv ef.sig.name = some ef.fSem :=
    lp.fnEnv_extern hnd_ext hmem
  have hef_nest_sym : lp.toSymbolicProg.findFun? ef.sig.name = some ef.sig.toSymbolicStub := by
    simp only [LinkedProgNested.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append]
    have hnone_safe : lp.safeFuns.toSymbolicProg.find? (fun d => d.name == ef.sig.name) =
        none := by
      have hnot_mem : ef.sig.name ∉ lp.safeFuns.map (fun s => s.decl.name) := by
        intro hm
        have hmem_ext : ef.sig.name ∈ lp.externFuns.map (fun e => e.sig.name) :=
          List.mem_map.mpr ⟨ef.toNested, hmem, rfl⟩
        exact hdisj ef.sig.name hm ef.sig.name hmem_ext rfl
      clear hsound hef_nest_sem hmem_pl hflat hnd_all hnd_ext hdisj
      revert hnot_mem
      induction lp.safeFuns with
      | nil => intro _; rfl
      | cons d ds ih =>
        intro hnot_mem
        simp only [List.map_cons, List.mem_cons, not_or] at hnot_mem
        have hne : d.toSymbolicFunDecl.name ≠ ef.sig.name := fun h => hnot_mem.1 h.symm
        rw [show LLBCSharp.SafeProg.toSymbolicProg (d :: ds) =
            d.toSymbolicFunDecl :: LLBCSharp.SafeProg.toSymbolicProg ds from rfl,
          List.find?_cons, beq_false_of_ne hne]
        exact ih hnot_mem.2
    rw [hnone_safe, Option.none_or,
      ← ef.toNested_toSymbolicStub_of_isStage1aFlatSig (ef.isStage1aFlatSig_of_isFlatWF hflat)]
    exact find?_sym_extern_of_mem hnd_ext hmem
  exact externFnBodySound_toNested_leaf hflat hmem_pl hef_nest_sym hef_nest_sem hsound

end LeanDev
