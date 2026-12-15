import LeanDev.Examples.Lib.SpawnSound
import LeanDev.LinkedProgNested
import LeanDev.LinkedProgNestedLift
import LeanDev.LLBCSharp.Generic.SubstStatic

/-!
# `'static`-Borrowing Detached `spawn` Soundness (`LeanDev/Examples/Lib/SpawnStaticSound.lean`)

Proves Stage 1b/2b `ExternFnBodySoundNested` for `(spawnDetachedExtern cbName τ_Env name).toNested`
directly over `lp : LinkedProgNested SpecE` when `τ_Env` is a `'static` + `Send` environment
type (`(toSymbolicTy τ_Env).staticShapeOk = Bool.true`, `(toSymbolicTy τ_Env).nonStaticRegions = []`,
`τ_Env.isSend = Bool.true`), allowing spawned detached workers to capture `&'static T` (`T : Sync`)
and `&'static mut T` (`T : Send`) borrows with `0` parent backward closures.
-/

namespace LeanDev.LLBC.SpawnLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.UnsafeAutomation
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp (SpecE SpecCall SpecRetShape)
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.Std _root_.Iris.Std.LawfulSet _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-! ## 1. `'static` Shape `Send`/`Sync` Leaf Lemmas & Unfiltered `shrTokMatch_send` -/

/-- Under `StaticTyShape τ` and `τ.isSend = Bool.true`, every `.ref staticRegion U` leaf has
    `U.isSync = Bool.true` and every `.refMut staticRegion U` leaf has `U.isSend = Bool.true`. -/
theorem staticTyShape_leaf_send_sync :
    ∀ {τ : LLBCSharp.Ty} (sh : LLBCSharp.Generic.StaticTyShape τ),
      τ.isSend = Bool.true →
      match sh with
      | .plain _ _ _ _ _ => True
      | .refShr U _ => U.isSync = Bool.true
      | .refMut U _ => U.isSend = Bool.true
      | .pair (τ₀ := τ₀) (τ₁ := τ₁) _ _ => τ₀.isSend = Bool.true ∧ τ₁.isSend = Bool.true
  | _, .plain _ _ _ _ _, _ => trivial
  | _, .refShr _ _, hs => by simpa [LLBCSharp.Ty.isSend] using hs
  | _, .refMut _ _, hs => by simpa [LLBCSharp.Ty.isSend] using hs
  | _, .pair _ _, hs => by simpa [LLBCSharp.Ty.isSend, Bool.and_eq_true] using hs

/-- Every shared-borrow leaf in a `Send` `'static` type has a `Sync` pointee (`(&U).isSend = U.isSync`). -/
theorem staticShrLeaves_isSync_of_isSend {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val}
    {hv : LLBC.DataVal}
    (_hshape : τ.staticShapeOk = Bool.true)
    (_hns : τ.nonStaticRegions = [])
    (hsend : τ.isSend = Bool.true)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC τ v_llbc hv) :
    ∀ l ∈ LLBCSharp.IrisWP.llbcShrLeaves τ v_llbc hv, l.2.2.1.isSync = Bool.true :=
  LLBCSharp.IrisWP.tyMatchesLLBC_shrLeaves_isSync hsend htm

/-- Unfiltered thread-id transfer of `rawShrTokBag` across `ShrTokMatch` when all shared-borrow
    leaves satisfy `isSync = Bool.true` (including `'static` shared-borrow entries that are not
    projected by any finite region `shrTokAt ρ`). -/
theorem shrTokMatch_send {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    {leaves : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBC.DataVal)}
    {γt γt' : LLBC.ThreadId}
    (hsync : ∀ l ∈ leaves, l.2.2.1.isSync = Bool.true)
    (hsm : LLBCSharp.IrisWP.ShrTokMatch xs leaves) :
    LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt
      (xs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
    LLBCSharp.IrisWP.rawShrTokBag γt'
      (xs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) :=
  LLBCSharp.IrisWP.shrTokMatch_send hsync hsm

/-! ## 2. `isFlatWF` & `ExternFunNested.WellFormed` for `'static` `spawnDetachedExtern` -/

theorem spawnDetachedStatic_isFlatWF (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_detached_" ++ cbName)
    (hshape : (LLBCSharp.toSymbolicTy τ_Env).staticShapeOk = Bool.true := by decide)
    (hns : (LLBCSharp.toSymbolicTy τ_Env).nonStaticRegions = [] := by decide) :
    (spawnDetachedExtern cbName τ_Env name).isFlatWF = Bool.true := by
  have hsnm : (LLBCSharp.toSymbolicTy τ_Env).hasSelfNestedMut = Bool.false :=
    (LLBCSharp.Generic.staticTyShape_of_static _ hshape hns).hasSelfNestedMut_false
  have hunit_ns : LLBCSharp.Ty.unit.nonStaticRegions = [] := rfl
  dsimp only [ExternFun.isFlatWF, spawnDetachedExtern, spawnDetachedSig,
    LLBC.FunSig.toSymbolicStub]
  simp [LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.hasSelfNestedMut, LLBCSharp.Ty.staticShapeOk,
    LLBCSharp.Ty.hasSelfNestedMut, LLBCSharp.Stmt.staticShapeOk,
    LLBCSharp.toSymbolicTy, hshape, hns, hsnm, hunit_ns]

theorem spawnDetachedStatic_toNested_wellFormed (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_detached_" ++ cbName)
    (hshape : (LLBCSharp.toSymbolicTy τ_Env).staticShapeOk = Bool.true := by decide)
    (hns : (LLBCSharp.toSymbolicTy τ_Env).nonStaticRegions = [] := by decide) :
    (spawnDetachedExtern cbName τ_Env name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (spawnDetachedExtern_wf cbName τ_Env name)
    (spawnDetachedStatic_isFlatWF cbName τ_Env name hshape hns)

private theorem spawnDetachedStatic_hasNonStaticMutSignature_false (cbName : LLBC.FunName)
    (τ_Env : LLBC.Ty) (name : String)
    (hns : (LLBCSharp.toSymbolicTy τ_Env).nonStaticRegions = []) :
    (spawnDetachedSig cbName τ_Env name).toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
  have hns_mut : (LLBCSharp.toSymbolicTy τ_Env).hasNonStaticMutBorrows = Bool.false :=
    LLBCSharp.Ty.hasNonStaticMutBorrows_eq_false_of_nonStaticRegions_nil hns
  dsimp only [spawnDetachedSig, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.FunDecl.hasNonStaticMutSignature]
  simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, hns_mut]

/-! ## 3. `spawnDetachedStatic_sound` (`ExternFnBodySoundNested`) -/

/-- Soundness of `'static`-borrowing `spawn_detached_<cb>` on `lp : LinkedProgNested SpecE`:
    allocates fresh `γt_child` via `llbcThread_alloc_empty`, transfers `ownVal γt v_env vs_env`
    to `γt_child` via `tyMatchesLLBC_send`, transfers `rawShrTokBag γt` on `i.shrArgs` to
    `γt_child` via unfiltered `shrTokMatch_send`, forks `cbName` via `PL.Iris.wp_fork_detached`,
    and verifies the child thread at `(γt_child, ⊤)` using `ProgFnSpecsNested` with `0` parent
    backward closures. -/
theorem spawnDetachedStatic_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnGpreS GF]
    {lp : LinkedProgNested SpecE}
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE)
    {cbName : LLBC.FunName} {cb_fd : LLBCSharp.FunDecl} {cb_sem : LLBCSharp.FnSem SpecE}
    {τ_Env : LLBC.Ty} {name : String}
    (hfind_sem : lp.fnEnv name = some (spawnDetachedExtern cbName τ_Env name).fSem)
    (hcb_fd : lp.toSymbolicProg.findFun? cbName = some cb_fd)
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hcb_regions : cb_fd.regions = [] := by rfl)
    (hcb_outlives : cb_fd.outlives = [] := by rfl)
    (hcb_params : cb_fd.params = [("env", LLBCSharp.toSymbolicTy τ_Env)] := by rfl)
    (_hcb_retTy : cb_fd.retTy = .unit := by rfl)
    (henv_shape : (LLBCSharp.toSymbolicTy τ_Env).staticShapeOk = Bool.true := by decide)
    (henv_ns : (LLBCSharp.toSymbolicTy τ_Env).nonStaticRegions = [] := by decide)
    (henv_send : τ_Env.isSend = Bool.true := by decide)
    (hspawn :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
      HasSpawnMagicSpecs lp.fnEnv MSpecs) :
    ExternFnBodySoundNested st (GF := GF) MSpecs lp
      (spawnDetachedExtern cbName τ_Env name).toNested := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have henv_send_sym : (LLBCSharp.toSymbolicTy τ_Env).isSend = Bool.true :=
    (isSend_toSymbolicTy τ_Env).trans henv_send
  intro γt E _hsub
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  intro i hi_fn hi_fd
  have hstub_eq : (spawnDetachedExtern cbName τ_Env name).toNested.toSymbolicStub =
      (spawnDetachedSig cbName τ_Env name).toSymbolicStub := rfl
  rw [hstub_eq] at hi_fd
  have hflat_i : i.fd.isStage1aFlatSig = Bool.true := by rw [hi_fd]; rfl
  have hmut_i : i.fd.hasNonStaticMutSignature = Bool.false := by
    rw [hi_fd]; exact spawnDetachedStatic_hasNonStaticMutSignature_false cbName τ_Env name henv_ns
  iintro #_Hprog #HAll Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  simp only [hflat_i, ↓reduceIte]
  icases Hpre with ⟨%f_sem, %⟨hfn, hl_llbc, hl_hvs, _, htm, hshr⟩, Hargs, Htoks, Hwp⟩
  rw [hi_fn, show (spawnDetachedExtern cbName τ_Env name).toNested.sig.name = name from rfl,
    hfind_sem] at hfn
  cases hfn
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [spawnDetachedSig, LLBC.FunSig.toSymbolicStub] using h
  rw [hi_fd] at hl_llbc hl_hvs htm hshr
  obtain ⟨vs_env, hvs_eq⟩ := list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_env, hv_eq⟩ :=
    list_exists_1_of_len_eq (by simpa [spawnDetachedSig, LLBC.FunSig.toSymbolicStub] using hl_llbc)
  obtain ⟨hv_env, hhv_eq⟩ :=
    list_exists_1_of_len_eq (by simpa [spawnDetachedSig, LLBC.FunSig.toSymbolicStub] using hl_hvs)
  rw [hv_eq, hhv_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm_env _ =>
    rcases hframe with ⟨hlen_pb, hlen_lb, hcal⟩
    rw [hvs_eq] at hlen_pb
    obtain ⟨b_env, rfl⟩ := list_exists_1_of_len_eq hlen_pb
    have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero
      (by simpa [spawnDetachedExtern, spawnDetachedPLDecl] using hlen_lb)
    subst hlb_nil
    have h_env : calleeEnv "env" = some b_env := by
      simpa [spawnDetachedExtern, spawnDetachedPLDecl, PL.lookupVarBlock] using hcal "env"
    have h_ret : calleeEnv "ret" = some retBlock := by
      simpa [spawnDetachedExtern, spawnDetachedPLDecl, PL.lookupVarBlock] using hcal "ret"
    irevert Hargs
    rw [hvs_eq, hv_eq]
    simp only [List.zip_cons_cons, List.zip_nil_left]
    iintro Hargs
    icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨%hll_env, Hown_env⟩, _⟩
    iunfold LLBC.Iris.ownVal at Hown_env
    icases Hown_env with ⟨Hc_env, Hno_env⟩
    ihave %hlen_v := LLBC.Iris.HasValConcretizes.length_eq $$ Hc_env
    ihave Hown_env : LLBC.Iris.ownVal γt v_env vs_env $$ [Hc_env Hno_env]
    · iunfold LLBC.Iris.ownVal; iframe Hc_env Hno_env
    have hlen_env : vs_env.length = τ_Env.sizeof :=
      hlen_v.trans (htm_env.sizeof_eq.trans (sizeof_toSymbolicTy τ_Env))
    have hpos_env : 1 ≤ τ_Env.sizeof := LLBC.Ty.sizeof_pos τ_Env
    have hne_env : vs_env ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hlen_env; omega
    irevert Hblocks
    simp only [List.append_nil]
    dsimp only [PL.Iris.ownBlocks]
    iintro ⟨Hbenv_sz, Hbenv_sl, _⟩
    irevert Hwp
    rw [hhv_eq]
    dsimp only [ExternFun.toNested_fSem, spawnDetachedExtern, spawnDetachedSem,
      LeanDev.ITree.Iris.wpMWithFail]
    erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
    iintro Hwp
    ihave Hspec := (hspawn γt
      (SpecCall.mk "spawn" "detached" [.adt cbName .unit, hv_env] none (.data .unit))
      E _ rfl) $$ Hwp
    irevert Hspec
    dsimp only [spawnExtraSpecs, magicSpecsOfCont, spawnContTbl]
    rw [condContSpec_run]
    simp only [↓reduceIte]
    rw [optContSpec_run, hcb_sem]
    dsimp only [spawnDetachedContSpec]
    iintro Hspec
    rw [funSpecPostNested_eq_funSpecPost γt E i hflat_i]
    dsimp only [ExternFun.toNested_plDecl, spawnDetachedExtern, spawnDetachedPLDecl,
      List.append_nil]
    iapply LLBC.Iris.lwp_of_wp
    iapply (wp_callWrap_bind (lbs := [b_env]) (retBlock := retBlock) (retSz := LLBC.Ty.unit.sizeof))
    dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [h_env, h_ret]
    dsimp only
    iapply PL.Iris.wp_seq
    rw [show [(PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof] =
        PL.Iris.EctxItem.valExprs [] ++
          [(PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof] from rfl]
    iapply PL.Iris.wp_fork_detached_eval
    dsimp only [PL.Iris.ForkDetachedArgsWP]
    iapply (PL.Iris.wp_load hlen_env hne_env) $$ Hbenv_sl
    iintro !> Hbenv_sl
    dsimp only [PL.Iris.ForkDetachedArgsWP, List.nil_append]
    iapply _root_.Iris.fupd_wp
    imod Hspec with ⟨Hchild_it, Hwp_ret⟩
    imod LLBC.Iris.llbcThread_alloc_empty with ⟨%γt_child, Hth_c⟩
    ihave Hown_env_c : LLBC.Iris.ownVal γt_child v_env vs_env $$ [Hown_env]
    · iapply (LLBCSharp.IrisWP.tyMatchesLLBC_send henv_send_sym htm_env)
      iexact Hown_env
    have hsync_leaves := staticShrLeaves_isSync_of_isSend henv_shape henv_ns henv_send_sym htm_env
    ihave Htoks_c : LLBCSharp.IrisWP.rawShrTokBag γt_child
        (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) $$ [Htoks]
    · iapply (shrTokMatch_send hsync_leaves hshr)
      iexact Htoks
    irevert Hwp_ret
    rw [LeanDev.ITree.Iris.wpWithFail_ret]
    iintro HΨ
    imod HΨ
    imodintro
    iapply (PL.Iris.wp_fork_detached)
      $$ [HΨ Hret_sz Hret_sl Hbenv_sz Hbenv_sl] [Hth_c Hown_env_c Htoks_c Hchild_it]
    · iintro !> !>
      pl_steps
      unfold LLBCSharp.IrisWP.funSpecPost
      simp only [hmut_i, Bool.false_eq_true, ↓reduceIte]
      rw [hi_fd]
      dsimp only [spawnDetachedSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
      have htm_u : LLBCSharp.IrisWP.TyMatchesLLBC .unit (.lit .unit) .unit :=
        .plain rfl .unit
      iexists (.lit .unit), .unit, [], []
      isplitl []
      · ipureintro
        exact ⟨rfl, rfl, rfl, rfl, htm_u, rfl, .nil⟩
      isplitl []
      · rw [show [PL.Cell.lit PL.Lit.unit] = [PL.Cell.lit (PL.compileLit .unit)] from rfl]
        iapply (ownVal_lit_intro γt .unit)
      isplitl []
      · dsimp only [LLBCSharp.IrisWP.rawShrTokBag, List.map]; ipureintro; trivial
      isplitl [HΨ]
      · imodintro; iexact HΨ
      · dsimp only [List.zip, List.zipWith, List.map]
        iapply BI.BigSepL.bigSepL_nil.mpr
        ipureintro; trivial
    · iintro !>
      ihave Hchild_it_c :
          LeanDev.ITree.Iris.wpWith (MSpecs γt_child) ⊤ iprop(True)
            (cb_sem [hv_env]) (fun _ => iprop(True)) $$ [Hchild_it]
      · iapply Hchild_it
      let idx_cb : LLBCSharp.IrisWP.FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := SpecE)
          lp.toSymbolicProg :=
        { fnName := cbName
          fd := cb_fd
          hfd := hcb_fd
          arg_pls := [vs_env]
          arg_llbcs := [v_env]
          arg_hvs := [hv_env]
          shrArgs := i.shrArgs
          hlen_pls := by rw [hcb_params]; rfl
          Φ_fail := FailPost.unwindOnly iprop(True)
          Ψ_itree := fun _ => iprop(True) }
      have hcb_flat : cb_fd.isStage1aFlatSig = Bool.true := by
        simp [LLBCSharp.FunDecl.isStage1aFlatSig, LLBCSharp.nestedInnerRegionsDagOf,
          hcb_regions, hcb_outlives]
      ihave HProg := HAll $$ %γt_child %⊤ []
      · ipureintro; exact fun x hx => CoPset.subseteq_top x hx
      iunfold LLBCSharp.IrisWP.ProgFnSpecsNested at HProg
      iunfold LLBC.Iris.LAllFnSpecs at HProg
      iunfold LLBC.Iris.LWP at HProg
      ihave Hcb_call := HProg $$ %idx_cb [Hown_env_c Htoks_c Hchild_it_c] Hth_c
      · unfold LLBCSharp.IrisWP.funSpecPreNested
        dsimp only [idx_cb]
        simp only [hcb_flat, ↓reduceIte]
        iexists cb_sem
        have htm_cb : List.Forall₂
            (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
            cb_fd.params [(v_env, hv_env)] := by
          rw [hcb_params]; exact .cons htm_env .nil
        have hshr_cb : LLBCSharp.IrisWP.ShrTokMatch i.shrArgs
            ((cb_fd.params.zip [(v_env, hv_env)]).flatMap
              fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
          rw [hcb_params]
          simpa [List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
            List.flatMap_nil, List.append_nil] using hshr
        isplitl []
        · ipureintro
          exact ⟨hcb_sem, by rw [hcb_params]; rfl, by rw [hcb_params]; rfl, trivial, htm_cb, hshr_cb⟩
        isplitl [Hown_env_c]
        · dsimp only [List.zip, List.zipWith]
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hown_env_c]
          · isplit; · ipureintro; exact hll_env
            · iexact Hown_env_c
          · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
        isplitl [Htoks_c]; · iexact Htoks_c
        · iintro !>
          irevert Hchild_it_c
          dsimp only [wpMWithFail, wpWithFail, FailPost.unwindOnly, wpWith]
          iintro Hchild_it_c
          iexact Hchild_it_c
      irevert Hcb_call
      dsimp only [LLBCSharp.IrisWP.funSpecFnNested, LLBCSharp.IrisWP.funSpecArgsNested, idx_cb]
      iintro Hcb_call
      iapply (_root_.Iris.wp_wand) $$ Hcb_call
      iintro %w _; itrivial

end LeanDev.LLBC.SpawnLib
