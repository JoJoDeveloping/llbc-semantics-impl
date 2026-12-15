import LeanDev.LinkedProg
import LeanDev.UnsafeAutomationProj

/-!
# Reusable Parametric `core::mem::swap<T>` Library (`LeanDev/Examples/Lib/MemSwap.lean`)

Provides a verified, effect-polymorphic (`Eff : LeanDev.ITree.Effect`) and type-parametric
(`τ : LLBC.Ty` with `τ.hasBorrows = Bool.false`) unsafe `core::mem::swap<T>` extern:
- `memSwapSigOf τ name`: `fn name<'0, '1>(a : &'0 mut τ, b : &'1 mut τ) -> ()` (`emitBack := false`)
- `memSwapPLDeclOf τ name`: stack-temporary swap (`tmp := *a; *a := *b; *b := tmp; ret := ()`)
- `memSwapSem`: returns `(.lit .unit, [fun _ => .ret [hv_b], fun _ => .ret [hv_a]])`
- `memSwapExternOf τ name`: `ExternFun Eff` packager
- `memSwapExternOf_wellFormed`: `WellFormed` proof
- `memSwapExternOf_externFnBodySound`: Iris separation-logic `ExternFnBodySound` proof for any
  borrow-free `τ : LLBC.Ty` (`Int`, `Cell<Int>`, `Mutex<Int>`, pairs, sums, etc.), arbitrary
  `Eff`, `MSpecs`, and `LinkedProg Eff`.
-/

namespace LeanDev.LLBC.MemSwapLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. Signature, `PL` Implementation, `ITree` Semantics, & Packager -/

@[reducible] def memSwapSigOf (τ : LLBC.Ty) (name : String := "mem_swap") : LLBC.FunSig :=
  { name := name
    regions := [0, 1]
    params := [("a", .refMut 0 τ), ("b", .refMut 1 τ)]
    retTy := .unit
    emitBack := Bool.false }

def memSwapPLDeclOf (τ : LLBC.Ty) (name : String := "mem_swap") : PL.FunDecl :=
  { name := name
    params := ["a", "b"]
    locals := [("tmp", τ.sizeof)]
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.assign (.var "tmp") (.op (.copy (.deref (.var "a")) τ.sizeof)))
        (.seq (.assign (.deref (.var "a")) (.op (.copy (.deref (.var "b")) τ.sizeof)))
          (.seq (.assign (.deref (.var "b")) (.op (.copy (.var "tmp") τ.sizeof)))
            (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret))) }

def memSwapSem {Eff : LeanDev.ITree.Effect} : LLBCSharp.FnSem Eff
  | [hv_a, hv_b] =>
    ITree.ret (.inl (.lit .unit, [fun _ => ITree.ret [hv_b], fun _ => ITree.ret [hv_a]]))
  | _ => ITree.ub

@[reducible] def memSwapExternOf {Eff : LeanDev.ITree.Effect}
    (τ : LLBC.Ty) (name : String := "mem_swap") : ExternFun Eff :=
  { sig := memSwapSigOf τ name
    plDecl := memSwapPLDeclOf τ name
    fSem := memSwapSem }

theorem memSwapExternOf_wellFormed {Eff : LeanDev.ITree.Effect}
    (τ : LLBC.Ty) (name : String := "mem_swap") :
    (memSwapExternOf (Eff := Eff) τ name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by dsimp only [memSwapExternOf, memSwapPLDeclOf, List.map, List.cons_append]; decide⟩,
    by dsimp only [memSwapExternOf, memSwapSigOf]; decide⟩

/-! ## 2. Local Helpers & `ExternFnBodySound` Proof -/

private theorem memSwapSig_hasProjSig_false (τ : LLBC.Ty)
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (memSwapSigOf τ name).toSymbolicStub.hasProjSig = Bool.false := by
  simpa [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
    LLBCSharp.Ty.hasProjTy, LLBCSharp.toSymbolicTy] using hnb

theorem memSwapExternOf_externFnBodySound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LLBC.ThreadId → MagicSpecs GF Eff)
    {lp : LinkedProg Eff} (τ : LLBC.Ty) (hnb : τ.hasBorrows = Bool.false)
    {name : String} (hfind : lp.fnEnv name = some (memSwapExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
    ExternFnBodySound st (GF := GF) MSpecs lp (memSwapExternOf τ name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ).trans hnb
  have hproj_false : (memSwapSigOf τ name).toSymbolicStub.hasProjSig = Bool.false :=
    memSwapSig_hasProjSig_false τ hnb_sym name
  refine externFnBodySound_of_fSem (ef := memSwapExternOf τ name) hfind ?_
  intro _ γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [memSwapSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_a_ptr, vs_b_ptr, hvs_in⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v_a_llbc, v_b_llbc, hv_in_llbc⟩ :=
    list_exists_2_of_len_eq (by simpa [memSwapSigOf] using hl_llbc)
  obtain ⟨hv_a, hv_b, hhvs_eq⟩ :=
    list_exists_2_of_len_eq (by simpa [memSwapSigOf] using hl_hvs)
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm_a htm_rest =>
    cases htm_rest with
    | cons htm_b _ =>
      obtain ⟨ℓ_a, v_a_in, rfl, hplain_a⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_mut_plain hnb_sym htm_a
      obtain ⟨ℓ_b, v_b_in, rfl, hplain_b⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_mut_plain hnb_sym htm_b
      have href : (LLBCSharp.toSymbolicTy τ).hasRef = Bool.false :=
        LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_sym
      simp only [LLBCSharp.IrisWP.llbcShrLeaves, href, Bool.false_eq_true, ↓reduceIte,
        List.nil_append] at hshr
      have hshr_nil : i.shrArgs = [] := shrTokMatch_nil_iff.mp hshr
      iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
        %hframe Hret_sz Hret_sl Hblocks
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      rw [hvs_in] at hlen_pb
      obtain ⟨b_a, b_b, rfl⟩ := list_exists_2_of_len_eq hlen_pb
      obtain ⟨b_tmp, rfl⟩ := list_exists_1_of_len_eq hlen_lb
      have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
          [("a", b_a), ("b", b_b), ("ret", retBlock), ("tmp", b_tmp)] y := by
        intro y; simpa [memSwapExternOf, memSwapPLDeclOf] using henv y
      irevert Hargs
      rw [hvs_in, hv_in_llbc]
      simp only [List.zip_cons_cons, List.zip_nil_left]
      iintro Hargs
      icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_a⟩, Hargs⟩
      icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_b⟩, _⟩
      icases (ownVal_borrowMut_elim γt ℓ_a v_a_in vs_a_ptr) $$ Hown_a with ⟨%a_a, #Haddr_a, %hvsa_eq, Hcells_a⟩
      icases (ownVal_borrowMut_elim γt ℓ_b v_b_in vs_b_ptr) $$ Hown_b with ⟨%a_b, #Haddr_b, %hvsb_eq, Hcells_b⟩
      subst hvsa_eq hvsb_eq
      icases (ownValCells_extract_slice γt a_a v_a_in hplain_a.to_ownPlainVal.hasOuterLoan_false) $$ Hcells_a
        with ⟨%vs_a, %hlen_va, Hsl_a, Hown_va⟩
      icases (ownValCells_extract_slice γt a_b v_b_in hplain_b.to_ownPlainVal.hasOuterLoan_false) $$ Hcells_b
        with ⟨%vs_b, %hlen_vb, Hsl_b, Hown_vb⟩
      have hsz_a : vs_a.length = τ.sizeof :=
        hlen_va.trans (hplain_a.sizeof_eq.trans (sizeof_toSymbolicTy τ))
      have hsz_b : vs_b.length = τ.sizeof :=
        hlen_vb.trans (hplain_b.sizeof_eq.trans (sizeof_toSymbolicTy τ))
      have hsz_pos : 0 < τ.sizeof := τ.sizeof_pos
      irevert Hblocks
      dsimp only [memSwapPLDeclOf]
      simp only [List.cons_append, List.nil_append, List.map,
        List.zip_cons_cons, List.zip_nil_left, PL.Iris.ownBlocks_cons]
      iintro ⟨Hba_sz, Hba_sl, Hbb_sz, Hbb_sl, Hbt_sz, Hbt_sl, _⟩
      irevert Hwp
      rw [hhvs_eq]
      dsimp only [memSwapExternOf, memSwapSem, LeanDev.ITree.Iris.wpMWithFail,
        LeanDev.ITree.Iris.wpWithFail]
      rw [LeanDev.ITree.Iris.wpWithAbort_ret]
      iintro HΨ_fupd
      have ha_lu : calleeEnv "a" = some b_a := by
        simpa [PL.Iris.lookupVarBlock] using henv' "a"
      have hb_lu : calleeEnv "b" = some b_b := by
        simpa [PL.Iris.lookupVarBlock] using henv' "b"
      have htmp_lu : calleeEnv "tmp" = some b_tmp := by
        simpa [PL.Iris.lookupVarBlock] using henv' "tmp"
      have hret_lu : calleeEnv "ret" = some retBlock := by
        simpa [PL.Iris.lookupVarBlock] using henv' "ret"
      simp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimePlace, PL.Iris.toRuntimeRval,
        PL.Iris.toRuntimeOperand, ha_lu, hb_lu, htmp_lu, hret_lu]
      have hne_a : vs_a ≠ [] := by intro h; rw [h, List.length_nil] at hsz_a; omega
      have hne_b : vs_b ≠ [] := by intro h; rw [h, List.length_nil] at hsz_b; omega
      have hne_tmp : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
        intro h; have hl := congrArg List.length h; simp at hl; omega
      pl_steps <;>
        first
        | exact absurd ‹vs_a = []› hne_a
        | exact absurd ‹vs_b = []› hne_b
        | exact absurd ‹List.replicate τ.sizeof PL.Cell.bot = []› hne_tmp
        | skip
      have hbt_len : (List.replicate τ.sizeof PL.Cell.bot).length = vs_a.length := by
        rw [List.length_replicate, hsz_a]
      irevert Hbt_sz
      rw [hbt_len]
      iintro Hbt_sz
      ihave Hbvs : PL.Iris.ownBlocks [(b_a, [.ptr a_a]), (b_b, [.ptr a_b]), (b_tmp, vs_a)] $$
          [Hba_sz Hba_sl Hbb_sz Hbb_sl Hbt_sz Hbt_sl]
      · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
        iframe Hba_sz Hba_sl Hbb_sz Hbb_sl Hbt_sz Hbt_sl
      iapply (PL.Iris.wp_callWrap_ret
        [(b_a, [.ptr a_a]), (b_b, [.ptr a_b]), (b_tmp, vs_a)]
        (localBlocks := [b_a, b_b, b_tmp])
        (retBlock := retBlock) (retSz := 1) (v_ret := [.lit .unit]) rfl rfl)
        $$ Hbvs Hret_sz Hret_sl
      iapply _root_.Iris.BI.later_intro
      ihave Hcells_a_new : LLBC.Iris.ownValCells γt a_a v_b_in $$ [Hsl_a Hown_vb]
      · iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_b.to_ownPlainVal.hasOuterLoan_false).mpr
        iexists vs_b; iframe Hsl_a Hown_vb
      ihave Hcells_b_new : LLBC.Iris.ownValCells γt a_b v_a_in $$ [Hsl_b Hown_va]
      · iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_a.to_ownPlainVal.hasOuterLoan_false).mpr
        iexists vs_a; iframe Hsl_b Hown_va
      have hi_fd_proj : i.fd.hasProjSig = Bool.false := by
        rw [hi_fd]; exact hproj_false
      have hi_fd_mut : i.fd.hasNonStaticMutSignature = Bool.true := by
        rw [hi_fd]
        simp [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasNonStaticMutSignature,
          LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.toSymbolicTy]
      unfold LLBCSharp.IrisWP.funSpecPost
      simp only [hi_fd_proj, hi_fd_mut, Bool.false_eq_true, ↓reduceIte]
      rw [hi_fd]
      dsimp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
      iexists (.lit .unit), (.lit .unit), [fun _ => ITree.ret [hv_b], fun _ => ITree.ret [hv_a]], []
      isplitl []
      · ipureintro
        refine ⟨rfl, rfl, rfl, rfl, .plain rfl .unit, rfl, .nil⟩
      isplitl []
      · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
        isplitl []; ipureintro; rfl; ipureintro; trivial
      isplitl []
      · dsimp only [rawShrTokBag, List.map]; ipureintro; trivial
      isplitl [HΨ_fupd]
      · iexact HΨ_fupd
      dsimp only [List.zip, List.map, List.filter]
      rw [hv_in_llbc]
      have hlo_01 : LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.toSymbolicTy (.refMut 1 τ))
          (.borrowMut ℓ_b v_b_in) = [] := by
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.toSymbolicTy]
      have hlo_10 : LLBCSharp.IrisWP.llbcLoansAt 1 (LLBCSharp.toSymbolicTy (.refMut 0 τ))
          (.borrowMut ℓ_a v_a_in) = [] := by
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.toSymbolicTy]
      have hlo_00 : LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.toSymbolicTy (.refMut 0 τ))
          (.borrowMut ℓ_a v_a_in) = [(ℓ_a, LLBCSharp.toSymbolicTy τ)] := by
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.toSymbolicTy]
      have hlo_11 : LLBCSharp.IrisWP.llbcLoansAt 1 (LLBCSharp.toSymbolicTy (.refMut 1 τ))
          (.borrowMut ℓ_b v_b_in) = [(ℓ_b, LLBCSharp.toSymbolicTy τ)] := by
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.toSymbolicTy]
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, hshr_nil, List.map]
      rw [BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_singleton.to_eq]
      simp only [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        hlo_00, hlo_01, hlo_10, hlo_11, List.nil_append, List.append_nil,
        List.filter_nil, List.map_nil, Bool.not_false]
      isplitl [Hcells_a_new]
      · dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
        isplit
        · iintro _ Hraw; imodintro; iexact Hraw
        iintro %loanHVs %Φ_p %Ψ_p %hlen_l Hwp_b _ Hraw
        have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
        subst hnil
        irevert Hwp_b
        dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail]
        rw [LeanDev.ITree.Iris.wpWithAbort_ret]
        iintro Hwp_b
        imod Hwp_b with HΨ_p
        imodintro
        iexists [hv_b]
        isplitl []; · ipureintro; rfl
        iframe HΨ_p Hraw
        dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, id_eq]
        isplitl [Hcells_a_new]
        · iexists v_b_in
          isplitl [Hcells_a_new]
          · unfold LLBC.Iris.mutLoanTok; iexists a_a; iframe Haddr_a Hcells_a_new
          · ipureintro; exact hplain_b
        · ipureintro; trivial
      · dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
        isplit
        · iintro _ Hraw; imodintro; iexact Hraw
        iintro %loanHVs %Φ_p %Ψ_p %hlen_l Hwp_a _ Hraw
        have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
        subst hnil
        irevert Hwp_a
        dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail]
        rw [LeanDev.ITree.Iris.wpWithAbort_ret]
        iintro Hwp_a
        imod Hwp_a with HΨ_p
        imodintro
        iexists [hv_a]
        isplitl []; · ipureintro; rfl
        iframe HΨ_p Hraw
        dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, id_eq]
        isplitl [Hcells_b_new]
        · iexists v_a_in
          isplitl [Hcells_b_new]
          · unfold LLBC.Iris.mutLoanTok; iexists a_b; iframe Haddr_b Hcells_b_new
          · ipureintro; exact hplain_a
        · ipureintro; trivial

end LeanDev.LLBC.MemSwapLib
