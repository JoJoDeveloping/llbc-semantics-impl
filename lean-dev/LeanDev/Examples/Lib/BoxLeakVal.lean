import LeanDev.LinkedProg
import LeanDev.UnsafeAutomationProj

/-!
# Reusable Parametric `Box::leak` Library (`LeanDev/Examples/Lib/BoxLeakVal.lean`)

Provides a verified, effect-polymorphic (`Eff : LeanDev.ITree.Effect`) and type-parametric
(`τ : LLBC.Ty` with `τ.hasBorrows = Bool.false`, i.e., `T : 'static`) unsafe `Box::leak` extern
fusing `Box::new` + `Box::leak` (`box_leak_val<'0, T: 'static>(x : T) -> &'0 mut T`):
- `boxLeakValSigOf τ name`: `fn name<'0>(x : τ) -> &'0 mut τ` (`emitBack := false`)
- `boxLeakValPLDeclOf τ name`: allocates a `τ.sizeof`-cell heap block `blk` (intentionally
  never freed), stores `*blk := copy x`, and returns `blk`
- `boxLeakValSem`: returns `(hv_x, [fun _ => ITree.ret []])`
- `boxLeakValExternOf τ name`: `ExternFun Eff` packager
- `boxLeakValExternOf_wellFormed`: `WellFormed` proof
- `boxLeakValExternOf_isFlatWF`: `isFlatWF = true` when `τ.hasBorrows = false`
- `boxLeakValExternOf_externFnBodySound`: Iris separation-logic `ExternFnBodySound` proof for
  any `'static` (borrow-free) `τ : LLBC.Ty`, arbitrary `Eff`, `MSpecs`, and `LinkedProg Eff`.
-/

namespace LeanDev.LLBC.BoxLeakValLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. Signature, `PL` Implementation, `ITree` Semantics, & Packager -/

@[reducible] def boxLeakValSigOf (τ : LLBC.Ty) (name : String := "box_leak_val") : LLBC.FunSig :=
  { name := name
    regions := [0]
    params := [("x", τ)]
    retTy := .refMut 0 τ
    emitBack := Bool.false }

def boxLeakValPLDeclOf (τ : LLBC.Ty) (name : String := "box_leak_val") : PL.FunDecl :=
  { name := name
    params := ["x"]
    locals := [("blk", 1)]
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.alloc (.var "blk") τ.sizeof)
        (.seq (.assign (.deref (.var "blk")) (.op (.copy (.var "x") τ.sizeof)))
          (.seq (.assign (.var "ret") (.op (.copy (.var "blk") 1))) .ret)) }

def boxLeakValSem {Eff : LeanDev.ITree.Effect} : LLBCSharp.FnSem Eff
  | [hv_x] => ITree.ret (hv_x, [fun _ => ITree.ret []])
  | _ => ITree.panic

@[reducible] def boxLeakValExternOf {Eff : LeanDev.ITree.Effect}
    (τ : LLBC.Ty) (name : String := "box_leak_val") : ExternFun Eff :=
  { sig := boxLeakValSigOf τ name
    plDecl := boxLeakValPLDeclOf τ name
    fSem := boxLeakValSem }

theorem boxLeakValExternOf_wellFormed {Eff : LeanDev.ITree.Effect}
    (τ : LLBC.Ty) (name : String := "box_leak_val") :
    (boxLeakValExternOf (Eff := Eff) τ name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [boxLeakValExternOf, boxLeakValPLDeclOf, List.map, List.cons_append]
    decide⟩,
    by dsimp only [boxLeakValExternOf, boxLeakValSigOf]; decide⟩

/-! ## 2. Flat Well-Formedness & `ExternFnBodySound` Proof -/

private theorem boxLeakValSig_hasProjSig_false (τ : LLBC.Ty)
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (boxLeakValSigOf τ name).toSymbolicStub.hasProjSig = Bool.false := by
  dsimp only [boxLeakValSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig]
  simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
  rw [hnb, LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hnb]

mutual
private theorem llbcTyList_allRegions_eq_nil_of_hasBorrows_false :
    ∀ τs : LLBC.TyList, τs.hasBorrows = Bool.false → τs.allRegions = []
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.allRegions,
      llbcTy_allRegions_eq_nil_of_hasBorrows_false hd h.1,
      llbcTyList_allRegions_eq_nil_of_hasBorrows_false tl h.2]

private theorem llbcAdtSpec_allRegions_eq_nil_of_hasBorrows_false :
    ∀ s : LLBC.AdtSpec, s.hasBorrows = Bool.false → s.allRegions = []
  | .mk _ args _ _ _ rs _, h => by
    simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false',
      List.isEmpty_iff] at h
    simp [LLBC.AdtSpec.allRegions, h.1,
      llbcTyList_allRegions_eq_nil_of_hasBorrows_false args h.2]

private theorem llbcTy_allRegions_eq_nil_of_hasBorrows_false :
    ∀ τ : LLBC.Ty, τ.hasBorrows = Bool.false → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.allRegions,
      llbcTy_allRegions_eq_nil_of_hasBorrows_false τ₀ h.1,
      llbcTy_allRegions_eq_nil_of_hasBorrows_false τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ, h => by
    simp only [LLBC.Ty.hasBorrows] at h
    simpa [LLBC.Ty.allRegions] using llbcTy_allRegions_eq_nil_of_hasBorrows_false τ h
  | .adt s, h => by
    simp only [LLBC.Ty.hasBorrows] at h
    simpa [LLBC.Ty.allRegions] using llbcAdtSpec_allRegions_eq_nil_of_hasBorrows_false s h
end

private theorem allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false :
    ∀ τ : LLBC.Ty, τ.hasBorrows = Bool.false →
      (LLBCSharp.toSymbolicTy τ).allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [toSymbolicTy, LLBCSharp.Ty.allRegions,
      allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ₀ h.1,
      allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ, h => by
    simp only [LLBC.Ty.hasBorrows] at h
    simpa [toSymbolicTy, LLBCSharp.Ty.allRegions] using
      allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ h
  | .adt s, h => by
    simp only [LLBC.Ty.hasBorrows] at h
    simpa [toSymbolicTy, LLBCSharp.Ty.allRegions] using
      llbcAdtSpec_allRegions_eq_nil_of_hasBorrows_false s h

private theorem hasSelfNestedMut_false_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = Bool.false) : τ.hasSelfNestedMut = Bool.false := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih0 ih1 | sum _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, ih0 h.1, ih1 h.2]
  | unsafeCell _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact ih h
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h

private theorem collectNestedOuterRegions_eq_nil_of_hasBorrows_false (ρ : LLBC.RegionVar)
    {τ : LLBCSharp.Ty} (h : τ.hasBorrows = Bool.false) :
    τ.collectNestedOuterRegions ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih0 ih1 | sum _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions, ih0 h.1, ih1 h.2]
  | unsafeCell _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact ih h
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h

theorem boxLeakValExternOf_isFlatWF {Eff : LeanDev.ITree.Effect}
    (τ : LLBC.Ty) (hnb : τ.hasBorrows = Bool.false) (name : String := "box_leak_val") :
    (boxLeakValExternOf (Eff := Eff) τ name).isFlatWF = Bool.true := by
  have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ).trans hnb
  have har := allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ hnb
  have hsnm := hasSelfNestedMut_false_of_hasBorrows_false hnb_sym
  have hcol := collectNestedOuterRegions_eq_nil_of_hasBorrows_false 0 hnb_sym
  dsimp only [ExternFun.isFlatWF, boxLeakValExternOf, boxLeakValSigOf, LLBC.FunSig.toSymbolicStub]
  simp [LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
    LLBCSharp.outerRegionsOfInner, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegions,
    LLBCSharp.Ty.hasSelfNestedMut, LLBCSharp.Ty.allRegions,
    hnb, hsnm, har, hcol]

private theorem wp_box_leak_val_pl_body {hlc : HasLC} {st : _root_.Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {Φ : PL.Iris.RtVal → IProp GF}
    {calleeEnv : PL.Iris.VarEnv} {b_x b_blk retBlock : PL.BlockId}
    {τ : LLBC.Ty} {name : String} {vs_x : PL.PLVal}
    (hsz : vs_x.length = τ.sizeof) (hne : vs_x ≠ [])
    (hx : calleeEnv "x" = some b_x)
    (hblk : calleeEnv "blk" = some b_blk)
    (hret : calleeEnv "ret" = some retBlock) :
    (retBlock ↦sz 1) -∗
    (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
    PL.Iris.ownBlocks [(b_x, vs_x), (b_blk, [.bot])] -∗
    ▷ (∀ (bi : PL.BlockId),
      (bi ↦sz τ.sizeof) -∗
      (⟨bi, 0⟩ ↦slice vs_x) -∗
      |={E}=> Φ (.val [.ptr ⟨bi, 0⟩])) -∗
    WP (PL.Iris.Expr.callWrap [b_x, b_blk] retBlock 1
        (PL.Iris.toRuntimeStmt calleeEnv (boxLeakValPLDeclOf τ name).body)) @ st; E {{ Φ }} := by
  dsimp only [PL.Iris.ownBlocks, boxLeakValPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hx, hblk, hret]
  dsimp only
  iintro Hret_sz Hret_sl ⟨Hbx_sz, Hbx_sl, Hbb_sz, Hbb_sl, _⟩ Hcont
  rw [← show (PL.Iris.EctxItem.callWrap [b_x, b_blk] retBlock 1).fillItem _ =
      PL.Iris.Expr.callWrap [b_x, b_blk] retBlock 1 _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_x, b_blk] retBlock 1))
  rw [← show (PL.Iris.EctxItem.seq _).fillItem _ = PL.Iris.Expr.seq _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.seq _))
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ = PL.Iris.Expr.store _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR _))
  iapply PL.Iris.wp_alloc
  iintro !> %bi Hbi_sz Hbi_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_store (old_vs := [.bot]) (v := [.ptr ⟨bi, 0⟩]) (by nofun) rfl) $$ Hbb_sl
  iintro !> Hbb_sl
  iapply PL.Iris.wp_seq_val; iintro !>
  rw [← show (PL.Iris.EctxItem.seq _).fillItem _ = PL.Iris.Expr.seq _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.seq _))
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ = PL.Iris.Expr.store _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR _))
  iapply (PL.Iris.wp_load hsz hne) $$ Hbx_sl
  iintro !> Hbx_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL _).fillItem _ = PL.Iris.Expr.store _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeL _))
  iapply (PL.Iris.wp_load rfl (by nofun)) $$ Hbb_sl
  iintro !> Hbb_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  have hpos : 0 < τ.sizeof := τ.sizeof_pos
  have hne_bot : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
    intro h; have hl := congrArg List.length h; simp at hl; omega
  have hlen_store : vs_x.length = (List.replicate τ.sizeof PL.Cell.bot).length := by
    simpa [List.length_replicate] using hsz
  iapply (PL.Iris.wp_store (old_vs := List.replicate τ.sizeof .bot) (v := vs_x) hne_bot hlen_store)
    $$ Hbi_sl
  iintro !> Hbi_sl
  iapply PL.Iris.wp_seq_val; iintro !>
  rw [← show (PL.Iris.EctxItem.seq _).fillItem _ = PL.Iris.Expr.seq _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.seq _))
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ = PL.Iris.Expr.store _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR _))
  iapply (PL.Iris.wp_load rfl (by nofun)) $$ Hbb_sl
  iintro !> Hbb_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_store (old_vs := [.bot]) (v := [.ptr ⟨bi, 0⟩]) (by nofun) rfl) $$ Hret_sl
  iintro !> Hret_sl
  iapply PL.Iris.wp_seq_val; iintro !>
  iapply PL.Iris.wp_val
  iapply _root_.Iris.fupd_wp
  imod Hcont $$ %bi Hbi_sz Hbi_sl with HΦ
  imodintro
  have hcall_ret :
      ⊢@{IProp GF}
        PL.Iris.ownBlocks [(b_x, vs_x), (b_blk, [.ptr ⟨bi, 0⟩])] -∗
        (retBlock ↦sz 1) -∗
        (⟨retBlock, 0⟩ ↦slice [.ptr ⟨bi, 0⟩]) -∗
        ▷ Φ (.val [.ptr ⟨bi, 0⟩]) -∗
        WP (PL.Iris.Expr.callWrap [b_x, b_blk] retBlock 1 (.val (.eff .ret))) @ st; E {{ Φ }} :=
    PL.Iris.wp_callWrap_ret [(b_x, vs_x), (b_blk, [.ptr ⟨bi, 0⟩])]
      (localBlocks := [b_x, b_blk]) (retSz := 1) (v_ret := [.ptr ⟨bi, 0⟩]) rfl rfl
  iapply hcall_ret $$ [Hbx_sz Hbx_sl Hbb_sz Hbb_sl] Hret_sz Hret_sl
  · dsimp only [PL.Iris.ownBlocks]; iframe Hbx_sz Hbx_sl Hbb_sz Hbb_sl
  · iintro !>; iexact HΦ

private theorem llbcShrLeaves_eq_nil_of_plain {τs : LLBCSharp.Ty}
    {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (hplain : OwnPlainValTy τs v hv)
    (href : τs.hasRef = Bool.false) :
    LLBCSharp.IrisWP.llbcShrLeaves τs v hv = [] := by
  induction hplain with
  | bool | int | unit | rawPtr | unsafeCell | adt => rfl
  | pair _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at href
    simp [LLBCSharp.IrisWP.llbcShrLeaves, ih0 href.1, ih1 href.2]
  | left _ _ ih0 =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at href
    exact ih0 href.1
  | right _ _ ih1 =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at href
    exact ih1 href.2

private theorem llbcLoansAt_eq_nil_of_plain (ρ : LLBC.RegionVar) {τs : LLBCSharp.Ty}
    {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (hplain : OwnPlainValTy τs v hv) :
    LLBCSharp.IrisWP.llbcLoansAt ρ τs v = [] := by
  induction hplain with
  | bool | int | unit | rawPtr | unsafeCell | adt | left | right => rfl
  | pair _ _ ih0 ih1 => simp [LLBCSharp.IrisWP.llbcLoansAt, ih0, ih1]

theorem boxLeakValExternOf_externFnBodySound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LLBC.ThreadId → MagicSpecs GF Eff)
    {lp : LinkedProg Eff} (τ : LLBC.Ty) (hnb : τ.hasBorrows = Bool.false)
    {name : String} (hfind : lp.fnEnv name = some (boxLeakValExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
    ExternFnBodySound st (GF := GF) MSpecs lp (boxLeakValExternOf τ name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ).trans hnb
  have hproj_false : (boxLeakValSigOf τ name).toSymbolicStub.hasProjSig = Bool.false :=
    boxLeakValSig_hasProjSig_false τ hnb_sym name
  refine externFnBodySound_of_fSem (ef := boxLeakValExternOf τ name) hfind ?_
  intro _ γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [boxLeakValSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_x, hvs_in⟩ := list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_x_llbc, hv_in_llbc⟩ :=
    list_exists_1_of_len_eq (by simpa [boxLeakValSigOf] using hl_llbc)
  obtain ⟨hv_x, hhvs_eq⟩ :=
    list_exists_1_of_len_eq (by simpa [boxLeakValSigOf] using hl_hvs)
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm_x _ =>
    have hplain_x : OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_x_llbc hv_x :=
      LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb_sym htm_x
    have href : (LLBCSharp.toSymbolicTy τ).hasRef = Bool.false :=
      LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_sym
    have hleaves_x :
        LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ) v_x_llbc hv_x = [] :=
      llbcShrLeaves_eq_nil_of_plain hplain_x href
    rw [hleaves_x] at hshr
    have hshr_nil : i.shrArgs = [] := shrTokMatch_nil_iff.mp hshr
    iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    rw [hvs_in] at hlen_pb
    obtain ⟨b_x, rfl⟩ := list_exists_1_of_len_eq hlen_pb
    obtain ⟨b_blk, rfl⟩ := list_exists_1_of_len_eq hlen_lb
    have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
        [("x", b_x), ("ret", retBlock), ("blk", b_blk)] y := by
      intro y; simpa [boxLeakValExternOf, boxLeakValPLDeclOf] using henv y
    have hx_lu : calleeEnv "x" = some b_x := by
      simpa [PL.Iris.lookupVarBlock] using henv' "x"
    have hblk_lu : calleeEnv "blk" = some b_blk := by
      simpa [PL.Iris.lookupVarBlock] using henv' "blk"
    have hret_lu : calleeEnv "ret" = some retBlock := by
      simpa [PL.Iris.lookupVarBlock] using henv' "ret"
    irevert Hargs
    rw [hvs_in, hv_in_llbc]
    simp only [List.zip_cons_cons, List.zip_nil_left]
    iintro Hargs
    icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_x⟩, _⟩
    iunfold LLBC.Iris.ownVal at Hown_x
    icases Hown_x with ⟨Hc_x, Hno_x⟩
    ihave %hlen_cx := LLBC.Iris.HasValConcretizes.length_eq $$ Hc_x
    ihave Hown_x : LLBC.Iris.ownVal γt v_x_llbc vs_x $$ [Hc_x Hno_x]
    · iunfold LLBC.Iris.ownVal; iframe Hc_x Hno_x
    have hsz_x : vs_x.length = τ.sizeof :=
      hlen_cx.trans (hplain_x.sizeof_eq.trans (sizeof_toSymbolicTy τ))
    have hpos_x : 0 < τ.sizeof := τ.sizeof_pos
    have hne_x : vs_x ≠ [] := by intro h; rw [h, List.length_nil] at hsz_x; omega
    irevert Hblocks
    dsimp only [boxLeakValExternOf, boxLeakValPLDeclOf]
    simp only [List.cons_append, List.nil_append, List.map,
      List.zip_cons_cons, List.zip_nil_left, List.replicate]
    iintro Hblocks
    irevert Hwp
    rw [hhvs_eq]
    dsimp only [boxLeakValExternOf, boxLeakValSem]
    rw [LeanDev.ITree.Iris.wpWith_ret]
    iintro HΨ_fupd
    iapply LLBC.Iris.lwp_of_wp
    have hpl := wp_box_leak_val_pl_body (GF := GF) (st := st) (E := E)
      (Φ := funSpecPost γt E i) (name := name) hsz_x hne_x hx_lu hblk_lu hret_lu
    dsimp only [boxLeakValPLDeclOf] at hpl
    iapply hpl $$ Hret_sz Hret_sl Hblocks
    iintro !> %bi _Hbi_sz Hbi_sl
    imod (LLBC.Iris.loanAddrTok_alloc ⟨bi, 0⟩) with ⟨%ℓ_0, #Haddr_0⟩
    imodintro
    ihave Hcells : LLBC.Iris.ownValCells γt ⟨bi, 0⟩ v_x_llbc $$ [Hbi_sl Hown_x]
    · iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_x.to_ownPlainVal.hasOuterLoan_false).mpr
      iexists vs_x; iframe Hbi_sl Hown_x
    ihave Hret_own : LLBC.Iris.ownVal γt (.borrowMut ℓ_0 v_x_llbc) [.ptr ⟨bi, 0⟩] $$ [Hcells]
    · iapply (ownVal_borrowMut_intro γt ℓ_0 ⟨bi, 0⟩ v_x_llbc) $$ Haddr_0 Hcells
    have hi_fd_proj : i.fd.hasProjSig = Bool.false := by
      rw [hi_fd]; exact hproj_false
    have hi_fd_mut : i.fd.hasMutSignature = Bool.true := by
      rw [hi_fd]
      simp [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
        LLBCSharp.Ty.hasMutBorrows, LLBCSharp.toSymbolicTy]
    unfold LLBCSharp.IrisWP.funSpecPost
    simp only [hi_fd_proj, hi_fd_mut, Bool.false_eq_true, ↓reduceIte]
    rw [hi_fd]
    dsimp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
    have htm_ret : TyMatchesLLBC (.refMut 0 (LLBCSharp.toSymbolicTy τ))
        (.borrowMut ℓ_0 v_x_llbc) hv_x :=
      .mut hnb_sym hplain_x
    have hleaves_ret :
        LLBCSharp.IrisWP.llbcShrLeaves (.refMut 0 (LLBCSharp.toSymbolicTy τ))
          (.borrowMut ℓ_0 v_x_llbc) hv_x = [] := by
      simp [LLBCSharp.IrisWP.llbcShrLeaves, href]
    iexists (.borrowMut ℓ_0 v_x_llbc), hv_x, [fun _ => ITree.ret []], []
    isplitl []
    · ipureintro
      refine ⟨rfl, ?_, rfl, ?_, htm_ret, rfl, hleaves_ret ▸ .nil⟩
      · simp [LLBC.Val.isLLBC, hplain_x.to_ownPlainVal.isLLBC]
      · simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]
    isplitl [Hret_own]
    · iexact Hret_own
    isplitl []
    · dsimp only [rawShrTokBag, List.map]; ipureintro; trivial
    isplitl [HΨ_fupd]
    · iexact HΨ_fupd
    dsimp only [List.zip, List.map, List.filter]
    rw [hv_in_llbc]
    have hlo_param : LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.toSymbolicTy τ) v_x_llbc = [] :=
      llbcLoansAt_eq_nil_of_plain 0 hplain_x
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hshr_nil, List.map]
    rw [BI.BigSepL.bigSepL_singleton.to_eq]
    simp only [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      hlo_param, List.filter_nil, List.map_nil, Bool.not_false]
    dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
    isplit
    · iintro _ Hraw; imodintro; iexact Hraw
    iintro %loanHVs %Φ_p %Ψ_p %hlen_l Hwp_b Hloans Hraw
    irevert Hwp_b
    dsimp only [LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_ret]
    iintro Hwp_b
    imod Hwp_b with HΨ_p
    imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe HΨ_p Hraw
    dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]
    ipureintro; trivial

end LeanDev.LLBC.BoxLeakValLib
