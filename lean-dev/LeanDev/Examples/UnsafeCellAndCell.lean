import LeanDev.Examples.Lib.UnsafeCell
import LeanDev.Elab.CompileLLBC
import LeanDev.UnsafeAutomation

/-!
# `UnsafeCell<T>` Tracked Demo & Safe `Cell<T>` Library (`SemAdtEnv` + Aliasing Demo)

This module builds on `LeanDev.Examples.Lib.UnsafeCell` (`SpecE`, `"pcell"` domain) and delivers
two verified components:

- **Part A (`LeanDev.LLBC.UnsafeCellAndCell.PartA`)**: A Verus-style tracked `UnsafeCell<Int>`
  client (`partAMainDecl`) using `unsafe_cell_new`, `unsafe_cell_get` (`emitBack := true`),
  `unsafe_cell_ptr_write`, `unsafe_cell_ptr_read`, ending `&UnsafeCell<Int>` (running
  `unsafe_cell_get`'s backward closure), and `unsafe_cell_into_inner`, proved safe and exact
  (`v = .val [.lit (.int 84)]`) via `pl_adequate_lit_of_linkedProg_wp_gen`.

- **Part B (`LeanDev.LLBC.UnsafeCellAndCell.PartB`)**: A reusable open `SemAdtEnv` library for
  `Cell<T>` (`cellSpec`, `CellModelF`, `CellGpreS`, `CellS`, `cellAdtOwn`, `cellAdtShr`,
  `cellSemAdtEntry`, `cellAdtEnv`, `WellFormedSemAdtEnv`, `cellMagicSpecs` over `SpecE` with
  `domain := "cell"`, plus parametric `ExternFnBodySound` proofs for `cell_new`,
  `cell_into_inner`, `cell_get`, `cell_set`, `cell_replace`) and the safe `LLBC` aliasing demo
  `alias_test(x : &'0 Cell<Int>, y : &'1 Cell<Int>) -> Int`, verified end-to-end via
  Iris `.NotStuck` `PL` adequacy for **both**:
  - `alias_test(&c, &c) == 20` (`alias_same_adequate`: true aliasing interior mutation)
  - `alias_test(&a, &b) == 10` (`alias_diff_adequate`: disjoint cells)
-/

namespace LeanDev.LLBC.UnsafeCellAndCell

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-!
## Part A: Verus-Style Tracked `UnsafeCell<Int>` Demo
-/

namespace PartA

abbrev unsafeCellNewExtern : ExternFun SpecE :=
  unsafeCellNewExternOf .int "unsafe_cell_new"

abbrev unsafeCellGetExtern : ExternFun SpecE :=
  unsafeCellGetExternOf .int rfl "unsafe_cell_get"

abbrev unsafeCellPtrWriteExtern : ExternFun SpecE :=
  unsafeCellPtrWriteExternOf .int "unsafe_cell_ptr_write"

abbrev unsafeCellPtrReadExtern : ExternFun SpecE :=
  unsafeCellPtrReadExternOf .int "unsafe_cell_ptr_read"

abbrev unsafeCellIntoInnerExtern : ExternFun SpecE :=
  unsafeCellIntoInnerExternOf .int "unsafe_cell_into_inner"

def externFuns : List (ExternFun SpecE) :=
  [unsafeCellNewExtern, unsafeCellGetExtern, unsafeCellPtrWriteExtern,
   unsafeCellPtrReadExtern, unsafeCellIntoInnerExtern]

def externFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("unsafe_cell_new", unsafeCellNewExtern.fSem),
     ("unsafe_cell_get", unsafeCellGetExtern.fSem),
     ("unsafe_cell_ptr_write", unsafeCellPtrWriteExtern.fSem),
     ("unsafe_cell_ptr_read", unsafeCellPtrReadExtern.fSem),
     ("unsafe_cell_into_inner", unsafeCellIntoInnerExtern.fSem)]
    fun _ => none

/-!
### Safe `LLBC` Client (`partAMainDecl`)

```rust
fn main() -> int {
    let u: UnsafeCell<int> = unsafe_cell_new(10);
    let r: &'0 UnsafeCell<int> = &u;
    let p: *mut int = unsafe_cell_get(move r); // emits backward closure on `'0`
    unsafe_cell_ptr_write(copy p, 42);
    let x: int = unsafe_cell_ptr_read(copy p);
    // Ending `'0` runs `unsafe_cell_get`'s backward closure (`release_shr`) before moving `u`:
    let y: int = unsafe_cell_into_inner(move u);
    x + y // = 42 + 42 = 84
}
```
-/

def U_A : TypedVar := Var.of "u" (.unsafeCell .int)
def R_A : TypedVar := Var.of "r" (.ref 0 (.unsafeCell .int))
def P_A : TypedVar := Var.of "p" (.rawPtr .int)
def DUMMY_A : TypedVar := Var.of "_u" .unit
def X_A : TypedVar := Var.of "x" .int
def Y_A : TypedVar := Var.of "y" .int
def RET_A : TypedVar := Var.of "ret" .int

def mainDecl : LLBC.FunDecl :=
  { name := "main"
    regions := [0]
    params := []
    locals := [U_A.decl, R_A.decl, P_A.decl, DUMMY_A.decl, X_A.decl, Y_A.decl]
    retVar := RET_A
    retTy := .int
    body := seq [
      call U_A "unsafe_cell_new" [i 10],
      R_A.assign_to (U_A.borrowed Shr),
      call P_A "unsafe_cell_get" [R_A.moved],
      call DUMMY_A "unsafe_cell_ptr_write" [P_A.copied, i 42],
      call X_A "unsafe_cell_ptr_read" [P_A.copied],
      call Y_A "unsafe_cell_into_inner" [U_A.moved],
      RET_A.assign_to (X_A.copied.add Y_A.copied),
      ret
    ] }

def safeFuns : LLBC.Prog := [mainDecl]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE) (fnEnv := externFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainDecl)

def linkedProg : LinkedProg SpecE where
  safeFuns := safeFuns
  externFuns := externFuns
  safeFnEnv := LLBCSharp.buildFnEnv
    [("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main)]
    fun _ => none

theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := by
  prove_borrow_checks main_borrow_checks

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hmem
  simp only [linkedProg, safeFuns, List.mem_singleton] at hmem
  subst hmem
  exact ⟨_, rfl, main_borrowChecksSem⟩

theorem wp_partA_main {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (pcellMagicSpecs γt) ⊤ (main ()) (fun r => iprop(⌜r = 84⌝)) := by
  dsimp only [main, toSymbolicTy, eraseTyData]
  wp_apply (wp_pcell_new_trigger (pcellMagicSpecsIn_self γt) .int (10 : Int))
  iintro %cid ⟨%v0, %hplain0, Hperm0⟩
  wp_apply (wp_pcell_get_shr_trigger (pcellMagicSpecsIn_self γt) .int cid)
  iintro %o ⟨%γ_sh, %ho, Hshr⟩
  rcases o with ⟨p, q, v_shr⟩
  dsimp only at ho
  subst ho
  wp_apply (wp_pcell_ptr_write_trigger (pcellMagicSpecsIn_self γt) .int cid γ_sh q p v0 (42 : Int)) $$
    Hperm0 Hshr
  iintro %_ ⟨⟨%v1, %hplain1, Hperm1⟩, Hshr1⟩
  have hread := wp_pcell_ptr_read_trigger (GF := GF) (pcellMagicSpecsIn_self γt) .int rfl cid γ_sh q p v1
    (42 : Int) hplain1 (M := ⊤) (Φ_panic := iprop(False))
  dsimp only [toSymbolicTy, eraseTyData, eraseTyToData] at hread
  wp_apply hread $$ Hperm1 Hshr1
  iintro %x_ret ⟨%hx_val, Hperm1', Hshr1'⟩
  subst hx_val
  wp_apply (wp_pcell_release_shr_trigger (pcellMagicSpecsIn_self γt) p q
    (.unsafeCellShr .int cid γ_sh)) $$ Hshr1'
  iintro %_ _
  have hinner := wp_pcell_into_inner_trigger (GF := GF) (pcellMagicSpecsIn_self γt) .int cid v1
    (42 : Int) hplain1 (M := ⊤) (Φ_panic := iprop(False))
  dsimp only [toSymbolicTy, eraseTyData, eraseTyToData] at hinner
  wp_apply hinner $$ Hperm1'
  iintro %y_ret %hy_val
  subst hy_val
  dsimp only [dataToEraseTy]
  simp only [show (42 : Int) + 42 = 84 from rfl]
  itree_steps

theorem partA_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 84)]) := by
  refine pl_adequate_int_of_linkedProg_wp_gen' (GF := LLBC.Iris.LLBCS)
    (by decide) ?_ safe_borrowChecksSem
    (fun [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] γt =>
      @pcellMagicSpecs _ _ (linkedProgGS linkedProg) _ γt)
    ?_ 84 (sig := mainDecl.sig) rfl rfl rfl main
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) rfl
    (wrapFnToSem_nil_int_eq (fd := mainDecl))
    (fun [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] γt =>
      @wp_partA_main _ _ (linkedProgGS linkedProg) _ γt)
  · extern_mem_cases
    · exact unsafeCellNew_wellFormed .int
    · exact unsafeCellGet_wellFormed .int rfl
    · exact unsafeCellPtrWrite_wellFormed .int
    · exact unsafeCellPtrRead_wellFormed .int
    · exact unsafeCellIntoInner_wellFormed .int
  · intro _
    letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := linkedProgGS linkedProg
    extern_mem_cases
    · exact unsafeCellNew_externFnBodySound .int rfl rfl hasPCellMagicSpecs_self
    · exact unsafeCellGet_externFnBodySound .int rfl rfl hasPCellMagicSpecs_self
    · exact unsafeCellPtrWrite_externFnBodySound .int rfl rfl hasPCellMagicSpecs_self
    · exact unsafeCellPtrRead_externFnBodySound .int rfl rfl hasPCellMagicSpecs_self
    · exact unsafeCellIntoInner_externFnBodySound .int rfl rfl hasPCellMagicSpecs_self

end PartA

/-!
## Part B: Reusable `Cell<T>` `SemAdtEnv` Library + Aliasing Demo
-/

namespace PartB

/-! ### B.1 Reusable `Cell<T>` Ghost State (`CellModelF`, `CellGpreS`, `CellS`) -/

section GhostState

/-- Exclusive-authoritative logical model resource for a `Cell<T>`, tracking `DataVal`. -/
abbrev CellModelF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.ExclAuth.ExclAuthURF (_root_.Iris.constOF (_root_.Iris.DiscreteO LLBCSharp.DataVal))

/-- Composable functor presence class for `Cell<T>` logical model resources. -/
class CellGpreS (GF : BundledGFunctors) where
  cellElem : _root_.Iris.ElemG GF CellModelF

attribute [reducible, instance] CellGpreS.cellElem

/-- Canonical `BundledGFunctors` extending `LLBC.Iris.LLBCS` at index `13` with `CellModelF`. -/
def CellS : BundledGFunctors :=
  extendLLBCS [⟨CellModelF⟩]

instance instCellGpreS_CellS : CellGpreS CellS where
  cellElem := ⟨13, rfl⟩

instance instLLBCBaseGpreS_CellS : LLBC.Iris.LLBCBaseGpreS .hasLC CellS :=
  instLLBCBaseGpreS_extendLLBCS _

section CellModelLemmas

/-- Authoritative half `●E hv` held inside `Cell<T>`'s invariant (`adtOwn` / `NaCInv`). -/
def cellModelAuth {GF : BundledGFunctors} [C : CellGpreS GF]
    (cid : _root_.Iris.GName) (dv : LLBCSharp.DataVal) : IProp GF :=
  _root_.Iris.iOwn (E := C.cellElem) cid
    (_root_.Iris.ExclAuth.auth (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) ⟨dv⟩ :
      CellModelF.ap (IProp GF))

/-- Client fragment `◯E hv` exposed via `SpecE` (`domain := "cell"`). -/
def cellModel {GF : BundledGFunctors} [C : CellGpreS GF]
    (cid : _root_.Iris.GName) (dv : LLBCSharp.DataVal) : IProp GF :=
  _root_.Iris.iOwn (E := C.cellElem) cid
    (_root_.Iris.ExclAuth.frag (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) ⟨dv⟩ :
      CellModelF.ap (IProp GF))

instance instTimelessCellModelAuth {GF : BundledGFunctors} [CellGpreS GF]
    (cid : _root_.Iris.GName) (dv : LLBCSharp.DataVal) :
    BI.Timeless (PROP := IProp GF) (cellModelAuth cid dv) := by
  unfold cellModelAuth; infer_instance

instance instTimelessCellModel {GF : BundledGFunctors} [CellGpreS GF]
    (cid : _root_.Iris.GName) (dv : LLBCSharp.DataVal) :
    BI.Timeless (PROP := IProp GF) (cellModel cid dv) := by
  unfold cellModel; infer_instance

theorem cellModel_alloc {GF : BundledGFunctors} [C : CellGpreS GF] (dv : LLBCSharp.DataVal) :
    ⊢@{IProp GF} |==> ∃ cid : _root_.Iris.GName, cellModelAuth cid dv ∗ cellModel cid dv := by
  let a_auth : CellModelF.ap (IProp GF) :=
    _root_.Iris.ExclAuth.auth (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) ⟨dv⟩
  let a_frag : CellModelF.ap (IProp GF) :=
    _root_.Iris.ExclAuth.frag (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) ⟨dv⟩
  imod (_root_.Iris.iOwn_alloc (E := C.cellElem) (a_auth • a_frag)
      _root_.Iris.ExclAuth.valid) with ⟨%cid, Hown⟩
  imodintro
  iexists cid
  icases (_root_.Iris.iOwn_op (E := C.cellElem) (γ := cid) (a1 := a_auth) (a2 := a_frag)).mp $$ Hown with
    ⟨Ha, Hf⟩
  unfold cellModelAuth cellModel
  iframe Ha Hf

theorem cellModel_agree {GF : BundledGFunctors} [C : CellGpreS GF]
    {cid : _root_.Iris.GName} {dv₁ dv₂ : LLBCSharp.DataVal} :
    ⊢@{IProp GF} cellModelAuth cid dv₁ -∗ cellModel cid dv₂ -∗ ⌜dv₁ = dv₂⌝ := by
  iintro Ha Hf
  unfold cellModelAuth cellModel
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := C.cellElem) (γ := cid)) $$ [$Ha $Hf]
  ipureintro
  have heq : (_root_.Iris.DiscreteO.mk dv₁) = (_root_.Iris.DiscreteO.mk dv₂) :=
    _root_.Iris.ExclAuth.agree hv
  exact congrArg _root_.Iris.DiscreteO.car heq

theorem cellModel_update {GF : BundledGFunctors} [C : CellGpreS GF]
    {cid : _root_.Iris.GName} {dv₁ dv₂ : LLBCSharp.DataVal}
    (dv' : LLBCSharp.DataVal) :
    ⊢@{IProp GF} cellModelAuth cid dv₁ -∗ cellModel cid dv₂ ==∗
      cellModelAuth cid dv' ∗ cellModel cid dv' := by
  iintro Ha Hf
  unfold cellModelAuth cellModel
  let a_auth : CellModelF.ap (IProp GF) :=
    _root_.Iris.ExclAuth.auth (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) ⟨dv₁⟩
  let a_frag : CellModelF.ap (IProp GF) :=
    _root_.Iris.ExclAuth.frag (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) ⟨dv₂⟩
  let a_auth' : CellModelF.ap (IProp GF) :=
    _root_.Iris.ExclAuth.auth (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) ⟨dv'⟩
  let a_frag' : CellModelF.ap (IProp GF) :=
    _root_.Iris.ExclAuth.frag (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) ⟨dv'⟩
  have hupd : (a_auth • a_frag) ~~> (a_auth' • a_frag') :=
    _root_.Iris.ExclAuth.update
  imod (_root_.Iris.iOwn_update_op (E := C.cellElem) hupd) $$ [Ha Hf] with H'
  · iframe Ha Hf
  imodintro
  icases (_root_.Iris.iOwn_op (E := C.cellElem) (γ := cid) (a1 := a_auth') (a2 := a_frag')).mp $$ H' with
    ⟨Ha', Hf'⟩
  iframe Ha' Hf'

end CellModelLemmas

end GhostState

/-! ### B.2 Open `Cell<T>` `SemAdtEntry` and `SemAdtEnv` (`cellAdtEnv`) -/

section OpenAdt

/-- `LLBC.AdtSpec` for `Cell<τ>`: non-`Freeze`, non-`Sync`, `Send` iff `τ.isSend`,
    logical model `.nat` carrying the `CellModelF` ghost name `cid`. -/
def cellSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "Cell" (.cons τ .nil) (τ.sizeof - 1) .nat
    { isFreeze := false, isSend := τ.isSend, isSync := false }

theorem cellSpec_sizeof (τ : LLBC.Ty) : (cellSpec τ).sizeof = τ.sizeof := by
  have h := τ.sizeof_pos
  simp only [LLBC.AdtSpec.sizeof, cellSpec]
  omega

/-- Base-GS variant of `UnsafeCellPermSem` (`[LLBCBaseGS hlc GF]`), definitionally equal to
    `LLBC.Iris.UnsafeCellPermSem I_T γt pcid v` whenever `[LLBCGS hlc GF]` is in scope. -/
def cellInnerPerm {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (pcid : LLBC.CellId) (v : LLBC.Val) : IProp GF := iprop%
  ∃ vs_p, LLBC.Iris.pcellFrag pcid (some vs_p) ∗ I_T.own γt v vs_p

/-- Semantic owned `Cell<T>` invariant (unconditionally `Timeless` for all `T`, even `!Send`). -/
def cellAdtOwn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF := iprop%
  ∃ (cid : _root_.Iris.GName) (pcid : LLBC.CellId) (v : LLBC.Val) (hv : LLBCSharp.DataVal),
    ⌜mv = .nat cid ∧ ownAux = .nat pcid ∧ vs.length = τ.sizeof ∧
      LLBC.OwnPlainValTyLLBC τ v hv ∧ (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T)⌝ ∗
    LLBC.Iris.pcellAuth pcid (some vs) ∗
    (∃ q_idle, LLBC.Iris.pcellPark pcid 1 q_idle) ∗
    cellInnerPerm I_T γt pcid v ∗
    cellModelAuth cid hv

/-- Semantic shared `&Cell<T>` invariant: physical slice delegated to `P_pcell` (`pcellN .@ pcid`),
    logical `cellInnerPerm ∗ cellModelAuth` wrapped inside `NaCInv` (`unsyncN .@ pcid` on `γt.naPool`). -/
def cellAdtShr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (q : Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) : IProp GF := iprop%
  ∃ (cid : _root_.Iris.GName) (pcid : LLBC.CellId) (γ_sh γ_na : _root_.Iris.GName),
    ⌜mv = .nat cid ∧ shrAux = .prod (.nat pcid) (.prod (.nat γ_sh) (.nat γ_na)) ∧
      (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T)⌝ ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ pcid) γ_sh
      (LLBC.Iris.P_pcell a τ pcid γ_sh) ∗
    _root_.Iris.CancelableInvariant.own γ_sh q ∗
    LLBC.Iris.NaCInv.na_cinv γt.naPool (LLBC.Iris.unsyncN .@ pcid) γ_na
      (iprop(∃ v hv, ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
        cellInnerPerm I_T γt pcid v ∗ cellModelAuth cid hv)) ∗
    LLBC.Iris.NaCInv.own γ_na q

private theorem unsyncN_cid_sub_syncN (pcid : LLBC.CellId) :
    (↑(LLBC.Iris.unsyncN .@ pcid) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (_root_.nclose_subseteq _ _) LLBC.Iris.unsyncN_sub_syncN

/-- Reusable `SemAdtEntry` for `Cell<T>`. -/
def cellSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) :
    LLBC.Iris.SemAdtEntry hlc GF (cellSpec τ) where
  adtOwn := cellAdtOwn τ I_T
  adtShr := cellAdtShr τ I_T
  timeless_own _ _ _ _ := by
    letI := I_T.timeless_own
    unfold cellAdtOwn cellInnerPerm
    infer_instance
  fractional_shr γt a mv shrAux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold cellAdtShr
      iintro ⟨%cid, %pcid, %γ_sh, %γ_na, %hpure, #Hcinv, Hown_sh, #Hna_cinv, Hown_na⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh r) p q).mp $$ Hown_sh with
        ⟨Hown_sh1, Hown_sh2⟩
      icases (Fractional.fractional (Φ := fun r =>
          LLBC.Iris.NaCInv.own (GF := GF) γ_na r) p q).mp $$ Hown_na with
        ⟨Hown_na1, Hown_na2⟩
      isplitl [Hown_sh1 Hown_na1]
      · iexists cid, pcid, γ_sh, γ_na
        isplitl []; · ipureintro; exact hpure
        iframe Hcinv Hown_sh1 Hna_cinv Hown_na1
      · iexists cid, pcid, γ_sh, γ_na
        isplitl []; · ipureintro; exact hpure
        iframe Hcinv Hown_sh2 Hna_cinv Hown_na2
    · unfold cellAdtShr
      iintro ⟨⟨%cid₁, %pcid₁, %γ_sh1, %γ_na1, ⟨%hmv1, %hshr1, %hsend1⟩, #Hcinv1, Hsh1, #Hna1, Hna1'⟩,
              ⟨%cid₂, %pcid₂, %γ_sh2, %γ_na2, ⟨%hmv2, %hshr2, _⟩, _, Hsh2, _, Hna2'⟩⟩
      rw [hmv1] at hmv2; injection hmv2 with hcid; subst hcid
      rw [hshr1] at hshr2
      injection hshr2 with hpcid_nat hrest
      injection hrest with hγsh_nat hγna_nat
      injection hpcid_nat with hpcid
      injection hγsh_nat with hγsh
      injection hγna_nat with hγna
      subst hpcid hγsh hγna
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh1 r) p q).mpr $$ [$Hsh1 $Hsh2] with
        Hsh
      icases (Fractional.fractional (Φ := fun r =>
          LLBC.Iris.NaCInv.own (GF := GF) γ_na1 r) p q).mpr $$ [$Hna1' $Hna2'] with
        Hna
      iexists cid₁, pcid₁, γ_sh1, γ_na1
      isplitl []; · ipureintro; exact ⟨hmv1, hshr1, hsend1⟩
      iframe Hcinv1 Hsh Hna1 Hna
  share {E γt a mv ownAux vs} hlen := by
    rw [cellSpec_sizeof] at hlen
    unfold cellAdtOwn
    iintro ⟨Hsl, %cid, %pcid, %v, %hv, ⟨%hmv, %haux, %hlen_vs, %hplain, %hsend⟩,
      Hauth, Hpark, Hperm, Hmauth⟩
    imod (LLBC.Iris.pcell_share (E := E) (τ := τ)) $$ Hsl [//] Hauth Hpark with
      ⟨%γ_sh, Hcinv, Hown_sh⟩
    imod (LLBC.Iris.NaCInv.alloc (p := γt.naPool) (E := E) (N := LLBC.Iris.unsyncN .@ pcid)
        (P := iprop(∃ v hv, ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
          cellInnerPerm I_T γt pcid v ∗ cellModelAuth cid hv)))
        $$ [Hperm Hmauth] with ⟨%γ_na, Hna_cinv, Hown_na⟩
    · inext
      iexists v, hv
      isplitl []; · ipureintro; exact hplain
      iframe Hperm Hmauth
    imodintro
    iexists (.prod (.nat pcid) (.prod (.nat γ_sh) (.nat γ_na)))
    unfold cellAdtShr
    iexists cid, pcid, γ_sh, γ_na
    isplitl []; · ipureintro; exact ⟨hmv, rfl, hsend⟩
    iframe Hcinv Hown_sh Hna_cinv Hown_na
  unshare {E γt a mv shrAux} hsub := by
    letI := I_T.timeless_own
    unfold cellAdtShr
    iintro ⟨%cid, %pcid, %γ_sh, %γ_na, ⟨%hmv, %hshr, %hsend⟩, #Hcinv, Hown_sh, #Hna_cinv, Hown_na⟩
    imod (LLBC.Iris.NaCInv.cancel (CoPset.subseteq_trans (unsyncN_cid_sub_syncN pcid) hsub)) $$
      Hna_cinv Hown_na with Hlat
    haveI : BI.Timeless (PROP := IProp GF)
        (iprop(∃ v hv, ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
          cellInnerPerm I_T γt pcid v ∗ cellModelAuth cid hv)) := by
      unfold cellInnerPerm; infer_instance
    imod Hlat with ⟨%v, %hv, %hplain, Hperm, Hmauth⟩
    imod (LLBC.Iris.pcell_unshare hsub) $$ Hcinv Hown_sh with ⟨%vs', %hlen', Hsl', Hauth', Hpark'⟩
    imodintro
    iexists (.nat pcid), vs'
    isplitl []; · ipureintro; rw [cellSpec_sizeof]; exact hlen'
    iframe Hsl'
    unfold cellAdtOwn
    iexists cid, pcid, v, hv
    isplitl []; · ipureintro; exact ⟨hmv, rfl, hlen', hplain, hsend⟩
    iframe Hauth' Hpark' Hperm Hmauth
  hSend hsend_s mv aux vs γt γt' _ := by
    dsimp only [cellSpec] at hsend_s
    unfold cellAdtOwn
    iintro ⟨%cid, %pcid, %v, %hv, ⟨%hmv, %haux, %hlen, %hplain, %hsend_I⟩,
      Hauth, Hpark, Hperm, Hmauth⟩
    irevert Hperm
    unfold cellInnerPerm
    iintro ⟨%vs_p, Hfrag, Hown_T⟩
    have Hsend_T := hsend_I hsend_s hv v vs_p γt γt' hplain
    iexists cid, pcid, v, hv
    isplitl []; · ipureintro; exact ⟨hmv, haux, hlen, hplain, hsend_I⟩
    iframe Hauth Hpark Hmauth
    iexists vs_p
    iframe Hfrag
    iapply Hsend_T $$ Hown_T
  hSync hsync_s := by
    dsimp only [cellSpec] at hsync_s
    cases hsync_s
  hForget := by intros; iintro _; imodintro; istop; exact BI.BigSepL.bigSepL_nil_intro

/-- Standalone open `SemAdtEnv` handling `Cell<T>`. -/
def cellAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  match s.typeArgs, args with
  | .cons τ .nil, [(τ', I_T)] =>
    if h : s = cellSpec τ ∧ τ' = τ then
      h.1 ▸ cellSemAdtEntry τ I_T
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _ => LLBC.Iris.SemAdtEntry.empty s

/-- Extensible predicate stating `adtEnv` handles `cellSpec τ` via `cellSemAdtEntry`.
    Reusable across larger `SemAdtEnv`s (e.g., `Cell + RefCell + Rc`). -/
def HasCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  ∀ (τ : LLBC.Ty),
    LLBC.Iris.evalAdtSpecSem adtEnv (cellSpec τ) =
      cellSemAdtEntry τ (LLBC.Iris.evalTySem adtEnv τ)

theorem cellAdtEnv_hasCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF] :
    HasCellAdtEnv (cellAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
    cellSpec, cellAdtEnv]
  exact (dite_eq_left_of_eq_true (eq_true (And.intro rfl rfl : _ ∧ τ = τ))).trans rfl

theorem cellAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (cellAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries cellAdtEnv

/-- Adapter lifting `cellAdtEnv` to `∀ {hlc} {GF} [LLBCBaseGS hlc GF], SemAdtEnv hlc GF`
    (returning `SemAdtEnv.empty` for `GF` without `CellGpreS GF`). -/
noncomputable def cellAdtEnvOrEmpty {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  open Classical in
  if h : Nonempty (CellGpreS GF) then
    letI : CellGpreS GF := Classical.choice h
    cellAdtEnv
  else LLBC.Iris.SemAdtEnv.empty

theorem cellAdtEnvOrEmpty_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (cellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  open Classical in
  unfold cellAdtEnvOrEmpty
  split
  · next h =>
    letI := Classical.choice h
    exact cellAdtEnv_wf
  · exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem cellAdtEnvOrEmpty_hasCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (CellGpreS GF)) :
    letI : CellGpreS GF := Classical.choice h
    HasCellAdtEnv (cellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  intro τ
  open Classical in
  unfold cellAdtEnvOrEmpty
  simp only [h, ↓reduceDIte]
  exact @cellAdtEnv_hasCellAdtEnv hlc GF _ (Classical.choice h) τ

end OpenAdt

/-! ### B.3 `Cell<T>` Signatures, `PL` Implementations, & `ITree` Specs (`domain := "cell"`) -/

section CellSignaturesAndSpecs

def cellNewSigOf (τ : LLBC.Ty) (name : String := "cell_new") : LLBC.FunSig :=
  { name, regions := [], params := [("x", τ)], retTy := .adt (cellSpec τ) }

def cellIntoInnerSigOf (τ : LLBC.Ty) (name : String := "cell_into_inner") : LLBC.FunSig :=
  { name, regions := [], params := [("c", .adt (cellSpec τ))], retTy := τ }

def cellGetSigOf (τ : LLBC.Ty) (name : String := "cell_get") : LLBC.FunSig :=
  { name, regions := [0], params := [("c", .ref 0 (.adt (cellSpec τ)))], retTy := τ }

def cellSetSigOf (τ : LLBC.Ty) (name : String := "cell_set") : LLBC.FunSig :=
  { name, regions := [0], params := [("c", .ref 0 (.adt (cellSpec τ))), ("x", τ)], retTy := .unit }

def cellReplaceSigOf (τ : LLBC.Ty) (name : String := "cell_replace") : LLBC.FunSig :=
  { name, regions := [0], params := [("c", .ref 0 (.adt (cellSpec τ))), ("x", τ)], retTy := τ }

def cellNewPLDeclOf (τ : LLBC.Ty) (name : String := "cell_new") : PL.FunDecl :=
  { name, params := ["x"], locals := [], retVar := "ret", retSz := τ.sizeof,
    body := .seq (.assign (.var "ret") (.op (.copy (.var "x") τ.sizeof))) .ret }

def cellIntoInnerPLDeclOf (τ : LLBC.Ty) (name : String := "cell_into_inner") : PL.FunDecl :=
  { name, params := ["c"], locals := [], retVar := "ret", retSz := τ.sizeof,
    body := .seq (.assign (.var "ret") (.op (.copy (.var "c") τ.sizeof))) .ret }

def cellGetPLDeclOf (τ : LLBC.Ty) (name : String := "cell_get") : PL.FunDecl :=
  { name, params := ["c"], locals := [], retVar := "ret", retSz := τ.sizeof,
    body := .seq (.assign (.var "ret") (.op (.copy (.deref (.var "c")) τ.sizeof))) .ret }

def cellSetPLDeclOf (τ : LLBC.Ty) (name : String := "cell_set") : PL.FunDecl :=
  { name, params := ["c", "x"], locals := [], retVar := "ret", retSz := 1,
    body := .seq (.assign (.deref (.var "c")) (.op (.copy (.var "x") τ.sizeof)))
      (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret) }

def cellReplacePLDeclOf (τ : LLBC.Ty) (name : String := "cell_replace") : PL.FunDecl :=
  { name, params := ["c", "x"], locals := [], retVar := "ret", retSz := τ.sizeof,
    body := .seq (.assign (.var "ret") (.op (.copy (.deref (.var "c")) τ.sizeof)))
      (.seq (.assign (.deref (.var "c")) (.op (.copy (.var "x") τ.sizeof))) .ret) }

/-! #### ITree Models (`SpecE`, `domain := "cell"`) -/

def cellNewCore (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE) Nat :=
  SpecE.call "cell" "new" [toDataVal (toSymbolicTy τ) x]
    (.data (.adt "Cell" .nat)) (some (1, .bot τ))

def cellNewFnOf (τ : LLBC.Ty) (name : String := "cell_new") :
    FnLean SpecE (cellNewSigOf τ name).toSymbolicStub :=
  fun x =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (UnsafeAutomation.eraseReturn_noRegions (E := SpecE) rfl).symm)
      (cellNewCore τ x)

def cellIntoInnerCore (τ : LLBC.Ty) (cid : Nat) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "cell" "into_inner" [.adt "Cell" (.nat cid)]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z => .ret (dataToEraseTy (toSymbolicTy τ) z)

def cellIntoInnerFnOf (τ : LLBC.Ty) (name : String := "cell_into_inner") :
    FnLean SpecE (cellIntoInnerSigOf τ name).toSymbolicStub :=
  fun cid =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (UnsafeAutomation.eraseReturn_noRegions (E := SpecE) rfl).symm)
      (cellIntoInnerCore τ cid)

private theorem cellSpec_hasBorrows_eq (τ : LLBC.Ty) :
    (cellSpec τ).hasBorrows = (toSymbolicTy τ).hasBorrows := by
  simp [cellSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
    LLBC.TyList.hasBorrows, toSymbolicTy_hasBorrows]

private theorem cellSpec_hasMutBorrows (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) :
    (LLBCSharp.Ty.adt (cellSpec τ)).hasMutBorrows = Bool.false :=
  LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (by
    dsimp only [LLBCSharp.Ty.hasBorrows]
    rw [cellSpec_hasBorrows_eq]
    exact hnb)

private theorem cellGetSig_noMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (cellGetSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  dsimp only [cellGetSigOf, LLBC.FunSig.toSymbolicStub]
  simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
    LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
  have h1 : (cellSpec τ).hasMutBorrowsIn (cellSpec τ).allRegions = Bool.false :=
    cellSpec_hasMutBorrows τ hnb
  have h2 : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
    hasMutBorrows_eq_false_of_hasBorrows_false hnb
  rw [h1, h2]

private theorem cellSetSig_noMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (cellSetSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  dsimp only [cellSetSigOf, LLBC.FunSig.toSymbolicStub]
  simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
    LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
  have h1 : (cellSpec τ).hasMutBorrowsIn (cellSpec τ).allRegions = Bool.false :=
    cellSpec_hasMutBorrows τ hnb
  have h2 : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
    hasMutBorrows_eq_false_of_hasBorrows_false hnb
  rw [h1, h2]

private theorem cellReplaceSig_noMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (cellReplaceSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  dsimp only [cellReplaceSigOf, LLBC.FunSig.toSymbolicStub]
  simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
    LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
  have h1 : (cellSpec τ).hasMutBorrowsIn (cellSpec τ).allRegions = Bool.false :=
    cellSpec_hasMutBorrows τ hnb
  have h2 : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
    hasMutBorrows_eq_false_of_hasBorrows_false hnb
  rw [h1, h2]; rfl

def cellGetCore (τ : LLBC.Ty) (cid : Nat) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "cell" "get" [.adt "Cell" (.nat cid)]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z => .ret (dataToEraseTy (toSymbolicTy τ) z)

def cellGetFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_get") :
    FnLean SpecE (cellGetSigOf τ name).toSymbolicStub :=
  fun cid =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
        (by rw [EraseReturn, cellGetSig_noMut τ hnb name]
            simp [cellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]))
      (cellGetCore τ cid)

def cellSetCore (τ : LLBC.Ty) (cid : Nat) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE) Unit :=
  SpecE.call "cell" "set" [.adt "Cell" (.nat cid), toDataVal (toSymbolicTy τ) x]
    (.data .unit) (some (1, .bot τ))

def cellSetFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_set") :
    FnLean SpecE (cellSetSigOf τ name).toSymbolicStub :=
  fun args =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
        (by rw [EraseReturn, cellSetSig_noMut τ hnb name]
            simp [cellSetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]))
      (cellSetCore τ args.1 args.2)

def cellReplaceCore (τ : LLBC.Ty) (cid : Nat) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "cell" "replace" [.adt "Cell" (.nat cid), toDataVal (toSymbolicTy τ) x]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z => .ret (dataToEraseTy (toSymbolicTy τ) z)

def cellReplaceFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_replace") :
    FnLean SpecE (cellReplaceSigOf τ name).toSymbolicStub :=
  fun args =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
        (by rw [EraseReturn, cellReplaceSig_noMut τ hnb name]
            simp [cellReplaceSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]))
      (cellReplaceCore τ args.1 args.2)

/-! #### `ExternFun` Packagers -/

abbrev cellNewExternOf (τ : LLBC.Ty) (name : String := "cell_new") : ExternFun SpecE :=
  ExternFun.ofFnLean (cellNewSigOf τ name) (cellNewPLDeclOf τ name) (cellNewFnOf τ name)

abbrev cellIntoInnerExternOf (τ : LLBC.Ty) (name : String := "cell_into_inner") :
    ExternFun SpecE :=
  ExternFun.ofFnLean (cellIntoInnerSigOf τ name) (cellIntoInnerPLDeclOf τ name)
    (cellIntoInnerFnOf τ name)

abbrev cellGetExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_get") : ExternFun SpecE :=
  ExternFun.ofFnLean (cellGetSigOf τ name) (cellGetPLDeclOf τ name) (cellGetFnOf τ hnb name)

abbrev cellSetExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_set") : ExternFun SpecE :=
  ExternFun.ofFnLean (cellSetSigOf τ name) (cellSetPLDeclOf τ name) (cellSetFnOf τ hnb name)

abbrev cellReplaceExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_replace") : ExternFun SpecE :=
  ExternFun.ofFnLean (cellReplaceSigOf τ name) (cellReplacePLDeclOf τ name)
    (cellReplaceFnOf τ hnb name)

/-! #### `HoareMagicSpec` for `domain := "cell"` -/

def cellMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF] (_γt : LLBC.ThreadId) (c : SpecCall) :
    Option (HoareMagicSpec GF SpecE c) :=
  match c with
  | ⟨"cell", "new", [hv_x], some (_, .bot τ), .data (.adt "Cell" .nat)⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜hv = hv_x ∧ LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝)
        Post := fun hv res => iprop(∃ cid : _root_.Iris.GName,
          ⌜res = cid⌝ ∗ cellModel cid hv) }
  | ⟨"cell", "into_inner", [.adt "Cell" (.nat cid)], some (_, .bot τ), .data dt⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗ cellModel cid hv)
        Post := fun hv res => iprop(⌜toDataValD dt res = hv⌝) }
  | ⟨"cell", "get", [.adt "Cell" (.nat cid)], some (_, .bot τ), .data dt⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗ cellModel cid hv)
        Post := fun hv res => iprop(⌜toDataValD dt res = hv⌝ ∗ cellModel cid hv) }
  | ⟨"cell", "set", [.adt "Cell" (.nat cid), hv_new], some (_, .bot τ), .data .unit⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv_old => iprop(⌜LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗
          cellModel cid hv_old)
        Post := fun _ _ => iprop(cellModel cid hv_new) }
  | ⟨"cell", "replace", [.adt "Cell" (.nat cid), hv_new], some (_, .bot τ), .data dt⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv_old => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv_old dt ∧
            LLBCSharp.DataValHasTy hv_new dt⌝ ∗ cellModel cid hv_old)
        Post := fun hv_old res => iprop(⌜toDataValD dt res = hv_old⌝ ∗ cellModel cid hv_new) }
  | _ => none

def cellMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) : MagicSpecs GF SpecE :=
  MagicSpecs.ofHoare (cellMagicSpec γt)

def HasCellMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) : Prop :=
  ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "cell" →
    (MSpecs γt).run c M Ψ ⊢ |={M}=> (cellMagicSpecs γt).run c M Ψ

theorem hasCellMagicSpecs_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF] :
    HasCellMagicSpecs (cellMagicSpecs (hlc := hlc) (GF := GF)) := by
  intro _ _ _ _ _; exact fupd_intro

theorem hasCellMagicSpecs_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    (specs : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (hcell : ∀ γt, specs γt "cell" = cellMagicSpecs γt) :
    HasCellMagicSpecs (fun γt => MagicSpecs.ofDomains (specs γt)) := by
  intro γt c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, hcell γt]
  exact fupd_intro

def CellMagicSpecsIn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    (_γt : LLBC.ThreadId) (MSpec : MagicSpecs GF SpecE) : Prop :=
  ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "cell" →
    (cellMagicSpecs _γt).run c M Ψ ⊢ MSpec.run c M Ψ

theorem cellMagicSpecsIn_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) :
    CellMagicSpecsIn γt (cellMagicSpecs (hlc := hlc) (GF := GF) γt) := by
  intro _ _ _ _; exact .rfl

theorem cellMagicSpecsIn_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (specs : String → MagicSpecs GF SpecE)
    (hcell : specs "cell" = cellMagicSpecs γt) :
    CellMagicSpecsIn γt (MagicSpecs.ofDomains specs) := by
  intro c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, hcell]

theorem wpWith_cell_new {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) (Φ : Nat → IProp GF)
    (hval : LLBCSharp.DataValHasTy (toDataVal (toSymbolicTy τ) x) (eraseTyData (toSymbolicTy τ))) :
    (∀ (cid : _root_.Iris.GName),
      cellModel cid (toDataVal (toSymbolicTy τ) x) ={M}=∗ Φ cid) -∗
    wpWith MSpec M Φ_panic (cellNewCore τ x) Φ := by
  iintro Hk
  dsimp only [cellNewCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [cellMagicSpecs, MagicSpecs.ofHoare, cellMagicSpec]
  imodintro
  iexists (toDataVal (toSymbolicTy τ) x)
  isplitl []
  · ipureintro; exact ⟨rfl, hval⟩
  · iintro %res ⟨%cid, %hres, Hmod⟩
    subst hres
    iapply Hk $$ Hmod

theorem wpWith_cell_into_inner {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (cid : Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (Φ : eraseTy (toSymbolicTy τ) → IProp GF) :
    cellModel cid hv -∗
    (∀ (x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) x) = hv⌝ ={M}=∗ Φ x) -∗
    wpWith MSpec M Φ_panic (cellIntoInnerCore τ cid) Φ := by
  iintro Hmod Hk
  dsimp only [cellIntoInnerCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [cellMagicSpecs, MagicSpecs.ofHoare, cellMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact ⟨trivial, hval⟩
    · iexact Hmod
  · iintro %z %hz
    rw [wpWith_ret]
    iapply Hk $$ %(dataToEraseTy (toSymbolicTy τ) z) []
    ipureintro
    rw [toDataValD_eraseTyToData, toDataVal_dataToEraseTy]
    exact hz

theorem wpWith_cell_get {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (cid : Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (Φ : eraseTy (toSymbolicTy τ) → IProp GF) :
    cellModel cid hv -∗
    (∀ (x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) x) = hv⌝ -∗
      cellModel cid hv ={M}=∗ Φ x) -∗
    wpWith MSpec M Φ_panic (cellGetCore τ cid) Φ := by
  iintro Hmod Hk
  dsimp only [cellGetCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [cellMagicSpecs, MagicSpecs.ofHoare, cellMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact ⟨trivial, hval⟩
    · iexact Hmod
  · iintro %z ⟨%hz, Hmod'⟩
    rw [wpWith_ret]
    iapply Hk $$ %(dataToEraseTy (toSymbolicTy τ) z) [] Hmod'
    ipureintro
    rw [toDataValD_eraseTyToData, toDataVal_dataToEraseTy]
    exact hz

theorem wpWith_cell_set {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (cid : Nat) (hv_old : LLBCSharp.DataVal) (x : eraseTy (toSymbolicTy τ))
    (hval_new : LLBCSharp.DataValHasTy (toDataVal (toSymbolicTy τ) x) (eraseTyData (toSymbolicTy τ)))
    (Φ : Unit → IProp GF) :
    cellModel cid hv_old -∗
    (cellModel cid (toDataVal (toSymbolicTy τ) x) ={M}=∗ Φ ()) -∗
    wpWith MSpec M Φ_panic (cellSetCore τ cid x) Φ := by
  iintro Hmod Hk
  dsimp only [cellSetCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [cellMagicSpecs, MagicSpecs.ofHoare, cellMagicSpec]
  imodintro
  iexists hv_old
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact hval_new
    · iexact Hmod
  · iintro %_ Hmod'
    iapply Hk $$ Hmod'

theorem wpWith_cell_replace {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (cid : Nat) (hv_old : LLBCSharp.DataVal) (x : eraseTy (toSymbolicTy τ))
    (hval_old : LLBCSharp.DataValHasTy hv_old (eraseTyData (toSymbolicTy τ)))
    (hval_new : LLBCSharp.DataValHasTy (toDataVal (toSymbolicTy τ) x) (eraseTyData (toSymbolicTy τ)))
    (Φ : eraseTy (toSymbolicTy τ) → IProp GF) :
    cellModel cid hv_old -∗
    (∀ (old_x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) old_x) = hv_old⌝ -∗
      cellModel cid (toDataVal (toSymbolicTy τ) x) ={M}=∗ Φ old_x) -∗
    wpWith MSpec M Φ_panic (cellReplaceCore τ cid x) Φ := by
  iintro Hmod Hk
  dsimp only [cellReplaceCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [cellMagicSpecs, MagicSpecs.ofHoare, cellMagicSpec]
  imodintro
  iexists hv_old
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact ⟨trivial, hval_old, hval_new⟩
    · iexact Hmod
  · iintro %z ⟨%hz, Hmod'⟩
    rw [wpWith_ret]
    iapply Hk $$ %(dataToEraseTy (toSymbolicTy τ) z) [] Hmod'
    ipureintro
    rw [toDataValD_eraseTyToData, toDataVal_dataToEraseTy]
    exact hz

/-! #### Trigger-Level Direct-Style `ITree` WPs for `Cell<T>` (for `wp_apply`) -/

theorem wp_cell_new_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ⊢@{IProp GF}
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "cell", op := "new", args := [toDataVal (toSymbolicTy τ) x],
            extra := some (1, .bot τ), ret := .data (.adt "Cell" .nat) })
        (fun cid => cellModel cid (toDataVal (toSymbolicTy τ) x)) := by
  have h := wpWith_cell_new (GF := GF) hin (M := M) (Φ_panic := Φ_panic) τ x
    (fun cid => cellModel cid (toDataVal (toSymbolicTy τ) x)) (toDataVal_hasTy (toSymbolicTy τ) x)
  dsimp only [cellNewCore, SpecE.call] at h
  iapply h
  iintro %cid Hmod
  imodintro
  iexact Hmod

theorem wp_cell_into_inner_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (dt : LLBCSharp.DataTy) (cid : Nat) {hv : LLBCSharp.DataVal}
    (x : eraseTy (toSymbolicTy τ))
    (hdt : dt = eraseTyData (toSymbolicTy τ) := by rfl)
    (hx : toDataVal (toSymbolicTy τ) x = hv := by rfl) :
    ⊢@{IProp GF}
      cellModel cid hv -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "cell", op := "into_inner", args := [.adt "Cell" (.nat cid)],
            extra := some (1, .bot τ), ret := .data dt })
        (fun z => iprop(⌜z = LLBCSharp.fromDataValD dt hv⌝)) := by
  iintro Hmod
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [cellMagicSpecs, MagicSpecs.ofHoare, cellMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []; · ipureintro; refine ⟨hdt, ?_⟩; subst hx; subst hdt; exact toDataVal_hasTy _ _
    · iexact Hmod
  · iintro %z %hz
    imodintro
    ipureintro
    subst hz
    exact (LLBCSharp.fromDataValD_toDataValD dt z).symm

theorem wp_cell_get_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (dt : LLBCSharp.DataTy) (cid : Nat) {hv : LLBCSharp.DataVal}
    (x : eraseTy (toSymbolicTy τ))
    (hdt : dt = eraseTyData (toSymbolicTy τ) := by rfl)
    (hx : toDataVal (toSymbolicTy τ) x = hv := by rfl) :
    ⊢@{IProp GF}
      cellModel cid hv -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "cell", op := "get", args := [.adt "Cell" (.nat cid)],
            extra := some (1, .bot τ), ret := .data dt })
        (fun z => iprop(⌜z = LLBCSharp.fromDataValD dt hv⌝ ∗ cellModel cid hv)) := by
  iintro Hmod
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [cellMagicSpecs, MagicSpecs.ofHoare, cellMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []; · ipureintro; refine ⟨hdt, ?_⟩; subst hx; subst hdt; exact toDataVal_hasTy _ _
    · iexact Hmod
  · iintro %z ⟨%hz, Hmod'⟩
    imodintro
    isplitl []; · ipureintro; subst hz; exact (LLBCSharp.fromDataValD_toDataValD dt z).symm
    · iexact Hmod'

theorem wp_cell_set_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (cid : Nat) {hv_old : LLBCSharp.DataVal} (x : eraseTy (toSymbolicTy τ)) :
    ⊢@{IProp GF}
      cellModel cid hv_old -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "cell", op := "set",
            args := [.adt "Cell" (.nat cid), toDataVal (toSymbolicTy τ) x],
            extra := some (1, .bot τ), ret := .data .unit })
        (fun _ => cellModel cid (toDataVal (toSymbolicTy τ) x)) := by
  have h := wpWith_cell_set (GF := GF) hin (M := M) (Φ_panic := Φ_panic) τ cid hv_old x
    (toDataVal_hasTy (toSymbolicTy τ) x)
    (fun _ => cellModel cid (toDataVal (toSymbolicTy τ) x))
  dsimp only [cellSetCore, SpecE.call] at h
  iintro Hmod
  iapply h $$ Hmod
  iintro Hmod'
  imodintro
  iexact Hmod'

theorem wp_cell_replace_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (dt : LLBCSharp.DataTy) (cid : Nat) {hv_old : LLBCSharp.DataVal}
    (x_old x_new : eraseTy (toSymbolicTy τ))
    (hdt : dt = eraseTyData (toSymbolicTy τ) := by rfl)
    (hx_old : toDataVal (toSymbolicTy τ) x_old = hv_old := by rfl) :
    ⊢@{IProp GF}
      cellModel cid hv_old -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "cell", op := "replace",
            args := [.adt "Cell" (.nat cid), toDataVal (toSymbolicTy τ) x_new],
            extra := some (1, .bot τ), ret := .data dt })
        (fun z => iprop(⌜z = LLBCSharp.fromDataValD dt hv_old⌝ ∗
          cellModel cid (toDataVal (toSymbolicTy τ) x_new))) := by
  iintro Hmod
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [cellMagicSpecs, MagicSpecs.ofHoare, cellMagicSpec]
  imodintro
  iexists hv_old
  isplitl [Hmod]
  · isplitl []
    · ipureintro
      refine ⟨hdt, ?_, ?_⟩
      · subst hx_old; subst hdt; exact toDataVal_hasTy _ _
      · subst hdt; exact toDataVal_hasTy _ _
    · iexact Hmod
  · iintro %z ⟨%hz, Hmod'⟩
    imodintro
    isplitl []; · ipureintro; subst hz; exact (LLBCSharp.fromDataValD_toDataValD dt z).symm
    · iexact Hmod'

end CellSignaturesAndSpecs

/-! ### B.4 `WellFormed` and Parametric `ExternFnBodySound` Proofs for `Cell<T>` -/

section CellSoundness

theorem cellNew_wellFormed (τ : LLBC.Ty) (name : String := "cell_new") :
    (cellNewExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩
  · simp [cellNewExternOf, ExternFun.ofFnLean, cellNewPLDeclOf, cellNewSigOf,
      LLBC.Ty.sizeof, cellSpec_sizeof]
  · simp only [cellNewExternOf, ExternFun.ofFnLean, cellNewPLDeclOf,
      List.map, List.cons_append, List.nil_append]; decide
  · simp only [cellNewExternOf, ExternFun.ofFnLean, cellNewSigOf]; decide

theorem cellIntoInner_wellFormed (τ : LLBC.Ty) (name : String := "cell_into_inner") :
    (cellIntoInnerExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [cellIntoInnerExternOf, ExternFun.ofFnLean, cellIntoInnerPLDeclOf,
      cellIntoInnerSigOf, List.map, List.cons_append, List.nil_append]; decide)

theorem cellGet_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_get") :
    (cellGetExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [cellGetExternOf, ExternFun.ofFnLean, cellGetPLDeclOf,
      cellGetSigOf, List.map, List.cons_append, List.nil_append]; decide)

theorem cellSet_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_set") :
    (cellSetExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [cellSetExternOf, ExternFun.ofFnLean, cellSetPLDeclOf,
      cellSetSigOf, List.map, List.cons_append, List.nil_append]; decide)

theorem cellReplace_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_replace") :
    (cellReplaceExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [cellReplaceExternOf, ExternFun.ofFnLean, cellReplacePLDeclOf,
      cellReplaceSigOf, List.map, List.cons_append, List.nil_append]; decide)

private theorem hasCellMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    {inst1 inst2 : LLBC.Iris.LLBCGS hlc GF} [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (h1 : inst1 = inst2)
    (hm : @HasCellMagicSpecs hlc GF inst1 _ _ MSpecs) :
    @HasCellMagicSpecs hlc GF inst2 _ _ MSpecs := by
  subst h1; exact hm

private theorem wpWith_cell_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasCellMagicSpecs MSpecs)
    (c : SpecCall) (hdom : c.domain = "cell")
    {E : CoPset} {Φ_panic : IProp GF} (Ψ : c.ret.TypeOf → IProp GF)
    (s : HoareMagicSpec GF SpecE c)
    (hs : cellMagicSpec (hlc := hlc) (GF := GF) γt c = some s) :
    wpWith (MSpecs γt) E Φ_panic (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE) c) Ψ ⊢
      |={E}=> ∃ idx : s.Idx, s.Pre idx ∗
        (∀ res : c.ret.TypeOf, s.Post idx res ={E}=∗ Ψ res) := by
  rw [wpWith_trigger_inr (E := SpecE)]
  iintro Hwp
  imod (hm γt c E Ψ hdom) $$ Hwp with Hcell
  have hrun : (cellMagicSpecs (hlc := hlc) (GF := GF) γt).run c E Ψ =
      iprop(|={E}=> ∃ idx : s.Idx, s.Pre idx ∗ (∀ res : c.ret.TypeOf, s.Post idx res ={E}=∗ Ψ res)) := by
    dsimp only [cellMagicSpecs, MagicSpecs.ofHoare]
    rw [hs]
  irevert Hcell; rw [hrun]; iintro Hres; iexact Hres

private theorem tyMatchesLLBC_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (hnb : σ.hasBorrows = Bool.false) {v : LLBC.Val} {dv : DataVal}
    (h : TyMatchesLLBC σ v dv) : OwnPlainValTy σ v dv :=
  LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb h

private theorem llbcLoansAt_eq_nil_of_hasBorrows_false {ρ : LLBC.RegionVar}
    {τ : LLBCSharp.Ty} (hnb : τ.hasBorrows = Bool.false) (v : LLBC.Val) :
    llbcLoansAt ρ τ v = [] := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v <;> simp [llbcLoansAt, ih0 hnb.1, ih1 hnb.2]
  | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | _ => cases v <;> simp [llbcLoansAt]

/-! #### 1. `cell_new` Soundness -/

theorem cellNew_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (cellNewExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (cellNewExternOf τ name) := by
  intro _ hcell_adt hm
  refine externFnBodySound_unary_plain' (ef := cellNewExternOf τ name)
    (fLean := cellNewFnOf τ name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS γt E _ i _ hi_fd x vs_in v_arg_llbc _ _ _ _
    hplain_in calleeEnv b_x localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasCellMagicSpecs MSpecs := hasCellMagicSpecs_of_gs_eq rfl hm
  unpack_callee_frame
  have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_arg_llbc (toDataVal (toSymbolicTy τ) x) := by
    have h := OwnPlainValTy.to_llbc.mp hplain_in
    rwa [toLLBCTy_toSymbolicTy] at h
  iintro #Hprog #Hall Hown_x Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl _
  iclear Hprog Hall
  have hconcr_len :
      LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
        ⌜vs_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in := by
    unfold LLBC.Iris.ownVal
    iintro ⟨Hconcr, Hno⟩
    icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
    have hvsz : v_arg_llbc.sizeof = τ.sizeof := by
      have hlen_p := hplain_in.sizeof_eq
      rwa [toSymbolicTy_sizeof_eq] at hlen_p
    isplitl []
    · ipureintro; rw [hlen, hvsz]
    · iframe Hconcr Hno
  icases hconcr_len $$ Hown_x with ⟨%hlen_vs, Hown_x⟩
  iapply LLBC.Iris.fupd_lwp
  imod (LLBC.Iris.pcell_alloc (GF := GF) vs_in) with ⟨%pcid, Hauth, Hfrag, Hpark⟩
  let hv_x : DataVal := toDataVal (toSymbolicTy τ) x
  imod (cellModel_alloc hv_x) with ⟨%cid, Hmauth, Hmfrag⟩
  irevert Hwp
  erw [cast_eq]
  dsimp only [cellNewFnOf]
  have hret_eq : Nat = EraseReturn (E := SpecE) (cellNewSigOf τ name).toSymbolicStub := by
    simp [EraseReturn, cellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      cellSpec, eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
  erw [wpWith_cast_ret _ hret_eq]
  dsimp only [cellNewCore, SpecE.call]
  iintro Hwp
  imod (wpWith_cell_unpack hm'
      { domain := "cell", op := "new", args := [hv_x],
        extra := some (1, .bot τ), ret := .data (.adt "Cell" .nat) } rfl _
      { Idx := DataVal,
        Pre := fun hv => iprop(⌜hv = hv_x ∧ DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝),
        Post := fun hv res => iprop(∃ cid : _root_.Iris.GName, ⌜res = cid⌝ ∗ cellModel cid hv) }
      rfl) $$ Hwp with
    ⟨%hv_spec, ⟨%hhv_eq, _⟩, Hpost⟩
  subst hhv_eq
  ispecialize Hpost $$ %cid [Hmfrag]
  · iexists cid; isplitl []; · ipureintro; rfl
    · iexact Hmfrag
  imod Hpost with HΨ
  imodintro
  have HI_x_w :
      LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
        (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_arg_llbc vs_in :=
    (LLBC.Iris.evalTySem_own_iff_ownVal hplain_llbc).mpr
  icases HI_x_w $$ Hown_x with HI_x
  have hpos := τ.sizeof_pos
  have hne_vs : vs_in ≠ [] := by intro h; subst h; simp at hlen_vs; omega
  have hne_bot : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
    intro h; rw [List.replicate_eq_nil_iff] at h; omega
  iapply LLBC.Iris.lwp_of_wp
  dsimp only [cellNewExternOf, ExternFun.ofFnLean, cellNewPLDeclOf,
    PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_x, h_ret]
  dsimp only
  pl_steps
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have hlen_sym : vs_in.length = (cellSpec τ).sizeof := by
    rw [cellSpec_sizeof]; exact hlen_vs
  have hplain_ret : OwnPlainValTy (.adt (cellSpec τ))
      (.adt (cellSpec τ) (.nat cid) (.nat pcid) vs_in) (.adt "Cell" (.nat cid)) :=
    .adt (by constructor) hlen_sym
  have htm_ret : TyMatchesLLBC i.fd.retTy
      (.adt (cellSpec τ) (.nat cid) (.nat pcid) vs_in) (.adt "Cell" (.nat cid)) := by
    rw [hi_fd]
    exact .plain
      (by simpa [cellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, LLBCSharp.Ty.hasBorrows,
        cellSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows,
        toSymbolicTy_hasBorrows] using hnb)
      hplain_ret
  have hlen_vs' : vs_in.length = i.fd.retTy.sizeof := by
    rw [hi_fd]; simp [cellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.sizeof, hlen_sym]
  have hsz_sym : (LLBC.Val.adt (cellSpec τ) (.nat cid) (.nat pcid) vs_in).sizeof =
      i.fd.retTy.sizeof := by
    rw [hi_fd]; simp [cellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.sizeof, LLBC.Val.sizeof, cellSpec_sizeof]
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]
    dsimp only [cellNewSigOf, LLBC.FunSig.toSymbolicStub]
    simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
      LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
    have h1 : (cellSpec τ).hasMutBorrowsIn (cellSpec τ).allRegions = Bool.false :=
      cellSpec_hasMutBorrows τ hnb
    have h2 : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
      hasMutBorrows_eq_false_of_hasBorrows_false hnb
    rw [h1, h2]
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    dsimp only [cellNewSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
    simp only [List.map, List.any, toSymbolicTy, Bool.or_false]
    rw [LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hnb,
      LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false
        (by dsimp only [LLBCSharp.Ty.hasBorrows]; rw [cellSpec_hasBorrows_eq]; exact hnb)]
    rfl
  dsimp only [cellNewSigOf] at hi_fd
  iapply (UnsafeAutomation.extern_post_plain
      (.adt (cellSpec τ) (.nat cid) (.nat pcid) vs_in) (.adt "Cell" (.nat cid))
      hno_mut hlen_vs' rfl rfl hsz_sym htm_ret (by rw [hi_fd]; rfl)) $$
    [Hauth Hpark Hfrag HI_x Hmauth] [HΨ]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; exact ⟨rfl, hlen_sym⟩
    · isplitl []; · ipureintro; exact hlen_sym
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hcell_adt τ]
      dsimp only [cellSemAdtEntry]
      unfold cellAdtOwn cellInnerPerm
      iexists cid, pcid, v_arg_llbc, hv_x
      isplitl []
      · ipureintro
        refine ⟨rfl, rfl, hlen_vs, hplain_llbc, fun hsend => ?_⟩
        exact LLBC.Iris.evalTySem_send hsend
      iframe Hauth Hpark Hmauth
      iexists vs_in
      iframe Hfrag HI_x
  · imodintro
    have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (cellNewSigOf τ name).toSymbolicStub rfl cid
    dsimp only [cellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal,
      cellSpec, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, LLBC.toModelVal, LLBC.AdtSpec.name] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
    simp_abs_interp
    iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! #### 2. `cell_into_inner` Soundness -/

theorem cellIntoInner_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (cellIntoInnerExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (cellIntoInnerExternOf τ name) := by
  intro _ hcell_adt hm
  refine externFnBodySound_unary_plain' (ef := cellIntoInnerExternOf τ name)
    (fLean := cellIntoInnerFnOf τ name) hfind_sem rfl rfl
    (by simpa [LLBC.FunSig.toSymbolicStub, toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      cellSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows,
      toSymbolicTy_hasBorrows] using hnb)
    rfl ?_
  intro instGS γt E _ i _ hi_fd x vs_in v_arg_llbc _ _ _ _
    hplain_in calleeEnv b_c localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasCellMagicSpecs MSpecs := hasCellMagicSpecs_of_gs_eq rfl hm
  unpack_callee_frame
  let cid : Nat := x
  dsimp only [toSymbolicTy] at hplain_in
  cases hplain_in with
  | @adt s_c mv_c aux_c vs_c hmv_c hlen_c =>
    have hm_eq : LLBC.toModelVal (cellSpec τ).model cid = .nat cid := rfl
    iintro #Hprog #Hall Hown_c Hwp Hret_sz Hret_sl Hbc_sz Hbc_sl _
    iclear Hprog Hall
    irevert Hown_c; rw [hm_eq]; iintro Hown_c
    have hunpack_c :
        LLBC.Iris.ownVal (GF := GF) γt (.adt (cellSpec τ) (.nat cid) aux_c vs_c) vs_in ⊢
          ⌜vs_in = vs_c ∧ vs_c.length = τ.sizeof⌝ ∗
            cellAdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt (.nat cid) aux_c vs_c := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      iintro ⟨⟨%h1, %h2⟩, ⟨_, Hadt⟩⟩
      isplitl []; · ipureintro; refine ⟨h1, by rw [← cellSpec_sizeof τ]; exact h2⟩
      irevert Hadt
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hcell_adt τ]
      dsimp only [cellSemAdtEntry]
      iintro Hadt; iexact Hadt
    icases hunpack_c $$ Hown_c with ⟨⟨%hvs_eq, %hlen_vs⟩, Hadt⟩
    subst hvs_eq
    irevert Hadt
    unfold cellAdtOwn cellInnerPerm
    iintro ⟨%cid', %pcid, %v_old, %hv_old, ⟨%hmv_eq, %haux_eq, _, %hplain_old, _⟩,
      Hauth, Hpark, ⟨%vs_p, Hfrag, HI_old⟩, Hmauth⟩
    injection hmv_eq with hcid_eq
    subst hcid_eq
    icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth Hfrag with %heq_opt
    injection heq_opt with hvs_p_eq
    subst hvs_p_eq
    have Hown_old_w : (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_old vs_in ⊢
        LLBC.Iris.ownVal (GF := GF) γt v_old vs_in :=
      (LLBC.Iris.evalTySem_own_iff_ownVal hplain_old).mp
    icases Hown_old_w $$ HI_old with Hown_out
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    erw [cast_eq]
    dsimp only [cellIntoInnerFnOf]
    have hret_eq : eraseTy (toSymbolicTy τ) = EraseReturn (E := SpecE) (cellIntoInnerSigOf τ name).toSymbolicStub := by
      simp [EraseReturn, cellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [cellIntoInnerCore, SpecE.call]
    rw [wpWith_bind_eq]
    iintro Hwp
    imod (wpWith_cell_unpack hm'
        { domain := "cell", op := "into_inner", args := [.adt "Cell" (.nat cid)],
          extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
        { Idx := DataVal,
          Pre := fun hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗ cellModel cid hv),
          Post := fun hv res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝) } rfl) $$ Hwp with
      ⟨%hv_spec, ⟨⟨_, %hval_spec⟩, Hmfrag⟩, Hpost⟩
    icases cellModel_agree $$ Hmauth Hmfrag with %hhv_eq
    subst hhv_eq
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_old := by
      apply OwnPlainValTy.to_llbc.mpr
      simpa [toLLBCTy_toSymbolicTy] using hplain_old
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost $$ %z_out [//]
    imod Hpost with Hcont
    irevert Hcont
    rw [wpWith_ret]
    iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    have hpos := τ.sizeof_pos
    have hne_vs : vs_in ≠ [] := by intro h; subst h; simp at hlen_vs; omega
    have hne_bot : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
      intro h; rw [List.replicate_eq_nil_iff] at h; omega
    iapply LLBC.Iris.lwp_of_wp
    dsimp only [cellIntoInnerExternOf, ExternFun.ofFnLean, cellIntoInnerPLDeclOf,
      PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [h_c, h_ret]
    dsimp only
    pl_steps
    have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
    have hsz_sym := toSymbolicTy_sizeof_eq τ
    have his_llbc := hplain_sym.to_ownPlainVal.isLLBC
    have hno_loan := hplain_sym.to_ownPlainVal.hasOuterLoan_false
    have hv_sz : v_old.sizeof = τ.sizeof := by
      have h1 := hplain_sym.sizeof_eq; rwa [hsz_sym] at h1
    have htm_ret : TyMatchesLLBC i.fd.retTy v_old hv_old := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    have hshr_nil : llbcShrLeaves (toSymbolicTy τ) v_old hv_old = [] :=
      UnsafeCellLib.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]
      dsimp only [cellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub]
      simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
        LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
      have h1 : (cellSpec τ).hasMutBorrowsIn (cellSpec τ).allRegions = Bool.false :=
        cellSpec_hasMutBorrows τ hnb
      have h2 : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
        hasMutBorrows_eq_false_of_hasBorrows_false hnb
      rw [h1, h2]
    have hno_proj : i.fd.hasProjSig = Bool.false := by
      rw [hi_fd]
      dsimp only [cellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
      simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
      rw [LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hnb,
        cellSpec_hasBorrows_eq, hnb]
      rfl
    have hlen_vs' : vs_in.length = i.fd.retTy.sizeof := by
      rw [hi_fd]; simp [cellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        hsz_sym, hlen_vs]
    have hv_sz' : v_old.sizeof = i.fd.retTy.sizeof := by
      rw [hi_fd]; simpa [cellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.sizeof, hsz_sym] using hv_sz
    dsimp only [cellIntoInnerSigOf] at hi_fd
    iapply (UnsafeAutomation.extern_post_plain v_old hv_old
        hno_mut hlen_vs' his_llbc hno_loan hv_sz' htm_ret (by rw [hi_fd]; exact hshr_nil)) $$ [Hown_out] [HΨ]
    · iexact Hown_out
    · imodintro
      have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE)
        (cellIntoInnerSigOf τ name).toSymbolicStub rfl (dataToEraseTy (toSymbolicTy τ) z_out)
      dsimp only [cellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, List.map, toSymbolicTy] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
      simp_abs_interp
      iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! #### 3. `cell_get` Soundness (`τ : Copy`) -/

theorem cellGet_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hcopy : τ.isCopy = Bool.true)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (cellGetExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (cellGetExternOf τ hnb name) := by
  intro _ hcell_adt hm
  refine externFnBodySound_unary_shr' (ef := cellGetExternOf τ hnb name)
    (fLean := cellGetFnOf τ hnb name) hfind_sem rfl rfl rfl ?_
    (hnb_in := by dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]; rw [cellSpec_hasBorrows_eq]; exact hnb)
  intro instGS γt E hsub i _ hi_fd x ℓ_pl F_in q v_in a _ hv_in_llbc hhvs_eq hx_shr
    hshr_plain hv_sz calleeEnv b_c localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasCellMagicSpecs MSpecs := hasCellMagicSpecs_of_gs_eq rfl hm
  unpack_callee_frame
  let cid : Nat := x
  dsimp only [toSymbolicTy] at hshr_plain
  cases hshr_plain with
  | @adt s_c mv_c aux_c hmv_c =>
    have hm_eq : LLBC.toModelVal (cellSpec τ).model cid = .nat cid := rfl
    iintro #Hprog #Hall #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbc_sz Hbc_sl _
    iclear Hprog Hall
    irevert Hshr_cells; rw [hm_eq]
    unfold LLBC.Iris.shrValCells
    erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hcell_adt τ]
    dsimp only [cellSemAdtEntry]
    unfold cellAdtShr cellInnerPerm
    iintro ⟨%cid', %pcid, %γ_sh, %γ_na, ⟨%hmv_eq, %hshr_eq, _⟩,
      #Hcinv, Hown_sh, #Hna_cinv, Hown_na⟩
    injection hmv_eq with hcid_eq
    subst hcid_eq
    unfold LLBC.Iris.LWP
    iintro Hth
    unfold LLBC.Iris.LLBCThread
    icases Hth with ⟨%Ω, %hΩ_llbc, Hloc, Hcells, HnaPool⟩
    iapply _root_.Iris.fupd_wp
    imod (LLBC.Iris.NaCInv.acc
        (CoPset.subseteq_trans (unsyncN_cid_sub_syncN pcid) hsub)
        (CoPset.subseteq_top)) $$ Hna_cinv Hown_na HnaPool with
      ⟨Hlat, HnaPool', Hclose_na⟩
    haveI := (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).timeless_own
    haveI : BI.Timeless (PROP := IProp GF)
        (iprop(∃ v hv, ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
          (∃ vs_p, LLBC.Iris.pcellFrag pcid (some vs_p) ∗
            (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v vs_p) ∗ cellModelAuth cid hv)) := by
      infer_instance
    imod Hlat with ⟨%v_old, %hv_old, %hplain_old, ⟨%vs_old, Hfrag, HI_old⟩, Hmauth⟩
    have Hown_old_w : (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_old vs_old ⊢
        LLBC.Iris.ownVal (GF := GF) γt v_old vs_old :=
      (LLBC.Iris.evalTySem_own_iff_ownVal hplain_old).mp
    icases Hown_old_w $$ HI_old with Hown_llbc
    icases ownVal_dup_of_isCopy hplain_old hcopy $$ Hown_llbc with ⟨Hown_keep, Hown_ret⟩
    have Hown_keep_w : LLBC.Iris.ownVal (GF := GF) γt v_old vs_old ⊢
        (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_old vs_old :=
      (LLBC.Iris.evalTySem_own_iff_ownVal hplain_old).mpr
    icases Hown_keep_w $$ Hown_keep with HI_keep
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_old := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_old
    have hc_len : LLBC.Iris.ownVal (GF := GF) γt v_old vs_old ⊢
        ⌜vs_old.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_old vs_old := by
      unfold LLBC.Iris.ownVal
      iintro ⟨Hconcr, Hno⟩
      icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen1
      have hvsz : v_old.sizeof = τ.sizeof := by
        have h1 := hplain_sym.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at h1
      isplitl []; · ipureintro; exact hlen1.trans hvsz
      · iframe Hconcr Hno
    icases hc_len $$ Hown_ret with ⟨%hlen_old, Hown_ret⟩
    imod (LLBC.Iris.pcell_checkout
        (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN pcid) hsub)) $$
        Hcinv Hown_sh Hfrag with
      ⟨%_, Hsl_a, Hfrag_none, Hpark_half, Hown_half⟩
    irevert Hwp
    erw [cast_eq]
    dsimp only [cellGetFnOf]
    have hret_eq : eraseTy (toSymbolicTy τ) = EraseReturn (E := SpecE) (cellGetSigOf τ name).toSymbolicStub := by
      rw [EraseReturn, cellGetSig_noMut τ hnb name]
      simp [cellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [cellGetCore, SpecE.call]
    rw [wpWith_bind_eq]
    iintro Hwp
    imod (wpWith_cell_unpack hm'
        { domain := "cell", op := "get", args := [.adt "Cell" (.nat cid)],
          extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
        { Idx := DataVal,
          Pre := fun hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗ cellModel cid hv),
          Post := fun hv res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝ ∗
              cellModel cid hv) } rfl) $$ Hwp with
      ⟨%hv_spec, ⟨⟨_, %hval_spec⟩, Hmfrag⟩, Hpost⟩
    icases cellModel_agree $$ Hmauth Hmfrag with %hhv_eq
    subst hhv_eq
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost $$ %z_out [Hmfrag]
    · isplitl []; · ipureintro; exact hz_out
      · iexact Hmfrag
    imod Hpost with Hcont
    irevert Hcont
    rw [wpWith_ret]
    iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    have hpos := τ.sizeof_pos
    have hne_old : vs_old ≠ [] := by intro h; subst h; simp at hlen_old; omega
    have hne_bot : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
      intro h; rw [List.replicate_eq_nil_iff] at h; omega
    iapply _root_.Iris.wp_fupd
    dsimp only [cellGetExternOf, ExternFun.ofFnLean, cellGetPLDeclOf,
      PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [h_c, h_ret]
    dsimp only
    pl_steps
    imod (LLBC.Iris.pcell_checkin
        (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN pcid) hsub)
        (vs' := vs_old)) $$ Hcinv [//] Hsl_a Hfrag_none Hpark_half Hown_half with
      ⟨Hfrag', Hown_sh'⟩
    imod Hclose_na $$ [HI_keep Hfrag' Hmauth HnaPool'] with ⟨Hown_na', HnaPool''⟩
    · iframe HnaPool'
      inext
      iexists v_old, hv_old
      isplitl []; · ipureintro; exact hplain_old
      isplitl [Hfrag' HI_keep]
      · iexists vs_old; iframe Hfrag' HI_keep
      · iexact Hmauth
    imodintro
    isplitl [Hloc Hcells HnaPool'']
    · iexists Ω
      isplitl []; · ipureintro; exact hΩ_llbc
      iframe Hloc Hcells HnaPool''
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]; exact cellGetSig_noMut τ hnb name
    have hno_proj : i.fd.hasProjSig = Bool.false := by
      rw [hi_fd]
      dsimp only [cellGetSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
      simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
      rw [LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hnb]
      dsimp only [LLBCSharp.Ty.hasBorrows]
      rw [cellSpec_hasBorrows_eq, hnb]
      rfl
    have hsz_sym := toSymbolicTy_sizeof_eq τ
    have his_llbc := hplain_sym.to_ownPlainVal.isLLBC
    have hno_loan := hplain_sym.to_ownPlainVal.hasOuterLoan_false
    have hv_sz' : v_old.sizeof = τ.sizeof := by
      have h1 := hplain_sym.sizeof_eq; rwa [hsz_sym] at h1
    have htm_ret : TyMatchesLLBC i.fd.retTy v_old hv_old := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    have hshr_nil : llbcShrLeaves (toSymbolicTy τ) v_old hv_old = [] :=
      UnsafeCellLib.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _
    have hlen_vs' : vs_old.length = i.fd.retTy.sizeof := by
      rw [hi_fd]; simp [cellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        hsz_sym, hlen_old]
    have hv_sz'' : v_old.sizeof = i.fd.retTy.sizeof := by
      rw [hi_fd]; simpa [cellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.sizeof, hsz_sym] using hv_sz'
    dsimp only [cellGetSigOf] at hi_fd
    iapply (UnsafeAutomation.extern_post_plain v_old hv_old
        hno_mut hlen_vs' his_llbc hno_loan hv_sz'' htm_ret (by rw [hi_fd]; exact hshr_nil)) $$ [Hown_ret] [HΨ]
    · iexact Hown_ret
    · imodintro
      have hwrap := wrapReturnData_eq_of_noMut (E := SpecE)
        (cellGetSigOf τ name).toSymbolicStub (cellGetSig_noMut τ hnb name)
        (dataToEraseTy (toSymbolicTy τ) z_out)
      dsimp only [cellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
      simp_abs_interp
      iapply BigSepL.bigSepL_singleton.mpr
      dsimp only [Prod.fst, Prod.snd]
      simp only [beq_self_eq_true, ↓reduceIte, List.map,
        llbcLoansAt_eq_nil_of_hasBorrows_false hnb]
      rw [hm_eq]
      iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in (.adtShr (cellSpec τ) (.nat cid) aux_c)) $$ Haddr
      iapply Hrem
      unfold LLBC.Iris.shrLoanTok
      iexists a
      isplitl []; · iexact Haddr
      unfold LLBC.Iris.shrValCells
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hcell_adt τ]
      dsimp only [cellSemAdtEntry]
      unfold cellAdtShr cellInnerPerm
      iexists cid, pcid, γ_sh, γ_na
      isplitl []
      · ipureintro
        refine ⟨rfl, hshr_eq, fun hsend => ?_⟩
        exact LLBC.Iris.evalTySem_send hsend
      iframe Hcinv Hown_sh' Hna_cinv Hown_na'

/-! #### 4. `cell_set` Soundness -/

theorem cellSet_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (cellSetExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (cellSetExternOf τ hnb name) := by
  intro _ hcell_adt hm
  refine externFnBodySound_binary_shr_plain' (ef := cellSetExternOf τ hnb name)
    (fLean := cellSetFnOf τ hnb name) hfind_sem rfl rfl hnb rfl ?_
    (hnb₀ := by dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]; rw [cellSpec_hasBorrows_eq]; exact hnb)
  intro instGS γt E hsub i _ hi_fd x₀ x₁ ℓ_pl F_in q v₀_in a vs_x_in vx_arg _ hv_arg_llbc
    hhvs_eq hx_shr hshr_plain _ hplain_x calleeEnv b_c b_x localBlocks' retBlock
    hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasCellMagicSpecs MSpecs := hasCellMagicSpecs_of_gs_eq rfl hm
  unpack_callee_frame
  have hplain_x_llbc : LLBC.OwnPlainValTyLLBC τ vx_arg (toDataVal (toSymbolicTy τ) x₁) := by
    have h := OwnPlainValTy.to_llbc.mp hplain_x
    rwa [toLLBCTy_toSymbolicTy] at h
  let cid : Nat := x₀
  let hv_new : DataVal := toDataVal (toSymbolicTy τ) x₁
  dsimp only [toSymbolicTy] at hshr_plain
  cases hshr_plain with
  | @adt s_c mv_c aux_c hmv_c =>
    have hm_eq : LLBC.toModelVal (cellSpec τ).model cid = .nat cid := rfl
    iintro #Hprog #Hall #Haddr Hshr_cells Hrem Hown_x Hwp Hret_sz Hret_sl Hbc_sz Hbc_sl Hbx_sz Hbx_sl _
    iclear Hprog Hall
    have hc_len_x :
        LLBC.Iris.ownVal (GF := GF) γt vx_arg vs_x_in ⊢
          ⌜vs_x_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt vx_arg vs_x_in := by
      unfold LLBC.Iris.ownVal
      iintro ⟨Hconcr, Hno⟩
      icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen_x_concr
      have hvsz : vx_arg.sizeof = τ.sizeof := by
        have hlen_p := hplain_x.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at hlen_p
      isplitl []; · ipureintro; exact hlen_x_concr.trans hvsz
      · iframe Hconcr Hno
    icases hc_len_x $$ Hown_x with ⟨%hlen_x, Hown_x⟩
    irevert Hshr_cells; rw [hm_eq]
    unfold LLBC.Iris.shrValCells
    erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hcell_adt τ]
    dsimp only [cellSemAdtEntry]
    unfold cellAdtShr cellInnerPerm
    iintro ⟨%cid', %pcid, %γ_sh, %γ_na, ⟨%hmv_eq, %hshr_eq, _⟩,
      #Hcinv, Hown_sh, #Hna_cinv, Hown_na⟩
    injection hmv_eq with hcid_eq
    subst hcid_eq
    unfold LLBC.Iris.LWP
    iintro Hth
    unfold LLBC.Iris.LLBCThread
    icases Hth with ⟨%Ω, %hΩ_llbc, Hloc, Hcells, HnaPool⟩
    iapply _root_.Iris.fupd_wp
    imod (LLBC.Iris.NaCInv.acc
        (CoPset.subseteq_trans (unsyncN_cid_sub_syncN pcid) hsub)
        (CoPset.subseteq_top)) $$ Hna_cinv Hown_na HnaPool with
      ⟨Hlat, HnaPool', Hclose_na⟩
    haveI := (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).timeless_own
    haveI : BI.Timeless (PROP := IProp GF)
        (iprop(∃ v hv, ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
          (∃ vs_p, LLBC.Iris.pcellFrag pcid (some vs_p) ∗
            (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v vs_p) ∗ cellModelAuth cid hv)) := by
      infer_instance
    imod Hlat with ⟨%v_old, %hv_old, %hplain_old, ⟨%vs_old, Hfrag, HI_old⟩, Hmauth⟩
    have Hown_old_w : (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_old vs_old ⊢
        LLBC.Iris.ownVal (GF := GF) γt v_old vs_old :=
      (LLBC.Iris.evalTySem_own_iff_ownVal hplain_old).mp
    icases Hown_old_w $$ HI_old with Hown_old
    have hc_len_old : LLBC.Iris.ownVal (GF := GF) γt v_old vs_old ⊢ ⌜vs_old.length = τ.sizeof⌝ := by
      unfold LLBC.Iris.ownVal
      iintro ⟨Hconcr, _⟩
      icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen1
      have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_old := by
        apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_old
      have hvsz : v_old.sizeof = τ.sizeof := by
        have h1 := hplain_sym.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at h1
      ipureintro; exact hlen1.trans hvsz
    icases hc_len_old $$ Hown_old with %hlen_old
    imod (LLBC.Iris.pcell_checkout
        (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN pcid) hsub)) $$
        Hcinv Hown_sh Hfrag with
      ⟨%_, Hsl_a, Hfrag_none, Hpark_half, Hown_half⟩
    irevert Hwp
    erw [cast_eq]
    dsimp only [cellSetFnOf]
    have hret_eq : Unit = EraseReturn (E := SpecE) (cellSetSigOf τ name).toSymbolicStub := by
      rw [EraseReturn, cellSetSig_noMut τ hnb name]
      simp [cellSetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [cellSetCore, SpecE.call]
    iintro Hwp
    imod (wpWith_cell_unpack hm'
        { domain := "cell", op := "set", args := [.adt "Cell" (.nat cid), hv_new],
          extra := some (1, .bot τ), ret := .data .unit } rfl _
        { Idx := DataVal,
          Pre := fun hv_spec =>
            iprop(⌜DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗ cellModel cid hv_spec),
          Post := fun _ _ => iprop(cellModel cid hv_new) } rfl) $$ Hwp with
      ⟨%hv_spec, ⟨_, Hmfrag⟩, Hpost⟩
    imod (cellModel_update hv_new) $$ Hmauth Hmfrag with ⟨Hmauth', Hmfrag'⟩
    imod Hpost $$ %() Hmfrag' with HΨ
    have HI_new_w :
        LLBC.Iris.ownVal (GF := GF) γt vx_arg vs_x_in ⊢
          (LLBC.Iris.evalTySem lp.adtEnv τ).own γt vx_arg vs_x_in :=
      (LLBC.Iris.evalTySem_own_iff_ownVal hplain_x_llbc).mpr
    icases HI_new_w $$ Hown_x with HI_new
    imodintro
    have hpos := τ.sizeof_pos
    have hne_old : vs_old ≠ [] := by intro h; subst h; simp at hlen_old; omega
    have hne_x : vs_x_in ≠ [] := by intro h; subst h; simp at hlen_x; omega
    iapply _root_.Iris.wp_fupd
    dsimp only [cellSetExternOf, ExternFun.ofFnLean, cellSetPLDeclOf,
      PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [h_c, h_x, h_ret]
    dsimp only
    pl_steps
    imod (LLBC.Iris.pcell_checkin
        (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN pcid) hsub)
        (vs' := vs_x_in)) $$ Hcinv [//] Hsl_a Hfrag_none Hpark_half Hown_half with
      ⟨Hfrag', Hown_sh'⟩
    imod Hclose_na $$ [HI_new Hfrag' Hmauth' HnaPool'] with ⟨Hown_na', HnaPool''⟩
    · iframe HnaPool'
      inext
      iexists vx_arg, hv_new
      isplitl []; · ipureintro; exact hplain_x_llbc
      isplitl [Hfrag' HI_new]
      · iexists vs_x_in; iframe Hfrag' HI_new
      · iexact Hmauth'
    imodintro
    isplitl [Hloc Hcells HnaPool'']
    · iexists Ω
      isplitl []; · ipureintro; exact hΩ_llbc
      iframe Hloc Hcells HnaPool''
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]; exact cellSetSig_noMut τ hnb name
    have hno_proj : i.fd.hasProjSig = Bool.false := by
      rw [hi_fd]
      dsimp only [cellSetSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
      simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
      rw [LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hnb]
      dsimp only [LLBCSharp.Ty.hasBorrows]
      rw [cellSpec_hasBorrows_eq, hnb]
      rfl
    have hlen_vs' : ([PL.Cell.lit .unit] : PL.PLVal).length = i.fd.retTy.sizeof := by
      rw [hi_fd]; rfl
    have hv_sz' : (LLBC.Val.lit .unit).sizeof = i.fd.retTy.sizeof := by
      rw [hi_fd]; rfl
    have htm_ret : TyMatchesLLBC i.fd.retTy (.lit .unit) (.lit .unit) := by
      rw [hi_fd]; exact .plain rfl .unit
    dsimp only [cellSetSigOf] at hi_fd
    iapply (UnsafeAutomation.extern_post_plain (.lit .unit) (.lit .unit)
        hno_mut hlen_vs' rfl rfl hv_sz' htm_ret (by rw [hi_fd]; rfl)) $$ [] [HΨ]
    · rw [show PL.Lit.unit = PL.compileLit .unit from rfl]
      iapply (ownVal_lit_intro γt .unit)
    · imodintro
      have hwrap := wrapReturnData_eq_of_noMut (E := SpecE)
        (cellSetSigOf τ name).toSymbolicStub (cellSetSig_noMut τ hnb name) ()
      dsimp only [cellSetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
      simp_abs_interp
      iapply BigSepL.bigSepL_singleton.mpr
      dsimp only [Prod.fst, Prod.snd]
      simp only [beq_self_eq_true, ↓reduceIte, List.map,
        llbcLoansAt_eq_nil_of_hasBorrows_false hnb]
      rw [hm_eq]
      iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in (.adtShr (cellSpec τ) (.nat cid) aux_c)) $$ Haddr
      iapply Hrem
      unfold LLBC.Iris.shrLoanTok
      iexists a
      isplitl []; · iexact Haddr
      unfold LLBC.Iris.shrValCells
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hcell_adt τ]
      dsimp only [cellSemAdtEntry]
      unfold cellAdtShr cellInnerPerm
      iexists cid, pcid, γ_sh, γ_na
      isplitl []
      · ipureintro
        refine ⟨rfl, hshr_eq, fun hsend => ?_⟩
        exact LLBC.Iris.evalTySem_send hsend
      iframe Hcinv Hown_sh' Hna_cinv Hown_na'

/-! #### 5. `cell_replace` Soundness (Arbitrary `!Copy` `T` Supported!) -/

theorem cellReplace_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (cellReplaceExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (cellReplaceExternOf τ hnb name) := by
  intro _ hcell_adt hm
  refine externFnBodySound_binary_shr_plain' (ef := cellReplaceExternOf τ hnb name)
    (fLean := cellReplaceFnOf τ hnb name) hfind_sem rfl rfl hnb rfl ?_
    (hnb₀ := by dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]; rw [cellSpec_hasBorrows_eq]; exact hnb)
  intro instGS γt E hsub i _ hi_fd x₀ x₁ ℓ_pl F_in q v₀_in a vs_x_in vx_arg _ hv_arg_llbc
    hhvs_eq hx_shr hshr_plain _ hplain_x calleeEnv b_c b_x localBlocks' retBlock
    hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasCellMagicSpecs MSpecs := hasCellMagicSpecs_of_gs_eq rfl hm
  unpack_callee_frame
  have hplain_x_llbc : LLBC.OwnPlainValTyLLBC τ vx_arg (toDataVal (toSymbolicTy τ) x₁) := by
    have h := OwnPlainValTy.to_llbc.mp hplain_x
    rwa [toLLBCTy_toSymbolicTy] at h
  let cid : Nat := x₀
  let hv_new : DataVal := toDataVal (toSymbolicTy τ) x₁
  dsimp only [toSymbolicTy] at hshr_plain
  cases hshr_plain with
  | @adt s_c mv_c aux_c hmv_c =>
    have hm_eq : LLBC.toModelVal (cellSpec τ).model cid = .nat cid := rfl
    iintro #Hprog #Hall #Haddr Hshr_cells Hrem Hown_x Hwp Hret_sz Hret_sl Hbc_sz Hbc_sl Hbx_sz Hbx_sl _
    iclear Hprog Hall
    have hc_len_x :
        LLBC.Iris.ownVal (GF := GF) γt vx_arg vs_x_in ⊢
          ⌜vs_x_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt vx_arg vs_x_in := by
      unfold LLBC.Iris.ownVal
      iintro ⟨Hconcr, Hno⟩
      icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen_x_concr
      have hvsz : vx_arg.sizeof = τ.sizeof := by
        have hlen_p := hplain_x.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at hlen_p
      isplitl []; · ipureintro; exact hlen_x_concr.trans hvsz
      · iframe Hconcr Hno
    icases hc_len_x $$ Hown_x with ⟨%hlen_x, Hown_x⟩
    irevert Hshr_cells; rw [hm_eq]
    unfold LLBC.Iris.shrValCells
    erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hcell_adt τ]
    dsimp only [cellSemAdtEntry]
    unfold cellAdtShr cellInnerPerm
    iintro ⟨%cid', %pcid, %γ_sh, %γ_na, ⟨%hmv_eq, %hshr_eq, _⟩,
      #Hcinv, Hown_sh, #Hna_cinv, Hown_na⟩
    injection hmv_eq with hcid_eq
    subst hcid_eq
    unfold LLBC.Iris.LWP
    iintro Hth
    unfold LLBC.Iris.LLBCThread
    icases Hth with ⟨%Ω, %hΩ_llbc, Hloc, Hcells, HnaPool⟩
    iapply _root_.Iris.fupd_wp
    imod (LLBC.Iris.NaCInv.acc
        (CoPset.subseteq_trans (unsyncN_cid_sub_syncN pcid) hsub)
        (CoPset.subseteq_top)) $$ Hna_cinv Hown_na HnaPool with
      ⟨Hlat, HnaPool', Hclose_na⟩
    haveI := (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).timeless_own
    haveI : BI.Timeless (PROP := IProp GF)
        (iprop(∃ v hv, ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
          (∃ vs_p, LLBC.Iris.pcellFrag pcid (some vs_p) ∗
            (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v vs_p) ∗ cellModelAuth cid hv)) := by
      infer_instance
    imod Hlat with ⟨%v_old, %hv_old, %hplain_old, ⟨%vs_old, Hfrag, HI_old⟩, Hmauth⟩
    have Hown_old_w : (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_old vs_old ⊢
        LLBC.Iris.ownVal (GF := GF) γt v_old vs_old :=
      (LLBC.Iris.evalTySem_own_iff_ownVal hplain_old).mp
    icases Hown_old_w $$ HI_old with Hown_old
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_old := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_old
    have hc_len_old :
        LLBC.Iris.ownVal (GF := GF) γt v_old vs_old ⊢
          ⌜vs_old.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_old vs_old := by
      unfold LLBC.Iris.ownVal
      iintro ⟨Hconcr, Hno⟩
      icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen1
      have hvsz : v_old.sizeof = τ.sizeof := by
        have h1 := hplain_sym.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at h1
      isplitl []; · ipureintro; exact hlen1.trans hvsz
      · iframe Hconcr Hno
    icases hc_len_old $$ Hown_old with ⟨%hlen_old, Hown_old⟩
    imod (LLBC.Iris.pcell_checkout
        (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN pcid) hsub)) $$
        Hcinv Hown_sh Hfrag with
      ⟨%_, Hsl_a, Hfrag_none, Hpark_half, Hown_half⟩
    irevert Hwp
    erw [cast_eq]
    dsimp only [cellReplaceFnOf]
    have hret_eq : eraseTy (toSymbolicTy τ) = EraseReturn (E := SpecE) (cellReplaceSigOf τ name).toSymbolicStub := by
      rw [EraseReturn, cellReplaceSig_noMut τ hnb name]
      simp [cellReplaceSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [cellReplaceCore, SpecE.call]
    rw [wpWith_bind_eq]
    iintro Hwp
    imod (wpWith_cell_unpack hm'
        { domain := "cell", op := "replace", args := [.adt "Cell" (.nat cid), hv_new],
          extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
        { Idx := DataVal,
          Pre := fun hv_spec => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv_spec (eraseTyData (toSymbolicTy τ)) ∧
              DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗ cellModel cid hv_spec),
          Post := fun hv_spec res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv_spec⌝ ∗
              cellModel cid hv_new) } rfl) $$ Hwp with
      ⟨%hv_spec, ⟨⟨_, %hval_spec, %hval_new⟩, Hmfrag⟩, Hpost⟩
    icases cellModel_agree $$ Hmauth Hmfrag with %hhv_eq
    subst hhv_eq
    imod (cellModel_update hv_new) $$ Hmauth Hmfrag with ⟨Hmauth', Hmfrag'⟩
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost $$ %z_out [Hmfrag']
    · isplitl []; · ipureintro; exact hz_out
      · iexact Hmfrag'
    imod Hpost with Hcont
    irevert Hcont
    rw [wpWith_ret]
    iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    have HI_new_w :
        LLBC.Iris.ownVal (GF := GF) γt vx_arg vs_x_in ⊢
          (LLBC.Iris.evalTySem lp.adtEnv τ).own γt vx_arg vs_x_in :=
      (LLBC.Iris.evalTySem_own_iff_ownVal hplain_x_llbc).mpr
    icases HI_new_w $$ Hown_x with HI_new
    imodintro
    have hpos := τ.sizeof_pos
    have hne_old : vs_old ≠ [] := by intro h; subst h; simp at hlen_old; omega
    have hne_x : vs_x_in ≠ [] := by intro h; subst h; simp at hlen_x; omega
    have hne_bot : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
      intro h; rw [List.replicate_eq_nil_iff] at h; omega
    iapply _root_.Iris.wp_fupd
    dsimp only [cellReplaceExternOf, ExternFun.ofFnLean, cellReplacePLDeclOf,
      PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [h_c, h_x, h_ret]
    dsimp only
    pl_steps
    imod (LLBC.Iris.pcell_checkin
        (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN pcid) hsub)
        (vs' := vs_x_in)) $$ Hcinv [//] Hsl_a Hfrag_none Hpark_half Hown_half with
      ⟨Hfrag', Hown_sh'⟩
    imod Hclose_na $$ [HI_new Hfrag' Hmauth' HnaPool'] with ⟨Hown_na', HnaPool''⟩
    · iframe HnaPool'
      inext
      iexists vx_arg, hv_new
      isplitl []; · ipureintro; exact hplain_x_llbc
      isplitl [Hfrag' HI_new]
      · iexists vs_x_in; iframe Hfrag' HI_new
      · iexact Hmauth'
    imodintro
    isplitl [Hloc Hcells HnaPool'']
    · iexists Ω
      isplitl []; · ipureintro; exact hΩ_llbc
      iframe Hloc Hcells HnaPool''
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]; exact cellReplaceSig_noMut τ hnb name
    have hno_proj : i.fd.hasProjSig = Bool.false := by
      rw [hi_fd]
      dsimp only [cellReplaceSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
      simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
      rw [LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hnb]
      dsimp only [LLBCSharp.Ty.hasBorrows]
      rw [cellSpec_hasBorrows_eq, hnb]
      rfl
    have hsz_sym := toSymbolicTy_sizeof_eq τ
    have his_llbc := hplain_sym.to_ownPlainVal.isLLBC
    have hno_loan := hplain_sym.to_ownPlainVal.hasOuterLoan_false
    have hv_sz' : v_old.sizeof = τ.sizeof := by
      have h1 := hplain_sym.sizeof_eq; rwa [hsz_sym] at h1
    have htm_ret : TyMatchesLLBC i.fd.retTy v_old hv_old := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    have hshr_nil : llbcShrLeaves (toSymbolicTy τ) v_old hv_old = [] :=
      UnsafeCellLib.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _
    have hlen_vs' : vs_old.length = i.fd.retTy.sizeof := by
      rw [hi_fd]; simp [cellReplaceSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        hsz_sym, hlen_old]
    have hv_sz'' : v_old.sizeof = i.fd.retTy.sizeof := by
      rw [hi_fd]; simpa [cellReplaceSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.sizeof, hsz_sym] using hv_sz'
    dsimp only [cellReplaceSigOf] at hi_fd
    iapply (UnsafeAutomation.extern_post_plain v_old hv_old
        hno_mut hlen_vs' his_llbc hno_loan hv_sz'' htm_ret (by rw [hi_fd]; exact hshr_nil)) $$ [Hown_old] [HΨ]
    · iexact Hown_old
    · imodintro
      have hwrap := wrapReturnData_eq_of_noMut (E := SpecE)
        (cellReplaceSigOf τ name).toSymbolicStub (cellReplaceSig_noMut τ hnb name)
        (dataToEraseTy (toSymbolicTy τ) z_out)
      dsimp only [cellReplaceSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
      simp_abs_interp
      iapply BigSepL.bigSepL_singleton.mpr
      dsimp only [Prod.fst, Prod.snd]
      simp only [beq_self_eq_true, ↓reduceIte, List.map,
        llbcLoansAt_eq_nil_of_hasBorrows_false hnb]
      rw [hm_eq]
      iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in (.adtShr (cellSpec τ) (.nat cid) aux_c)) $$ Haddr
      iapply Hrem
      unfold LLBC.Iris.shrLoanTok
      iexists a
      isplitl []; · iexact Haddr
      unfold LLBC.Iris.shrValCells
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hcell_adt τ]
      dsimp only [cellSemAdtEntry]
      unfold cellAdtShr cellInnerPerm
      iexists cid, pcid, γ_sh, γ_na
      isplitl []
      · ipureintro
        refine ⟨rfl, hshr_eq, fun hsend => ?_⟩
        exact LLBC.Iris.evalTySem_send hsend
      iframe Hcinv Hown_sh' Hna_cinv Hown_na'

end CellSoundness

/-! ### B.5 Aliasing Demo (`alias_test(&x, &y)`: Same Cell = `20`, Distinct Cells = `10`) -/

section AliasingDemo

abbrev cellNewIntExtern : ExternFun SpecE := cellNewExternOf .int "cell_new"
abbrev cellIntoInnerIntExtern : ExternFun SpecE := cellIntoInnerExternOf .int "cell_into_inner"
abbrev cellGetIntExtern : ExternFun SpecE := cellGetExternOf .int rfl "cell_get"
abbrev cellSetIntExtern : ExternFun SpecE := cellSetExternOf .int rfl "cell_set"
abbrev cellReplaceIntExtern : ExternFun SpecE := cellReplaceExternOf .int rfl "cell_replace"

def externFuns : List (ExternFun SpecE) :=
  [cellNewIntExtern, cellIntoInnerIntExtern, cellGetIntExtern,
   cellSetIntExtern, cellReplaceIntExtern]

def externFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("cell_new", cellNewIntExtern.fSem),
     ("cell_into_inner", cellIntoInnerIntExtern.fSem),
     ("cell_get", cellGetIntExtern.fSem),
     ("cell_set", cellSetIntExtern.fSem),
     ("cell_replace", cellReplaceIntExtern.fSem)]
    fun _ => none

/-!
#### Safe `LLBC` Functions

```rust
fn alias_test<'0, '1>(x : &'0 Cell<int>, y : &'1 Cell<int>) -> int {
    cell_set(copy x, 10);
    cell_set(copy y, 20);
    cell_get(copy x)
}

fn main_alias_same() -> int {
    let c : Cell<int> = cell_new(0);
    let x : &'0 Cell<int> = &c;
    let y : &'0 Cell<int> = &c;
    alias_test(move x, move y) // == 20
}

fn main_alias_diff() -> int {
    let a : Cell<int> = cell_new(0);
    let b : Cell<int> = cell_new(0);
    let x : &'0 Cell<int> = &a;
    let y : &'1 Cell<int> = &b;
    alias_test(move x, move y) // == 10
}
```
-/

def X_T : TypedVar := Var.of "x" (.ref 0 (.adt (cellSpec .int)))
def Y_T : TypedVar := Var.of "y" (.ref 1 (.adt (cellSpec .int)))
def U_T : TypedVar := Var.of "_u" .unit
def RET_T : TypedVar := Var.of "ret" .int

def aliasTestDecl : LLBC.FunDecl :=
  { name := "alias_test"
    regions := [0, 1]
    params := [X_T.decl, Y_T.decl]
    locals := [U_T.decl]
    retVar := RET_T
    retTy := .int
    body := seq [
      call U_T "cell_set" [X_T.copied, i 10],
      call U_T "cell_set" [Y_T.copied, i 20],
      call RET_T "cell_get" [X_T.copied],
      ret
    ] }

def C_S : TypedVar := Var.of "c" (.adt (cellSpec .int))
def X_S : TypedVar := Var.of "x" (.ref 0 (.adt (cellSpec .int)))
def Y_S : TypedVar := Var.of "y" (.ref 0 (.adt (cellSpec .int)))
def RET_S : TypedVar := Var.of "ret" .int

def mainAliasSameDecl : LLBC.FunDecl :=
  { name := "main_alias_same"
    regions := [0]
    params := []
    locals := [C_S.decl, X_S.decl, Y_S.decl]
    retVar := RET_S
    retTy := .int
    body := seq [
      call C_S "cell_new" [i 0],
      X_S.assign_to (C_S.borrowed Shr),
      Y_S.assign_to (C_S.borrowed Shr),
      call RET_S "alias_test" [X_S.moved, Y_S.moved],
      ret
    ] }

def A_D : TypedVar := Var.of "a" (.adt (cellSpec .int))
def B_D : TypedVar := Var.of "b" (.adt (cellSpec .int))
def X_D : TypedVar := Var.of "x" (.ref 0 (.adt (cellSpec .int)))
def Y_D : TypedVar := Var.of "y" (.ref 1 (.adt (cellSpec .int)))
def RET_D : TypedVar := Var.of "ret" .int

def mainAliasDiffDecl : LLBC.FunDecl :=
  { name := "main_alias_diff"
    regions := [0, 1]
    params := []
    locals := [A_D.decl, B_D.decl, X_D.decl, Y_D.decl]
    retVar := RET_D
    retTy := .int
    body := seq [
      call A_D "cell_new" [i 0],
      call B_D "cell_new" [i 0],
      X_D.assign_to (A_D.borrowed Shr),
      Y_D.assign_to (B_D.borrowed Shr),
      call RET_D "alias_test" [X_D.moved, Y_D.moved],
      ret
    ] }

def safeFuns : LLBC.Prog := [aliasTestDecl, mainAliasSameDecl, mainAliasDiffDecl]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE) (fnEnv := externFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl aliasTestDecl)

def midFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("alias_test", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aliasTestDecl) alias_test)]
    externFnEnv

#compile_llbc (eff := SpecE) (fnEnv := midFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl)

#compile_llbc (eff := SpecE) (fnEnv := midFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl)

noncomputable def linkedProg : LinkedProg SpecE where
  safeFuns := safeFuns
  externFuns := externFuns
  adtEnv := cellAdtEnvOrEmpty
  safeFnEnv := LLBCSharp.buildFnEnv
    [("alias_test", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aliasTestDecl) alias_test),
     ("main_alias_same",
       LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl) main_alias_same),
     ("main_alias_diff",
       LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl) main_alias_diff)]
    fun _ => none
  adtEnv_wf := cellAdtEnvOrEmpty_wf

theorem aliasTest_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl aliasTestDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aliasTestDecl) alias_test) := by
  prove_borrow_checks alias_test_borrow_checks

theorem mainAliasSame_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl) main_alias_same) := by
  prove_borrow_checks main_alias_same_borrow_checks

theorem mainAliasDiff_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl) main_alias_diff) := by
  prove_borrow_checks main_alias_diff_borrow_checks

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hmem
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ⟨_, rfl, aliasTest_borrowChecksSem⟩
  · exact ⟨_, rfl, mainAliasSame_borrowChecksSem⟩
  · exact ⟨_, rfl, mainAliasDiff_borrowChecksSem⟩

/-! #### High-Level `ITree` WPs (`alias_test(&c, &c) == 20` and `alias_test(&a, &b) == 10`) -/

theorem wp_alias_test_same {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (cid : Nat) (hv0 : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      cellModel cid hv0 -∗
      wp (cellMagicSpecs γt) ⊤ (alias_test (cid, cid)) (fun r => iprop(⌜r = 20⌝ ∗ cellModel cid (.lit (.int 20)))) := by
  iintro Hmod
  dsimp only [alias_test, toSymbolicTy, toDataVal, eraseTyData]
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid (10 : Int)) $$ Hmod
  iintro %_ Hmod1
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid (20 : Int)) $$ Hmod1
  iintro %_ Hmod2
  wp_apply (wp_cell_get_trigger (cellMagicSpecsIn_self γt) .int .int cid (20 : Int)) $$ Hmod2
  iintro %x_ret ⟨%hx, Hmod2'⟩
  subst hx
  itree_steps
  imodintro
  isplitl []; · ipureintro; rfl
  · irevert Hmod2'; dsimp only [toSymbolicTy, toDataVal]; iintro $

theorem wp_alias_test_diff {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (cid_a cid_b : Nat) (hva hvb : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      cellModel cid_a hva -∗
      cellModel cid_b hvb -∗
      wp (cellMagicSpecs γt) ⊤ (alias_test (cid_a, cid_b))
        (fun r => iprop(⌜r = 10⌝ ∗ cellModel cid_a (.lit (.int 10)) ∗ cellModel cid_b (.lit (.int 20)))) := by
  iintro Hmoda Hmodb
  dsimp only [alias_test, toSymbolicTy, toDataVal, eraseTyData]
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid_a (10 : Int)) $$ Hmoda
  iintro %_ Hmoda1
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid_b (20 : Int)) $$ Hmodb
  iintro %_ Hmodb1
  wp_apply (wp_cell_get_trigger (cellMagicSpecsIn_self γt) .int .int cid_a (10 : Int)) $$ Hmoda1
  iintro %x_ret ⟨%hx, Hmoda1'⟩
  subst hx
  itree_steps
  imodintro
  irevert Hmoda1' Hmodb1; dsimp only [toSymbolicTy, toDataVal]; iintro Hmoda1' Hmodb1
  isplitl []; · ipureintro; rfl
  iframe Hmoda1' Hmodb1

theorem wp_main_alias_same {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (cellMagicSpecs γt) ⊤ (main_alias_same ()) (fun r => iprop(⌜r = 20⌝)) := by
  dsimp only [main_alias_same, toSymbolicTy, toDataVal, eraseTyData, eraseDataTy, dataToEraseTy]
  wp_apply (wp_cell_new_trigger (cellMagicSpecsIn_self γt) .int (0 : Int))
  iintro %cid Hmod
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid (10 : Int)) $$ Hmod
  iintro %_ Hmod1
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid (20 : Int)) $$ Hmod1
  iintro %_ Hmod2
  wp_apply (wp_cell_get_trigger (cellMagicSpecsIn_self γt) .int .int cid (20 : Int)) $$ Hmod2
  iintro %x_ret ⟨%hx, _⟩
  ipureintro; exact hx

theorem wp_main_alias_diff {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (cellMagicSpecs γt) ⊤ (main_alias_diff ()) (fun r => iprop(⌜r = 10⌝)) := by
  dsimp only [main_alias_diff, toSymbolicTy, toDataVal, eraseTyData, eraseDataTy, dataToEraseTy]
  wp_apply (wp_cell_new_trigger (cellMagicSpecsIn_self γt) .int (0 : Int))
  iintro %cid_a Hmoda
  wp_apply (wp_cell_new_trigger (cellMagicSpecsIn_self γt) .int (0 : Int))
  iintro %cid_b Hmodb
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid_a (10 : Int)) $$ Hmoda
  iintro %_ Hmoda1
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid_b (20 : Int)) $$ Hmodb
  iintro %_ Hmodb1
  wp_apply (wp_cell_get_trigger (cellMagicSpecsIn_self γt) .int .int cid_a (10 : Int)) $$ Hmoda1
  iintro %x_ret ⟨%hx, _⟩
  ipureintro; exact hx

/-! #### Closed End-to-End `PL` Adequacy for `alias_test(&c, &c) == 20` and `alias_test(&a, &b) == 10` -/

private theorem linkedProg_extern_wf :
    ∀ ef ∈ linkedProg.externFuns, ef.WellFormed := by
  extern_mem_cases
  · exact cellNew_wellFormed .int
  · exact cellIntoInner_wellFormed .int
  · exact cellGet_wellFormed .int rfl
  · exact cellSet_wellFormed .int rfl
  · exact cellReplace_wellFormed .int rfl

private theorem linkedProg_extern_sound {hlc : HasLC} [LLBC.Iris.LLBCBaseGS hlc CellS] :
    let _ : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
    let _ : LLBC.Iris.LLBCGS hlc CellS := linkedProgGS linkedProg
    ∀ ef ∈ linkedProg.externFuns,
      ExternFnBodySound .NotStuck (cellMagicSpecs (hlc := hlc) (GF := CellS)) linkedProg ef := by
  intro _ _
  have hcell_adt : HasCellAdtEnv (linkedProg.adtEnv (hlc := hlc) (GF := CellS)) :=
    cellAdtEnvOrEmpty_hasCellAdtEnv ⟨instCellGpreS_CellS⟩
  extern_mem_cases
  · exact cellNew_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellIntoInner_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellGet_externFnBodySound .int rfl rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellSet_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellReplace_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self

theorem alias_same_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_alias_same" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) :=
  pl_adequate_int_of_linkedProg_wp_gen' (GF := CellS)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] γt =>
      let _ : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
      @cellMagicSpecs _ _ (linkedProgGS linkedProg) _ _ γt)
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] => linkedProg_extern_sound)
    20 (sig := mainAliasSameDecl.sig) rfl rfl rfl main_alias_same
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl) main_alias_same) rfl
    (wrapFnToSem_nil_int_eq (fd := mainAliasSameDecl))
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] γt =>
      let _ : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
      @wp_main_alias_same _ _ (linkedProgGS linkedProg) _ _ γt)

theorem alias_diff_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_alias_diff" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) :=
  pl_adequate_int_of_linkedProg_wp_gen' (GF := CellS)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] γt =>
      let _ : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
      @cellMagicSpecs _ _ (linkedProgGS linkedProg) _ _ γt)
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] => linkedProg_extern_sound)
    10 (sig := mainAliasDiffDecl.sig) rfl rfl rfl main_alias_diff
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl) main_alias_diff) rfl
    (wrapFnToSem_nil_int_eq (fd := mainAliasDiffDecl))
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] γt =>
      let _ : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
      @wp_main_alias_diff _ _ (linkedProgGS linkedProg) _ _ γt)

end AliasingDemo

end PartB

def example_unsafe_cell_and_cell : IO Unit := do
  IO.println "=== unsafe_cell_and_cell (Part A: UnsafeCell<Int>, Part B: Cell<T> aliasing) ==="
  IO.println s!"Part A Linked PL:\n{PL.Prog.toStr (PL.compileProg PartA.safeFuns ++ PartA.externFuns.map (·.plDecl))}\n"
  IO.println s!"Part B Linked PL:\n{PL.Prog.toStr (PL.compileProg PartB.safeFuns ++ PartB.externFuns.map (·.plDecl))}\n"

end LeanDev.LLBC.UnsafeCellAndCell
