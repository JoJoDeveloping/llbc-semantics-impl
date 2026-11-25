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
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_) main_borrow_checks
  have hmem' : fn ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns := hmem
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns,
      x = "unsafe_cell_new" ∨ x = "unsafe_cell_get" ∨
      x = "unsafe_cell_ptr_write" ∨ x = "unsafe_cell_ptr_read" ∨
      x = "unsafe_cell_into_inner" := by decide
  rcases hall fn hmem' with rfl | rfl | rfl | rfl | rfl <;> rfl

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
  itree_steps
  wp_bind
  have h1 := wpWith_pcell_new (GF := GF) (pcellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False)) .int (10 : Int)
  dsimp only [unsafeCellNewCore, SpecE.call, toSymbolicTy] at h1
  iapply h1
  iintro %cid %v0 %hplain0 Hperm0
  imodintro
  itree_steps
  wp_bind
  have h2 := wpWith_pcell_get_shr (GF := GF) (pcellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False)) .int cid
  dsimp only [SpecE.call, toSymbolicTy] at h2
  iapply h2
  iintro %p %q %γ_sh Hshr
  imodintro
  itree_steps
  wp_bind
  have h3 := wpWith_pcell_ptr_write (GF := GF) (pcellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid γ_sh q p v0 (42 : Int)
  dsimp only [unsafeCellPtrWriteCore, SpecE.call, toSymbolicTy] at h3
  iapply h3 $$ Hperm0 Hshr
  iintro %v1 %hplain1 Hperm1 Hshr1
  imodintro
  itree_steps
  wp_bind
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "pcell", op := "ptr_read", args := [.rawPtr p.blockId p.offset],
      extra := some (1, .bot .int), ret := .data .int })]
  have h4 := wpWith_pcell_ptr_read (GF := GF) (pcellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int rfl cid γ_sh q p v1 _ hplain1
  dsimp only [unsafeCellPtrReadCore, SpecE.call, toSymbolicTy, dataToEraseTy, eraseDataTy, eraseTyData] at h4
  rw [show (fun z : Int => (ITree.ret z : ITree (BaseE ⊕ₑ SpecE) Int)) = ITree.ret from rfl] at h4
  iapply h4 $$ Hperm1 Hshr1
  iintro %x_ret %hx_eq Hperm1' Hshr1'
  imodintro
  have hx_val : x_ret = 42 := by
    cases hplain1; cases hx_eq; rfl
  subst hx_val
  wp_bind
  have h5 := wpWith_pcell_release_shr (GF := GF) (pcellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    p q (.unsafeCellShr .int cid γ_sh)
  dsimp only [unsafeCellGetBackFnOf, SpecE.call] at h5
  iapply h5 $$ Hshr1'
  itree_steps
  wp_bind
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "pcell", op := "into_inner", args := [.cellId cid],
      extra := some (1, .bot .int), ret := .data .int })]
  have h6 := wpWith_pcell_into_inner (GF := GF) (pcellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid v1 _ hplain1
  dsimp only [unsafeCellIntoInnerCore, SpecE.call, toSymbolicTy, dataToEraseTy, eraseDataTy, eraseTyData] at h6
  rw [show (fun z : Int => (ITree.ret z : ITree (BaseE ⊕ₑ SpecE) Int)) = ITree.ret from rfl] at h6
  iapply h6 $$ Hperm1'
  iintro %y_ret %hy_eq
  imodintro
  have hy_val : y_ret = 42 := by
    cases hplain1; cases hy_eq; rfl
  subst hy_val
  dsimp only [dataToEraseTy]
  simp only [show (42 : Int) + 42 = 84 from rfl]
  itree_steps

theorem partA_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 84)]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := LLBC.Iris.LLBCS)
    (by decide) ?_ safe_borrowChecksSem (.int 84) (sig := mainDecl.sig) rfl rfl rfl
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) rfl ?_
  · intro ef hef
    simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl
    · exact unsafeCellNew_wellFormed .int
    · exact unsafeCellGet_wellFormed .int rfl
    · exact unsafeCellPtrWrite_wellFormed .int
    · exact unsafeCellPtrRead_wellFormed .int
    · exact unsafeCellIntoInner_wellFormed .int
  · intro instBase γt
    letI := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)
    letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
      LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
    imodintro
    iexists (pcellMagicSpecs (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    isplitl []
    · ipureintro
      intro ef hef
      simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
      rcases hef with rfl | rfl | rfl | rfl | rfl
      · exact unsafeCellNew_externFnBodySound .int rfl rfl (hasPCellMagicSpecs_self)
      · exact unsafeCellGet_externFnBodySound .int rfl rfl (hasPCellMagicSpecs_self)
      · exact unsafeCellPtrWrite_externFnBodySound .int rfl rfl (hasPCellMagicSpecs_self)
      · exact unsafeCellPtrRead_externFnBodySound .int rfl rfl (hasPCellMagicSpecs_self)
      · exact unsafeCellIntoInner_externFnBodySound .int rfl rfl (hasPCellMagicSpecs_self)
    · have hsem : wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main [] =
          ITree.bind (main ()) (fun r => .ret (.lit (.int r), [])) := by
        simp [wrapFnToSem, LLBCSharp.toSymbolicFunDecl, mainDecl, List.map,
          ofDataTuple, wrapReturnData, toSymbolicTy, toDataVal, EraseReturn,
          FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
        congr 1
      rw [hsem]
      iapply ITree.Iris.wp_bind
      iapply (ITree.Iris.wp_wand (Φ₁ := fun x => iprop(⌜x = (84 : Int)⌝)))
      · iintro %r %hr; subst hr
        rw [ITree.Iris.wp_ret]; imodintro; ipureintro; rfl
      · iapply (wp_partA_main γt)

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
def CellS : BundledGFunctors
  | 13 => ⟨CellModelF⟩
  | k => LLBC.Iris.LLBCS k

instance instCellGpreS_CellS : CellGpreS CellS where
  cellElem := ⟨13, rfl⟩

instance instLLBCBaseGpreS_CellS : LLBC.Iris.LLBCBaseGpreS .hasLC CellS where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3
  fn_pre := ⟨⟨4, rfl⟩⟩
  size_pre := ⟨⟨5, rfl⟩⟩
  cell_pre := ⟨6, rfl⟩
  loc_pre := ⟨⟨7, rfl⟩⟩
  loanAddrElem := ⟨8, rfl⟩
  pcellElem := ⟨9, rfl⟩
  naCInvG := { inv := ⟨10, rfl⟩, slot := ⟨11, rfl⟩ }
  cinvG := ⟨⟨12, rfl⟩⟩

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
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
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
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (cellIntoInnerCore τ cid)

private theorem cellGetSig_noMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (cellGetSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  simp [cellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
    hasMutBorrows_eq_false_of_hasBorrows_false hnb]

private theorem cellSetSig_noMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (cellSetSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  simp [cellSetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
    hasMutBorrows_eq_false_of_hasBorrows_false hnb]

private theorem cellReplaceSig_noMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (cellReplaceSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  simp [cellReplaceSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
    hasMutBorrows_eq_false_of_hasBorrows_false hnb]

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

end CellSignaturesAndSpecs

/-! ### B.4 `WellFormed` and Parametric `ExternFnBodySound` Proofs for `Cell<T>` -/

section CellSoundness

theorem cellNew_wellFormed (τ : LLBC.Ty) (name : String := "cell_new") :
    (cellNewExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩
  · simp [cellNewExternOf, ExternFun.ofFnLean, cellNewPLDeclOf, cellNewSigOf,
      LLBC.Ty.sizeof, cellSpec_sizeof]
  · dsimp only [cellNewExternOf, ExternFun.ofFnLean, cellNewPLDeclOf]; decide
  · dsimp only [cellNewExternOf, ExternFun.ofFnLean, cellNewSigOf]; decide

theorem cellIntoInner_wellFormed (τ : LLBC.Ty) (name : String := "cell_into_inner") :
    (cellIntoInnerExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [cellIntoInnerExternOf, ExternFun.ofFnLean, cellIntoInnerPLDeclOf]; decide
  · dsimp only [cellIntoInnerExternOf, ExternFun.ofFnLean, cellIntoInnerSigOf]; decide

theorem cellGet_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_get") :
    (cellGetExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [cellGetExternOf, ExternFun.ofFnLean, cellGetPLDeclOf]; decide
  · dsimp only [cellGetExternOf, ExternFun.ofFnLean, cellGetSigOf]; decide

theorem cellSet_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_set") :
    (cellSetExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [cellSetExternOf, ExternFun.ofFnLean, cellSetPLDeclOf]; decide
  · dsimp only [cellSetExternOf, ExternFun.ofFnLean, cellSetSigOf]; decide

theorem cellReplace_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "cell_replace") :
    (cellReplaceExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [cellReplaceExternOf, ExternFun.ofFnLean, cellReplacePLDeclOf]; decide
  · dsimp only [cellReplaceExternOf, ExternFun.ofFnLean, cellReplaceSigOf]; decide

private theorem hasCellMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    {inst1 inst2 : LLBC.Iris.LLBCGS hlc GF} [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (h1 : inst1 = inst2)
    (hm : @HasCellMagicSpecs hlc GF inst1 _ _ MSpecs) :
    @HasCellMagicSpecs hlc GF inst2 _ _ MSpecs := by
  subst h1; exact hm

private theorem wpWith_cast {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF}
    {A B : Type} (h : A = B) (hTree : ITree (BaseE ⊕ₑ E) A = ITree (BaseE ⊕ₑ E) B)
    (t : ITree (BaseE ⊕ₑ E) A) (Φ : B → IProp GF) :
    wpWith MSpecs M Φ_panic (cast hTree t) Φ =
      wpWith MSpecs M Φ_panic t (fun a => Φ (cast h a)) := by
  subst h; rfl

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
    (h : TyMatchesLLBC σ v dv) : OwnPlainValTy σ v dv := by
  cases h with
  | plain _ hp => exact hp
  | pair h₀ h₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (tyMatchesLLBC_of_hasBorrows_false hnb.1 h₀)
      (tyMatchesLLBC_of_hasBorrows_false hnb.2 h₁)
  | «mut» h1 _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | shr h1 => simp [LLBCSharp.Ty.hasBorrows] at hnb

open PL.Iris in
private theorem wp_copy_slice_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {paramName : String} {b_p retBlock : PL.BlockId}
    {sz : Nat} {vs : PL.PLVal} {Φ : RtVal → IProp GF}
    (hsz_pos : 1 ≤ sz) (hlen : vs.length = sz)
    (hp : calleeEnv paramName = some b_p) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz sz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate sz .bot)) -∗
      ownBlocks [(b_p, vs)] -∗
      ▷ Φ (.val vs) -∗
      WP (Expr.callWrap [b_p] retBlock sz
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.var "ret") (.op (.copy (.var paramName) sz))) .ret))) @ st ; E {{ Φ }} := by
  have hne : vs ≠ [] := by intro h; subst h; simp at hlen; omega
  have hne_bot : List.replicate sz PL.Cell.bot ≠ [] := by
    intro h; have : (List.replicate sz PL.Cell.bot).length = 0 := by rw [h]; rfl
    simp at this; omega
  have hlen_eq : vs.length = (List.replicate sz PL.Cell.bot).length := by simp [hlen]
  unfold ownBlocks
  iintro Hret_sz Hret_sl ⟨Hbp_sz, Hbp_sl, _⟩ HΦ
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hp, hret]
  dsimp only
  pl_step; pl_step; pl_step
  iapply (twp_load hlen hne) $$ Hbp_sl
  iintro Hbp_sl
  dsimp only [EctxItem.fillItem]
  iapply (twp_store hne_bot hlen_eq) $$ Hret_sl
  iintro Hret_sl
  dsimp only
  pl_steps
  iexact HΦ

open PL.Iris in
private theorem wp_deref_copy_slice_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {b_c retBlock : PL.BlockId} {a : PL.Addr}
    {sz : Nat} {vs_cell : PL.PLVal}
    (hsz_pos : 1 ≤ sz) (hlen : vs_cell.length = sz)
    (hc : calleeEnv "c" = some b_c) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (a ↦slice vs_cell) -∗
      (retBlock ↦sz sz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate sz .bot)) -∗
      ownBlocks [(b_c, [PL.Cell.ptr a])] -∗
      WP (Expr.callWrap [b_c] retBlock sz
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.var "ret") (.op (.copy (.deref (.var "c")) sz))) .ret))) @ st ; E
        {{ w, ⌜w = .val vs_cell⌝ ∗ (a ↦slice vs_cell) }} := by
  have hne_cell : vs_cell ≠ [] := by intro h; subst h; simp at hlen; omega
  have hne_bot : List.replicate sz PL.Cell.bot ≠ [] := by
    intro h; have : (List.replicate sz PL.Cell.bot).length = 0 := by rw [h]; rfl
    simp at this; omega
  have hlen_eq : vs_cell.length = (List.replicate sz PL.Cell.bot).length := by simp [hlen]
  dsimp only [ownBlocks]
  iintro Hsl_a Hret_sz Hret_sl ⟨Hbc_sz, Hbc_sl, _⟩
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hc, hret]
  dsimp only
  pl_step; pl_step; pl_step; pl_step; pl_step
  dsimp only [EctxItem.fillItem]
  iapply (twp_load hlen hne_cell) $$ Hsl_a
  iintro Hsl_a
  iapply (twp_store hne_bot hlen_eq) $$ Hret_sl
  iintro Hret_sl
  dsimp only
  pl_steps
  inext
  isplitl []; · ipureintro; rfl
  · iexact Hsl_a

open PL.Iris in
private theorem wp_deref_write_slice_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {b_c b_x retBlock : PL.BlockId} {a : PL.Addr}
    {sz : Nat} {vs_old vs_new : PL.PLVal}
    (hsz_pos : 1 ≤ sz) (hlen_old : vs_old.length = sz) (hlen_new : vs_new.length = sz)
    (hc : calleeEnv "c" = some b_c) (hx : calleeEnv "x" = some b_x)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (a ↦slice vs_old) -∗
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      ownBlocks [(b_c, [PL.Cell.ptr a]), (b_x, vs_new)] -∗
      WP (Expr.callWrap [b_c, b_x] retBlock 1
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.deref (.var "c")) (.op (.copy (.var "x") sz)))
              (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret)))) @ st ; E
        {{ w, ⌜w = .val [.lit .unit]⌝ ∗ (a ↦slice vs_new) }} := by
  have hne_old : vs_old ≠ [] := by intro h; subst h; simp at hlen_old; omega
  have hne_new : vs_new ≠ [] := by intro h; subst h; simp at hlen_new; omega
  have hlen_on : vs_new.length = vs_old.length := hlen_new.trans hlen_old.symm
  dsimp only [ownBlocks]
  iintro Hsl_a Hret_sz Hret_sl ⟨Hbc_sz, Hbc_sl, Hbx_sz, Hbx_sl, _⟩
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hc, hx, hret]
  dsimp only
  pl_step; pl_step; pl_step
  iapply (twp_load hlen_new hne_new) $$ Hbx_sl
  iintro Hbx_sl
  dsimp only [EctxItem.fillItem]
  pl_step; pl_step
  dsimp only [EctxItem.fillItem]
  iapply (twp_store hne_old hlen_on) $$ Hsl_a
  iintro Hsl_a
  dsimp only
  pl_steps
  inext
  isplitl []; · ipureintro; rfl
  · iexact Hsl_a

open PL.Iris in
private theorem wp_deref_replace_slice_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {b_c b_x retBlock : PL.BlockId} {a : PL.Addr}
    {sz : Nat} {vs_old vs_new : PL.PLVal}
    (hsz_pos : 1 ≤ sz) (hlen_old : vs_old.length = sz) (hlen_new : vs_new.length = sz)
    (hc : calleeEnv "c" = some b_c) (hx : calleeEnv "x" = some b_x)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (a ↦slice vs_old) -∗
      (retBlock ↦sz sz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate sz .bot)) -∗
      ownBlocks [(b_c, [PL.Cell.ptr a]), (b_x, vs_new)] -∗
      WP (Expr.callWrap [b_c, b_x] retBlock sz
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.var "ret") (.op (.copy (.deref (.var "c")) sz)))
              (.seq (.assign (.deref (.var "c")) (.op (.copy (.var "x") sz))) .ret)))) @ st ; E
        {{ w, ⌜w = .val vs_old⌝ ∗ (a ↦slice vs_new) }} := by
  have hne_old : vs_old ≠ [] := by intro h; subst h; simp at hlen_old; omega
  have hne_new : vs_new ≠ [] := by intro h; subst h; simp at hlen_new; omega
  have hne_bot : List.replicate sz PL.Cell.bot ≠ [] := by
    intro h; have : (List.replicate sz PL.Cell.bot).length = 0 := by rw [h]; rfl
    simp at this; omega
  have hlen_ob : vs_old.length = (List.replicate sz PL.Cell.bot).length := by simp [hlen_old]
  have hlen_on : vs_new.length = vs_old.length := hlen_new.trans hlen_old.symm
  dsimp only [ownBlocks]
  iintro Hsl_a Hret_sz Hret_sl ⟨Hbc_sz, Hbc_sl, Hbx_sz, Hbx_sl, _⟩
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hc, hx, hret]
  dsimp only
  pl_step; pl_step; pl_step; pl_step; pl_step
  dsimp only [EctxItem.fillItem]
  iapply (twp_load hlen_old hne_old) $$ Hsl_a
  iintro Hsl_a
  iapply (twp_store hne_bot hlen_ob) $$ Hret_sl
  iintro Hret_sl
  dsimp only
  pl_step; pl_step
  iapply (twp_load hlen_new hne_new) $$ Hbx_sl
  iintro Hbx_sl
  dsimp only [EctxItem.fillItem]
  pl_step; pl_step
  dsimp only [EctxItem.fillItem]
  iapply (twp_store hne_old hlen_on) $$ Hsl_a
  iintro Hsl_a
  dsimp only
  pl_steps
  inext
  isplitl []; · ipureintro; rfl
  · iexact Hsl_a

private theorem wrapReturnData_eq_of_noRegions_gen (fd : LLBCSharp.FunDecl) (h : fd.regions = [])
    (h_ret : eraseTy fd.retTy = EraseReturn (E := SpecE) fd) (x : eraseTy fd.retTy) :
    wrapReturnData fd (cast h_ret x) = (toDataVal fd.retTy x, []) := by
  have hcond : (fd.hasMutSignature && !fd.regions.isEmpty) = Bool.false := by simp [h]
  unfold wrapReturnData
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1
  congr 1
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

private theorem wrapReturnData_eq_of_noMut_gen (fd : LLBCSharp.FunDecl)
    (h : fd.hasMutSignature = Bool.false)
    (h_ret : eraseTy fd.retTy = EraseReturn (E := SpecE) fd) (x : eraseTy fd.retTy) :
    wrapReturnData fd (cast h_ret x) = (toDataVal fd.retTy x, []) := by
  have hcond : (fd.hasMutSignature && !fd.regions.isEmpty) = Bool.false := by simp [h]
  unfold wrapReturnData
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1
  congr 1
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

private theorem llbcLoansAt_eq_nil_of_hasBorrows_false {ρ : LLBC.RegionVar}
    {τ : LLBCSharp.Ty} (hnb : τ.hasBorrows = Bool.false) (v : LLBC.Val) :
    llbcLoansAt ρ τ v = [] := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v <;> simp [llbcLoansAt, ih0 hnb.1, ih1 hnb.2]
  | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | _ => cases v <;> simp [llbcLoansAt]

private theorem cell_unitBack_absInterp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset) (ℓ_pl : LLBC.Loan) (a_pl : PL.Addr) (F_in : PosFrac)
    (u_shr : LLBC.Val) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a_pl) -∗
      shrLoanTokFrac (GF := GF) γt ℓ_pl F_in.toShrFrac u_shr -∗
      ConcreteAbsInterpG (Eff := SpecE) γt E [] [] [] [(ℓ_pl, F_in.toShrFrac, u_shr)]
        unitBackITree Bool.true := by
  iintro #Haddr Hshr_back
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ _; imodintro; dsimp only [rawShrTokBag, rawShrTok]
    isplitl [Hshr_back]
    · iexists a_pl; iframe Hshr_back Haddr
    · ipureintro; trivial
  · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ _
    have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
    subst hnil_l
    irevert Hwp_b
    dsimp only [unitBackITree, wpMWith]
    rw [wpWith_ret]
    iintro Hwp_b
    imod Hwp_b; imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe Hwp_b
    dsimp only [List.flatten, List.append_nil, absMutBorrowOutputs, rawShrTokBag, rawShrTok]
    isplitl []; · ipureintro; trivial
    isplitl [Hshr_back]
    · iexists a_pl; iframe Hshr_back Haddr
    · ipureintro; trivial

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
  intro instGS hcell_adt hm
  refine externFnBodySound_unary_plain (ef := cellNewExternOf τ name)
    (fLean := cellNewFnOf τ name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd x vs_in v_arg_llbc hvs_in hv_arg_llbc hhvs_eq hshr_nil
    hplain_in calleeEnv b_x localBlocks' retBlock hlen_lb henv
  let instBase' : LLBC.Iris.LLBCBaseGS hlc GF := inferInstance
  letI := instGS'
  letI := instBase'
  letI := instBase'.toPLGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : @HasCellMagicSpecs hlc GF instGS' (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS) _ MSpecs :=
    hasCellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
  subst hlb_nil
  have hx_env : calleeEnv "x" = some b_x := by
    simpa [PL.lookupVarBlock, cellNewExternOf, ExternFun.ofFnLean, cellNewPLDeclOf] using henv "x"
  have hret_env : calleeEnv "ret" = some retBlock := by
    simpa [PL.lookupVarBlock, cellNewExternOf, ExternFun.ofFnLean, cellNewPLDeclOf] using henv "ret"
  have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_arg_llbc (toDataVal (toSymbolicTy τ) x) := by
    have h := OwnPlainValTy.to_llbc.mp hplain_in
    rwa [toLLBCTy_toSymbolicTy] at h
  iintro #Hprog #Hall Hown_x Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl _
  iclear Hprog Hall
  have hconcr_len :
      LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
        ⌜vs_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in := by
    iintro H
    unfold LLBC.Iris.ownVal
    icases H with ⟨Hconcr, Hno⟩
    icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
    have hvsz : v_arg_llbc.sizeof = τ.sizeof := by
      have hlen_p := hplain_in.sizeof_eq
      rwa [toSymbolicTy_sizeof_eq] at hlen_p
    isplitl []
    · ipureintro; rw [hlen, hvsz]
    · iframe Hconcr Hno
  icases hconcr_len $$ Hown_x with ⟨%hlen_vs, Hown_x⟩
  irevert Hbx_sz; rw [hlen_vs]; iintro Hbx_sz
  iapply LLBC.Iris.fupd_lwp
  erw [show ∀ P : IProp GF,
      (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) =
      (letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF); iprop(|={E}=> P)) from fun _ => rfl]
  imod (LLBC.Iris.pcell_alloc (GF := GF) vs_in) with ⟨%pcid, Hauth, Hfrag, Hpark⟩
  let hv_x : DataVal := toDataVal (toSymbolicTy τ) x
  imod (cellModel_alloc hv_x) with ⟨%cid, Hmauth, Hmfrag⟩
  irevert Hwp
  erw [cast_eq]
  dsimp only [cellNewFnOf]
  have h_ret : Nat = EraseReturn (E := SpecE) (cellNewSigOf τ name).toSymbolicStub := by
    simp [EraseReturn, cellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      cellSpec, eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
  erw [wpWith_cast h_ret]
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
        (@LLBC.Iris.evalTySem hlc GF instBase' lp.adtEnv τ).own γt v_arg_llbc vs_in :=
    (LLBC.Iris.evalTySem_own_iff_ownVal hplain_llbc).mpr
  icases HI_x_w $$ Hown_x with HI_x
  irevert Hret_sz Hret_sl
  dsimp only [cellNewExternOf, ExternFun.ofFnLean, cellNewPLDeclOf]
  iintro Hret_sz Hret_sl
  ihave Hpl_res :
      (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS retBlock (.own 1) τ.sizeof ∗
       @PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨retBlock, 0⟩ (.own 1) (List.replicate τ.sizeof .bot) ∗
       @PL.Iris.ownBlocks hlc GF instGS'.toLLBCBaseGS.toPLGS [(b_x, vs_in)]) $$
      [Hret_sz Hret_sl Hbx_sz Hbx_sl]
  · unfold PL.Iris.ownBlocks
    rw [show instGS'.toLLBCBaseGS.toPLGS = instBase'.toPLGS from rfl, PL.Iris.ownBlocks_nil, hlen_vs]
    iframe Hret_sz Hret_sl Hbx_sz Hbx_sl
  icases Hpl_res with ⟨Hret_sz, Hret_sl, Hblocks⟩
  iapply LLBC.Iris.lwp_of_wp
  iapply (@wp_copy_slice_pl_body hlc st E GF instGS'.toLLBCBaseGS.toPLGS
    (calleeEnv := calleeEnv) (paramName := "x") (b_p := b_x) (retBlock := retBlock)
    (sz := τ.sizeof) (vs := vs_in) _ τ.sizeof_pos hlen_vs hx_env hret_env) $$ Hret_sz Hret_sl Hblocks
  iintro !>
  have hlen_sym : vs_in.length = (cellSpec τ).sizeof := by
    rw [cellSpec_sizeof]; exact hlen_vs
  have hplain_ret : OwnPlainValTy (.adt (cellSpec τ))
      (.adt (cellSpec τ) (.nat cid) (.nat pcid) vs_in) (.adt "Cell" (.nat cid)) :=
    .adt (by constructor) hlen_sym
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]
    simp [cellNewExternOf, ExternFun.ofFnLean, cellNewSigOf, LLBC.FunSig.toSymbolicStub,
      FunDecl.hasMutSignature, toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
      hasMutBorrows_eq_false_of_hasBorrows_false hnb]
  have hret_sz : i.fd.retTy.sizeof = (cellSpec τ).sizeof := by
    rw [hi_fd]; simp [cellNewExternOf, ExternFun.ofFnLean, cellNewSigOf,
      LLBC.FunSig.toSymbolicStub, toSymbolicTy, LLBCSharp.Ty.sizeof]
  have hlen_vs' : vs_in.length = i.fd.retTy.sizeof := by rw [hret_sz]; exact hlen_sym
  have hsz_sym : (LLBC.Val.adt (cellSpec τ) (.nat cid) (.nat pcid) vs_in).sizeof =
      i.fd.retTy.sizeof := by
    rw [hret_sz]; simp [LLBC.Val.sizeof, cellSpec_sizeof]
  have htm_ret : TyMatchesLLBC i.fd.retTy
      (.adt (cellSpec τ) (.nat cid) (.nat pcid) vs_in) (.adt "Cell" (.nat cid)) := by
    rw [hi_fd]; exact .plain rfl hplain_ret
  iapply (@extern_post_plain hlc GF instGS' SpecE { mspecs := MSpecs γt } γt E lp.toSymbolicProg i _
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
        exact @LLBC.Iris.evalTySem_send hlc GF instGS τ hsend
      iframe Hauth Hpark Hmauth
      iexists vs_in
      iframe Hfrag HI_x
  · erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.instIrisGS_PL hlc GF instBase'.toPLGS).invGS; iprop(|={E}=> P)) =
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
    imodintro
    have hwrap := wrapReturnData_eq_of_noRegions_gen
      { name := name, params := [("x", toSymbolicTy τ)], locals := [],
        retVar := "_extern_ret", retTy := LLBCSharp.Ty.adt (cellSpec τ),
        body := LLBCSharp.Stmt.panic } rfl h_ret cid
    have hdt_cell : toDataVal (LLBCSharp.Ty.adt (cellSpec τ)) cid = .adt "Cell" (.nat cid) := rfl
    rw [hdt_cell] at hwrap
    irevert HΨ
    erw [hwrap]
    iintro $
  · rw [hi_fd]
    dsimp only [cellNewExternOf, ExternFun.ofFnLean, cellNewSigOf,
      LLBC.FunSig.toSymbolicStub, FunDecl.regions, List.map, List.zip, List.zip_nil_left]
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
  intro instGS hcell_adt hm
  refine externFnBodySound_unary_plain (ef := cellIntoInnerExternOf τ name)
    (fLean := cellIntoInnerFnOf τ name) hfind_sem rfl rfl rfl rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd x vs_in v_arg_llbc hvs_in hv_arg_llbc hhvs_eq hshr_nil
    hplain_in calleeEnv b_c localBlocks' retBlock hlen_lb henv
  let instBase' : LLBC.Iris.LLBCBaseGS hlc GF := inferInstance
  letI := instGS'
  letI := instBase'
  letI := instBase'.toPLGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : @HasCellMagicSpecs hlc GF instGS' (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS) _ MSpecs :=
    hasCellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
  subst hlb_nil
  have hc_env : calleeEnv "c" = some b_c := by
    simpa [PL.lookupVarBlock, cellIntoInnerExternOf, ExternFun.ofFnLean, cellIntoInnerPLDeclOf] using henv "c"
  have hret_env : calleeEnv "ret" = some retBlock := by
    simpa [PL.lookupVarBlock, cellIntoInnerExternOf, ExternFun.ofFnLean, cellIntoInnerPLDeclOf] using henv "ret"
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
    irevert Hbc_sz; rw [hlen_vs]; iintro Hbc_sz
    iapply LLBC.Iris.fupd_lwp
    erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) =
        (letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF); iprop(|={E}=> P)) from fun _ => rfl]
    irevert Hwp
    erw [cast_eq]
    dsimp only [cellIntoInnerFnOf]
    have h_ret : eraseTy (toSymbolicTy τ) = EraseReturn (E := SpecE) (cellIntoInnerSigOf τ name).toSymbolicStub := by
      simp [EraseReturn, cellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_cast h_ret]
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
    irevert Hret_sz Hret_sl
    dsimp only [cellIntoInnerExternOf, ExternFun.ofFnLean, cellIntoInnerPLDeclOf]
    iintro Hret_sz Hret_sl
    ihave Hpl_res :
        (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS retBlock (.own 1) τ.sizeof ∗
         @PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨retBlock, 0⟩ (.own 1) (List.replicate τ.sizeof .bot) ∗
         @PL.Iris.ownBlocks hlc GF instGS'.toLLBCBaseGS.toPLGS [(b_c, vs_in)]) $$
        [Hret_sz Hret_sl Hbc_sz Hbc_sl]
    · unfold PL.Iris.ownBlocks
      rw [show instGS'.toLLBCBaseGS.toPLGS = instBase'.toPLGS from rfl, PL.Iris.ownBlocks_nil, hlen_vs]
      iframe Hret_sz Hret_sl Hbc_sz Hbc_sl
    icases Hpl_res with ⟨Hret_sz, Hret_sl, Hblocks⟩
    iapply LLBC.Iris.lwp_of_wp
    iapply (@wp_copy_slice_pl_body hlc st E GF instGS'.toLLBCBaseGS.toPLGS
      (calleeEnv := calleeEnv) (paramName := "c") (b_p := b_c) (retBlock := retBlock)
      (sz := τ.sizeof) (vs := vs_in) _ τ.sizeof_pos hlen_vs hc_env hret_env) $$ Hret_sz Hret_sl Hblocks
    iintro !>
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]
      simp [cellIntoInnerExternOf, ExternFun.ofFnLean, cellIntoInnerSigOf,
        LLBC.FunSig.toSymbolicStub, FunDecl.hasMutSignature, toSymbolicTy,
        LLBCSharp.Ty.hasMutBorrows, hasMutBorrows_eq_false_of_hasBorrows_false hnb]
    have hret_sz : i.fd.retTy.sizeof = τ.sizeof := by
      rw [hi_fd]; simp [cellIntoInnerExternOf, ExternFun.ofFnLean, cellIntoInnerSigOf,
        LLBC.FunSig.toSymbolicStub]
    have hlen_vs' : vs_in.length = i.fd.retTy.sizeof := by rw [hret_sz]; exact hlen_vs
    have hsz_sym : v_old.sizeof = i.fd.retTy.sizeof := by
      rw [hret_sz]; have h1 := hplain_sym.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at h1
    have htm_ret : TyMatchesLLBC i.fd.retTy v_old hv_old := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    have hshr_ret : llbcShrLeaves i.fd.retTy v_old hv_old = [] := by
      rw [hi_fd]
      dsimp only [cellIntoInnerExternOf, ExternFun.ofFnLean, cellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub]
      exact llbcShrLeaves_eq_nil_of_hasBorrows_false hnb v_old hv_old
    iapply (@extern_post_plain hlc GF instGS' SpecE { mspecs := MSpecs γt } γt E lp.toSymbolicProg i _
      v_old hv_old
      hno_mut hlen_vs' hplain_sym.to_ownPlainVal.isLLBC hplain_sym.to_ownPlainVal.hasOuterLoan_false
      hsz_sym htm_ret hshr_ret) $$ [Hown_out] [HΨ]
    · iexact Hown_out
    · erw [show ∀ P : IProp GF,
          (letI := (@PL.Iris.instIrisGS_PL hlc GF instBase'.toPLGS).invGS; iprop(|={E}=> P)) =
          (letI := (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
      imodintro
      have hwrap := wrapReturnData_eq_of_noRegions_gen
        (cellIntoInnerSigOf τ name).toSymbolicStub rfl h_ret (dataToEraseTy (toSymbolicTy τ) z_out)
      dsimp only [cellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, List.map, toSymbolicTy] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · rw [hi_fd]
      dsimp only [cellIntoInnerExternOf, ExternFun.ofFnLean, cellIntoInnerSigOf,
        LLBC.FunSig.toSymbolicStub, FunDecl.regions, List.map, List.zip, List.zip_nil_left]
      iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! #### 3. `cell_get` Soundness (`τ : Copy`) -/

theorem cellGet_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hcopy : τ.isCopy = Bool.true)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (cellGetExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (cellGetExternOf τ hnb name) := by
  intro instGS hcell_adt hm
  refine externFnBodySound_unary_shr (ef := cellGetExternOf τ hnb name)
    (fLean := cellGetFnOf τ hnb name) hfind_sem rfl rfl rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd x ℓ_pl F_in q v_in a hvs_in hv_in_llbc hhvs_eq hx_shr
    hshr_plain hv_sz calleeEnv b_c localBlocks' retBlock hlen_lb henv
  let instBase' := instBase
  letI := instGS'
  letI := instBase'
  letI := instBase'.toPLGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : @HasCellMagicSpecs hlc GF instGS' (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS) _ MSpecs :=
    hasCellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
  subst hlb_nil
  have hc_env : calleeEnv "c" = some b_c := by
    simpa [PL.lookupVarBlock, cellGetExternOf, ExternFun.ofFnLean, cellGetPLDeclOf] using henv "c"
  have hret_env : calleeEnv "ret" = some retBlock := by
    simpa [PL.lookupVarBlock, cellGetExternOf, ExternFun.ofFnLean, cellGetPLDeclOf] using henv "ret"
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
    have hna_eq : ∀ E' : CoPset,
        (@_root_.Iris.NonAtomicInvariant.own GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS.naCInvG.toNaInvG γt.naPool E') =
        (@_root_.Iris.NonAtomicInvariant.own GF instBase'.toLLBCBaseGpreS.naCInvG.toNaInvG γt.naPool E') :=
      fun _ => rfl
    irevert HnaPool; erw [hna_eq]; iintro HnaPool
    iapply _root_.Iris.fupd_wp
    erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) =
        (letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF); iprop(|={E}=> P)) from fun _ => rfl]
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
      iintro H
      unfold LLBC.Iris.ownVal
      icases H with ⟨Hconcr, Hno⟩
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
    have h_ret : eraseTy (toSymbolicTy τ) = EraseReturn (E := SpecE) (cellGetSigOf τ name).toSymbolicStub := by
      rw [EraseReturn, cellGetSig_noMut τ hnb name]
      simp [cellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_cast h_ret]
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
    irevert Hret_sz Hret_sl
    dsimp only [cellGetExternOf, ExternFun.ofFnLean, cellGetPLDeclOf]
    iintro Hret_sz Hret_sl
    ihave Hpl_res :
        (@PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS a (.own 1) vs_old ∗
         @PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS retBlock (.own 1) τ.sizeof ∗
         @PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨retBlock, 0⟩ (.own 1) (List.replicate τ.sizeof .bot) ∗
         @PL.Iris.ownBlocks hlc GF instGS'.toLLBCBaseGS.toPLGS [(b_c, [PL.Cell.ptr a])]) $$
        [Hsl_a Hret_sz Hret_sl Hbc_sz Hbc_sl]
    · unfold PL.Iris.ownBlocks
      rw [show instGS'.toLLBCBaseGS.toPLGS = instBase'.toPLGS from rfl, PL.Iris.ownBlocks_nil]
      iframe Hsl_a Hret_sz Hret_sl Hbc_sz Hbc_sl
    icases Hpl_res with ⟨Hsl_a, Hret_sz, Hret_sl, Hblocks⟩
    letI := instGS'.toLLBCBaseGS.toPLGS
    iapply _root_.Iris.wp_fupd
    iapply (_root_.Iris.wp_wand (Φ := fun w => iprop(⌜w = .val vs_old⌝ ∗ (a ↦slice vs_old)))) $$
      [Hsl_a Hret_sz Hret_sl Hblocks]
    · iapply (@wp_deref_copy_slice_pl_body hlc st E GF instGS'.toLLBCBaseGS.toPLGS
        (calleeEnv := calleeEnv) (b_c := b_c) (retBlock := retBlock) (a := a)
        (sz := τ.sizeof) (vs_cell := vs_old) τ.sizeof_pos hlen_old hc_env hret_env) $$
        Hsl_a Hret_sz Hret_sl Hblocks
    iintro %w ⟨%hw_eq, Hsl_a'⟩
    subst hw_eq
    letI := instBase'
    letI := instBase'.toPLGS
    have hinv_swap : ∀ P : IProp GF,
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS); iprop(|={E}=> P)) =
        iprop(|={E}=> P) := fun _ => rfl
    erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instGS'.toLLBCBaseGS.toPLGS).invGS) =
      (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instBase'.toPLGS).invGS) from rfl]
    irevert Hsl_a'
    rw [show (@PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS a (.own 1) vs_old) =
      (@PL.Iris.pointsToSlice hlc GF instBase'.toPLGS a (.own 1) vs_old) from rfl]
    iintro Hsl_a'
    have Hchk := LLBC.Iris.pcell_checkin (GF := GF) (a := a) (τ := τ) (cid := pcid) (γ_sh := γ_sh) (q := q)
      (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN pcid) hsub) (vs' := vs_old)
    erw [hinv_swap] at Hchk
    imod Hchk $$ Hcinv [//] Hsl_a' Hfrag_none Hpark_half Hown_half with
      ⟨Hfrag', Hown_sh'⟩
    irevert Hclose_na; erw [hinv_swap]; iintro Hclose_na
    imod Hclose_na $$ [HI_keep Hfrag' Hmauth HnaPool'] with ⟨Hown_na', HnaPool''⟩
    · iframe HnaPool'
      inext
      iexists v_old, hv_old
      isplitl []; · ipureintro; exact hplain_old
      isplitl [Hfrag' HI_keep]
      · iexists vs_old; iframe Hfrag' HI_keep
      · iexact Hmauth
    imodintro
    irevert HnaPool''; erw [← hna_eq]; iintro HnaPool''
    isplitl [Hloc Hcells HnaPool'']
    · iexists Ω
      isplitl []; · ipureintro; exact hΩ_llbc
      iframe Hloc Hcells HnaPool''
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]; exact cellGetSig_noMut τ hnb name
    have hret_sz : i.fd.retTy.sizeof = τ.sizeof := by
      rw [hi_fd]; simp [cellGetExternOf, ExternFun.ofFnLean, cellGetSigOf,
        LLBC.FunSig.toSymbolicStub]
    have hlen_vs' : vs_old.length = i.fd.retTy.sizeof := by rw [hret_sz]; exact hlen_old
    have hsz_sym : v_old.sizeof = i.fd.retTy.sizeof := by
      rw [hret_sz]; have h1 := hplain_sym.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at h1
    have htm_ret : TyMatchesLLBC i.fd.retTy v_old hv_old := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    iapply (@extern_post_plain hlc GF instGS' SpecE { mspecs := MSpecs γt } γt E lp.toSymbolicProg i _
      v_old hv_old
      hno_mut hlen_vs' hplain_sym.to_ownPlainVal.isLLBC hplain_sym.to_ownPlainVal.hasOuterLoan_false
      hsz_sym htm_ret (by rw [hi_fd]; dsimp only [cellGetExternOf, ExternFun.ofFnLean, cellGetSigOf, LLBC.FunSig.toSymbolicStub]; exact llbcShrLeaves_eq_nil_of_hasBorrows_false hnb v_old hv_old)) $$
      [Hown_ret] [HΨ]
    · iexact Hown_ret
    · erw [show ∀ P : IProp GF,
          (letI := (@PL.Iris.instIrisGS_PL hlc GF instBase'.toPLGS).invGS; iprop(|={E}=> P)) =
          (letI := (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
      imodintro
      have hwrap := wrapReturnData_eq_of_noMut_gen
        (cellGetSigOf τ name).toSymbolicStub (cellGetSig_noMut τ hnb name)
        h_ret (dataToEraseTy (toSymbolicTy τ) z_out)
      rw [show toDataVal (cellGetSigOf τ name).toSymbolicStub.retTy
          (dataToEraseTy (toSymbolicTy τ) z_out) = hv_old by
        simp only [cellGetSigOf, LLBC.FunSig.toSymbolicStub,
          toDataVal_dataToEraseTy, hz_out]] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · ihave #Haddr_gs : (@LLBC.Iris.loanAddrTok hlc GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
      · erw [show (@LLBC.Iris.loanAddrTok hlc GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) =
          (@LLBC.Iris.loanAddrTok hlc GF instBase.toLLBCBaseGpreS ℓ_pl a) from rfl]
        iexact Haddr
      ihave Hshr_back :
          @shrLoanTokFrac hlc GF instGS' γt ℓ_pl F_in.toShrFrac
            (.adtShr (cellSpec τ) (.nat cid) aux_c) $$ [Hown_sh' Hown_na' Hrem]
      · iapply Hrem
        unfold LLBC.Iris.shrLoanTok
        iexists a
        isplitl []; · iexact Haddr_gs
        unfold LLBC.Iris.shrValCells
        erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hcell_adt τ]
        dsimp only [cellSemAdtEntry]
        unfold cellAdtShr cellInnerPerm
        iexists cid, pcid, γ_sh, γ_na
        isplitl []
        · ipureintro
          refine ⟨rfl, hshr_eq, fun hsend => ?_⟩
          exact @LLBC.Iris.evalTySem_send hlc GF instGS τ hsend
        iframe Hcinv Hown_sh' Hna_cinv Hown_na'
      rw [hi_fd, hv_in_llbc, hx_shr]
      dsimp only [cellGetExternOf, ExternFun.ofFnLean, cellGetSigOf, LLBC.FunSig.toSymbolicStub,
        FunDecl.regions, FunDecl.params, List.map, List.zip, List.zipWith]
      iapply BigSepL.bigSepL_singleton.mpr
      dsimp only [Prod.fst, Prod.snd]
      simp only [toSymbolicTy, llbcLoansAt, llbcLoansAt_eq_nil_of_hasBorrows_false hnb,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, shrTokAt, List.filter,
        beq_self_eq_true, List.map, Bool.not_false]
      rw [show LLBC.toModelVal (cellSpec τ).model x = .nat cid from hm_eq]
      iapply (@cell_unitBack_absInterp hlc GF instGS' { mspecs := MSpecs γt }
        γt E ℓ_pl a F_in (.adtShr (cellSpec τ) (.nat cid) aux_c)) $$ Haddr_gs Hshr_back

/-! #### 4. `cell_set` Soundness -/

theorem cellSet_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (cellSetExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (cellSetExternOf τ hnb name) := by
  intro instGS hcell_adt hm
  refine externFnBodySound_binary_shr_plain (ef := cellSetExternOf τ hnb name)
    (fLean := cellSetFnOf τ hnb name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd x₀ x₁ ℓ_pl F_in q v₀_in a vs_x_in vx_arg hvs_in hv_arg_llbc
    hhvs_eq hx_shr hshr_plain hv₀_sz hplain_x calleeEnv b_c b_x localBlocks' retBlock
    hlen_lb henv
  let instBase' := instBase
  letI := instGS'
  letI := instBase'
  letI := instBase'.toPLGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : @HasCellMagicSpecs hlc GF instGS' (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS) _ MSpecs :=
    hasCellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
  subst hlb_nil
  have hc_env : calleeEnv "c" = some b_c := by
    simpa [PL.lookupVarBlock, cellSetExternOf, ExternFun.ofFnLean, cellSetPLDeclOf] using henv "c"
  have hx_env : calleeEnv "x" = some b_x := by
    simpa [PL.lookupVarBlock, cellSetExternOf, ExternFun.ofFnLean, cellSetPLDeclOf] using henv "x"
  have hret_env : calleeEnv "ret" = some retBlock := by
    simpa [PL.lookupVarBlock, cellSetExternOf, ExternFun.ofFnLean, cellSetPLDeclOf] using henv "ret"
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
      iintro H
      unfold LLBC.Iris.ownVal
      icases H with ⟨Hconcr, Hno⟩
      icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen_x_concr
      have hvsz : vx_arg.sizeof = τ.sizeof := by
        have hlen_p := hplain_x.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at hlen_p
      isplitl []; · ipureintro; exact hlen_x_concr.trans hvsz
      · iframe Hconcr Hno
    icases hc_len_x $$ Hown_x with ⟨%hlen_x, Hown_x⟩
    irevert Hbx_sz; rw [hlen_x]; iintro Hbx_sz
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
    have hna_eq : ∀ E' : CoPset,
        (@_root_.Iris.NonAtomicInvariant.own GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS.naCInvG.toNaInvG γt.naPool E') =
        (@_root_.Iris.NonAtomicInvariant.own GF instBase'.toLLBCBaseGpreS.naCInvG.toNaInvG γt.naPool E') :=
      fun _ => rfl
    irevert HnaPool; erw [hna_eq]; iintro HnaPool
    iapply _root_.Iris.fupd_wp
    erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) =
        (letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF); iprop(|={E}=> P)) from fun _ => rfl]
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
    have h_ret : Unit = EraseReturn (E := SpecE) (cellSetSigOf τ name).toSymbolicStub := by
      rw [EraseReturn, cellSetSig_noMut τ hnb name]
      simp [cellSetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_cast h_ret]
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
          (@LLBC.Iris.evalTySem hlc GF instBase' lp.adtEnv τ).own γt vx_arg vs_x_in :=
      (LLBC.Iris.evalTySem_own_iff_ownVal hplain_x_llbc).mpr
    icases HI_new_w $$ Hown_x with HI_new
    imodintro
    irevert Hret_sz Hret_sl
    dsimp only [cellSetExternOf, ExternFun.ofFnLean, cellSetPLDeclOf]
    rw [show List.replicate 1 PL.Cell.bot = [PL.Cell.bot] from rfl]
    iintro Hret_sz Hret_sl
    ihave Hpl_res :
        (@PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS a (.own 1) vs_old ∗
         @PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS retBlock (.own 1) 1 ∗
         @PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨retBlock, 0⟩ (.own 1) [PL.Cell.bot] ∗
         @PL.Iris.ownBlocks hlc GF instGS'.toLLBCBaseGS.toPLGS [(b_c, [PL.Cell.ptr a]), (b_x, vs_x_in)]) $$
        [Hsl_a Hret_sz Hret_sl Hbc_sz Hbc_sl Hbx_sz Hbx_sl]
    · dsimp only [PL.Iris.ownBlocks]
      rw [show instGS'.toLLBCBaseGS.toPLGS = instBase'.toPLGS from rfl, hlen_x]
      iframe Hsl_a Hret_sz Hret_sl Hbc_sz Hbc_sl Hbx_sz Hbx_sl
    icases Hpl_res with ⟨Hsl_a, Hret_sz, Hret_sl, Hblocks⟩
    letI := instGS'.toLLBCBaseGS.toPLGS
    iapply _root_.Iris.wp_fupd
    iapply (_root_.Iris.wp_wand (Φ := fun w => iprop(⌜w = .val [.lit .unit]⌝ ∗ (a ↦slice vs_x_in)))) $$
      [Hsl_a Hret_sz Hret_sl Hblocks]
    · iapply (@wp_deref_write_slice_pl_body hlc st E GF instGS'.toLLBCBaseGS.toPLGS
        (calleeEnv := calleeEnv) (b_c := b_c) (b_x := b_x) (retBlock := retBlock) (a := a)
        (sz := τ.sizeof) (vs_old := vs_old) (vs_new := vs_x_in) τ.sizeof_pos hlen_old hlen_x
        hc_env hx_env hret_env) $$ Hsl_a Hret_sz Hret_sl Hblocks
    iintro %w ⟨%hw_eq, Hsl_a'⟩
    subst hw_eq
    letI := instBase'
    letI := instBase'.toPLGS
    have hinv_swap : ∀ P : IProp GF,
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS); iprop(|={E}=> P)) =
        iprop(|={E}=> P) := fun _ => rfl
    erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instGS'.toLLBCBaseGS.toPLGS).invGS) =
      (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instBase'.toPLGS).invGS) from rfl]
    irevert Hsl_a'
    rw [show (@PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS a (.own 1) vs_x_in) =
      (@PL.Iris.pointsToSlice hlc GF instBase'.toPLGS a (.own 1) vs_x_in) from rfl]
    iintro Hsl_a'
    have Hchk := LLBC.Iris.pcell_checkin (GF := GF) (a := a) (τ := τ) (cid := pcid) (γ_sh := γ_sh) (q := q)
      (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN pcid) hsub) (vs' := vs_x_in)
    erw [hinv_swap] at Hchk
    imod Hchk $$ Hcinv [//] Hsl_a' Hfrag_none Hpark_half Hown_half with
      ⟨Hfrag', Hown_sh'⟩
    irevert Hclose_na; erw [hinv_swap]; iintro Hclose_na
    imod Hclose_na $$ [HI_new Hfrag' Hmauth' HnaPool'] with ⟨Hown_na', HnaPool''⟩
    · iframe HnaPool'
      inext
      iexists vx_arg, hv_new
      isplitl []; · ipureintro; exact hplain_x_llbc
      isplitl [Hfrag' HI_new]
      · iexists vs_x_in; iframe Hfrag' HI_new
      · iexact Hmauth'
    imodintro
    irevert HnaPool''; erw [← hna_eq]; iintro HnaPool''
    isplitl [Hloc Hcells HnaPool'']
    · iexists Ω
      isplitl []; · ipureintro; exact hΩ_llbc
      iframe Hloc Hcells HnaPool''
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]; exact cellSetSig_noMut τ hnb name
    have hret_sz : i.fd.retTy.sizeof = 1 := by
      rw [hi_fd]; rfl
    have hret_len : ([PL.Cell.lit .unit] : PL.PLVal).length = i.fd.retTy.sizeof := by
      rw [hret_sz]; rfl
    iapply (@extern_post_plain hlc GF instGS' SpecE { mspecs := MSpecs γt } γt E lp.toSymbolicProg i _
      (.lit .unit) (.lit .unit)
      hno_mut hret_len rfl rfl (by rw [hret_sz]; rfl) (by rw [hi_fd]; exact .plain rfl .unit)
      (by rw [hi_fd]; rfl)) $$ [] [HΨ]
    · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      isplitl []; · ipureintro; rfl
      · ipureintro; trivial
    · erw [show ∀ P : IProp GF,
          (letI := (@PL.Iris.instIrisGS_PL hlc GF instBase'.toPLGS).invGS; iprop(|={E}=> P)) =
          (letI := (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
      imodintro
      have hwrap := wrapReturnData_eq_of_noMut_gen
        (cellSetSigOf τ name).toSymbolicStub (cellSetSig_noMut τ hnb name) h_ret ()
      rw [show toDataVal (cellSetSigOf τ name).toSymbolicStub.retTy () = .lit .unit by rfl] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · ihave #Haddr_gs : (@LLBC.Iris.loanAddrTok hlc GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
      · erw [show (@LLBC.Iris.loanAddrTok hlc GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) =
          (@LLBC.Iris.loanAddrTok hlc GF instBase.toLLBCBaseGpreS ℓ_pl a) from rfl]
        iexact Haddr
      ihave Hshr_back :
          @shrLoanTokFrac hlc GF instGS' γt ℓ_pl F_in.toShrFrac
            (.adtShr (cellSpec τ) (.nat cid) aux_c) $$ [Hown_sh' Hown_na' Hrem]
      · iapply Hrem
        unfold LLBC.Iris.shrLoanTok
        iexists a
        isplitl []; · iexact Haddr_gs
        unfold LLBC.Iris.shrValCells
        erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hcell_adt τ]
        dsimp only [cellSemAdtEntry]
        unfold cellAdtShr cellInnerPerm
        iexists cid, pcid, γ_sh, γ_na
        isplitl []
        · ipureintro
          refine ⟨rfl, hshr_eq, fun hsend => ?_⟩
          exact @LLBC.Iris.evalTySem_send hlc GF instGS τ hsend
        iframe Hcinv Hown_sh' Hna_cinv Hown_na'
      rw [hi_fd, hv_arg_llbc, hx_shr]
      dsimp only [cellSetExternOf, ExternFun.ofFnLean, cellSetSigOf, LLBC.FunSig.toSymbolicStub,
        FunDecl.regions, FunDecl.params, List.map, List.zip, List.zipWith]
      iapply BigSepL.bigSepL_singleton.mpr
      dsimp only [Prod.fst, Prod.snd]
      simp only [toSymbolicTy, llbcLoansAt, llbcLoansAt_eq_nil_of_hasBorrows_false hnb,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, shrTokAt, List.filter,
        beq_self_eq_true, List.map, Bool.not_false]
      rw [show LLBC.toModelVal (cellSpec τ).model x₀ = .nat cid from hm_eq]
      iapply (@cell_unitBack_absInterp hlc GF instGS' { mspecs := MSpecs γt }
        γt E ℓ_pl a F_in (.adtShr (cellSpec τ) (.nat cid) aux_c)) $$ Haddr_gs Hshr_back

/-! #### 5. `cell_replace` Soundness (Arbitrary `!Copy` `T` Supported!) -/

theorem cellReplace_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (cellReplaceExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (cellReplaceExternOf τ hnb name) := by
  intro instGS hcell_adt hm
  refine externFnBodySound_binary_shr_plain (ef := cellReplaceExternOf τ hnb name)
    (fLean := cellReplaceFnOf τ hnb name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd x₀ x₁ ℓ_pl F_in q v₀_in a vs_x_in vx_arg hvs_in hv_arg_llbc
    hhvs_eq hx_shr hshr_plain hv₀_sz hplain_x calleeEnv b_c b_x localBlocks' retBlock
    hlen_lb henv
  let instBase' := instBase
  letI := instGS'
  letI := instBase'
  letI := instBase'.toPLGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : @HasCellMagicSpecs hlc GF instGS' (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS) _ MSpecs :=
    hasCellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
  subst hlb_nil
  have hc_env : calleeEnv "c" = some b_c := by
    simpa [PL.lookupVarBlock, cellReplaceExternOf, ExternFun.ofFnLean, cellReplacePLDeclOf] using henv "c"
  have hx_env : calleeEnv "x" = some b_x := by
    simpa [PL.lookupVarBlock, cellReplaceExternOf, ExternFun.ofFnLean, cellReplacePLDeclOf] using henv "x"
  have hret_env : calleeEnv "ret" = some retBlock := by
    simpa [PL.lookupVarBlock, cellReplaceExternOf, ExternFun.ofFnLean, cellReplacePLDeclOf] using henv "ret"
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
      iintro H
      unfold LLBC.Iris.ownVal
      icases H with ⟨Hconcr, Hno⟩
      icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen_x_concr
      have hvsz : vx_arg.sizeof = τ.sizeof := by
        have hlen_p := hplain_x.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at hlen_p
      isplitl []; · ipureintro; exact hlen_x_concr.trans hvsz
      · iframe Hconcr Hno
    icases hc_len_x $$ Hown_x with ⟨%hlen_x, Hown_x⟩
    irevert Hbx_sz; rw [hlen_x]; iintro Hbx_sz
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
    have hna_eq : ∀ E' : CoPset,
        (@_root_.Iris.NonAtomicInvariant.own GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS.naCInvG.toNaInvG γt.naPool E') =
        (@_root_.Iris.NonAtomicInvariant.own GF instBase'.toLLBCBaseGpreS.naCInvG.toNaInvG γt.naPool E') :=
      fun _ => rfl
    irevert HnaPool; erw [hna_eq]; iintro HnaPool
    iapply _root_.Iris.fupd_wp
    erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) =
        (letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF); iprop(|={E}=> P)) from fun _ => rfl]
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
      iintro H
      unfold LLBC.Iris.ownVal
      icases H with ⟨Hconcr, Hno⟩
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
    have h_ret : eraseTy (toSymbolicTy τ) = EraseReturn (E := SpecE) (cellReplaceSigOf τ name).toSymbolicStub := by
      rw [EraseReturn, cellReplaceSig_noMut τ hnb name]
      simp [cellReplaceSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_cast h_ret]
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
          (@LLBC.Iris.evalTySem hlc GF instBase' lp.adtEnv τ).own γt vx_arg vs_x_in :=
      (LLBC.Iris.evalTySem_own_iff_ownVal hplain_x_llbc).mpr
    icases HI_new_w $$ Hown_x with HI_new
    imodintro
    irevert Hret_sz Hret_sl
    dsimp only [cellReplaceExternOf, ExternFun.ofFnLean, cellReplacePLDeclOf]
    iintro Hret_sz Hret_sl
    ihave Hpl_res :
        (@PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS a (.own 1) vs_old ∗
         @PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS retBlock (.own 1) τ.sizeof ∗
         @PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨retBlock, 0⟩ (.own 1) (List.replicate τ.sizeof .bot) ∗
         @PL.Iris.ownBlocks hlc GF instGS'.toLLBCBaseGS.toPLGS [(b_c, [PL.Cell.ptr a]), (b_x, vs_x_in)]) $$
        [Hsl_a Hret_sz Hret_sl Hbc_sz Hbc_sl Hbx_sz Hbx_sl]
    · dsimp only [PL.Iris.ownBlocks]
      rw [show instGS'.toLLBCBaseGS.toPLGS = instBase'.toPLGS from rfl, hlen_x]
      iframe Hsl_a Hret_sz Hret_sl Hbc_sz Hbc_sl Hbx_sz Hbx_sl
    icases Hpl_res with ⟨Hsl_a, Hret_sz, Hret_sl, Hblocks⟩
    letI := instGS'.toLLBCBaseGS.toPLGS
    iapply _root_.Iris.wp_fupd
    iapply (_root_.Iris.wp_wand (Φ := fun w => iprop(⌜w = .val vs_old⌝ ∗ (a ↦slice vs_x_in)))) $$
      [Hsl_a Hret_sz Hret_sl Hblocks]
    · iapply (@wp_deref_replace_slice_pl_body hlc st E GF instGS'.toLLBCBaseGS.toPLGS
        (calleeEnv := calleeEnv) (b_c := b_c) (b_x := b_x) (retBlock := retBlock) (a := a)
        (sz := τ.sizeof) (vs_old := vs_old) (vs_new := vs_x_in) τ.sizeof_pos hlen_old hlen_x
        hc_env hx_env hret_env) $$ Hsl_a Hret_sz Hret_sl Hblocks
    iintro %w ⟨%hw_eq, Hsl_a'⟩
    subst hw_eq
    letI := instBase'
    letI := instBase'.toPLGS
    have hinv_swap : ∀ P : IProp GF,
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS); iprop(|={E}=> P)) =
        iprop(|={E}=> P) := fun _ => rfl
    erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instGS'.toLLBCBaseGS.toPLGS).invGS) =
      (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instBase'.toPLGS).invGS) from rfl]
    irevert Hsl_a'
    rw [show (@PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS a (.own 1) vs_x_in) =
      (@PL.Iris.pointsToSlice hlc GF instBase'.toPLGS a (.own 1) vs_x_in) from rfl]
    iintro Hsl_a'
    have Hchk := LLBC.Iris.pcell_checkin (GF := GF) (a := a) (τ := τ) (cid := pcid) (γ_sh := γ_sh) (q := q)
      (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN pcid) hsub) (vs' := vs_x_in)
    erw [hinv_swap] at Hchk
    imod Hchk $$ Hcinv [//] Hsl_a' Hfrag_none Hpark_half Hown_half with
      ⟨Hfrag', Hown_sh'⟩
    irevert Hclose_na; erw [hinv_swap]; iintro Hclose_na
    imod Hclose_na $$ [HI_new Hfrag' Hmauth' HnaPool'] with ⟨Hown_na', HnaPool''⟩
    · iframe HnaPool'
      inext
      iexists vx_arg, hv_new
      isplitl []; · ipureintro; exact hplain_x_llbc
      isplitl [Hfrag' HI_new]
      · iexists vs_x_in; iframe Hfrag' HI_new
      · iexact Hmauth'
    imodintro
    irevert HnaPool''; erw [← hna_eq]; iintro HnaPool''
    isplitl [Hloc Hcells HnaPool'']
    · iexists Ω
      isplitl []; · ipureintro; exact hΩ_llbc
      iframe Hloc Hcells HnaPool''
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]; exact cellReplaceSig_noMut τ hnb name
    have hret_sz : i.fd.retTy.sizeof = τ.sizeof := by
      rw [hi_fd]; simp [cellReplaceExternOf, ExternFun.ofFnLean, cellReplaceSigOf,
        LLBC.FunSig.toSymbolicStub]
    have hlen_vs' : vs_old.length = i.fd.retTy.sizeof := by rw [hret_sz]; exact hlen_old
    have hsz_sym : v_old.sizeof = i.fd.retTy.sizeof := by
      rw [hret_sz]; have h1 := hplain_sym.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at h1
    have htm_ret : TyMatchesLLBC i.fd.retTy v_old hv_old := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    iapply (@extern_post_plain hlc GF instGS' SpecE { mspecs := MSpecs γt } γt E lp.toSymbolicProg i _
      v_old hv_old
      hno_mut hlen_vs' hplain_sym.to_ownPlainVal.isLLBC hplain_sym.to_ownPlainVal.hasOuterLoan_false
      hsz_sym htm_ret (by rw [hi_fd]; dsimp only [cellReplaceExternOf, ExternFun.ofFnLean, cellReplaceSigOf, LLBC.FunSig.toSymbolicStub]; exact llbcShrLeaves_eq_nil_of_hasBorrows_false hnb v_old hv_old)) $$
      [Hown_old] [HΨ]
    · iexact Hown_old
    · erw [show ∀ P : IProp GF,
          (letI := (@PL.Iris.instIrisGS_PL hlc GF instBase'.toPLGS).invGS; iprop(|={E}=> P)) =
          (letI := (@PL.Iris.PLGS.invGS hlc GF instBase'.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
      imodintro
      have hwrap := wrapReturnData_eq_of_noMut_gen
        (cellReplaceSigOf τ name).toSymbolicStub (cellReplaceSig_noMut τ hnb name)
        h_ret (dataToEraseTy (toSymbolicTy τ) z_out)
      rw [show toDataVal (cellReplaceSigOf τ name).toSymbolicStub.retTy
          (dataToEraseTy (toSymbolicTy τ) z_out) = hv_old by
        simp only [cellReplaceSigOf, LLBC.FunSig.toSymbolicStub,
          toDataVal_dataToEraseTy, hz_out]] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · ihave #Haddr_gs : (@LLBC.Iris.loanAddrTok hlc GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
      · erw [show (@LLBC.Iris.loanAddrTok hlc GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) =
          (@LLBC.Iris.loanAddrTok hlc GF instBase.toLLBCBaseGpreS ℓ_pl a) from rfl]
        iexact Haddr
      ihave Hshr_back :
          @shrLoanTokFrac hlc GF instGS' γt ℓ_pl F_in.toShrFrac
            (.adtShr (cellSpec τ) (.nat cid) aux_c) $$ [Hown_sh' Hown_na' Hrem]
      · iapply Hrem
        unfold LLBC.Iris.shrLoanTok
        iexists a
        isplitl []; · iexact Haddr_gs
        unfold LLBC.Iris.shrValCells
        erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hcell_adt τ]
        dsimp only [cellSemAdtEntry]
        unfold cellAdtShr cellInnerPerm
        iexists cid, pcid, γ_sh, γ_na
        isplitl []
        · ipureintro
          refine ⟨rfl, hshr_eq, fun hsend => ?_⟩
          exact @LLBC.Iris.evalTySem_send hlc GF instGS τ hsend
        iframe Hcinv Hown_sh' Hna_cinv Hown_na'
      rw [hi_fd, hv_arg_llbc, hx_shr]
      dsimp only [cellReplaceExternOf, ExternFun.ofFnLean, cellReplaceSigOf, LLBC.FunSig.toSymbolicStub,
        FunDecl.regions, FunDecl.params, List.map, List.zip, List.zipWith]
      iapply BigSepL.bigSepL_singleton.mpr
      dsimp only [Prod.fst, Prod.snd]
      simp only [toSymbolicTy, llbcLoansAt, llbcLoansAt_eq_nil_of_hasBorrows_false hnb,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, shrTokAt, List.filter,
        beq_self_eq_true, List.map, Bool.not_false]
      rw [show LLBC.toModelVal (cellSpec τ).model x₀ = .nat cid from hm_eq]
      iapply (@cell_unitBack_absInterp hlc GF instGS' { mspecs := MSpecs γt }
        γt E ℓ_pl a F_in (.adtShr (cellSpec τ) (.nat cid) aux_c)) $$ Haddr_gs Hshr_back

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
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_) alias_test_borrow_checks
  have hmem' : fn ∈ (LLBCSharp.toSymbolicFunDecl aliasTestDecl).body.calledFuns := hmem
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl aliasTestDecl).body.calledFuns,
      x = "cell_set" ∨ x = "cell_get" := by decide
  rcases hall fn hmem' with rfl | rfl <;> rfl

theorem mainAliasSame_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl) main_alias_same) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_) main_alias_same_borrow_checks
  have hmem' : fn ∈ (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl).body.calledFuns := hmem
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl).body.calledFuns,
      x = "cell_new" ∨ x = "alias_test" := by decide
  rcases hall fn hmem' with rfl | rfl <;> rfl

theorem mainAliasDiff_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl) main_alias_diff) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_) main_alias_diff_borrow_checks
  have hmem' : fn ∈ (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl).body.calledFuns := hmem
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl).body.calledFuns,
      x = "cell_new" ∨ x = "alias_test" := by decide
  rcases hall fn hmem' with rfl | rfl <;> rfl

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
  itree_steps
  wp_bind
  have h1 := wpWith_cell_set (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid hv0 (10 : Int) (DataValHasTy.litInt 10)
  dsimp only [cellSetCore, SpecE.call, toSymbolicTy, toDataVal] at h1
  iapply h1 $$ Hmod
  iintro Hmod1
  imodintro
  itree_steps
  wp_bind
  have h2 := wpWith_cell_set (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid (.lit (.int 10)) (20 : Int) (DataValHasTy.litInt 20)
  dsimp only [cellSetCore, SpecE.call, toSymbolicTy, toDataVal] at h2
  iapply h2 $$ Hmod1
  iintro Hmod2
  imodintro
  itree_steps
  wp_bind
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "cell", op := "get", args := [.adt "Cell" (.nat cid)],
      extra := some (1, .bot .int), ret := .data .int })]
  have h3 := wpWith_cell_get (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid (.lit (.int 20)) (DataValHasTy.litInt 20)
  dsimp only [cellGetCore, SpecE.call, toSymbolicTy, dataToEraseTy, eraseDataTy, eraseTyData] at h3
  rw [show (fun z : Int => (ITree.ret z : ITree (BaseE ⊕ₑ SpecE) Int)) = ITree.ret from rfl] at h3
  iapply h3 $$ Hmod2
  iintro %x_ret %hx_eq Hmod2'
  imodintro
  have hx : x_ret = 20 := by
    dsimp only [toDataValD, eraseTyData, eraseTyToData] at hx_eq
    cases hx_eq; rfl
  subst hx
  itree_steps
  isplitl []; · ipureintro; rfl
  · iexact Hmod2'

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
  itree_steps
  wp_bind
  have h1 := wpWith_cell_set (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid_a hva (10 : Int) (DataValHasTy.litInt 10)
  dsimp only [cellSetCore, SpecE.call, toSymbolicTy, toDataVal] at h1
  iapply h1 $$ Hmoda
  iintro Hmoda1
  imodintro
  itree_steps
  wp_bind
  have h2 := wpWith_cell_set (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid_b hvb (20 : Int) (DataValHasTy.litInt 20)
  dsimp only [cellSetCore, SpecE.call, toSymbolicTy, toDataVal] at h2
  iapply h2 $$ Hmodb
  iintro Hmodb1
  imodintro
  itree_steps
  wp_bind
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "cell", op := "get", args := [.adt "Cell" (.nat cid_a)],
      extra := some (1, .bot .int), ret := .data .int })]
  have h3 := wpWith_cell_get (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid_a (.lit (.int 10)) (DataValHasTy.litInt 10)
  dsimp only [cellGetCore, SpecE.call, toSymbolicTy, dataToEraseTy, eraseDataTy, eraseTyData] at h3
  rw [show (fun z : Int => (ITree.ret z : ITree (BaseE ⊕ₑ SpecE) Int)) = ITree.ret from rfl] at h3
  iapply h3 $$ Hmoda1
  iintro %x_ret %hx_eq Hmoda1'
  imodintro
  have hx : x_ret = 10 := by
    dsimp only [toDataValD, eraseTyData, eraseTyToData] at hx_eq
    cases hx_eq; rfl
  subst hx
  itree_steps
  isplitl []; · ipureintro; rfl
  iframe Hmoda1' Hmodb1

theorem wp_main_alias_same {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (cellMagicSpecs γt) ⊤ (main_alias_same ()) (fun r => iprop(⌜r = 20⌝)) := by
  dsimp only [main_alias_same, toSymbolicTy, toDataVal, eraseTyData, eraseDataTy, dataToEraseTy]
  itree_steps
  wp_bind
  have h1 := fun Φ => wpWith_cell_new (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int (0 : Int) Φ (DataValHasTy.litInt 0)
  dsimp only [cellNewCore, SpecE.call, toSymbolicTy, toDataVal] at h1
  iapply (h1 _)
  iintro %cid Hmod
  imodintro
  itree_steps
  wp_bind
  have h_s1 := wpWith_cell_set (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid (.lit (.int 0)) (10 : Int) (DataValHasTy.litInt 10)
  dsimp only [cellSetCore, SpecE.call, toSymbolicTy, toDataVal] at h_s1
  iapply h_s1 $$ Hmod
  iintro Hmod1
  imodintro
  itree_steps
  wp_bind
  have h_s2 := wpWith_cell_set (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid (.lit (.int 10)) (20 : Int) (DataValHasTy.litInt 20)
  dsimp only [cellSetCore, SpecE.call, toSymbolicTy, toDataVal] at h_s2
  iapply h_s2 $$ Hmod1
  iintro Hmod2
  imodintro
  itree_steps
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "cell", op := "get", args := [.adt "Cell" (.nat cid)],
      extra := some (1, .bot .int), ret := .data .int })]
  have h_g := wpWith_cell_get (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid (.lit (.int 20)) (DataValHasTy.litInt 20)
  dsimp only [cellGetCore, SpecE.call, toSymbolicTy, dataToEraseTy, eraseDataTy, eraseTyData] at h_g
  rw [show (fun z : Int => (ITree.ret z : ITree (BaseE ⊕ₑ SpecE) Int)) = ITree.ret from rfl] at h_g
  iapply h_g $$ Hmod2
  iintro %x_ret %hx_eq _
  imodintro
  have hx : x_ret = 20 := by
    dsimp only [toDataValD, eraseTyData, eraseTyToData] at hx_eq
    cases hx_eq; rfl
  subst hx
  ipureintro; rfl

theorem wp_main_alias_diff {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (cellMagicSpecs γt) ⊤ (main_alias_diff ()) (fun r => iprop(⌜r = 10⌝)) := by
  dsimp only [main_alias_diff, toSymbolicTy, toDataVal, eraseTyData, eraseDataTy, dataToEraseTy]
  itree_steps
  wp_bind
  have h1 := fun Φ => wpWith_cell_new (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int (0 : Int) Φ (DataValHasTy.litInt 0)
  dsimp only [cellNewCore, SpecE.call, toSymbolicTy, toDataVal] at h1
  iapply (h1 _)
  iintro %cid_a Hmoda
  imodintro
  itree_steps
  wp_bind
  have h2 := fun Φ => wpWith_cell_new (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int (0 : Int) Φ (DataValHasTy.litInt 0)
  dsimp only [cellNewCore, SpecE.call, toSymbolicTy, toDataVal] at h2
  iapply (h2 _)
  iintro %cid_b Hmodb
  imodintro
  itree_steps
  wp_bind
  have h_s1 := wpWith_cell_set (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid_a (.lit (.int 0)) (10 : Int) (DataValHasTy.litInt 10)
  dsimp only [cellSetCore, SpecE.call, toSymbolicTy, toDataVal] at h_s1
  iapply h_s1 $$ Hmoda
  iintro Hmoda1
  imodintro
  itree_steps
  wp_bind
  have h_s2 := wpWith_cell_set (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid_b (.lit (.int 0)) (20 : Int) (DataValHasTy.litInt 20)
  dsimp only [cellSetCore, SpecE.call, toSymbolicTy, toDataVal] at h_s2
  iapply h_s2 $$ Hmodb
  iintro Hmodb1
  imodintro
  itree_steps
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "cell", op := "get", args := [.adt "Cell" (.nat cid_a)],
      extra := some (1, .bot .int), ret := .data .int })]
  have h_g := wpWith_cell_get (GF := GF) (cellMagicSpecsIn_self γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid_a (.lit (.int 10)) (DataValHasTy.litInt 10)
  dsimp only [cellGetCore, SpecE.call, toSymbolicTy, dataToEraseTy, eraseDataTy, eraseTyData] at h_g
  rw [show (fun z : Int => (ITree.ret z : ITree (BaseE ⊕ₑ SpecE) Int)) = ITree.ret from rfl] at h_g
  iapply h_g $$ Hmoda1
  iintro %x_ret %hx_eq _
  imodintro
  have hx : x_ret = 10 := by
    dsimp only [toDataValD, eraseTyData, eraseTyToData] at hx_eq
    cases hx_eq; rfl
  subst hx
  ipureintro; rfl

/-! #### Closed End-to-End `PL` Adequacy for `alias_test(&c, &c) == 20` and `alias_test(&a, &b) == 10` -/

private theorem linkedProg_extern_wf :
    ∀ ef ∈ linkedProg.externFuns, ef.WellFormed := by
  intro ef hef
  simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl
  · exact cellNew_wellFormed .int
  · exact cellIntoInner_wellFormed .int
  · exact cellGet_wellFormed .int rfl
  · exact cellSet_wellFormed .int rfl
  · exact cellReplace_wellFormed .int rfl

private theorem linkedProg_extern_sound {hlc : HasLC} [LLBC.Iris.LLBCBaseGS hlc CellS] :
    let _ : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
    let _ : LLBC.Iris.LLBCGS hlc CellS := LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
    ∀ ef ∈ linkedProg.externFuns,
      ExternFnBodySound .NotStuck (cellMagicSpecs (hlc := hlc) (GF := CellS)) linkedProg ef := by
  intro _ _ ef hef
  have hcell_adt : HasCellAdtEnv (linkedProg.adtEnv (hlc := hlc) (GF := CellS)) :=
    cellAdtEnvOrEmpty_hasCellAdtEnv ⟨instCellGpreS_CellS⟩
  have hef' : ef ∈ PartB.externFuns := hef
  simp only [PartB.externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef'
  rcases hef' with rfl | rfl | rfl | rfl | rfl
  · exact cellNew_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellIntoInner_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellGet_externFnBodySound .int rfl rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellSet_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellReplace_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self

theorem alias_same_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_alias_same" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := CellS)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem (.int 20) (sig := mainAliasSameDecl.sig)
    rfl rfl rfl
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl) main_alias_same) rfl ?_
  intro instBase γt
  letI := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := CellS)
  letI : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
  letI : LLBC.Iris.LLBCGS .hasLC CellS :=
    LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
  imodintro
  iexists (cellMagicSpecs (hlc := .hasLC) (GF := CellS))
  isplitl []
  · ipureintro; exact linkedProg_extern_sound
  · have hsem : wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl) main_alias_same [] =
        ITree.bind (main_alias_same ()) (fun r => .ret (.lit (.int r), [])) := by
      simp [wrapFnToSem, LLBCSharp.toSymbolicFunDecl, mainAliasSameDecl, List.map,
        ofDataTuple, wrapReturnData, toSymbolicTy, toDataVal, EraseReturn,
        FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
      congr 1
    rw [hsem]
    iapply ITree.Iris.wp_bind
    iapply (ITree.Iris.wp_wand (Φ₁ := fun x => iprop(⌜x = (20 : Int)⌝)))
    · iintro %r %hr; subst hr
      rw [ITree.Iris.wp_ret]; imodintro; ipureintro; rfl
    · iapply (wp_main_alias_same γt)

theorem alias_diff_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_alias_diff" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := CellS)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem (.int 10) (sig := mainAliasDiffDecl.sig)
    rfl rfl rfl
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl) main_alias_diff) rfl ?_
  intro instBase γt
  letI := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := CellS)
  letI : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
  letI : LLBC.Iris.LLBCGS .hasLC CellS :=
    LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
  imodintro
  iexists (cellMagicSpecs (hlc := .hasLC) (GF := CellS))
  isplitl []
  · ipureintro; exact linkedProg_extern_sound
  · have hsem : wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl) main_alias_diff [] =
        ITree.bind (main_alias_diff ()) (fun r => .ret (.lit (.int r), [])) := by
      simp [wrapFnToSem, LLBCSharp.toSymbolicFunDecl, mainAliasDiffDecl, List.map,
        ofDataTuple, wrapReturnData, toSymbolicTy, toDataVal, EraseReturn,
        FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
      congr 1
    rw [hsem]
    iapply ITree.Iris.wp_bind
    iapply (ITree.Iris.wp_wand (Φ₁ := fun x => iprop(⌜x = (10 : Int)⌝)))
    · iintro %r %hr; subst hr
      rw [ITree.Iris.wp_ret]; imodintro; ipureintro; rfl
    · iapply (wp_main_alias_diff γt)

end AliasingDemo

end PartB

def example_unsafe_cell_and_cell : IO Unit := do
  IO.println "=== unsafe_cell_and_cell (Part A: UnsafeCell<Int>, Part B: Cell<T> aliasing) ==="
  IO.println s!"Part A Linked PL:\n{PL.Prog.toStr (PL.compileProg PartA.safeFuns ++ PartA.externFuns.map (·.plDecl))}\n"
  IO.println s!"Part B Linked PL:\n{PL.Prog.toStr (PL.compileProg PartB.safeFuns ++ PartB.externFuns.map (·.plDecl))}\n"

end LeanDev.LLBC.UnsafeCellAndCell
