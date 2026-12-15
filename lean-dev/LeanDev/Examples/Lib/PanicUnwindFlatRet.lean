import LeanDev.LinkedProgNestedLift

/-!
# Shared `catch_unwind` Low-Level `PL` Stepping & Stage 1a Mutable-Return Regime B (`Examples/Lib/PanicUnwindFlatRet.lean`)

Companion module re-exported by `LeanDev/Examples/Lib/PanicUnwind.lean` providing:
1. **`abortExtern` / `abortExternFlat` (`std::process::abort`)**: `abortSig`, `abortPLDecl`,
   `abortSem`, `abortExternFlat`, `abortExtern`, `WellFormed` / `WellFormedDag`,
   `ExternFnBodySound` & `ExternFnBodySoundNested`, and `wpWithFail_abortSem*` helpers.
2. Shared `catchUnwindSig`, `catchUnwindPLDecl`, sum-layout `ownVal` packing lemmas
   (`ownVal_left_unit_of_ownVal`, `ownVal_right_unit`), and the callback-parametric `PL.Iris`
   execution theorem `wp_catch_unwind_pl_body` handling `.val vs_ret`, `.eff .panic`, and
   `.eff .abort` via `PL.Stmt.call`'s `onUnwind` edge.
3. **Regime B (`catchUnwindFlatRetExtern` / `catchUnwindFlatRetExternFlat`)**: Stage 1a flat
   `std::panic::catch_unwind` supporting mutable-borrow-bearing return types `τ_R`
   (e.g. `Result<&'0 mut Int, ()>`, `Result<(&'0 mut Int, &'0 mut Int), ()>`, or mixed
   product/projector returns) via `splitGiveBackDirectAndProj`, `WellFormed` / `WellFormedDag`,
   `ExternFnBodySound` & `ExternFnBodySoundNested`, and `ITree.Iris` WP evaluation helpers.
-/

namespace LeanDev.LLBC.PanicUnwindLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.ProgramLogic

theorem sizeof_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).sizeof = τ.sizeof
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ | .rawPtr _ | .adt _ => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ₀, sizeof_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ₀, sizeof_toSymbolicTy τ₁]
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ]

/-! ## Section 1: Shared `catch_unwind` Signature, `PL` Body, & Sum-Value Layout Helpers -/

/-- `LLBC.FunSig` for `std::panic::catch_unwind` wrapping callback `cbSig : fn(env: τ_Env) -> τ_R`
    into `fn name<regions>(env: τ_Env) -> .sum τ_R .unit where outlives`
    (`Result<τ_R, ()>`: `.left v` = `Ok(v)`, `.right (.lit .unit)` = `Err(())`). -/
def catchUnwindSig (cbSig : LLBC.FunSig) (name : String := "catch_unwind") : LLBC.FunSig :=
  { cbSig with
    name := name
    retTy := .sum cbSig.retTy .unit }

@[simp] theorem catchUnwindSig_name (cbSig : LLBC.FunSig) (name : String) :
    (catchUnwindSig cbSig name).name = name := rfl
@[simp] theorem catchUnwindSig_regions (cbSig : LLBC.FunSig) (name : String) :
    (catchUnwindSig cbSig name).regions = cbSig.regions := rfl
@[simp] theorem catchUnwindSig_params (cbSig : LLBC.FunSig) (name : String) :
    (catchUnwindSig cbSig name).params = cbSig.params := rfl
@[simp] theorem catchUnwindSig_retTy (cbSig : LLBC.FunSig) (name : String) :
    (catchUnwindSig cbSig name).retTy = .sum cbSig.retTy .unit := rfl
@[simp] theorem catchUnwindSig_emitBack (cbSig : LLBC.FunSig) (name : String) :
    (catchUnwindSig cbSig name).emitBack = cbSig.emitBack := rfl
@[simp] theorem catchUnwindSig_outlives (cbSig : LLBC.FunSig) (name : String) :
    (catchUnwindSig cbSig name).outlives = cbSig.outlives := rfl
@[simp] theorem catchUnwindSig_pureShrOk (cbSig : LLBC.FunSig) (name : String) :
    (catchUnwindSig cbSig name).pureShrOk = cbSig.pureShrOk := rfl

/-- Low-level `PL.Stmt` body for `std::panic::catch_unwind`:
    invokes `_tmp := cbName(copy env)` with `onUnwind := { _ret := Right(()); return }`
    and normal fallthrough `{ _ret := Left(copy _tmp); return }`. -/
def catchUnwindPLBody (τ_Env τ_R : LLBC.Ty) (cbName : String) : PL.Stmt :=
  .seq
    (.call (.var "_tmp") cbName [.copy (.var "env") τ_Env.sizeof]
      (onUnwind := .seq (.assign (.var "_ret") (.op (.right (.lit .unit) τ_R.sizeof)))
                        .ret))
    (.seq (.assign (.var "_ret") (.op (.left (.copy (.var "_tmp") τ_R.sizeof) LLBC.Ty.unit.sizeof)))
          .ret)

/-- Low-level `PL.FunDecl` for `std::panic::catch_unwind`. -/
def catchUnwindPLDecl (τ_Env τ_R : LLBC.Ty) (cbName : String)
    (name : String := "catch_unwind") : PL.FunDecl :=
  { name := name
    params := ["env"]
    locals := [("_tmp", τ_R.sizeof)]
    retVar := "_ret"
    retSz := (LLBC.Ty.sum τ_R .unit).sizeof
    body := catchUnwindPLBody τ_Env τ_R cbName }

/-- Extract the single parameter type `τ_Env` from a 1-argument `cbSig : LLBC.FunSig`
    (defaulting to `.unit` if `cbSig.params` does not have length 1). -/
def callbackEnvTy (cbSig : LLBC.FunSig) : LLBC.Ty :=
  match cbSig.params with
  | [(_, τ)] => τ
  | _ => .unit

@[simp] theorem callbackEnvTy_singleton (x : LLBC.Var) (τ : LLBC.Ty)
    (nm : LLBC.FunName) (regs : List LLBC.RegionVar) (ret : LLBC.Ty)
    (eb : Bool) (outl : List (LLBC.RegionVar × LLBC.RegionVar)) (ps : Bool) :
    callbackEnvTy { name := nm, regions := regs, params := [(x, τ)], retTy := ret,
                    emitBack := eb, outlives := outl, pureShrOk := ps } = τ := rfl

theorem callbackEnvTy_of_params {cbSig : LLBC.FunSig} {x : LLBC.Var} {τ : LLBC.Ty}
    (h : cbSig.params = [(x, τ)]) : callbackEnvTy cbSig = τ := by
  unfold callbackEnvTy; rw [h]

theorem catchUnwindPLDecl_matchesLLBCSig {cbSig : LLBC.FunSig} {envVar : LLBC.Var}
    {τ_Env : LLBC.Ty} (name : String) (hparams : cbSig.params = [(envVar, τ_Env)]) :
    (catchUnwindPLDecl τ_Env cbSig.retTy cbSig.name name).MatchesLLBCSig
      (catchUnwindSig cbSig name) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · simp [catchUnwindPLDecl, catchUnwindSig, hparams]
  · change (["env"] ++ "_ret" :: ["_tmp"]).Nodup; decide

theorem sum_unit_sizeof_eq (τ_R : LLBC.Ty) :
    (LLBC.Ty.sum τ_R .unit).sizeof = 1 + τ_R.sizeof := by
  dsimp only [LLBC.Ty.sizeof]
  have hpos : 1 ≤ τ_R.sizeof := τ_R.sizeof_pos
  omega

/-- Physical cell slice produced by `Right(())` in `.sum τ_R .unit`. -/
def catchUnwindErrPLVal (τ_R : LLBC.Ty) : PL.PLVal :=
  .true :: (.lit .unit :: List.replicate (τ_R.sizeof - 1) .bot)

theorem catchUnwindErrPLVal_length (τ_R : LLBC.Ty) :
    (catchUnwindErrPLVal τ_R).length = (LLBC.Ty.sum τ_R .unit).sizeof := by
  simp only [catchUnwindErrPLVal, List.length_cons, List.length_replicate, sum_unit_sizeof_eq]
  have hpos : 1 ≤ τ_R.sizeof := τ_R.sizeof_pos
  omega

/-- Wrap `LLBC.Iris.ownVal γt v_ret vs_ret` (`v_ret.sizeof = τ_R.sizeof`) into
    `LLBC.Iris.ownVal γt (.left v_ret .unit) (.false :: vs_ret)`. -/
theorem ownVal_left_unit_of_ownVal {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v_ret : LLBC.Val} {vs_ret : PL.PLVal}
    (hsz : v_ret.sizeof ≥ 1 := v_ret.sizeof_pos) :
    LLBC.Iris.ownVal γt v_ret vs_ret ⊢
      LLBC.Iris.ownVal (GF := GF) γt (.left v_ret .unit) (.false :: vs_ret) := by
  unfold LLBC.Iris.ownVal
  iintro ⟨Hc, Hno⟩
  isplitl [Hc]
  · dsimp only [LLBC.Iris.HasValConcretizes]
    iexists vs_ret, []
    isplitl []
    · ipureintro
      simp only [List.append_nil, List.length_nil, LLBC.Ty.sizeof]
      exact ⟨trivial, by omega⟩
    · iexact Hc
  · dsimp only [LLBC.Iris.ownValCellsNoAddr]
    iexact Hno

/-- Construct `LLBC.Iris.ownVal γt (.right (.lit .unit) τ_R) (catchUnwindErrPLVal τ_R)`. -/
theorem ownVal_right_unit {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (τ_R : LLBC.Ty) :
    ⊢@{IProp GF} LLBC.Iris.ownVal γt (.right (.lit .unit) τ_R) (catchUnwindErrPLVal τ_R) := by
  unfold LLBC.Iris.ownVal
  isplitl []
  · dsimp only [LLBC.Iris.HasValConcretizes]
    iexists [.lit .unit], List.replicate (τ_R.sizeof - 1) .bot
    isplitl []
    · ipureintro
      simp only [catchUnwindErrPLVal, List.cons_append, List.nil_append,
        List.length_replicate, LLBC.Val.sizeof]
      exact ⟨trivial, trivial⟩
    · dsimp only [LLBC.Iris.HasValConcretizes, PL.compileLit]
      ipureintro; rfl
  · dsimp only [LLBC.Iris.ownValCellsNoAddr]
    itrivial

/-- Shared `PL.Iris` stepping theorem for `catchUnwindPLDecl`:
    loads `env`, invokes `cbName(vs_env)` under `Expr.onUnwind`, and routes all runtime outcomes:
    - `.val vs_ret` (`vs_ret.length = τ_R.sizeof`): writes `.false :: vs_ret` (`Ok`) and pops the frame;
    - `.eff .panic`: catches unwind, writes `catchUnwindErrPLVal τ_R` (`Err(())`), and pops the frame;
    - `.eff .abort`: bubbles `.eff .abort` directly through `onUnwind` and `callWrap`;
    - any other effect: eliminated by `CbPost`. -/
theorem wp_catch_unwind_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {Φ : PL.Iris.RtVal → IProp GF}
    {calleeEnv : PL.Iris.VarEnv} {b_env b_tmp retBlock : PL.BlockId}
    {τ_Env τ_R : LLBC.Ty} {cbName : String} {vs_env : PL.PLVal}
    (CbPost : PL.Iris.RtVal → IProp GF)
    (hlen_env : vs_env.length = τ_Env.sizeof)
    (henv : calleeEnv "env" = some b_env)
    (htmp : calleeEnv "_tmp" = some b_tmp)
    (hret : calleeEnv "_ret" = some retBlock) :
    (retBlock ↦sz (LLBC.Ty.sum τ_R .unit).sizeof) -∗
    (⟨retBlock, 0⟩ ↦slice (List.replicate (LLBC.Ty.sum τ_R .unit).sizeof .bot)) -∗
    PL.Iris.ownBlocks [(b_env, vs_env), (b_tmp, List.replicate τ_R.sizeof .bot)] -∗
    (LLBC.Iris.LLBCThread γt -∗
      WP (PL.Iris.Expr.call cbName [PL.Iris.Expr.val (.val vs_env)]) @ st; E
        {{ w_call, LLBC.Iris.LLBCThread γt ∗ CbPost w_call }}) -∗
    (∀ vs_ret, CbPost (.val vs_ret) -∗
      ⌜vs_ret.length = τ_R.sizeof⌝ ∗ Φ (.val (.false :: vs_ret))) -∗
    (CbPost (.eff .panic) -∗ Φ (.val (catchUnwindErrPLVal τ_R))) -∗
    (CbPost (.eff .abort) -∗ Φ (.eff .abort)) -∗
    (∀ eff, ⌜eff ≠ .panic ∧ eff ≠ .abort⌝ -∗ CbPost (.eff eff) -∗ False) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.callWrap [b_env, b_tmp] retBlock (LLBC.Ty.sum τ_R .unit).sizeof
        (PL.Iris.toRuntimeStmt calleeEnv (catchUnwindPLBody τ_Env τ_R cbName)))
      st E Φ := by
  iintro Hret_sz Hret_sl Hblocks Hcall Hpost_ok Hpost_panic Hpost_abort Hpost_other
  rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  icases Hblocks with ⟨Hbenv_sz, Hbenv_sl, Hbtmp_sz, Hbtmp_sl, -⟩
  have hne_env : vs_env ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen_env
    have := τ_Env.sizeof_pos; omega
  have hpos_r : 1 ≤ τ_R.sizeof := τ_R.sizeof_pos
  have hne_tmp_bot : List.replicate τ_R.sizeof PL.Cell.bot ≠ [] := by
    intro h; have h1 := congrArg List.length h; simp at h1; omega
  have hne_ret_bot : List.replicate (LLBC.Ty.sum τ_R .unit).sizeof PL.Cell.bot ≠ [] := by
    intro h; have h1 := congrArg List.length h
    have h2 := (LLBC.Ty.sum τ_R .unit).sizeof_pos
    simp at h1; omega
  unfold LLBC.Iris.LWP
  iintro Hth
  rw [← show (PL.Iris.EctxItem.callWrap [b_env, b_tmp] retBlock
      (LLBC.Ty.sum τ_R .unit).sizeof).fillItem _ =
      PL.Iris.Expr.callWrap [b_env, b_tmp] retBlock (LLBC.Ty.sum τ_R .unit).sizeof _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_env, b_tmp] retBlock (LLBC.Ty.sum τ_R .unit).sizeof))
  dsimp only [PL.Iris.EctxItem.fillItem]
  dsimp only [catchUnwindPLBody, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, List.map]
  rw [henv, htmp, hret]
  dsimp only [PL.Operand.sumPad, PL.Operand.sizeof]
  have hmax_left : max τ_R.sizeof LLBC.Ty.unit.sizeof - τ_R.sizeof = 0 := by
    dsimp [LLBC.Ty.sizeof]; omega
  have hmax_right : max 1 τ_R.sizeof - 1 = τ_R.sizeof - 1 := by omega
  rw [hmax_left, hmax_right]
  dsimp only [List.replicate]
  let e_unwind : PL.Iris.Expr :=
    .seq
      (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
        (.splat (.val (.val [.true]))
          (.splat (.val (.val [.lit .unit]))
            (.val (.val (List.replicate (τ_R.sizeof - 1) .bot))))))
      (.val (.eff .ret))
  let e_fall : PL.Iris.Expr :=
    .seq
      (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
        (.splat (.val (.val [.false]))
          (.splat (.load (.val (.val [.ptr ⟨b_tmp, 0⟩])) τ_R.sizeof)
            (.val (.val [])))))
      (.val (.eff .ret))
  rw [← show (PL.Iris.EctxItem.seq e_fall).fillItem _ = PL.Iris.Expr.seq _ e_fall from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.seq e_fall))
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.onUnwind e_unwind).fillItem _ =
      PL.Iris.Expr.onUnwind _ e_unwind from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.onUnwind e_unwind))
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_tmp, 0⟩]))).fillItem _ =
      PL.Iris.Expr.store (.val (.val [.ptr ⟨b_tmp, 0⟩])) _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_tmp, 0⟩]))))
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.callArg cbName [] []).fillItem
        (.load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_Env.sizeof) =
      PL.Iris.Expr.call cbName [.load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_Env.sizeof] from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callArg cbName [] []))
  iapply (PL.Iris.wp_load hlen_env hne_env) $$ Hbenv_sl
  iintro !> Hbenv_sl
  dsimp only [PL.Iris.EctxItem.fillItem, PL.Iris.EctxItem.valExprs, List.map, List.nil_append]
  ihave Hcb := Hcall $$ Hth
  iapply _root_.Iris.wp_wand $$ Hcb
  iintro %w_call ⟨Hth, Hcb_post⟩
  cases w_call with
  | val vs_ret =>
    ihave Hok := Hpost_ok $$ %vs_ret Hcb_post
    icases Hok with ⟨%hlen_ret, HΦ_ok⟩
    have hlen_store_tmp : vs_ret.length = (List.replicate τ_R.sizeof PL.Cell.bot).length := by
      simpa [List.length_replicate] using hlen_ret
    have hne_ret : vs_ret ≠ [] := by
      intro h; rw [h, List.length_nil] at hlen_ret; omega
    iapply (PL.Iris.wp_store (old_vs := List.replicate τ_R.sizeof .bot) (v := vs_ret)
      hne_tmp_bot hlen_store_tmp) $$ Hbtmp_sl
    iintro !> Hbtmp_sl
    iapply PL.Iris.wp_onUnwind_val
    iintro !>
    iapply PL.Iris.wp_seq_val
    iintro !>
    dsimp only [e_fall]
    rw [← show (PL.Iris.EctxItem.seq (.val (.eff .ret))).fillItem _ =
        PL.Iris.Expr.seq _ (.val (.eff .ret)) from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.seq (.val (.eff .ret))))
    dsimp only [PL.Iris.EctxItem.fillItem]
    rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem _ =
        PL.Iris.Expr.store (.val (.val [.ptr ⟨retBlock, 0⟩])) _ from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
    dsimp only [PL.Iris.EctxItem.fillItem]
    rw [← show (PL.Iris.EctxItem.splatR [.false]).fillItem _ =
        PL.Iris.Expr.splat (.val (.val [.false])) _ from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.splatR [.false]))
    dsimp only [PL.Iris.EctxItem.fillItem]
    rw [← show (PL.Iris.EctxItem.splatL (.val (.val []))).fillItem _ =
        PL.Iris.Expr.splat _ (.val (.val [])) from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.splatL (.val (.val []))))
    iapply (PL.Iris.wp_load hlen_ret hne_ret) $$ Hbtmp_sl
    iintro !> Hbtmp_sl
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply PL.Iris.wp_splat
    iintro !>
    rw [List.append_nil]
    iapply PL.Iris.wp_splat
    iintro !>
    dsimp only [List.cons_append, List.nil_append]
    have hlen_ok : (PL.Cell.false :: vs_ret).length =
        (List.replicate (LLBC.Ty.sum τ_R .unit).sizeof PL.Cell.bot).length := by
      simp [List.length_replicate, sum_unit_sizeof_eq, hlen_ret]; omega
    iapply (PL.Iris.wp_store (old_vs := List.replicate (LLBC.Ty.sum τ_R .unit).sizeof .bot)
      (v := .false :: vs_ret) hne_ret_bot hlen_ok) $$ Hret_sl
    iintro !> Hret_sl
    iapply PL.Iris.wp_seq_val
    iintro !>
    iapply PL.Iris.wp_val
    have hlen_ok' : (PL.Cell.false :: vs_ret).length = (LLBC.Ty.sum τ_R .unit).sizeof := by
      simp [sum_unit_sizeof_eq, hlen_ret]; omega
    ihave Hbvs : PL.Iris.ownBlocks [(b_env, vs_env), (b_tmp, vs_ret)] $$
      [Hbenv_sz Hbenv_sl Hbtmp_sz Hbtmp_sl]
    · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
      rw [← hlen_store_tmp]
      iframe Hbenv_sz Hbenv_sl Hbtmp_sz Hbtmp_sl
    rw [show [b_env, b_tmp] = List.map Prod.fst [(b_env, vs_env), (b_tmp, vs_ret)] from rfl]
    iapply (PL.Iris.wp_callWrap_ret [(b_env, vs_env), (b_tmp, vs_ret)] rfl hlen_ok')
      $$ Hbvs Hret_sz Hret_sl
    iintro !>
    iframe Hth HΦ_ok
  | eff eff =>
    by_cases hp : eff = .panic
    · subst hp
      ihave HΦ_err := Hpost_panic $$ Hcb_post
      rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_tmp, 0⟩]))).fillItem
            (.val (.eff .panic)) = PL.Iris.Expr.store _ _ from rfl]
      iapply (PL.Iris.wp_bubble_eff (Ki := .storeR _) rfl)
      iintro !>
      iapply PL.Iris.wp_onUnwind_panic
      iintro !>
      dsimp only [e_unwind]
      rw [← show (PL.Iris.EctxItem.seq (.val (.eff .ret))).fillItem _ =
          PL.Iris.Expr.seq _ (.val (.eff .ret)) from rfl]
      iapply (PL.Iris.wp_bind_fillItem (.seq (.val (.eff .ret))))
      dsimp only [PL.Iris.EctxItem.fillItem]
      rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem _ =
          PL.Iris.Expr.store (.val (.val [.ptr ⟨retBlock, 0⟩])) _ from rfl]
      iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
      dsimp only [PL.Iris.EctxItem.fillItem]
      rw [← show (PL.Iris.EctxItem.splatR [.true]).fillItem _ =
          PL.Iris.Expr.splat (.val (.val [.true])) _ from rfl]
      iapply (PL.Iris.wp_bind_fillItem (.splatR [.true]))
      iapply PL.Iris.wp_splat
      iintro !>
      dsimp only [PL.Iris.EctxItem.fillItem, List.cons_append, List.nil_append]
      iapply PL.Iris.wp_splat
      iintro !>
      rw [show [PL.Cell.true] ++ (PL.Cell.lit .unit :: List.replicate (τ_R.sizeof - 1) PL.Cell.bot) =
          catchUnwindErrPLVal τ_R from rfl]
      have hlen_err := catchUnwindErrPLVal_length τ_R
      have hlen_err_rep : (catchUnwindErrPLVal τ_R).length =
          (List.replicate (LLBC.Ty.sum τ_R .unit).sizeof PL.Cell.bot).length := by
        simpa [List.length_replicate] using hlen_err
      iapply (PL.Iris.wp_store (old_vs := List.replicate (LLBC.Ty.sum τ_R .unit).sizeof .bot)
        (v := catchUnwindErrPLVal τ_R) hne_ret_bot hlen_err_rep) $$ Hret_sl
      iintro !> Hret_sl
      iapply PL.Iris.wp_seq_val
      iintro !>
      iapply PL.Iris.wp_val
      rw [← show (PL.Iris.EctxItem.seq e_fall).fillItem (.val (.eff .ret)) =
          PL.Iris.Expr.seq _ e_fall from rfl]
      iapply (PL.Iris.wp_bubble_eff (Ki := .seq e_fall) rfl)
      iintro !>
      ihave Hbvs : PL.Iris.ownBlocks [(b_env, vs_env), (b_tmp, List.replicate τ_R.sizeof .bot)] $$
        [Hbenv_sz Hbenv_sl Hbtmp_sz Hbtmp_sl]
      · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
        iframe Hbenv_sz Hbenv_sl Hbtmp_sz Hbtmp_sl
      rw [show [b_env, b_tmp] =
          List.map Prod.fst [(b_env, vs_env), (b_tmp, List.replicate τ_R.sizeof .bot)] from rfl]
      iapply (PL.Iris.wp_callWrap_ret [(b_env, vs_env), (b_tmp, List.replicate τ_R.sizeof .bot)]
        rfl hlen_err) $$ Hbvs Hret_sz Hret_sl
      iintro !>
      iframe Hth HΦ_err
    · by_cases ha : eff = .abort
      · subst ha
        ihave HΦ_ab := Hpost_abort $$ Hcb_post
        rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_tmp, 0⟩]))).fillItem
              (.val (.eff .abort)) = PL.Iris.Expr.store _ _ from rfl]
        iapply (PL.Iris.wp_bubble_eff (Ki := .storeR _) rfl)
        iintro !>
        iapply (PL.Iris.wp_onUnwind_bubble (by nofun))
        iintro !>
        rw [← show (PL.Iris.EctxItem.seq e_fall).fillItem (.val (.eff .abort)) =
            PL.Iris.Expr.seq _ e_fall from rfl]
        iapply (PL.Iris.wp_bubble_eff (Ki := .seq e_fall) rfl)
        iintro !>
        iapply PL.Iris.wp_callWrap_abort
        iintro !>
        iframe Hth HΦ_ab
      · have hpa : eff ≠ .panic ∧ eff ≠ .abort := ⟨hp, ha⟩
        ihave Hbad := Hpost_other $$ %eff %hpa Hcb_post
        iexfalso; iexact Hbad

/-! ## Section 2: Stage 1a Normalization & Regime B (`catchUnwindFlatRetExtern`) -/

private theorem flatMap_mutProj_nil_of_hasProjSig_false {r : LLBCSharp.RegionVar}
    {params : List (LLBCSharp.Var × LLBCSharp.Ty)} {vs : List LLBC.Val}
    (hall : ∀ p ∈ params, p.2.hasProjTy = Bool.false) :
    ((params.zip vs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro q hq
  exact llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false q.2 (hall q.1 (List.of_mem_zip hq).1)

private theorem flatMap_adtShr_nil_of_hasProjSig_false {r : LLBCSharp.RegionVar}
    {params : List (LLBCSharp.Var × LLBCSharp.Ty)} {vs : List LLBC.Val}
    (hall : ∀ p ∈ params, p.2.hasProjTy = Bool.false) :
    ((params.zip vs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro q hq
  exact adtShrSlotsAt_eq_nil_of_hasProjTy_false q.2 (hall q.1 (List.of_mem_zip hq).1)

/-- Uniform Stage 1a per-region abstraction equivalence: whether `fd.hasProjSig` is `true` or
    `false`, the Stage 1a `.val` branch per-region predicate is equivalent to `ConcreteAbsInterpProjG`. -/
theorem stage1a_absInterp_iff_projG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset) (fd : LLBCSharp.FunDecl)
    (arg_llbcs : List LLBC.Val) (v_ret_llbc : LLBC.Val)
    (shrRets shrArgs : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (r : LLBCSharp.RegionVar) (v_back : LLBCSharp.BackClosure Eff) :
    (if fd.hasProjSig then
      ConcreteAbsInterpProjG (GF := GF) γt E r
        (llbcLoansAt r fd.retTy v_ret_llbc)
        (llbcMutProjSlotsAt r fd.retTy v_ret_llbc)
        (adtShrSlotsAt r fd.retTy v_ret_llbc)
        (llbcBorrowsOutListAt r fd.params arg_llbcs)
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
        (shrTokAt r shrRets) (shrTokAt r shrArgs) v_back (!fd.emitBack)
    else
      ConcreteAbsInterpG γt E
        (llbcLoansAt r fd.retTy v_ret_llbc)
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
        (shrTokAt r shrRets) (shrTokAt r shrArgs) v_back (!fd.emitBack)) ⊣⊢
    ConcreteAbsInterpProjG γt E r
      (llbcLoansAt r fd.retTy v_ret_llbc)
      (llbcMutProjSlotsAt r fd.retTy v_ret_llbc)
      (adtShrSlotsAt r fd.retTy v_ret_llbc)
      (llbcBorrowsOutListAt r fd.params arg_llbcs)
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
      ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
      (shrTokAt r shrRets) (shrTokAt r shrArgs) v_back (!fd.emitBack) := by
  cases hproj : fd.hasProjSig with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hp : fd.retTy.hasProjTy = Bool.false ∧ ∀ p ∈ fd.params, p.2.hasProjTy = Bool.false := by
      simpa [LLBCSharp.FunDecl.hasProjSig, Bool.or_eq_false_iff, List.any_eq_false] using hproj
    rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false v_ret_llbc hp.1,
      adtShrSlotsAt_eq_nil_of_hasProjTy_false v_ret_llbc hp.1,
      flatMap_mutProj_nil_of_hasProjSig_false hp.2,
      flatMap_adtShr_nil_of_hasProjSig_false hp.2,
      llbcBorrowsOutListAt_eq_flatMap]
    exact concreteAbsInterpG_iff_projG γt E r _ _ _ _ v_back (!fd.emitBack)

/-- Panic-branch counterpart of `stage1a_absInterp_iff_projG`. -/
theorem stage1a_absInterp_panic_iff_projG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset) (fd : LLBCSharp.FunDecl)
    (arg_llbcs : List LLBC.Val)
    (shrArgs : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (r : LLBCSharp.RegionVar) (v_back : LLBCSharp.BackClosure Eff) :
    (if fd.hasProjSig then
      ConcreteAbsInterpProjG (GF := GF) γt E r
        [] [] []
        (llbcBorrowsOutListAt r fd.params arg_llbcs)
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
        [] (shrTokAt r shrArgs) v_back (!fd.emitBack)
    else
      ConcreteAbsInterpG γt E
        []
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
        [] (shrTokAt r shrArgs) v_back (!fd.emitBack)) ⊣⊢
    ConcreteAbsInterpProjG γt E r
      [] [] []
      (llbcBorrowsOutListAt r fd.params arg_llbcs)
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
      ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
      [] (shrTokAt r shrArgs) v_back (!fd.emitBack) := by
  cases hproj : fd.hasProjSig with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hp : fd.retTy.hasProjTy = Bool.false ∧ ∀ p ∈ fd.params, p.2.hasProjTy = Bool.false := by
      simpa [LLBCSharp.FunDecl.hasProjSig, Bool.or_eq_false_iff, List.any_eq_false] using hproj
    rw [flatMap_mutProj_nil_of_hasProjSig_false hp.2,
      flatMap_adtShr_nil_of_hasProjSig_false hp.2,
      llbcBorrowsOutListAt_eq_flatMap]
    exact concreteAbsInterpG_iff_projG γt E r _ _ _ _ v_back (!fd.emitBack)

/-- Decidable return-type guard for Regime B (`catchUnwindFlatRetExtern`):
    Stage 1a flat mutable-borrow-bearing `τ_R` (e.g. `&'0 mut Int`, `(&'0 mut Int, &'0 mut Int)`,
    or mixed `(Option<&'0 mut Int>, &'0 mut Int)`). -/
def CatchUnwindFlatRetOk (τ_R : LLBCSharp.Ty) : Bool :=
  τ_R.flatMut &&
  τ_R.noRefInRef &&
  τ_R.noRawPtrRegions &&
  τ_R.isFlatSymForget &&
  !τ_R.containsRegion staticRegion

/-- Type-directed splitter mapping a single projector give-back `DataVal` `dv` for
    `giveBackDataTy? [ρ] τ_R = some _` into `(dirVals, projVals)` aligned 1-to-1 with
    `τ_R.mutBorrowDataTysAt ρ = τ_R.directMutDataTysAt ρ ++ τ_R.projMutDataTysAt ρ`. -/
def splitGiveBackDirectAndProj (ρ : LLBCSharp.RegionVar) :
    LLBCSharp.Ty → DataVal → Option (List DataVal × List DataVal)
  | .refMut ρ' _, dv =>
      if ρ' == ρ then some ([dv], []) else none
  | .sum τ₀ τ₁, dv =>
      if (LLBCSharp.giveBackDataTy? [ρ] (.sum τ₀ τ₁)).isSome then some ([], [dv]) else none
  | .adt s, dv =>
      if (LLBCSharp.giveBackDataTy? [ρ] (.adt s)).isSome then some ([], [dv]) else none
  | .pair τ₀ τ₁, dv =>
      match (LLBCSharp.giveBackDataTy? [ρ] τ₀).isSome,
            (LLBCSharp.giveBackDataTy? [ρ] τ₁).isSome with
      | Bool.true, Bool.false => splitGiveBackDirectAndProj ρ τ₀ dv
      | Bool.false, Bool.true => splitGiveBackDirectAndProj ρ τ₁ dv
      | Bool.true, Bool.true =>
          match dv with
          | .pair dv₀ dv₁ =>
              match splitGiveBackDirectAndProj ρ τ₀ dv₀,
                    splitGiveBackDirectAndProj ρ τ₁ dv₁ with
              | some (d₀, p₀), some (d₁, p₁) => some (d₀ ++ d₁, p₀ ++ p₁)
              | _, _ => none
          | _ => none
      | Bool.false, Bool.false => none
  | _, _ => none

/-- Adapt a single normal-return backward closure `b` at region `ρ` for `Result<τ_R, ()>`:
    unadapted when `giveBackDataTy? [ρ] τ_R = none`; otherwise unwraps `[.inl dv_in]` and splits
    `dv_in` via `splitGiveBackDirectAndProj ρ τ_R`. -/
def adaptCatchUnwindFlatOkBack {Eff : LeanDev.ITree.Effect}
    (ρ : LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty)
    (b : LLBCSharp.BackClosure Eff) : LLBCSharp.BackClosure Eff :=
  match LLBCSharp.giveBackDataTy? [ρ] τ_R with
  | none => b
  | some _ =>
      fun
        | [.inl dv_in] =>
            match splitGiveBackDirectAndProj ρ τ_R dv_in with
            | some (dirVals, projVals) => b (dirVals ++ projVals)
            | none => ITree.ub
        | _ => ITree.ub

/-- Adapt a single panic-unwind backward closure `b` at region `ρ` for `Result<τ_R, ()>`:
    unadapted when `giveBackDataTy? [ρ] τ_R = none`; otherwise ignores the vacuous `[.inr ()]`
    projector input on `Err(())` and invokes `b []`. -/
def adaptCatchUnwindFlatPanicBack {Eff : LeanDev.ITree.Effect}
    (ρ : LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty)
    (b : LLBCSharp.BackClosure Eff) : LLBCSharp.BackClosure Eff :=
  match LLBCSharp.giveBackDataTy? [ρ] τ_R with
  | none => b
  | some _ =>
      fun
        | [_] => b []
        | _ => ITree.ub

/-- Region-indexed list adaptation of normal-return backward closures for Regime B. -/
def adaptCatchUnwindFlatOkBacks {Eff : LeanDev.ITree.Effect}
    (regions : List LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty)
    (okBacks : List (LLBCSharp.BackClosure Eff)) : List (LLBCSharp.BackClosure Eff) :=
  List.zipWith (fun ρ b => adaptCatchUnwindFlatOkBack ρ τ_R b) regions okBacks

/-- Region-indexed list adaptation of panic-unwind backward closures for Regime B. -/
def adaptCatchUnwindFlatPanicBacks {Eff : LeanDev.ITree.Effect}
    (regions : List LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty)
    (panicBacks : List (LLBCSharp.BackClosure Eff)) : List (LLBCSharp.BackClosure Eff) :=
  List.zipWith (fun ρ b => adaptCatchUnwindFlatPanicBack ρ τ_R b) regions panicBacks

/-- `ITree` semantics for Regime B `catchUnwindFlatRetExtern`. -/
def catchUnwindFlatRetSem {Eff : LeanDev.ITree.Effect}
    (regions : List LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty)
    (cb_sem : LLBCSharp.FnSem Eff) : LLBCSharp.FnSem Eff :=
  fun argVals =>
    ITree.bind (cb_sem argVals) fun
      | .inl (dv_ret, okBacks) =>
          .ret (.inl (.inl dv_ret, adaptCatchUnwindFlatOkBacks regions τ_R okBacks))
      | .inr panicBacks =>
          .ret (.inl (.inr (.lit .unit), adaptCatchUnwindFlatPanicBacks regions τ_R panicBacks))

/-- Stage 1a flat `ExternFun Eff` for `std::panic::catch_unwind` supporting mutable-borrow-bearing
    return types `τ_R` (Regime B). -/
def catchUnwindFlatRetExternFlat {Eff : LeanDev.ITree.Effect}
    (cbSig : LLBC.FunSig) (cb_sem : LLBCSharp.FnSem Eff)
    (name : String := "catch_unwind") : ExternFun Eff :=
  { sig := catchUnwindSig cbSig name
    plDecl := catchUnwindPLDecl (callbackEnvTy cbSig) cbSig.retTy cbSig.name name
    fSem := catchUnwindFlatRetSem cbSig.regions (LLBCSharp.toSymbolicTy cbSig.retTy) cb_sem }

/-- Stage 1b/2b `ExternFunNested Eff` lifting of `catchUnwindFlatRetExternFlat` (Regime B). -/
def catchUnwindFlatRetExtern {Eff : LeanDev.ITree.Effect}
    (cbSig : LLBC.FunSig) (cb_sem : LLBCSharp.FnSem Eff)
    (name : String := "catch_unwind") : ExternFunNested Eff :=
  (catchUnwindFlatRetExternFlat cbSig cb_sem name).toNested

@[simp] theorem catchUnwindFlatRetExtern_sig {Eff : LeanDev.ITree.Effect}
    (cbSig : LLBC.FunSig) (cb_sem : LLBCSharp.FnSem Eff) (name : String) :
    (catchUnwindFlatRetExtern cbSig cb_sem name).sig = catchUnwindSig cbSig name := rfl
@[simp] theorem catchUnwindFlatRetExtern_plDecl {Eff : LeanDev.ITree.Effect}
    (cbSig : LLBC.FunSig) (cb_sem : LLBCSharp.FnSem Eff) (name : String) :
    (catchUnwindFlatRetExtern cbSig cb_sem name).plDecl =
      catchUnwindPLDecl (callbackEnvTy cbSig) cbSig.retTy cbSig.name name := rfl
@[simp] theorem catchUnwindFlatRetExtern_fSem {Eff : LeanDev.ITree.Effect}
    (cbSig : LLBC.FunSig) (cb_sem : LLBCSharp.FnSem Eff) (name : String) :
    (catchUnwindFlatRetExtern cbSig cb_sem name).fSem =
      catchUnwindFlatRetSem cbSig.regions (LLBCSharp.toSymbolicTy cbSig.retTy) cb_sem := rfl

/-! ### Pure Regime B Signature Well-Formedness Helpers -/

theorem flatMut_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = Bool.false) : τ.flatMut = Bool.true := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatMut, ih₀ h.1, ih₁ h.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
  | unsafeCell τ _ =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simp [LLBCSharp.Ty.flatMut, h]
  | adt s =>
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2]

theorem collectNestedOuterRegions_nil_of_flatMut (ρ : LLBCSharp.RegionVar)
    {τ : LLBCSharp.Ty} (h : τ.flatMut = Bool.true) :
    τ.collectNestedOuterRegions ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih => exact ih h
  | unsafeCell τ ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    exact ih (flatMut_of_hasBorrows_false h)
  | refMut _ τ_in ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions, h, ih (flatMut_of_hasBorrows_false h)]

theorem hasSelfNestedMut_false_of_flatMut {τ : LLBCSharp.Ty}
    (h : τ.flatMut = Bool.true) : τ.hasSelfNestedMut = Bool.false := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih => exact ih h
  | unsafeCell τ ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    exact ih (flatMut_of_hasBorrows_false h)
  | refMut _ τ_in ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, h, ih (flatMut_of_hasBorrows_false h)]

theorem sum_unit_collectNestedOuterRegions_eq (ρ : LLBCSharp.RegionVar) (τ : LLBCSharp.Ty)
    (h : τ.collectNestedOuterRegions ρ = []) :
    (LLBCSharp.Ty.sum τ .unit).collectNestedOuterRegions ρ = [] := by
  simp [LLBCSharp.Ty.collectNestedOuterRegions, h]

theorem sum_unit_staticShapeOk_of_not_containsStatic {τ : LLBCSharp.Ty}
    (hnc : (!τ.containsRegion staticRegion) = Bool.true) :
    (LLBCSharp.Ty.sum τ .unit).staticShapeOk = Bool.true := by
  have hs : τ.staticShapeOk = Bool.true := LLBCSharp.Ty.staticShapeOk_of_not_containsStatic hnc
  have hnc' : τ.containsRegion staticRegion = Bool.false := by simpa using hnc
  have hu' : LLBCSharp.Ty.unit.containsRegion staticRegion = Bool.false := rfl
  simp [LLBCSharp.Ty.staticShapeOk, hnc', hu', hs]

theorem sum_unit_nonStaticRegions_eq (τ : LLBCSharp.Ty) :
    (LLBCSharp.Ty.sum τ .unit).nonStaticRegions = τ.nonStaticRegions := by
  simp [LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Ty.allRegions]

theorem catchUnwindSig_regionsStaticWF_of_cb {cbSig : LLBC.FunSig} {name : String}
    (hwf : cbSig.toSymbolicStub.regionsStaticWF = Bool.true)
    (hnc : (!(LLBCSharp.toSymbolicTy cbSig.retTy).containsRegion staticRegion) = Bool.true) :
    (catchUnwindSig cbSig name).toSymbolicStub.regionsStaticWF = Bool.true := by
  have hsum_ok := sum_unit_staticShapeOk_of_not_containsStatic hnc
  have hns_eq := sum_unit_nonStaticRegions_eq (LLBCSharp.toSymbolicTy cbSig.retTy)
  dsimp only [LLBC.FunSig.toSymbolicStub, catchUnwindSig, LLBCSharp.toSymbolicTy,
    LLBCSharp.FunDecl.regionsStaticWF] at hwf ⊢
  simp only [Bool.and_eq_true] at hwf ⊢
  rw [hns_eq]
  exact ⟨⟨⟨hwf.1.1.1, hsum_ok⟩, hwf.1.2⟩, hwf.2⟩

theorem catchUnwindFlatRetExternFlat_wf {Eff : LeanDev.ITree.Effect}
    {cbSig : LLBC.FunSig} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hnodup : cbSig.regions.Nodup := by decide) :
    (catchUnwindFlatRetExternFlat cbSig cb_sem name).WellFormed := by
  refine ⟨?_, hnodup⟩
  dsimp only [catchUnwindFlatRetExternFlat]
  rw [callbackEnvTy_of_params hparams]
  exact catchUnwindPLDecl_matchesLLBCSig name hparams

theorem catchUnwindFlatRetExternFlat_isFlatWF {Eff : LeanDev.ITree.Effect}
    {cbSig : LLBC.FunSig}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hcb_flat : cbSig.toSymbolicStub.nestedInnerRegions = [] := by decide)
    (hcb_static : cbSig.toSymbolicStub.regionsStaticWF = Bool.true := by decide)
    (hcb_self : LLBCSharp.hasSelfNestedMut cbSig.toSymbolicStub.params cbSig.toSymbolicStub.retTy =
      Bool.false := by decide)
    (hcb_outl : cbSig.outlives = [] := by decide)
    (hret_ok : CatchUnwindFlatRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    (catchUnwindFlatRetExternFlat cbSig cb_sem name).isFlatWF = Bool.true := by
  simp only [CatchUnwindFlatRetOk, Bool.and_eq_true] at hret_ok
  obtain ⟨⟨⟨⟨hflat_r, _⟩, _⟩, _⟩, hnc_r⟩ := hret_ok
  have hstat_cu : (catchUnwindSig cbSig name).toSymbolicStub.regionsStaticWF = Bool.true :=
    catchUnwindSig_regionsStaticWF_of_cb hcb_static hnc_r
  have hret_col : ∀ ρ, (LLBCSharp.toSymbolicTy cbSig.retTy).collectNestedOuterRegions ρ = [] :=
    fun ρ => collectNestedOuterRegions_nil_of_flatMut ρ hflat_r
  have hsum_col : ∀ ρ,
      (LLBCSharp.Ty.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit).collectNestedOuterRegions ρ = [] :=
    fun ρ => sum_unit_collectNestedOuterRegions_eq ρ _ (hret_col ρ)
  have hni_eq : (catchUnwindSig cbSig name).toSymbolicStub.nestedInnerRegions =
      cbSig.toSymbolicStub.nestedInnerRegions := by
    dsimp only [LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
      LLBCSharp.outerRegionsOfInner, LLBC.FunSig.toSymbolicStub, catchUnwindSig,
      LLBCSharp.toSymbolicTy]
    congr 1; funext ρ
    rw [hret_col ρ, hsum_col ρ]
  have hself_cu : LLBCSharp.hasSelfNestedMut
      (catchUnwindSig cbSig name).toSymbolicStub.params
      (catchUnwindSig cbSig name).toSymbolicStub.retTy = Bool.false := by
    dsimp only [LLBCSharp.hasSelfNestedMut, LLBC.FunSig.toSymbolicStub, catchUnwindSig,
      LLBCSharp.toSymbolicTy] at hcb_self ⊢
    rw [Bool.or_eq_false_iff] at hcb_self ⊢
    exact ⟨hcb_self.1, by simp [LLBCSharp.Ty.hasSelfNestedMut,
      hasSelfNestedMut_false_of_flatMut hflat_r]⟩
  dsimp only [ExternFun.isFlatWF, catchUnwindFlatRetExternFlat]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff]
  exact ⟨⟨⟨by rw [hni_eq, hcb_flat], hstat_cu⟩, hself_cu⟩, hcb_outl⟩

theorem catchUnwindFlatRetExtern_wf {Eff : LeanDev.ITree.Effect}
    {cbSig : LLBC.FunSig} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hnodup : cbSig.regions.Nodup := by decide)
    (hcb_flat : cbSig.toSymbolicStub.nestedInnerRegions = [] := by decide)
    (hcb_static : cbSig.toSymbolicStub.regionsStaticWF = Bool.true := by decide)
    (hcb_self : LLBCSharp.hasSelfNestedMut cbSig.toSymbolicStub.params cbSig.toSymbolicStub.retTy =
      Bool.false := by decide)
    (hcb_outl : cbSig.outlives = [] := by decide)
    (hret_ok : CatchUnwindFlatRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    (catchUnwindFlatRetExtern cbSig cb_sem name).WellFormed :=
  ExternFun.toNested_wellFormed
    (catchUnwindFlatRetExternFlat_wf cb_sem name hparams hnodup)
    (catchUnwindFlatRetExternFlat_isFlatWF cb_sem name hcb_flat hcb_static hcb_self hcb_outl hret_ok)

theorem catchUnwindFlatRetExtern_wfDag {Eff : LeanDev.ITree.Effect}
    {cbSig : LLBC.FunSig} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hnodup : cbSig.regions.Nodup := by decide)
    (hcb_flat : cbSig.toSymbolicStub.nestedInnerRegions = [] := by decide)
    (hcb_static : cbSig.toSymbolicStub.regionsStaticWF = Bool.true := by decide)
    (hcb_self : LLBCSharp.hasSelfNestedMut cbSig.toSymbolicStub.params cbSig.toSymbolicStub.retTy =
      Bool.false := by decide)
    (hcb_outl : cbSig.outlives = [] := by decide)
    (hret_ok : CatchUnwindFlatRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    (catchUnwindFlatRetExtern cbSig cb_sem name).WellFormedDag :=
  (catchUnwindFlatRetExtern_wf cb_sem name hparams hnodup hcb_flat hcb_static hcb_self hcb_outl hret_ok).to_wellFormedDag

/-! ### `ProjResMut` Decomposition & Per-Region Backward-Closure Adaptation -/

theorem hasBorrows_true_of_giveBack_isSome {R : List LLBCSharp.RegionVar} {τ : LLBCSharp.Ty}
    (h : (LLBCSharp.giveBackDataTy? R τ).isSome = Bool.true) :
    τ.hasBorrows = Bool.true := by
  cases hb : τ.hasBorrows with
  | true => rfl
  | false =>
    rw [LLBCSharp.giveBackDataTy?_eq_none_of_hasBorrows_false R hb] at h
    cases h

theorem giveBackDataTy?_eq_none_of_hasMutBorrows_false (R : List LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → LLBCSharp.giveBackDataTy? R τ = none := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ => intro _; rfl
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro h
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.giveBackDataTy?, LLBCSharp.combinePairBackTy, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro h
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.giveBackDataTy?, ih₀ h.1, ih₁ h.2]
  | adt s =>
    intro h
    dsimp only [LLBCSharp.Ty.hasMutBorrows] at h
    have hnone_sub : ∀ (τ_l : LLBC.Ty), τ_l.hasMutBorrowsIn τ_l.allRegions = Bool.false →
        LLBCSharp.giveBackDataTyLLBC? R τ_l = none := by
      intro τ_l
      exact @LLBC.Ty.rec
        (motive_1 := fun τs => ∀ (R_sup : List LLBCSharp.RegionVar),
          (∀ r ∈ τs.allRegions, r ∈ R_sup) →
          τs.hasMutBorrowsIn R_sup = Bool.false →
          LLBCSharp.giveBackDataTyList? R τs = none)
        (motive_2 := fun s' => ∀ (R_sup : List LLBCSharp.RegionVar),
          (∀ r ∈ s'.allRegions, r ∈ R_sup) →
          s'.hasMutBorrowsIn R_sup = Bool.false →
          LLBCSharp.combineAdtBackTys R s' = none)
        (motive_3 := fun τ' => ∀ (R_sup : List LLBCSharp.RegionVar),
          (∀ r ∈ τ'.allRegions, r ∈ R_sup) →
          τ'.hasMutBorrowsIn R_sup = Bool.false →
          LLBCSharp.giveBackDataTyLLBC? R τ' = none)
        (fun _ _ _ => rfl)
        (fun hd tl ih_hd ih_tl R_sup hsub hm => by
          simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm
          simp only [LLBC.TyList.allRegions, List.mem_append] at hsub
          simp [LLBCSharp.giveBackDataTyList?, LLBCSharp.combinePairBackTy,
            ih_hd R_sup (fun r hr => hsub r (.inl hr)) hm.1,
            ih_tl R_sup (fun r hr => hsub r (.inr hr)) hm.2])
        (fun name args szm1 model flags rs bms ih_args R_sup hsub hm => by
          dsimp only [LLBC.AdtSpec.hasMutBorrowsIn] at hm
          rw [Bool.or_eq_false_iff] at hm
          have hsub_rs : ∀ r ∈ rs, r ∈ R_sup := fun r hr =>
            hsub r (by simp [LLBC.AdtSpec.allRegions, List.mem_append, hr])
          have hsub_args : ∀ r ∈ args.allRegions, r ∈ R_sup := fun r hr =>
            hsub r (by simp [LLBC.AdtSpec.allRegions, List.mem_append, hr])
          have hargs_none := ih_args R_sup hsub_args hm.2
          have hfold_none : ∀ (l : List (LLBCSharp.RegionVar × Option LLBC.ModelTy)),
              (∀ p ∈ l, p.1 ∈ R_sup) →
              l.any (fun p => R_sup.contains p.1 && p.2.isSome) = Bool.false →
              l.foldl (fun acc x =>
                match x.snd with
                | some m => if R.contains x.fst then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy name m)) else acc
                | none => acc) none = none := by
            intro l hl hany
            induction l with
            | nil => rfl
            | cons p tl ihl =>
              rcases p with ⟨ρ, bm⟩
              simp only [List.any_cons, Bool.or_eq_false_iff] at hany
              cases bm with
              | none =>
                exact ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hany.2
              | some m =>
                have hρ_mem : ρ ∈ R_sup := hl (ρ, some m) List.mem_cons_self
                simp [hρ_mem] at hany
          have hreg_none := hfold_none (rs.zip bms)
            (fun p hp => hsub_rs p.1 (List.of_mem_zip hp).1) hm.1
          dsimp only [LLBCSharp.combineAdtBackTys]
          erw [hreg_none, hargs_none]; rfl)
        (fun _ _ _ => rfl)
        (fun _ _ _ => rfl)
        (fun _ _ _ => rfl)
        (fun τ₀ τ₁ ih₀ ih₁ R_sup hsub hm => by
          simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm
          simp only [LLBC.Ty.allRegions, List.mem_append] at hsub
          simp [LLBCSharp.giveBackDataTyLLBC?, LLBCSharp.combinePairBackTy,
            ih₀ R_sup (fun r hr => hsub r (.inl hr)) hm.1,
            ih₁ R_sup (fun r hr => hsub r (.inr hr)) hm.2])
        (fun τ₀ τ₁ ih₀ ih₁ R_sup hsub hm => by
          simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm
          simp only [LLBC.Ty.allRegions, List.mem_append] at hsub
          simp [LLBCSharp.giveBackDataTyLLBC?,
            ih₀ R_sup (fun r hr => hsub r (.inl hr)) hm.1,
            ih₁ R_sup (fun r hr => hsub r (.inr hr)) hm.2])
        (fun _ _ _ _ _ _ => rfl)
        (fun ρ' τ_in _ R_sup hsub hm => by
          have hρ' : ρ' ∈ R_sup := hsub ρ' (by simp [LLBC.Ty.allRegions])
          simp [LLBC.Ty.hasMutBorrowsIn, hρ'] at hm)
        (fun _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ => rfl)
        (fun s' ih R_sup hsub hm => ih R_sup hsub hm)
        τ_l τ_l.allRegions (fun _ hr => hr)
    exact hnone_sub (.adt s) h

theorem llbcLoansAt_eq_nil_of_giveBack_none (ρ : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty} (v : LLBC.Val),
      LLBCSharp.giveBackDataTy? [ρ] τ = none → llbcLoansAt ρ τ v = []
  | .pair τ₀ τ₁, .pair v₀ v₁, h => by
    dsimp only [LLBCSharp.giveBackDataTy?] at h
    cases h₀ : LLBCSharp.giveBackDataTy? [ρ] τ₀ <;>
      cases h₁ : LLBCSharp.giveBackDataTy? [ρ] τ₁ <;>
      rw [h₀, h₁] at h <;> try cases h
    simp [llbcLoansAt,
      llbcLoansAt_eq_nil_of_giveBack_none ρ v₀ h₀,
      llbcLoansAt_eq_nil_of_giveBack_none ρ v₁ h₁]
  | .refMut ρ' τ, .borrowMut ℓ_pl _, h => by
    dsimp only [LLBCSharp.giveBackDataTy?] at h
    have hne : (ρ' == ρ) = Bool.false := by
      cases hc : ρ' == ρ with
      | false => rfl
      | true =>
        have hcon : ([ρ] : List LLBCSharp.RegionVar).contains ρ' = Bool.true := by
          simp [eq_of_beq hc]
        rw [hcon] at h; cases h
    simp [llbcLoansAt, hne]
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .ref _ _, _, _ | .unsafeCell _, _, _ | .sum _ _, _, _ | .adt _, _, _ => by
    cases ‹LLBC.Val› <;> rfl
  | .pair _ _, .lit _, _ | .pair _ _, .rawPtr _ _, _ | .pair _ _, .bot _, _
  | .pair _ _, .left _ _, _ | .pair _ _, .right _ _, _
  | .pair _ _, .loanMut _ _, _ | .pair _ _, .borrowMut _ _, _
  | .pair _ _, .loanShr _ _, _ | .pair _ _, .borrowShr _, _
  | .pair _ _, .borrowRes _, _ | .pair _ _, .loc _ _, _ | .pair _ _, .ptr _, _
  | .pair _ _, .unsafeCell _ _ _, _ | .pair _ _, .unsafeCellShr _ _ _, _
  | .pair _ _, .adt _ _ _ _, _ | .pair _ _, .adtShr _ _ _, _ => rfl
  | .refMut _ _, .lit _, _ | .refMut _ _, .rawPtr _ _, _ | .refMut _ _, .bot _, _
  | .refMut _ _, .pair _ _, _ | .refMut _ _, .left _ _, _ | .refMut _ _, .right _ _, _
  | .refMut _ _, .loanMut _ _, _ | .refMut _ _, .loanShr _ _, _
  | .refMut _ _, .borrowShr _, _ | .refMut _ _, .borrowRes _, _
  | .refMut _ _, .loc _ _, _ | .refMut _ _, .ptr _, _
  | .refMut _ _, .unsafeCell _ _ _, _ | .refMut _ _, .unsafeCellShr _ _ _, _
  | .refMut _ _, .adt _ _ _ _, _ | .refMut _ _, .adtShr _ _ _, _ => rfl

theorem llbcMutProjSlotsAt_eq_nil_of_giveBack_none (ρ : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty} (v : LLBC.Val),
      LLBCSharp.giveBackDataTy? [ρ] τ = none → llbcMutProjSlotsAt ρ τ v = []
  | .pair τ₀ τ₁, .pair v₀ v₁, h => by
    dsimp only [LLBCSharp.giveBackDataTy?] at h
    cases h₀ : LLBCSharp.giveBackDataTy? [ρ] τ₀ <;>
      cases h₁ : LLBCSharp.giveBackDataTy? [ρ] τ₁ <;>
      rw [h₀, h₁] at h <;> try cases h
    simp [llbcMutProjSlotsAt,
      llbcMutProjSlotsAt_eq_nil_of_giveBack_none ρ v₀ h₀,
      llbcMutProjSlotsAt_eq_nil_of_giveBack_none ρ v₁ h₁]
  | .sum τ₀ τ₁, v, h => by
    dsimp only [llbcMutProjSlotsAt]
    rw [h]; simp
  | .adt s, v, h => by
    dsimp only [llbcMutProjSlotsAt]
    rw [h]; simp
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .ref _ _, _, _ | .refMut _ _, _, _ | .unsafeCell _, _, _ => rfl
  | .pair _ _, .lit _, _ | .pair _ _, .rawPtr _ _, _ | .pair _ _, .bot _, _
  | .pair _ _, .left _ _, _ | .pair _ _, .right _ _, _
  | .pair _ _, .loanMut _ _, _ | .pair _ _, .borrowMut _ _, _
  | .pair _ _, .loanShr _ _, _ | .pair _ _, .borrowShr _, _
  | .pair _ _, .borrowRes _, _ | .pair _ _, .loc _ _, _ | .pair _ _, .ptr _, _
  | .pair _ _, .unsafeCell _ _ _, _ | .pair _ _, .unsafeCellShr _ _ _, _
  | .pair _ _, .adt _ _ _ _, _ | .pair _ _, .adtShr _ _ _, _ => rfl

private theorem absMutLoanInputs_append_id {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} :
    ∀ {l₀ l₁ : List (LLBC.Loan × LLBCSharp.Ty)} {d₀ d₁ : List DataVal},
      d₀.length = l₀.length →
      absMutLoanInputs (GF := GF) γt id l₀ d₀ ∗ absMutLoanInputs γt id l₁ d₁ ⊢
        absMutLoanInputs γt id (l₀ ++ l₁) (d₀ ++ d₁)
  | [], _, [], _, _ => by
    dsimp only [absMutLoanInputs, List.nil_append]
    iintro ⟨_, H₁⟩; iexact H₁
  | [], _, _ :: _, _, h => by cases h
  | _ :: _, _, [], _, h => by cases h
  | (ℓ, τ) :: l₀, l₁, dv :: d₀, d₁, h => by
    dsimp only [List.cons_append, absMutLoanInputs]
    iintro ⟨⟨Hhd, H₀⟩, H₁⟩
    iframe Hhd
    iapply (absMutLoanInputs_append_id (Nat.succ.inj h))
    iframe H₀ H₁

private theorem concreteProjMut_append_id {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ρ : LLBCSharp.RegionVar} :
    ∀ {m₀ m₁ : List (LLBCSharp.Ty × LLBC.Val)} {p₀ p₁ : List DataVal},
      p₀.length = m₀.length →
      concreteProjMut (GF := GF) γt ρ m₀ p₀ ∗ concreteProjMut γt ρ m₁ p₁ ⊢
        concreteProjMut γt ρ (m₀ ++ m₁) (p₀ ++ p₁)
  | [], _, [], _, _ => by
    dsimp only [concreteProjMut, List.nil_append]
    iintro ⟨_, H₁⟩; iexact H₁
  | [], _, _ :: _, _, h => by cases h
  | _ :: _, _, [], _, h => by cases h
  | (τ, v) :: m₀, m₁, pv :: p₀, p₁, h => by
    dsimp only [List.cons_append, concreteProjMut]
    iintro ⟨⟨Hhd, H₀⟩, H₁⟩
    iframe Hhd
    iapply (concreteProjMut_append_id (Nat.succ.inj h))
    iframe H₀ H₁

/-- Core Regime B decomposition theorem: under `TyMatchesLLBC τ v_llbc hv`, `τ.flatMut = Bool.true`,
    and `(giveBackDataTy? [ρ] τ).isSome = Bool.true`, `ProjResMut γt [ρ] τ v_llbc dv` decomposes
    into `absMutLoanInputs` + `concreteProjMut` matching `splitGiveBackDirectAndProj ρ τ dv`. -/
theorem projResMut_splitGiveBackDirectAndProj {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ρ : LLBCSharp.RegionVar}
    {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv dv : DataVal}
    (htm : TyMatchesLLBC τ v_llbc hv)
    (hflat : τ.flatMut = Bool.true)
    (hgb : (LLBCSharp.giveBackDataTy? [ρ] τ).isSome = Bool.true) :
    ProjResMut (GF := GF) γt [ρ] τ v_llbc dv ⊢
      ∃ (dirVals projVals : List DataVal),
        ⌜splitGiveBackDirectAndProj ρ τ dv = some (dirVals, projVals) ∧
          dirVals.length = (llbcLoansAt ρ τ v_llbc).length ∧
          projVals.length = (llbcMutProjSlotsAt ρ τ v_llbc).length⌝ ∗
        absMutLoanInputs γt id (llbcLoansAt ρ τ v_llbc) dirVals ∗
        concreteProjMut γt ρ (llbcMutProjSlotsAt ρ τ v_llbc) projVals := by
  induction τ generalizing v_llbc hv dv with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ =>
    simp [LLBCSharp.giveBackDataTy?] at hgb
  | refMut ρ' τ_in _ =>
    have hnb_in : τ_in.hasBorrows = Bool.false := by
      simpa [LLBCSharp.Ty.flatMut] using hflat
    have hgb_in : LLBCSharp.giveBackDataTy? [ρ] τ_in = none :=
      LLBCSharp.giveBackDataTy?_eq_none_of_hasBorrows_false [ρ] hnb_in
    have hcon : ([ρ] : List LLBCSharp.RegionVar).contains ρ' = Bool.true := by
      dsimp only [LLBCSharp.giveBackDataTy?] at hgb
      cases hc : ([ρ] : List LLBCSharp.RegionVar).contains ρ' with
      | true => rfl
      | false => rw [hc, hgb_in] at hgb; simp at hgb
    have hρ_eq : (ρ' == ρ) = Bool.true := by
      rw [List.contains_iff_mem, List.mem_singleton] at hcon
      exact beq_iff_eq.mpr hcon
    cases htm with
    | plain hnb => simp [LLBCSharp.Ty.hasBorrows] at hnb
    | @«mut» _ _ ℓ_pl v_snap _ _ _ =>
      dsimp only [ProjResMut, llbcLoansAt, llbcMutProjSlotsAt, splitGiveBackDirectAndProj]
      simp only [hcon, hρ_eq, hnb_in, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%v_in_llbc, ⟨_, %hplain⟩, Htok⟩
      iexists [dv], []
      isplitl []
      · ipureintro; exact ⟨rfl, rfl, rfl⟩
      isplitl [Htok]
      · dsimp only [absMutLoanInputs, id_eq]
        isplitl [Htok]
        · iexists v_in_llbc; iframe Htok; ipureintro; exact hplain
        · itrivial
      · dsimp only [concreteProjMut]; ipureintro; trivial
    | mutProj hbor _ _ => rw [hnb_in] at hbor; cases hbor
  | sum τ₀ τ₁ _ _ =>
    have hbor : (LLBCSharp.Ty.sum τ₀ τ₁).hasBorrows = Bool.true :=
      hasBorrows_true_of_giveBack_isSome hgb
    have hl : llbcLoansAt ρ (.sum τ₀ τ₁) v_llbc = [] := by cases v_llbc <;> rfl
    have hm : llbcMutProjSlotsAt ρ (.sum τ₀ τ₁) v_llbc = [(.sum τ₀ τ₁, v_llbc)] := by
      dsimp only [llbcMutProjSlotsAt]; rw [hbor, hgb]; rfl
    iintro Hproj
    iexists [], [dv]
    isplitl []
    · ipureintro
      simp [splitGiveBackDirectAndProj, hl, hm, hgb]
    isplitl []
    · rw [hl]; dsimp only [absMutLoanInputs]; itrivial
    · rw [hm]; dsimp only [concreteProjMut]; iframe Hproj
  | adt s =>
    have hbor : s.hasBorrows = Bool.true :=
      hasBorrows_true_of_giveBack_isSome (τ := .adt s) hgb
    have hl : llbcLoansAt ρ (.adt s) v_llbc = [] := by cases v_llbc <;> rfl
    have hm : llbcMutProjSlotsAt ρ (.adt s) v_llbc = [(.adt s, v_llbc)] := by
      dsimp only [llbcMutProjSlotsAt]; rw [hbor, hgb]; rfl
    iintro Hproj
    iexists [], [dv]
    isplitl []
    · ipureintro
      simp [splitGiveBackDirectAndProj, hl, hm, hgb]
    isplitl []
    · rw [hl]; dsimp only [absMutLoanInputs]; itrivial
    · rw [hm]; dsimp only [concreteProjMut]; iframe Hproj
  | pair τ₀ τ₁ ih₀ ih₁ =>
    have hbor : (LLBCSharp.Ty.pair τ₀ τ₁).hasBorrows = Bool.true :=
      hasBorrows_true_of_giveBack_isSome hgb
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hflat
    cases htm with
    | plain hnb => rw [hbor] at hnb; cases hnb
    | @pair _ _ v₀ v₁ hv₀ hv₁ htm₀ htm₁ =>
      dsimp only [LLBCSharp.giveBackDataTy?] at hgb
      cases hg₀ : LLBCSharp.giveBackDataTy? [ρ] τ₀ with
      | none =>
        cases hg₁ : LLBCSharp.giveBackDataTy? [ρ] τ₁ with
        | none => rw [hg₀, hg₁] at hgb; simp [LLBCSharp.combinePairBackTy] at hgb
        | some d₁ =>
          dsimp only [ProjResMut, splitGiveBackDirectAndProj, llbcLoansAt, llbcMutProjSlotsAt]
          rw [hg₀, hg₁]
          dsimp only [Option.isSome]
          rw [llbcLoansAt_eq_nil_of_giveBack_none ρ v₀ hg₀,
            llbcMutProjSlotsAt_eq_nil_of_giveBack_none ρ v₀ hg₀,
            List.nil_append, List.nil_append]
          exact ih₁ htm₁ hflat.2 (by simp [hg₁])
      | some d₀ =>
        cases hg₁ : LLBCSharp.giveBackDataTy? [ρ] τ₁ with
        | none =>
          dsimp only [ProjResMut, splitGiveBackDirectAndProj, llbcLoansAt, llbcMutProjSlotsAt]
          rw [hg₀, hg₁]
          dsimp only [Option.isSome]
          rw [llbcLoansAt_eq_nil_of_giveBack_none ρ v₁ hg₁,
            llbcMutProjSlotsAt_eq_nil_of_giveBack_none ρ v₁ hg₁,
            List.append_nil, List.append_nil]
          exact ih₀ htm₀ hflat.1 (by simp [hg₀])
        | some d₁ =>
          cases dv with
          | pair dv₀ dv₁ =>
            dsimp only [ProjResMut, splitGiveBackDirectAndProj, llbcLoansAt, llbcMutProjSlotsAt]
            rw [hg₀, hg₁]
            dsimp only [Option.isSome]
            iintro ⟨Hp₀, Hp₁⟩
            icases ih₀ htm₀ hflat.1 (by simp [hg₀]) $$ Hp₀ with
              ⟨%d₀_vals, %p₀_vals, ⟨%hsp₀, %hld₀, %hlp₀⟩, Hmut₀, Hc₀⟩
            icases ih₁ htm₁ hflat.2 (by simp [hg₁]) $$ Hp₁ with
              ⟨%d₁_vals, %p₁_vals, ⟨%hsp₁, %hld₁, %hlp₁⟩, Hmut₁, Hc₁⟩
            iexists (d₀_vals ++ d₁_vals), (p₀_vals ++ p₁_vals)
            isplitl []
            · ipureintro
              rw [hsp₀, hsp₁]
              simp [List.length_append, hld₀, hld₁, hlp₀, hlp₁]
            isplitl [Hmut₀ Hmut₁]
            · iapply (absMutLoanInputs_append_id hld₀); iframe Hmut₀ Hmut₁
            · iapply (concreteProjMut_append_id hlp₀); iframe Hc₀ Hc₁
          | _ =>
            dsimp only [ProjResMut]
            rw [hg₀, hg₁]
            iintro Hfalse; iexfalso; iexact Hfalse

/-- Per-region adaptation of `ConcreteAbsInterpProjG` on the `Ok` (`Left`) return path. -/
theorem concreteAbsInterpProjG_adaptOkBack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {ρ : LLBCSharp.RegionVar}
    {τ_R : LLBCSharp.Ty} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {borrowsOut : List (LLBC.Loan × LLBCSharp.Ty)}
    {projMutOut projShrOut : List (LLBCSharp.Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {okBack : LLBCSharp.BackClosure Eff} {pureShr : Bool}
    (htm : TyMatchesLLBC τ_R v_ret_llbc hv_ret)
    (hflat : τ_R.flatMut = Bool.true) :
    ConcreteAbsInterpProjG (GF := GF) γt E ρ
      (llbcLoansAt ρ τ_R v_ret_llbc)
      (llbcMutProjSlotsAt ρ τ_R v_ret_llbc)
      (adtShrSlotsAt ρ τ_R v_ret_llbc)
      borrowsOut projMutOut projShrOut
      shrIn shrOut okBack pureShr ⊢
    ConcreteAbsInterpProjG γt E ρ
      (llbcLoansAt ρ (.sum τ_R .unit) (.left v_ret_llbc .unit))
      (llbcMutProjSlotsAt ρ (.sum τ_R .unit) (.left v_ret_llbc .unit))
      (adtShrSlotsAt ρ (.sum τ_R .unit) (.left v_ret_llbc .unit))
      borrowsOut projMutOut projShrOut
      shrIn shrOut (adaptCatchUnwindFlatOkBack ρ τ_R okBack) pureShr := by
  cases hgb : LLBCSharp.giveBackDataTy? [ρ] τ_R with
  | none =>
    have hgb_sum : LLBCSharp.giveBackDataTy? [ρ] (.sum τ_R .unit) = none := by
      simp [LLBCSharp.giveBackDataTy?, hgb]
    have hl_cb : llbcLoansAt ρ τ_R v_ret_llbc = [] :=
      llbcLoansAt_eq_nil_of_giveBack_none ρ v_ret_llbc hgb
    have hm_cb : llbcMutProjSlotsAt ρ τ_R v_ret_llbc = [] :=
      llbcMutProjSlotsAt_eq_nil_of_giveBack_none ρ v_ret_llbc hgb
    have hm_cu : llbcMutProjSlotsAt ρ (.sum τ_R .unit) (.left v_ret_llbc .unit) = [] :=
      llbcMutProjSlotsAt_eq_nil_of_giveBack_none ρ _ hgb_sum
    dsimp only [adaptCatchUnwindFlatOkBack, llbcLoansAt, adtShrSlotsAt]
    rw [hgb, hl_cb, hm_cb, hm_cu]
  | some dty =>
    have hbor_r : τ_R.hasBorrows = Bool.true :=
      hasBorrows_true_of_giveBack_isSome (by rw [hgb]; rfl)
    have hbor_sum : (LLBCSharp.Ty.sum τ_R .unit).hasBorrows = Bool.true := by
      simp [LLBCSharp.Ty.hasBorrows, hbor_r]
    have hgb_sum : LLBCSharp.giveBackDataTy? [ρ] (.sum τ_R .unit) = some (.sum dty .unit) := by
      simp [LLBCSharp.giveBackDataTy?, hgb]
    have hm_cu : llbcMutProjSlotsAt ρ (.sum τ_R .unit) (.left v_ret_llbc .unit) =
        [(.sum τ_R .unit, .left v_ret_llbc .unit)] := by
      simp [llbcMutProjSlotsAt, hbor_sum, hgb_sum]
    dsimp only [ConcreteAbsInterpProjG, adtShrSlotsAt, llbcLoansAt]
    rw [hm_cu]
    iintro Hcb
    isplit
    · icases BI.and_elim_l $$ Hcb with Hpure
      iexact Hpure
    · icases BI.and_elim_r $$ Hcb with Hfull
      iintro %loanHVs %Φ_fail %Ψ %hlen Hwp ⟨_, Hpmut, Hsi, Hpsi⟩
      rcases loanHVs with _ | ⟨gb, _ | _⟩ <;> try (simp at hlen)
      irevert Hpmut
      dsimp only [List.length_nil, List.drop, concreteProjMut]
      iintro ⟨Hres_sum, -⟩
      cases gb with
      | inl dv_in =>
        irevert Hres_sum
        dsimp only [ProjResMut]
        rw [hgb_sum]
        dsimp only
        iintro Hres_sum
        icases (projResMut_splitGiveBackDirectAndProj htm hflat (by rw [hgb]; rfl)) $$ Hres_sum with
          ⟨%dirVals, %projVals, ⟨%hsplit, %hld, %hlp⟩, Hmut_cb, Hpmut_cb⟩
        irevert Hwp
        dsimp only [adaptCatchUnwindFlatOkBack]
        rw [hgb]
        dsimp only
        rw [hsplit]
        dsimp only
        iintro Hwp
        let cbHVs := dirVals ++ projVals
        have hlen_cb : cbHVs.length =
            (llbcLoansAt ρ τ_R v_ret_llbc).length + (llbcMutProjSlotsAt ρ τ_R v_ret_llbc).length := by
          simp [cbHVs, List.length_append, hld, hlp]
        have htake_cb : cbHVs.take (llbcLoansAt ρ τ_R v_ret_llbc).length = dirVals :=
          List.take_left' hld
        have hdrop_cb : cbHVs.drop (llbcLoansAt ρ τ_R v_ret_llbc).length = projVals :=
          List.drop_left' hld
        ihave Hbundle :
          (absMutLoanInputs (GF := GF) γt id (llbcLoansAt ρ τ_R v_ret_llbc)
              (cbHVs.take (llbcLoansAt ρ τ_R v_ret_llbc).length) ∗
            concreteProjMut γt ρ (llbcMutProjSlotsAt ρ τ_R v_ret_llbc)
              (cbHVs.drop (llbcLoansAt ρ τ_R v_ret_llbc).length) ∗
            rawShrTokBag γt shrIn ∗
            concreteProjShr γt ρ (adtShrSlotsAt ρ τ_R v_ret_llbc)) $$
          [Hmut_cb Hpmut_cb Hsi Hpsi]
        · rw [htake_cb, hdrop_cb]
          iframe Hmut_cb Hpmut_cb Hsi Hpsi
        iapply Hfull $$ %cbHVs %Φ_fail %Ψ %hlen_cb Hwp Hbundle
      | _ =>
        irevert Hres_sum
        dsimp only [ProjResMut]
        rw [hgb_sum]
        iintro Hres_sum
        iexfalso; iexact Hres_sum

/-- Per-region adaptation of `ConcreteAbsInterpProjG` on the `Err(())` (`Right`) panic-unwind path. -/
theorem concreteAbsInterpProjG_adaptPanicBack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} (ρ : LLBCSharp.RegionVar)
    (τ_R_llbc : LLBC.Ty)
    {borrowsOut : List (LLBC.Loan × LLBCSharp.Ty)}
    {projMutOut projShrOut : List (LLBCSharp.Ty × LLBC.Val)}
    {shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {panicBack : LLBCSharp.BackClosure Eff} {pureShr : Bool} :
    let τ_R := LLBCSharp.toSymbolicTy τ_R_llbc
    ConcreteAbsInterpProjG (GF := GF) γt E ρ
      [] [] []
      borrowsOut projMutOut projShrOut
      [] shrOut panicBack pureShr ⊢
    ConcreteAbsInterpProjG γt E ρ
      (llbcLoansAt ρ (.sum τ_R .unit) (.right (.lit .unit) τ_R_llbc))
      (llbcMutProjSlotsAt ρ (.sum τ_R .unit) (.right (.lit .unit) τ_R_llbc))
      (adtShrSlotsAt ρ (.sum τ_R .unit) (.right (.lit .unit) τ_R_llbc))
      borrowsOut projMutOut projShrOut
      [] shrOut (adaptCatchUnwindFlatPanicBack ρ τ_R panicBack) pureShr := by
  intro τ_R
  cases hgb : LLBCSharp.giveBackDataTy? [ρ] τ_R with
  | none =>
    have hgb_sum : LLBCSharp.giveBackDataTy? [ρ] (.sum τ_R .unit) = none := by
      simp [LLBCSharp.giveBackDataTy?, hgb]
    have hm_cu : llbcMutProjSlotsAt ρ (.sum τ_R .unit) (.right (.lit .unit) τ_R_llbc) = [] :=
      llbcMutProjSlotsAt_eq_nil_of_giveBack_none ρ _ hgb_sum
    dsimp only [adaptCatchUnwindFlatPanicBack, llbcLoansAt, adtShrSlotsAt]
    rw [hgb, hm_cu]
  | some dty =>
    have hbor_r : τ_R.hasBorrows = Bool.true :=
      hasBorrows_true_of_giveBack_isSome (by rw [hgb]; rfl)
    have hbor_sum : (LLBCSharp.Ty.sum τ_R .unit).hasBorrows = Bool.true := by
      simp [LLBCSharp.Ty.hasBorrows, hbor_r]
    have hgb_sum : LLBCSharp.giveBackDataTy? [ρ] (.sum τ_R .unit) = some (.sum dty .unit) := by
      simp [LLBCSharp.giveBackDataTy?, hgb]
    have hm_cu : llbcMutProjSlotsAt ρ (.sum τ_R .unit) (.right (.lit .unit) τ_R_llbc) =
        [(.sum τ_R .unit, .right (.lit .unit) τ_R_llbc)] := by
      simp [llbcMutProjSlotsAt, hbor_sum, hgb_sum]
    dsimp only [ConcreteAbsInterpProjG, adtShrSlotsAt, llbcLoansAt]
    rw [hm_cu]
    iintro Hcb
    isplit
    · icases BI.and_elim_l $$ Hcb with Hpure
      iexact Hpure
    · icases BI.and_elim_r $$ Hcb with Hfull
      iintro %loanHVs %Φ_fail %Ψ %hlen Hwp ⟨_, _, Hsi, Hpsi⟩
      rcases loanHVs with _ | ⟨gb, _ | _⟩ <;> try (simp at hlen)
      irevert Hwp
      dsimp only [adaptCatchUnwindFlatPanicBack]
      rw [hgb]
      dsimp only
      iintro Hwp
      ihave Hbundle :
        (absMutLoanInputs (GF := GF) γt id [] (([] : List DataVal).take ([] : List (LLBC.Loan × LLBCSharp.Ty)).length) ∗
          concreteProjMut γt ρ [] (([] : List DataVal).drop ([] : List (LLBC.Loan × LLBCSharp.Ty)).length) ∗
          rawShrTokBag γt [] ∗
          concreteProjShr γt ρ []) $$ [Hsi Hpsi]
      · dsimp only [List.length_nil, List.take, List.drop, absMutLoanInputs, concreteProjMut]
        iframe Hsi Hpsi
      iapply Hfull $$ %([] : List DataVal) %Φ_fail %Ψ %(rfl : ([] : List DataVal).length = 0 + 0)
        Hwp Hbundle

/-! ### List & Signature Helpers for Regime B Soundness -/

theorem zip_zipWith_self {α β γ : Type _} (f : α → β → γ) :
    ∀ (rs : List α) (bs : List β), bs.length = rs.length →
      rs.zip (List.zipWith f rs bs) = (rs.zip bs).map (fun p => (p.1, f p.1 p.2))
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | r :: rs, b :: bs, h => by
    simp [List.zipWith, zip_zipWith_self f rs bs (Nat.succ.inj h)]

@[simp] theorem adaptCatchUnwindFlatOkBacks_nil {Eff : LeanDev.ITree.Effect}
    (regions : List LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty) :
    adaptCatchUnwindFlatOkBacks (Eff := Eff) regions τ_R [] = [] := by
  cases regions <;> rfl

@[simp] theorem adaptCatchUnwindFlatPanicBacks_nil {Eff : LeanDev.ITree.Effect}
    (regions : List LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty) :
    adaptCatchUnwindFlatPanicBacks (Eff := Eff) regions τ_R [] = [] := by
  cases regions <;> rfl

theorem adaptCatchUnwindFlatOkBacks_length {Eff : LeanDev.ITree.Effect}
    {regions : List LLBCSharp.RegionVar} {τ_R : LLBCSharp.Ty}
    {bs : List (LLBCSharp.BackClosure Eff)} (h : bs.length = regions.length) :
    (adaptCatchUnwindFlatOkBacks regions τ_R bs).length = regions.length := by
  simp [adaptCatchUnwindFlatOkBacks, h]

theorem adaptCatchUnwindFlatPanicBacks_length {Eff : LeanDev.ITree.Effect}
    {regions : List LLBCSharp.RegionVar} {τ_R : LLBCSharp.Ty}
    {bs : List (LLBCSharp.BackClosure Eff)} (h : bs.length = regions.length) :
    (adaptCatchUnwindFlatPanicBacks regions τ_R bs).length = regions.length := by
  simp [adaptCatchUnwindFlatPanicBacks, h]

theorem adaptCatchUnwindFlatOkBacks_eq_self_of_hasMutBorrows_false {Eff : LeanDev.ITree.Effect}
    (τ_R : LLBCSharp.Ty) (hno : τ_R.hasMutBorrows = Bool.false) :
    ∀ (regions : List LLBCSharp.RegionVar) (bs : List (LLBCSharp.BackClosure Eff)),
      bs.length = regions.length →
      adaptCatchUnwindFlatOkBacks regions τ_R bs = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | ρ :: rs, b :: bs, h => by
    dsimp only [adaptCatchUnwindFlatOkBacks, List.zipWith, adaptCatchUnwindFlatOkBack]
    rw [giveBackDataTy?_eq_none_of_hasMutBorrows_false [ρ] hno]
    dsimp only
    congr 1
    exact adaptCatchUnwindFlatOkBacks_eq_self_of_hasMutBorrows_false τ_R hno rs bs (Nat.succ.inj h)

theorem adaptCatchUnwindFlatPanicBacks_eq_self_of_hasMutBorrows_false {Eff : LeanDev.ITree.Effect}
    (τ_R : LLBCSharp.Ty) (hno : τ_R.hasMutBorrows = Bool.false) :
    ∀ (regions : List LLBCSharp.RegionVar) (bs : List (LLBCSharp.BackClosure Eff)),
      bs.length = regions.length →
      adaptCatchUnwindFlatPanicBacks regions τ_R bs = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | ρ :: rs, b :: bs, h => by
    dsimp only [adaptCatchUnwindFlatPanicBacks, List.zipWith, adaptCatchUnwindFlatPanicBack]
    rw [giveBackDataTy?_eq_none_of_hasMutBorrows_false [ρ] hno]
    dsimp only
    congr 1
    exact adaptCatchUnwindFlatPanicBacks_eq_self_of_hasMutBorrows_false τ_R hno rs bs (Nat.succ.inj h)

theorem sum_unit_hasNonStaticMutBorrows_eq (τ : LLBCSharp.Ty) :
    (LLBCSharp.Ty.sum τ .unit).hasNonStaticMutBorrows = τ.hasNonStaticMutBorrows := by
  simp [LLBCSharp.Ty.hasNonStaticMutBorrows]

/-- Erase body-only fields of a `LLBCSharp.FunDecl`, leaving all signature-level queries
    definitionally unchanged. -/
abbrev eraseFunDeclBody (fd : LLBCSharp.FunDecl) : LLBCSharp.FunDecl :=
  { fd with locals := [], retVar := "_extern_ret", body := .panic }

theorem funDecl_sig_fields_of_erase {fd target : LLBCSharp.FunDecl}
    (h : eraseFunDeclBody fd = target) :
    fd.regions = target.regions ∧
    fd.params = target.params ∧
    fd.retTy = target.retTy ∧
    fd.emitBack = target.emitBack ∧
    fd.outlives = target.outlives ∧
    fd.remSlotTys = target.remSlotTys ∧
    fd.remEdgeSlotTys = target.remEdgeSlotTys :=
  ⟨show (eraseFunDeclBody fd).regions = target.regions from congrArg LLBCSharp.FunDecl.regions h,
   show (eraseFunDeclBody fd).params = target.params from congrArg LLBCSharp.FunDecl.params h,
   show (eraseFunDeclBody fd).retTy = target.retTy from congrArg LLBCSharp.FunDecl.retTy h,
   show (eraseFunDeclBody fd).emitBack = target.emitBack from congrArg LLBCSharp.FunDecl.emitBack h,
   show (eraseFunDeclBody fd).outlives = target.outlives from congrArg LLBCSharp.FunDecl.outlives h,
   show (eraseFunDeclBody fd).remSlotTys = target.remSlotTys from congrArg LLBCSharp.FunDecl.remSlotTys h,
   show (eraseFunDeclBody fd).remEdgeSlotTys = target.remEdgeSlotTys from congrArg LLBCSharp.FunDecl.remEdgeSlotTys h⟩

/-! ### Regime B Stage 1a Postcondition Transfer Lemmas -/

private theorem stage1a_ok_post_transfer {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {cbFd cuFd : LLBCSharp.FunDecl} {τ_R_llbc : LLBC.Ty}
    {arg_llbcs : List LLBC.Val}
    {shrArgs : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {Ψ_cu : LLBCSharp.FnOutcome Eff → IProp GF}
    (vs_ret : PL.PLVal)
    (hregs : cuFd.regions = cbFd.regions)
    (hparams_eq : cuFd.params = cbFd.params)
    (hret_cb : cbFd.retTy = LLBCSharp.toSymbolicTy τ_R_llbc)
    (hret_cu : cuFd.retTy = .sum (LLBCSharp.toSymbolicTy τ_R_llbc) .unit)
    (hemit : cuFd.emitBack = cbFd.emitBack)
    (hflat_r : (LLBCSharp.toSymbolicTy τ_R_llbc).flatMut = Bool.true)
    (hnc_r : (!(LLBCSharp.toSymbolicTy τ_R_llbc).containsRegion staticRegion) = Bool.true) :
    let τ_R := LLBCSharp.toSymbolicTy τ_R_llbc
    let Ψ_cb : LLBCSharp.FnOutcome Eff → IProp GF := fun
      | .inl (dv_ret, okBacks) =>
          iprop(|={E}=> Ψ_cu (.inl (.inl dv_ret, adaptCatchUnwindFlatOkBacks cbFd.regions τ_R okBacks)))
      | .inr panicBacks =>
          iprop(|={E}=> Ψ_cu (.inl (.inr (.lit .unit), adaptCatchUnwindFlatPanicBacks cbFd.regions τ_R panicBacks)))
    let hasMut_cb := cbFd.hasNonStaticMutSignature
    let hasMut_cu := cuFd.hasNonStaticMutSignature
    (∃ (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
        (backHVs : List (LLBCSharp.BackClosure Eff))
        (shrRets : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
      ⌜vs_ret.length = cbFd.retTy.sizeof ∧ v_ret_llbc.isLLBC = Bool.true ∧
        v_ret_llbc.hasOuterLoan = Bool.false ∧
        v_ret_llbc.sizeof = cbFd.retTy.sizeof ∧ TyMatchesLLBC cbFd.retTy v_ret_llbc hv_ret ∧
        backHVs.length = (if hasMut_cb then cbFd.regions.length else 0) ∧
        ShrTokMatch shrRets (llbcShrLeaves cbFd.retTy v_ret_llbc hv_ret)⌝ ∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret ∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
      (|={E}=> Ψ_cb (.inl (hv_ret, if hasMut_cb then backHVs else []))) ∗
      ([∗list] p ∈ cbFd.regions.zip (if hasMut_cb then backHVs else cbFd.regions.map fun _ => unitBackITreeNested),
        if cbFd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1
            (llbcLoansAt p.1 cbFd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 cbFd.retTy v_ret_llbc)
            (adtShrSlotsAt p.1 cbFd.retTy v_ret_llbc)
            (llbcBorrowsOutListAt p.1 cbFd.params arg_llbcs)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack)
        else
          ConcreteAbsInterpG γt E
            (llbcLoansAt p.1 cbFd.retTy v_ret_llbc)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack))) ⊢
    ⌜vs_ret.length = τ_R_llbc.sizeof⌝ ∗
    (∃ (v_cu_llbc : LLBC.Val) (hv_cu : DataVal)
        (cuBacks : List (LLBCSharp.BackClosure Eff))
        (shrRets : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
      ⌜(PL.Cell.false :: vs_ret).length = cuFd.retTy.sizeof ∧ v_cu_llbc.isLLBC = Bool.true ∧
        v_cu_llbc.hasOuterLoan = Bool.false ∧
        v_cu_llbc.sizeof = cuFd.retTy.sizeof ∧ TyMatchesLLBC cuFd.retTy v_cu_llbc hv_cu ∧
        cuBacks.length = (if hasMut_cu then cuFd.regions.length else 0) ∧
        ShrTokMatch shrRets (llbcShrLeaves cuFd.retTy v_cu_llbc hv_cu)⌝ ∗
      LLBC.Iris.ownVal γt v_cu_llbc (.false :: vs_ret) ∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
      (|={E}=> Ψ_cu (.inl (hv_cu, if hasMut_cu then cuBacks else []))) ∗
      ([∗list] p ∈ cuFd.regions.zip (if hasMut_cu then cuBacks else cuFd.regions.map fun _ => unitBackITreeNested),
        if cuFd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1
            (llbcLoansAt p.1 cuFd.retTy v_cu_llbc)
            (llbcMutProjSlotsAt p.1 cuFd.retTy v_cu_llbc)
            (adtShrSlotsAt p.1 cuFd.retTy v_cu_llbc)
            (llbcBorrowsOutListAt p.1 cuFd.params arg_llbcs)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cuFd.emitBack)
        else
          ConcreteAbsInterpG γt E
            (llbcLoansAt p.1 cuFd.retTy v_cu_llbc)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cuFd.emitBack))) := by
  intro τ_R Ψ_cb hasMut_cb hasMut_cu
  have hmut_eq : hasMut_cu = hasMut_cb := by
    dsimp only [hasMut_cu, hasMut_cb, LLBCSharp.FunDecl.hasNonStaticMutSignature]
    rw [hemit, hparams_eq, hret_cu, hret_cb, sum_unit_hasNonStaticMutBorrows_eq]
  iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets,
    ⟨%hlen_vs, %his_llbc, %hno_out, %hsz_v, %htm, %hlen_backs, %hshr_ret⟩,
    Hown_v, Hshr_ret, HΨ_cb, Habs_cb⟩
  have hlen_vs_llbc : vs_ret.length = τ_R_llbc.sizeof := by
    rw [hlen_vs, hret_cb, sizeof_toSymbolicTy]
  have htm_r : TyMatchesLLBC τ_R v_ret_llbc hv_ret := by rwa [hret_cb] at htm
  have hcu_sz : cuFd.retTy.sizeof = 1 + τ_R_llbc.sizeof := by
    rw [hret_cu]
    change (LLBCSharp.toSymbolicTy (LLBC.Ty.sum τ_R_llbc .unit)).sizeof = 1 + τ_R_llbc.sizeof
    rw [sizeof_toSymbolicTy, sum_unit_sizeof_eq]
  isplitl []
  · ipureintro; exact hlen_vs_llbc
  let cuBacks := if hasMut_cb then adaptCatchUnwindFlatOkBacks cbFd.regions τ_R backHVs else []
  iexists (.left v_ret_llbc .unit), (.inl hv_ret), cuBacks, shrRets
  isplitl []
  · ipureintro
    have h1 : (PL.Cell.false :: vs_ret).length = cuFd.retTy.sizeof := by
      simp only [List.length_cons, hlen_vs_llbc, hcu_sz]; omega
    have h2 : (LLBC.Val.left v_ret_llbc .unit).isLLBC = Bool.true := his_llbc
    have h3 : (LLBC.Val.left v_ret_llbc .unit).hasOuterLoan = Bool.false := hno_out
    have h4 : (LLBC.Val.left v_ret_llbc .unit).sizeof = cuFd.retTy.sizeof := by
      have hpos : 1 ≤ τ_R_llbc.sizeof := τ_R_llbc.sizeof_pos
      have hsz_v' : v_ret_llbc.sizeof = τ_R_llbc.sizeof := by
        rw [hsz_v, hret_cb, sizeof_toSymbolicTy]
      dsimp only [LLBC.Val.sizeof, LLBC.Ty.sizeof]
      rw [hsz_v', hcu_sz]; omega
    have h5 : TyMatchesLLBC cuFd.retTy (.left v_ret_llbc .unit) (.inl hv_ret) := by
      rw [hret_cu]; exact .left htm_r rfl
    have h6 : cuBacks.length = (if hasMut_cu then cuFd.regions.length else 0) := by
      rw [hmut_eq, hregs]
      cases hm : hasMut_cb with
      | true =>
        simp only [cuBacks, hm, ↓reduceIte] at hlen_backs ⊢
        exact adaptCatchUnwindFlatOkBacks_length hlen_backs
      | false => simp [cuBacks, hm]
    have h7 : ShrTokMatch shrRets (llbcShrLeaves cuFd.retTy (.left v_ret_llbc .unit) (.inl hv_ret)) := by
      rw [hret_cu]; dsimp only [llbcShrLeaves]; rwa [hret_cb] at hshr_ret
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  isplitl [Hown_v]
  · iapply ownVal_left_unit_of_ownVal $$ Hown_v
  iframe Hshr_ret
  isplitl [HΨ_cb]
  · rw [hmut_eq]
    have harg_eq : (if hasMut_cb then cuBacks else []) =
        adaptCatchUnwindFlatOkBacks cbFd.regions τ_R (if hasMut_cb then backHVs else []) := by
      cases hm : hasMut_cb <;> simp [cuBacks, hm]
    rw [harg_eq]
    irevert HΨ_cb
    dsimp only [Ψ_cb]
    iintro HΨ_cb
    imod HΨ_cb with HΨ; iexact HΨ
  · have hlist_eq :
        cuFd.regions.zip (if hasMut_cu then cuBacks else cuFd.regions.map fun _ => unitBackITreeNested) =
        (cbFd.regions.zip (if hasMut_cb then backHVs else cbFd.regions.map fun _ => unitBackITreeNested)).map
          (fun p => (p.1, adaptCatchUnwindFlatOkBack p.1 τ_R p.2)) := by
      rw [hregs, hmut_eq]
      cases hm : hasMut_cb with
      | true =>
        simp only [cuBacks, hm, ↓reduceIte] at hlen_backs ⊢
        exact zip_zipWith_self _ cbFd.regions backHVs hlen_backs
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hno_ns : τ_R.hasNonStaticMutBorrows = Bool.false := by
          have hf := ((LLBCSharp.FunDecl.hasNonStaticMutSignature_eq_false_iff cbFd).mp hm).2.2
          rwa [hret_cb] at hf
        have hno_mut : τ_R.hasMutBorrows = Bool.false := by
          rwa [← LLBCSharp.Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic hnc_r]
        have hlen_u : (cbFd.regions.map fun _ => (unitBackITreeNested : LLBCSharp.BackClosure Eff)).length =
            cbFd.regions.length := List.length_map _
        rw [← zip_zipWith_self (fun ρ b => adaptCatchUnwindFlatOkBack ρ τ_R b) _ _ hlen_u]
        congr 1
        exact (adaptCatchUnwindFlatOkBacks_eq_self_of_hasMutBorrows_false τ_R hno_mut _ _ hlen_u).symm
    rw [hlist_eq, BI.BigSepL.bigSepL_map]
    have hstep_ok : ∀ (k : Nat) (p : LLBCSharp.RegionVar × LLBCSharp.BackClosure Eff),
        (if cbFd.hasProjSig then
          ConcreteAbsInterpProjG (GF := GF) γt E p.1
            (llbcLoansAt p.1 cbFd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 cbFd.retTy v_ret_llbc)
            (adtShrSlotsAt p.1 cbFd.retTy v_ret_llbc)
            (llbcBorrowsOutListAt p.1 cbFd.params arg_llbcs)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack)
        else
          ConcreteAbsInterpG γt E
            (llbcLoansAt p.1 cbFd.retTy v_ret_llbc)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack)) ⊢
        (if cuFd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1
            (llbcLoansAt p.1 cuFd.retTy (.left v_ret_llbc .unit))
            (llbcMutProjSlotsAt p.1 cuFd.retTy (.left v_ret_llbc .unit))
            (adtShrSlotsAt p.1 cuFd.retTy (.left v_ret_llbc .unit))
            (llbcBorrowsOutListAt p.1 cuFd.params arg_llbcs)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs)
            (adaptCatchUnwindFlatOkBack p.1 τ_R p.2) (!cuFd.emitBack)
        else
          ConcreteAbsInterpG γt E
            (llbcLoansAt p.1 cuFd.retTy (.left v_ret_llbc .unit))
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs)
            (adaptCatchUnwindFlatOkBack p.1 τ_R p.2) (!cuFd.emitBack)) := by
      intro _ p
      iintro Hp
      icases (stage1a_absInterp_iff_projG γt E cbFd arg_llbcs v_ret_llbc shrRets shrArgs p.1 p.2).mp $$ Hp with Hp_proj
      iapply (stage1a_absInterp_iff_projG γt E cuFd arg_llbcs (.left v_ret_llbc .unit) shrRets shrArgs p.1
        (adaptCatchUnwindFlatOkBack p.1 τ_R p.2)).mpr
      rw [hparams_eq, hemit, hret_cu]
      irevert Hp_proj; rw [hret_cb]; iintro Hp_proj
      iapply (concreteAbsInterpProjG_adaptOkBack htm_r hflat_r) $$ Hp_proj
    iapply (BI.BigSepL.bigSepL_mono fun {k p} _ => hstep_ok k p) $$ Habs_cb

private theorem stage1a_panic_post_transfer {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {cbFd cuFd : LLBCSharp.FunDecl} {τ_R_llbc : LLBC.Ty}
    {arg_llbcs : List LLBC.Val}
    {shrArgs : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {Ψ_cu : LLBCSharp.FnOutcome Eff → IProp GF}
    (hregs : cuFd.regions = cbFd.regions)
    (hparams_eq : cuFd.params = cbFd.params)
    (hret_cb : cbFd.retTy = LLBCSharp.toSymbolicTy τ_R_llbc)
    (hret_cu : cuFd.retTy = .sum (LLBCSharp.toSymbolicTy τ_R_llbc) .unit)
    (hemit : cuFd.emitBack = cbFd.emitBack)
    (hnc_r : (!(LLBCSharp.toSymbolicTy τ_R_llbc).containsRegion staticRegion) = Bool.true) :
    let τ_R := LLBCSharp.toSymbolicTy τ_R_llbc
    let Ψ_cb : LLBCSharp.FnOutcome Eff → IProp GF := fun
      | .inl (dv_ret, okBacks) =>
          iprop(|={E}=> Ψ_cu (.inl (.inl dv_ret, adaptCatchUnwindFlatOkBacks cbFd.regions τ_R okBacks)))
      | .inr panicBacks =>
          iprop(|={E}=> Ψ_cu (.inl (.inr (.lit .unit), adaptCatchUnwindFlatPanicBacks cbFd.regions τ_R panicBacks)))
    let hasMut_cb := cbFd.hasNonStaticMutSignature
    let hasMut_cu := cuFd.hasNonStaticMutSignature
    (∃ (panicBacks : List (LLBCSharp.BackClosure Eff)),
      ⌜panicBacks.length = (if hasMut_cb then cbFd.regions.length else 0)⌝ ∗
      (|={E}=> Ψ_cb (.inr (if hasMut_cb then panicBacks else []))) ∗
      ([∗list] p ∈ cbFd.regions.zip (if hasMut_cb then panicBacks else cbFd.regions.map fun _ => unitBackITreeNested),
        if cbFd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1
            [] [] []
            (llbcBorrowsOutListAt p.1 cbFd.params arg_llbcs)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            [] (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack)
        else
          ConcreteAbsInterpG γt E
            []
            ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            [] (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack))) ⊢
    (∃ (v_cu_llbc : LLBC.Val) (hv_cu : DataVal)
        (cuBacks : List (LLBCSharp.BackClosure Eff))
        (shrRets : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
      ⌜(catchUnwindErrPLVal τ_R_llbc).length = cuFd.retTy.sizeof ∧ v_cu_llbc.isLLBC = Bool.true ∧
        v_cu_llbc.hasOuterLoan = Bool.false ∧
        v_cu_llbc.sizeof = cuFd.retTy.sizeof ∧ TyMatchesLLBC cuFd.retTy v_cu_llbc hv_cu ∧
        cuBacks.length = (if hasMut_cu then cuFd.regions.length else 0) ∧
        ShrTokMatch shrRets (llbcShrLeaves cuFd.retTy v_cu_llbc hv_cu)⌝ ∗
      LLBC.Iris.ownVal γt v_cu_llbc (catchUnwindErrPLVal τ_R_llbc) ∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
      (|={E}=> Ψ_cu (.inl (hv_cu, if hasMut_cu then cuBacks else []))) ∗
      ([∗list] p ∈ cuFd.regions.zip (if hasMut_cu then cuBacks else cuFd.regions.map fun _ => unitBackITreeNested),
        if cuFd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1
            (llbcLoansAt p.1 cuFd.retTy v_cu_llbc)
            (llbcMutProjSlotsAt p.1 cuFd.retTy v_cu_llbc)
            (adtShrSlotsAt p.1 cuFd.retTy v_cu_llbc)
            (llbcBorrowsOutListAt p.1 cuFd.params arg_llbcs)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cuFd.emitBack)
        else
          ConcreteAbsInterpG γt E
            (llbcLoansAt p.1 cuFd.retTy v_cu_llbc)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cuFd.emitBack))) := by
  intro τ_R Ψ_cb hasMut_cb hasMut_cu
  have hmut_eq : hasMut_cu = hasMut_cb := by
    dsimp only [hasMut_cu, hasMut_cb, LLBCSharp.FunDecl.hasNonStaticMutSignature]
    rw [hemit, hparams_eq, hret_cu, hret_cb, sum_unit_hasNonStaticMutBorrows_eq]
  iintro ⟨%panicBacks, %hlen_backs, HΨ_cb, Habs_cb⟩
  have hcu_sz : cuFd.retTy.sizeof = (LLBC.Ty.sum τ_R_llbc .unit).sizeof := by
    rw [hret_cu]
    change (LLBCSharp.toSymbolicTy (LLBC.Ty.sum τ_R_llbc .unit)).sizeof = _
    rw [sizeof_toSymbolicTy]
  let cuBacks := if hasMut_cb then adaptCatchUnwindFlatPanicBacks cbFd.regions τ_R panicBacks else []
  iexists (.right (.lit .unit) τ_R_llbc), (.inr (.lit .unit)), cuBacks, []
  isplitl []
  · ipureintro
    have h1 : (catchUnwindErrPLVal τ_R_llbc).length = cuFd.retTy.sizeof := by
      rw [catchUnwindErrPLVal_length, hcu_sz]
    have h4 : (LLBC.Val.right (.lit .unit) τ_R_llbc).sizeof = cuFd.retTy.sizeof := by
      rw [hcu_sz]; rfl
    have h5 : TyMatchesLLBC cuFd.retTy (.right (.lit .unit) τ_R_llbc) (.inr (.lit .unit)) := by
      rw [hret_cu]
      exact .right (.plain rfl .unit) (sizeof_toSymbolicTy τ_R_llbc).symm
    have h6 : cuBacks.length = (if hasMut_cu then cuFd.regions.length else 0) := by
      rw [hmut_eq, hregs]
      cases hm : hasMut_cb with
      | true =>
        simp only [cuBacks, hm, ↓reduceIte] at hlen_backs ⊢
        exact adaptCatchUnwindFlatPanicBacks_length hlen_backs
      | false => simp [cuBacks, hm]
    have h7 : ShrTokMatch [] (llbcShrLeaves cuFd.retTy (.right (.lit .unit) τ_R_llbc) (.inr (.lit .unit))) := by
      rw [hret_cu]; dsimp only [llbcShrLeaves]; exact ShrTokMatch.nil
    exact ⟨h1, rfl, rfl, h4, h5, h6, h7⟩
  isplitl []
  · iapply (ownVal_right_unit γt τ_R_llbc)
  isplitl []
  · dsimp only [List.map, rawShrTokBag]; itrivial
  isplitl [HΨ_cb]
  · rw [hmut_eq]
    have harg_eq : (if hasMut_cb then cuBacks else []) =
        adaptCatchUnwindFlatPanicBacks cbFd.regions τ_R (if hasMut_cb then panicBacks else []) := by
      cases hm : hasMut_cb <;> simp [cuBacks, hm]
    rw [harg_eq]
    irevert HΨ_cb
    dsimp only [Ψ_cb]
    iintro HΨ_cb
    imod HΨ_cb with HΨ; iexact HΨ
  · have hlist_eq :
        cuFd.regions.zip (if hasMut_cu then cuBacks else cuFd.regions.map fun _ => unitBackITreeNested) =
        (cbFd.regions.zip (if hasMut_cb then panicBacks else cbFd.regions.map fun _ => unitBackITreeNested)).map
          (fun p => (p.1, adaptCatchUnwindFlatPanicBack p.1 τ_R p.2)) := by
      rw [hregs, hmut_eq]
      cases hm : hasMut_cb with
      | true =>
        simp only [cuBacks, hm, ↓reduceIte] at hlen_backs ⊢
        exact zip_zipWith_self _ cbFd.regions panicBacks hlen_backs
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hno_ns : τ_R.hasNonStaticMutBorrows = Bool.false := by
          have hf := ((LLBCSharp.FunDecl.hasNonStaticMutSignature_eq_false_iff cbFd).mp hm).2.2
          rwa [hret_cb] at hf
        have hno_mut : τ_R.hasMutBorrows = Bool.false := by
          rwa [← LLBCSharp.Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic hnc_r]
        have hlen_u : (cbFd.regions.map fun _ => (unitBackITreeNested : LLBCSharp.BackClosure Eff)).length =
            cbFd.regions.length := List.length_map _
        rw [← zip_zipWith_self (fun ρ b => adaptCatchUnwindFlatPanicBack ρ τ_R b) _ _ hlen_u]
        congr 1
        exact (adaptCatchUnwindFlatPanicBacks_eq_self_of_hasMutBorrows_false τ_R hno_mut _ _ hlen_u).symm
    rw [hlist_eq, BI.BigSepL.bigSepL_map]
    have hstep_panic : ∀ (k : Nat) (p : LLBCSharp.RegionVar × LLBCSharp.BackClosure Eff),
        (if cbFd.hasProjSig then
          ConcreteAbsInterpProjG (GF := GF) γt E p.1
            [] [] []
            (llbcBorrowsOutListAt p.1 cbFd.params arg_llbcs)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            [] (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack)
        else
          ConcreteAbsInterpG γt E
            []
            ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            [] (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack)) ⊢
        (if cuFd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1
            (llbcLoansAt p.1 cuFd.retTy (.right (.lit .unit) τ_R_llbc))
            (llbcMutProjSlotsAt p.1 cuFd.retTy (.right (.lit .unit) τ_R_llbc))
            (adtShrSlotsAt p.1 cuFd.retTy (.right (.lit .unit) τ_R_llbc))
            (llbcBorrowsOutListAt p.1 cuFd.params arg_llbcs)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 []) (shrTokAt p.1 shrArgs)
            (adaptCatchUnwindFlatPanicBack p.1 τ_R p.2) (!cuFd.emitBack)
        else
          ConcreteAbsInterpG γt E
            (llbcLoansAt p.1 cuFd.retTy (.right (.lit .unit) τ_R_llbc))
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 []) (shrTokAt p.1 shrArgs)
            (adaptCatchUnwindFlatPanicBack p.1 τ_R p.2) (!cuFd.emitBack)) := by
      intro _ p
      iintro Hp
      icases (stage1a_absInterp_panic_iff_projG γt E cbFd arg_llbcs shrArgs p.1 p.2).mp $$ Hp with Hp_proj
      iapply (stage1a_absInterp_iff_projG γt E cuFd arg_llbcs (.right (.lit .unit) τ_R_llbc) [] shrArgs p.1
        (adaptCatchUnwindFlatPanicBack p.1 τ_R p.2)).mpr
      have hshr_nil : shrTokAt p.1 ([] : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) = [] := rfl
      rw [hparams_eq, hemit, hret_cu, hshr_nil]
      iapply (concreteAbsInterpProjG_adaptPanicBack p.1 τ_R_llbc) $$ Hp_proj
    iapply (BI.BigSepL.bigSepL_mono fun {k p} _ => hstep_panic k p) $$ Habs_cb

/-- Extract `vs.length = v.sizeof` non-destructively from `LLBC.Iris.ownVal γt v vs`. -/
theorem ownVal_extract_length {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : LLBC.Val} {vs : PL.PLVal} :
    LLBC.Iris.ownVal (GF := GF) γt v vs ⊢
      ⌜vs.length = v.sizeof⌝ ∗ LLBC.Iris.ownVal γt v vs := by
  unfold LLBC.Iris.ownVal
  iintro ⟨#Hc, Hno⟩
  ihave %hlen := LLBC.Iris.HasValConcretizes.length_eq $$ Hc
  isplitl []; · ipureintro; exact hlen
  iframe Hc Hno

/-! ### Regime B External Body Soundness (`ExternFnBodySound` & `ExternFnBodySoundNested`) -/

/-- Stage 1a flat external body soundness for `catchUnwindFlatRetExternFlat` (Regime B). -/
theorem catchUnwindFlatRetExternFlat_sound {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProg Eff)
    {cbSig : LLBC.FunSig} {cbFd : LLBCSharp.FunDecl} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hcb_fd : lp.toSymbolicProg.findFun? cbSig.name = some cbFd)
    (hcb_stub : eraseFunDeclBody cbFd = cbSig.toSymbolicStub := by rfl)
    (hcb_sem : lp.fnEnv cbSig.name = some cb_sem)
    (hcu_sem : lp.fnEnv name = some (catchUnwindFlatRetExternFlat cbSig cb_sem name).fSem)
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hret_ok : CatchUnwindFlatRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    ExternFnBodySound st MSpecs lp (catchUnwindFlatRetExternFlat cbSig cb_sem name) := by
  apply externFnBodySound_of_fSem hcu_sem
  intro _ γt E hsub i _ hfd_eq hlen_llbcs hlen_hvs htm_args hshr_args
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  obtain ⟨hcb_regs, hcb_params, hcb_ret, hcb_emit, _, _, _⟩ := funDecl_sig_fields_of_erase hcb_stub
  simp only [CatchUnwindFlatRetOk, Bool.and_eq_true] at hret_ok
  obtain ⟨⟨⟨⟨hflat_r, _⟩, _⟩, _⟩, hnc_r⟩ := hret_ok
  have hparams_sym : (catchUnwindFlatRetExternFlat cbSig cb_sem name).sig.toSymbolicStub.params =
      [(envVar, LLBCSharp.toSymbolicTy τ_Env)] := by
    simp [catchUnwindFlatRetExternFlat, catchUnwindSig, LLBC.FunSig.toSymbolicStub, hparams]
  have hcb_params_eq : cbFd.params = [(envVar, LLBCSharp.toSymbolicTy τ_Env)] := by
    simpa [LLBC.FunSig.toSymbolicStub, hparams] using hcb_params
  have hcu_params_eq : i.fd.params = cbFd.params := by
    rw [hfd_eq, hparams_sym, hcb_params_eq]
  have hcu_regs_eq : i.fd.regions = cbFd.regions := by
    rw [hfd_eq, hcb_regs]; rfl
  have hcu_emit_eq : i.fd.emitBack = cbFd.emitBack := by
    rw [hfd_eq, hcb_emit]; rfl
  have hcb_ret_eq : cbFd.retTy = LLBCSharp.toSymbolicTy cbSig.retTy := hcb_ret
  have hcu_ret_eq : i.fd.retTy = .sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit := by
    rw [hfd_eq]; rfl
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hfd_eq, hparams_sym] at h; simpa using h
  have hlen_llbcs' : i.arg_llbcs.length = 1 := by
    simpa [catchUnwindFlatRetExternFlat, hparams] using hlen_llbcs
  have hlen_hvs' : i.arg_hvs.length = 1 := by
    simpa [catchUnwindFlatRetExternFlat, hparams] using hlen_hvs
  rcases hpls : i.arg_pls with _ | ⟨vs_env, _ | _⟩ <;> rw [hpls] at hlen_pls <;> try cases hlen_pls
  rcases hllbcs : i.arg_llbcs with _ | ⟨v_env, _ | _⟩ <;> rw [hllbcs] at hlen_llbcs' <;> try cases hlen_llbcs'
  rcases hhvs : i.arg_hvs with _ | ⟨hv_env, _ | _⟩ <;> rw [hhvs] at hlen_hvs' <;> try cases hlen_hvs'
  rw [hparams_sym, hllbcs, hhvs] at htm_args hshr_args
  cases htm_args with
  | cons htm_env _ =>
    let τ_R := LLBCSharp.toSymbolicTy cbSig.retTy
    let idx_cb : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg :=
      { fnName := cbSig.name
        fd := cbFd
        hfd := hcb_fd
        arg_pls := [vs_env]
        arg_llbcs := [v_env]
        arg_hvs := [hv_env]
        shrArgs := i.shrArgs
        hlen_pls := by rw [hcb_params_eq]; rfl
        Φ_fail := i.Φ_fail
        Ψ_itree := fun
          | .inl (dv_ret, okBacks) =>
              iprop(|={E}=> i.Ψ_itree (.inl (.inl dv_ret, adaptCatchUnwindFlatOkBacks cbFd.regions τ_R okBacks)))
          | .inr panicBacks =>
              iprop(|={E}=> i.Ψ_itree (.inl (.inr (.lit .unit), adaptCatchUnwindFlatPanicBacks cbFd.regions τ_R panicBacks))) }
    iintro #Hprog #HAll Hargs_own Hshr_bag Hwp
      %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
    dsimp only [catchUnwindFlatRetExternFlat, catchUnwindPLDecl, List.length] at hlb
    rcases paramBlocks with _ | ⟨b_env, _ | _⟩ <;> try cases hpb
    rcases localBlocks' with _ | ⟨b_tmp, _ | _⟩ <;> try cases hlb
    have henv_ty : callbackEnvTy cbSig = τ_Env := callbackEnvTy_of_params hparams
    dsimp only [catchUnwindFlatRetExternFlat] at hlu ⊢
    rw [henv_ty] at hlu ⊢
    iintro Hret_sz Hret_sl Hblocks
    irevert Hblocks
    dsimp only [catchUnwindPLDecl, List.zip, List.zipWith, List.map, List.cons_append, List.nil_append]
    iintro Hblocks
    have henv_lu : calleeEnv "env" = some b_env := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "env"
    have htmp_lu : calleeEnv "_tmp" = some b_tmp := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "_tmp"
    have hret_lu : calleeEnv "_ret" = some retBlock := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "_ret"
    icases Hargs_own with ⟨⟨%his_env, Hown_env⟩, -⟩
    icases ownVal_extract_length $$ Hown_env with ⟨%hlen_vs_v, Hown_env⟩
    have hlen_vs_env : vs_env.length = τ_Env.sizeof :=
      hlen_vs_v.trans (htm_env.sizeof_eq.trans (sizeof_toSymbolicTy τ_Env))
    ihave HProg := HAll $$ %γt %E %hsub
    iunfold LLBCSharp.IrisWP.ProgFnSpecs at HProg
    iunfold LLBC.Iris.LAllFnSpecs at HProg
    iunfold LLBC.Iris.LWP at HProg
    ihave Hcb_call :
      (LLBC.Iris.LLBCThread γt -∗
        WP (PL.Iris.Expr.call cbSig.name [PL.Iris.Expr.val (.val vs_env)]) @ st; E
          {{ w_call, LLBC.Iris.LLBCThread γt ∗
              LLBCSharp.IrisWP.funSpecPost γt E idx_cb w_call }}) $$
      [Hown_env Hshr_bag Hwp]
    · iintro Hth
      ihave Hc := HProg $$ %idx_cb [Hown_env Hshr_bag Hwp] Hth
      · unfold LLBCSharp.IrisWP.funSpecPre
        iexists cb_sem
        isplitl []
        · ipureintro
          refine ⟨hcb_sem, by rw [hcb_params_eq]; rfl, by rw [hcb_params_eq]; rfl, ?_, ?_⟩
          · dsimp only [idx_cb]; rw [hcb_params_eq]; exact .cons htm_env .nil
          · dsimp only [idx_cb]; rw [hcb_params_eq]; exact hshr_args
        isplitl [Hown_env]
        · dsimp only [idx_cb, List.zip, List.zipWith]
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hown_env]
          · isplitl []; · ipureintro; exact his_env
            · iexact Hown_env
          · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
        iframe Hshr_bag
        iintro !>
        irevert Hwp
        dsimp only [catchUnwindFlatRetExternFlat, catchUnwindFlatRetSem, idx_cb]
        rw [show cbSig.regions = cbFd.regions from hcb_regs.symm]
        erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
        have hcont_eq :
            (fun out : LLBCSharp.FnOutcome Eff =>
              LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail
                (match out with
                | .inl (dv_ret, okBacks) =>
                    .ret (.inl (.inl dv_ret, adaptCatchUnwindFlatOkBacks cbFd.regions τ_R okBacks))
                | .inr panicBacks =>
                    .ret (.inl (.inr (.lit .unit), adaptCatchUnwindFlatPanicBacks cbFd.regions τ_R panicBacks)))
                i.Ψ_itree) =
            idx_cb.Ψ_itree := by
          funext out
          cases out with
          | inl p => rcases p with ⟨dv_ret, okBacks⟩; exact LeanDev.ITree.Iris.wpWithFail_ret _ _
          | inr panicBacks => exact LeanDev.ITree.Iris.wpWithFail_ret _ _
        rw [hcont_eq]
        iintro Hwp; iexact Hwp
      irevert Hc
      dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs, idx_cb,
        PL.Iris.EctxItem.valExprs, List.map]
      iintro Hc; iexact Hc
    iapply (wp_catch_unwind_pl_body (LLBCSharp.IrisWP.funSpecPost γt E idx_cb)
      hlen_vs_env henv_lu htmp_lu hret_lu)
      $$ Hret_sz Hret_sl Hblocks Hcb_call [] [] [] []
    · iintro %vs_ret Hcb_ok
      irevert Hcb_ok
      dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
      rw [show (unitBackITree : LLBCSharp.BackClosure Eff) = unitBackITreeNested from rfl, hllbcs]
      iintro Hcb_ok
      iapply (stage1a_ok_post_transfer (Ψ_cu := i.Ψ_itree) vs_ret
        hcu_regs_eq hcu_params_eq hcb_ret_eq hcu_ret_eq hcu_emit_eq hflat_r hnc_r) $$ Hcb_ok
    · iintro Hcb_panic
      irevert Hcb_panic
      dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
      rw [show (unitBackITree : LLBCSharp.BackClosure Eff) = unitBackITreeNested from rfl, hllbcs]
      iintro Hcb_panic
      iapply (stage1a_panic_post_transfer (Ψ_cu := i.Ψ_itree)
        hcu_regs_eq hcu_params_eq hcb_ret_eq hcu_ret_eq hcu_emit_eq hnc_r) $$ Hcb_panic
    · iintro Hcb_ab
      irevert Hcb_ab
      dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
      iintro Hcb_ab; iexact Hcb_ab
    · iintro %eff ⟨%hp, %ha⟩
      cases eff <;> first | contradiction | (dsimp only [LLBCSharp.IrisWP.funSpecPost]; iintro H; iexact H)

/-- Convenience `_of_mem` wrapper for `catchUnwindFlatRetExternFlat_sound`. -/
theorem catchUnwindFlatRetExternFlat_sound_of_mem {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProg Eff)
    {cbSig : LLBC.FunSig} {cbFd : LLBCSharp.FunDecl} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hnd_ext : (lp.externFuns.map (·.sig.name)).Nodup)
    (hmem : catchUnwindFlatRetExternFlat cbSig cb_sem name ∈ lp.externFuns)
    (hcb_fd : lp.toSymbolicProg.findFun? cbSig.name = some cbFd)
    (hcb_stub : eraseFunDeclBody cbFd = cbSig.toSymbolicStub := by rfl)
    (hcb_sem : lp.fnEnv cbSig.name = some cb_sem)
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hret_ok : CatchUnwindFlatRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    ExternFnBodySound st MSpecs lp (catchUnwindFlatRetExternFlat cbSig cb_sem name) :=
  catchUnwindFlatRetExternFlat_sound st MSpecs lp cb_sem name hcb_fd hcb_stub hcb_sem
    (lp.fnEnv_extern hnd_ext hmem) hparams hret_ok

/-- Stage 1b/2b `ExternFnBodySoundNested` for `catchUnwindFlatRetExtern` (Regime B):
    allows linking Regime B `catch_unwind` into any `LinkedProgNested Eff` alongside arbitrary
    Stage 1b/2b functions! -/
theorem catchUnwindFlatRetExtern_sound {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProgNested Eff)
    {cbSig : LLBC.FunSig} {cbFd : LLBCSharp.FunDecl} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hcb_fd : lp.toSymbolicProg.findFun? cbSig.name = some cbFd)
    (hcb_stub : eraseFunDeclBody cbFd = ExternFunNested.stubOfSig cbSig := by rfl)
    (hcb_sem : lp.fnEnv cbSig.name = some cb_sem)
    (hcu_sem : lp.fnEnv name = some (catchUnwindFlatRetExtern cbSig cb_sem name).fSem)
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hcb_flat : cbSig.toSymbolicStub.nestedInnerRegions = [] := by decide)
    (hcb_static : cbSig.toSymbolicStub.regionsStaticWF = Bool.true := by decide)
    (hcb_self : LLBCSharp.hasSelfNestedMut cbSig.toSymbolicStub.params cbSig.toSymbolicStub.retTy =
      Bool.false := by decide)
    (hcb_outl : cbSig.outlives = [] := by decide)
    (hret_ok : CatchUnwindFlatRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    ExternFnBodySoundNested st MSpecs lp (catchUnwindFlatRetExtern cbSig cb_sem name) := by
  let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  intro γt E hsub i hfn_eq hfd_eq
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  have hflat_ef := catchUnwindFlatRetExternFlat_isFlatWF cb_sem name
    hcb_flat hcb_static hcb_self hcb_outl hret_ok
  have hcu_1a_stub : (catchUnwindFlatRetExternFlat cbSig cb_sem name).sig.toSymbolicStub.isStage1aFlatSig =
      Bool.true :=
    ExternFun.isStage1aFlatSig_of_isFlatWF hflat_ef
  have hcu_stub_eq : (catchUnwindFlatRetExtern cbSig cb_sem name).toSymbolicStub =
      (catchUnwindFlatRetExternFlat cbSig cb_sem name).sig.toSymbolicStub :=
    ExternFun.toNested_toSymbolicStub_of_isStage1aFlatSig hcu_1a_stub
  have hcu_1a : i.fd.isStage1aFlatSig = Bool.true := by
    rw [hfd_eq, hcu_stub_eq]; exact hcu_1a_stub
  have hcb_1a_stub : cbSig.toSymbolicStub.isStage1aFlatSig = Bool.true :=
    LLBCSharp.IrisWP.isStage1aFlatSig_of_nestedInnerRegions_nil hcb_flat hcb_static hcb_self hcb_outl
  obtain ⟨hcb_regs, hcb_params, hcb_ret, hcb_emit, hcb_outl_fd, _, _⟩ :=
    funDecl_sig_fields_of_erase hcb_stub
  have hcb_1a : cbFd.isStage1aFlatSig = Bool.true := by
    dsimp only [LLBCSharp.FunDecl.isStage1aFlatSig, LLBCSharp.FunDecl.nestedInnerRegionsDag]
      at hcb_1a_stub ⊢
    rw [hcb_regs, hcb_params, hcb_ret, hcb_outl_fd]
    exact hcb_1a_stub
  simp only [CatchUnwindFlatRetOk, Bool.and_eq_true] at hret_ok
  obtain ⟨⟨⟨⟨hflat_r, _⟩, _⟩, _⟩, hnc_r⟩ := hret_ok
  have hparams_sym : i.fd.params = [(envVar, LLBCSharp.toSymbolicTy τ_Env)] := by
    rw [hfd_eq, hcu_stub_eq]
    simp [catchUnwindFlatRetExternFlat, catchUnwindSig, LLBC.FunSig.toSymbolicStub, hparams]
  have hcb_params_eq : cbFd.params = [(envVar, LLBCSharp.toSymbolicTy τ_Env)] := by
    simpa [ExternFunNested.stubOfSig, LLBC.FunSig.toSymbolicStub, hparams] using hcb_params
  have hcu_params_eq : i.fd.params = cbFd.params := hparams_sym.trans hcb_params_eq.symm
  have hcu_regs_eq : i.fd.regions = cbFd.regions := by
    rw [hfd_eq, hcu_stub_eq, hcb_regs]; rfl
  have hcu_emit_eq : i.fd.emitBack = cbFd.emitBack := by
    rw [hfd_eq, hcu_stub_eq, hcb_emit]; rfl
  have hcb_ret_eq : cbFd.retTy = LLBCSharp.toSymbolicTy cbSig.retTy := hcb_ret
  have hcu_ret_eq : i.fd.retTy = .sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit := by
    rw [hfd_eq, hcu_stub_eq]; rfl
  iintro #Hprog #HAll Hpre
  iunfold LLBCSharp.IrisWP.funSpecPreBodyNested at Hpre
  icases Hpre with ⟨%f_sem, ⟨%hf_sem, %hlen_llbcs, %hlen_hvs, -, %htm_args, %hshr_args⟩,
    Hargs_own, Hshr_bag, Hwp⟩
  rw [hfn_eq] at hf_sem
  dsimp only [catchUnwindFlatRetExtern, ExternFun.toNested, catchUnwindFlatRetExternFlat,
    catchUnwindSig] at hf_sem
  rw [hcu_sem] at hf_sem; injection hf_sem with hf_eq; subst hf_eq
  simp only [hcu_1a, ↓reduceIte] at htm_args hshr_args
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hparams_sym] at h; simpa using h
  have hlen_llbcs' : i.arg_llbcs.length = 1 := by rw [hparams_sym] at hlen_llbcs; simpa using hlen_llbcs
  have hlen_hvs' : i.arg_hvs.length = 1 := by rw [hparams_sym] at hlen_hvs; simpa using hlen_hvs
  rcases hpls : i.arg_pls with _ | ⟨vs_env, _ | _⟩ <;> rw [hpls] at hlen_pls <;> try cases hlen_pls
  rcases hllbcs : i.arg_llbcs with _ | ⟨v_env, _ | _⟩ <;> rw [hllbcs] at hlen_llbcs' <;> try cases hlen_llbcs'
  rcases hhvs : i.arg_hvs with _ | ⟨hv_env, _ | _⟩ <;> rw [hhvs] at hlen_hvs' <;> try cases hlen_hvs'
  rw [hparams_sym, hllbcs, hhvs] at htm_args hshr_args
  cases htm_args with
  | cons htm_env _ =>
    let τ_R := LLBCSharp.toSymbolicTy cbSig.retTy
    let idx_cb : LLBCSharp.IrisWP.FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg :=
      { fnName := cbSig.name
        fd := cbFd
        hfd := hcb_fd
        arg_pls := [vs_env]
        arg_llbcs := [v_env]
        arg_hvs := [hv_env]
        shrArgs := i.shrArgs
        hlen_pls := by rw [hcb_params_eq]; rfl
        Φ_fail := i.Φ_fail
        Ψ_itree := fun
          | .inl (dv_ret, okBacks) =>
              iprop(|={E}=> i.Ψ_itree (.inl (.inl dv_ret, adaptCatchUnwindFlatOkBacks cbFd.regions τ_R okBacks)))
          | .inr panicBacks =>
              iprop(|={E}=> i.Ψ_itree (.inl (.inr (.lit .unit), adaptCatchUnwindFlatPanicBacks cbFd.regions τ_R panicBacks))) }
    iintro %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
    dsimp only [catchUnwindFlatRetExtern, ExternFun.toNested, catchUnwindFlatRetExternFlat,
      catchUnwindPLDecl, List.length] at hlb
    rcases paramBlocks with _ | ⟨b_env, _ | _⟩ <;> try cases hpb
    rcases localBlocks' with _ | ⟨b_tmp, _ | _⟩ <;> try cases hlb
    have henv_ty : callbackEnvTy cbSig = τ_Env := callbackEnvTy_of_params hparams
    dsimp only [catchUnwindFlatRetExtern, ExternFun.toNested, catchUnwindFlatRetExternFlat]
      at hlu ⊢
    rw [henv_ty] at hlu ⊢
    iintro Hret_sz Hret_sl Hblocks
    irevert Hblocks
    dsimp only [catchUnwindPLDecl, List.zip, List.zipWith, List.map, List.cons_append, List.nil_append]
    iintro Hblocks
    have henv_lu : calleeEnv "env" = some b_env := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "env"
    have htmp_lu : calleeEnv "_tmp" = some b_tmp := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "_tmp"
    have hret_lu : calleeEnv "_ret" = some retBlock := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "_ret"
    icases Hargs_own with ⟨⟨%his_env, Hown_env⟩, -⟩
    icases ownVal_extract_length $$ Hown_env with ⟨%hlen_vs_v, Hown_env⟩
    have hlen_vs_env : vs_env.length = τ_Env.sizeof :=
      hlen_vs_v.trans (htm_env.sizeof_eq.trans (sizeof_toSymbolicTy τ_Env))
    ihave HProg := HAll $$ %γt %E %hsub
    iunfold LLBCSharp.IrisWP.ProgFnSpecsNested at HProg
    iunfold LLBC.Iris.LAllFnSpecs at HProg
    iunfold LLBC.Iris.LWP at HProg
    ihave Hcb_call :
      (LLBC.Iris.LLBCThread γt -∗
        WP (PL.Iris.Expr.call cbSig.name [PL.Iris.Expr.val (.val vs_env)]) @ st; E
          {{ w_call, LLBC.Iris.LLBCThread γt ∗
              LLBCSharp.IrisWP.funSpecPostNested γt E idx_cb w_call }}) $$
      [Hown_env Hshr_bag Hwp]
    · iintro Hth
      ihave Hc := HProg $$ %idx_cb [Hown_env Hshr_bag Hwp] Hth
      · unfold LLBCSharp.IrisWP.funSpecPreNested
        iexists cb_sem
        isplitl []
        · ipureintro
          dsimp only [idx_cb]
          simp only [hcb_1a, ↓reduceIte]
          refine ⟨hcb_sem, by rw [hcb_params_eq]; rfl, by rw [hcb_params_eq]; rfl, trivial, ?_, ?_⟩
          · rw [hcb_params_eq]; exact .cons htm_env .nil
          · rw [hcb_params_eq]; exact hshr_args
        isplitl [Hown_env]
        · dsimp only [idx_cb, List.zip, List.zipWith]
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hown_env]
          · isplitl []; · ipureintro; exact his_env
            · iexact Hown_env
          · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
        iframe Hshr_bag
        iintro !>
        irevert Hwp
        dsimp only [LeanDev.ITree.Iris.wpMWithFail, catchUnwindFlatRetExtern,
          ExternFun.toNested, catchUnwindFlatRetExternFlat, catchUnwindFlatRetSem, idx_cb]
        rw [show cbSig.regions = cbFd.regions from hcb_regs.symm]
        erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
        have hcont_eq :
            (fun out : LLBCSharp.FnOutcome Eff =>
              LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail
                (match out with
                | .inl (dv_ret, okBacks) =>
                    .ret (.inl (.inl dv_ret, adaptCatchUnwindFlatOkBacks cbFd.regions τ_R okBacks))
                | .inr panicBacks =>
                    .ret (.inl (.inr (.lit .unit), adaptCatchUnwindFlatPanicBacks cbFd.regions τ_R panicBacks)))
                i.Ψ_itree) =
            idx_cb.Ψ_itree := by
          funext out
          cases out with
          | inl p => rcases p with ⟨dv_ret, okBacks⟩; exact LeanDev.ITree.Iris.wpWithFail_ret _ _
          | inr panicBacks => exact LeanDev.ITree.Iris.wpWithFail_ret _ _
        rw [hcont_eq]
        iintro Hwp; iexact Hwp
      irevert Hc
      dsimp only [LLBCSharp.IrisWP.funSpecFnNested, LLBCSharp.IrisWP.funSpecArgsNested, idx_cb,
        PL.Iris.EctxItem.valExprs, List.map]
      iintro Hc; iexact Hc
    iapply (wp_catch_unwind_pl_body (LLBCSharp.IrisWP.funSpecPostNested γt E idx_cb)
      hlen_vs_env henv_lu htmp_lu hret_lu)
      $$ Hret_sz Hret_sl Hblocks Hcb_call [] [] [] []
    · iintro %vs_ret Hcb_ok
      irevert Hcb_ok
      dsimp only [LLBCSharp.IrisWP.funSpecPostNested, idx_cb]
      simp only [hcb_1a, hcu_1a, ↓reduceIte]
      rw [hllbcs]
      iintro Hcb_ok
      iapply (stage1a_ok_post_transfer vs_ret hcu_regs_eq hcu_params_eq hcb_ret_eq hcu_ret_eq
        hcu_emit_eq hflat_r hnc_r) $$ Hcb_ok
    · iintro Hcb_panic
      irevert Hcb_panic
      dsimp only [LLBCSharp.IrisWP.funSpecPostNested, idx_cb]
      simp only [hcb_1a, hcu_1a, ↓reduceIte]
      rw [hllbcs]
      iintro Hcb_panic
      iapply (stage1a_panic_post_transfer hcu_regs_eq hcu_params_eq hcb_ret_eq hcu_ret_eq
        hcu_emit_eq hnc_r) $$ Hcb_panic
    · iintro Hcb_ab
      irevert Hcb_ab
      dsimp only [LLBCSharp.IrisWP.funSpecPostNested, idx_cb]
      iintro Hcb_ab; iexact Hcb_ab
    · iintro %eff ⟨%hp, %ha⟩
      cases eff <;> first | contradiction | (dsimp only [LLBCSharp.IrisWP.funSpecPostNested]; iintro H; iexact H)

/-- Convenience `_of_mem` wrapper for `catchUnwindFlatRetExtern_sound`. -/
theorem catchUnwindFlatRetExtern_sound_of_mem {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProgNested Eff)
    {cbSig : LLBC.FunSig} {cbFd : LLBCSharp.FunDecl} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hnd_ext : (lp.externFuns.map (·.sig.name)).Nodup)
    (hmem : catchUnwindFlatRetExtern cbSig cb_sem name ∈ lp.externFuns)
    (hcb_fd : lp.toSymbolicProg.findFun? cbSig.name = some cbFd)
    (hcb_stub : eraseFunDeclBody cbFd = ExternFunNested.stubOfSig cbSig := by rfl)
    (hcb_sem : lp.fnEnv cbSig.name = some cb_sem)
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hcb_flat : cbSig.toSymbolicStub.nestedInnerRegions = [] := by decide)
    (hcb_static : cbSig.toSymbolicStub.regionsStaticWF = Bool.true := by decide)
    (hcb_self : LLBCSharp.hasSelfNestedMut cbSig.toSymbolicStub.params cbSig.toSymbolicStub.retTy =
      Bool.false := by decide)
    (hcb_outl : cbSig.outlives = [] := by decide)
    (hret_ok : CatchUnwindFlatRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    ExternFnBodySoundNested st MSpecs lp (catchUnwindFlatRetExtern cbSig cb_sem name) :=
  catchUnwindFlatRetExtern_sound st MSpecs lp cb_sem name hcb_fd hcb_stub hcb_sem
    (lp.fnEnv_extern hnd_ext hmem) hparams hcb_flat hcb_static hcb_self hcb_outl hret_ok

/-! ## Section 3: High-Level `ITree.Iris` WP Evaluation Helpers for Regime B (`catchUnwindFlatRetSem`) -/

theorem wpWithFail_catchUnwindFlatRetSem_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (regions : List LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty)
    (cb_sem : LLBCSharp.FnSem Eff) (argVals : List DataVal)
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (catchUnwindFlatRetSem regions τ_R cb_sem argVals) Ψ =
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (cb_sem argVals)
      (fun
        | .inl (dv_ret, okBacks) =>
            iprop(|={M}=> Ψ (.inl (.inl dv_ret, adaptCatchUnwindFlatOkBacks regions τ_R okBacks)))
        | .inr panicBacks =>
            iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), adaptCatchUnwindFlatPanicBacks regions τ_R panicBacks)))) := by
  dsimp only [catchUnwindFlatRetSem]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  congr 1
  funext out
  cases out with
  | inl p => rcases p with ⟨dv_ret, okBacks⟩; exact LeanDev.ITree.Iris.wpWithFail_ret _ _
  | inr panicBacks => exact LeanDev.ITree.Iris.wpWithFail_ret _ _

theorem wpWithFail_catchUnwindFlatRetSem {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (regions : List LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty)
    (cb_sem : LLBCSharp.FnSem Eff) (argVals : List DataVal)
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (cb_sem argVals)
      (fun
        | .inl (dv_ret, okBacks) =>
            iprop(|={M}=> Ψ (.inl (.inl dv_ret, adaptCatchUnwindFlatOkBacks regions τ_R okBacks)))
        | .inr panicBacks =>
            iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), adaptCatchUnwindFlatPanicBacks regions τ_R panicBacks)))) ⊢
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (catchUnwindFlatRetSem regions τ_R cb_sem argVals) Ψ := by
  rw [wpWithFail_catchUnwindFlatRetSem_eq]

theorem wpWith_catchUnwindFlatRetSem {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_panic : IProp GF)
    (regions : List LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty)
    (cb_sem : LLBCSharp.FnSem Eff) (argVals : List DataVal)
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic
      (cb_sem argVals)
      (fun
        | .inl (dv_ret, okBacks) =>
            iprop(|={M}=> Ψ (.inl (.inl dv_ret, adaptCatchUnwindFlatOkBacks regions τ_R okBacks)))
        | .inr panicBacks =>
            iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), adaptCatchUnwindFlatPanicBacks regions τ_R panicBacks)))) ⊢
    LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic
      (catchUnwindFlatRetSem regions τ_R cb_sem argVals) Ψ :=
  wpWithFail_catchUnwindFlatRetSem MSpecs M (.unwindOnly Φ_panic) regions τ_R cb_sem argVals Ψ

theorem wp_catchUnwindFlatRetSem {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (regions : List LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty)
    (cb_sem : LLBCSharp.FnSem Eff) (argVals : List DataVal)
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wp MSpecs M
      (cb_sem argVals)
      (fun
        | .inl (dv_ret, okBacks) =>
            iprop(|={M}=> Ψ (.inl (.inl dv_ret, adaptCatchUnwindFlatOkBacks regions τ_R okBacks)))
        | .inr panicBacks =>
            iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), adaptCatchUnwindFlatPanicBacks regions τ_R panicBacks)))) ⊢
    LeanDev.ITree.Iris.wp MSpecs M
      (catchUnwindFlatRetSem regions τ_R cb_sem argVals) Ψ :=
  wpWithFail_catchUnwindFlatRetSem MSpecs M .none regions τ_R cb_sem argVals Ψ

/-- Direct `wpWithFail` evaluation for Regime B `catchUnwindFlatRetSem ... (wrapFnToSemPanic fd f_lean)`. -/
theorem wpWithFail_catchUnwindFlatRetSem_wrapFnToSemPanic_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (regions : List LLBCSharp.RegionVar) (τ_R : LLBCSharp.Ty)
    (fd : LLBCSharp.FunDecl) (f_lean : LLBCSharp.FnLeanPanic Eff fd)
    (args : LLBCSharp.EraseTuple (fd.params.map Prod.snd))
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (catchUnwindFlatRetSem regions τ_R (LLBCSharp.wrapFnToSemPanic fd f_lean)
        (LLBCSharp.toDataTuple (fd.params.map Prod.snd) args)) Ψ =
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (f_lean args)
      (fun
        | .inl res => iprop(|={M}=> Ψ (.inl (.inl (LLBCSharp.wrapReturnData fd res).1,
            adaptCatchUnwindFlatOkBacks regions τ_R (LLBCSharp.wrapReturnData fd res).2)))
        | .inr pbs => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit),
            adaptCatchUnwindFlatPanicBacks regions τ_R (LLBCSharp.wrapPanicReturnData fd pbs))))) := by
  rw [wpWithFail_catchUnwindFlatRetSem_eq, LLBCSharp.wrapFnToSemPanic_toDataTuple]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  congr 1; funext out
  cases out with
  | inl res =>
    rcases hw : LLBCSharp.wrapReturnData fd res with ⟨dv, bs⟩
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]
  | inr pbs =>
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]

/-! ## `abortExtern` (`std::process::abort`) -/

/-- `LLBC.FunSig` for `std::process::abort` monomorphized at return type `τ_R` (default `.unit`). -/
def abortSig (τ_R : LLBC.Ty := .unit) (name : String := "abort") : LLBC.FunSig :=
  { name := name, regions := [], params := [], retTy := τ_R, emitBack := false, outlives := [] }

@[simp] theorem abortSig_name (τ_R : LLBC.Ty) (name : String) : (abortSig τ_R name).name = name := rfl
@[simp] theorem abortSig_regions (τ_R : LLBC.Ty) (name : String) : (abortSig τ_R name).regions = [] := rfl
@[simp] theorem abortSig_params (τ_R : LLBC.Ty) (name : String) : (abortSig τ_R name).params = [] := rfl
@[simp] theorem abortSig_retTy (τ_R : LLBC.Ty) (name : String) : (abortSig τ_R name).retTy = τ_R := rfl
@[simp] theorem abortSig_emitBack (τ_R : LLBC.Ty) (name : String) : (abortSig τ_R name).emitBack = false := rfl
@[simp] theorem abortSig_outlives (τ_R : LLBC.Ty) (name : String) : (abortSig τ_R name).outlives = [] := rfl
@[simp] theorem abortSig_pureShrOk (τ_R : LLBC.Ty) (name : String) : (abortSig τ_R name).pureShrOk = true := rfl

/-- Low-level `PL.FunDecl` for `std::process::abort` (`body := PL.Stmt.abort`). -/
def abortPLDecl (τ_R : LLBC.Ty := .unit) (name : String := "abort") : PL.FunDecl :=
  { name := name, params := [], locals := [], retVar := "_ret", retSz := τ_R.sizeof, body := .abort }

theorem abortPLDecl_matchesLLBCSig (τ_R : LLBC.Ty) (name : String) :
    (abortPLDecl τ_R name).MatchesLLBCSig (abortSig τ_R name) :=
  ⟨rfl, rfl, rfl, by change (["_ret"] : List String).Nodup; decide⟩

/-- `ITree` semantics for `std::process::abort` (`fun _ => ITree.abort`). -/
def abortSem {Eff : LeanDev.ITree.Effect} : LLBCSharp.FnSem Eff := fun _ => ITree.abort

/-- Stage 1a flat `ExternFun Eff` for `std::process::abort`. -/
def abortExternFlat {Eff : LeanDev.ITree.Effect}
    (τ_R : LLBC.Ty := .unit) (name : String := "abort") : ExternFun Eff :=
  { sig := abortSig τ_R name, plDecl := abortPLDecl τ_R name, fSem := abortSem }

/-- Stage 1b/2b `ExternFunNested Eff` for `std::process::abort`. -/
def abortExtern {Eff : LeanDev.ITree.Effect}
    (τ_R : LLBC.Ty := .unit) (name : String := "abort") : ExternFunNested Eff :=
  (abortExternFlat τ_R name).toNested

@[simp] theorem abortExtern_sig {Eff : LeanDev.ITree.Effect} (τ_R : LLBC.Ty) (name : String) :
    (abortExtern (Eff := Eff) τ_R name).sig = abortSig τ_R name := rfl
@[simp] theorem abortExtern_plDecl {Eff : LeanDev.ITree.Effect} (τ_R : LLBC.Ty) (name : String) :
    (abortExtern (Eff := Eff) τ_R name).plDecl = abortPLDecl τ_R name := rfl
@[simp] theorem abortExtern_fSem {Eff : LeanDev.ITree.Effect} (τ_R : LLBC.Ty) (name : String) :
    (abortExtern (Eff := Eff) τ_R name).fSem = abortSem := rfl

theorem allRegions_eq_nil_of_hasBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = Bool.false → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.allRegions, allRegions_eq_nil_of_hasBorrows_false h.1,
      allRegions_eq_nil_of_hasBorrows_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell τ, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simpa [LLBCSharp.Ty.allRegions] using allRegions_eq_nil_of_hasBorrows_false h
  | .adt s, h => by
    dsimp only [LLBCSharp.Ty.hasBorrows] at h
    have hadt : ∀ (τ_l : LLBC.Ty), τ_l.hasBorrows = Bool.false → τ_l.allRegions = [] := fun τ_l =>
      @LLBC.Ty.rec
        (motive_1 := fun τs => τs.hasBorrows = Bool.false → τs.allRegions = [])
        (motive_2 := fun s' => s'.hasBorrows = Bool.false → s'.allRegions = [])
        (motive_3 := fun τ' => τ'.hasBorrows = Bool.false → τ'.allRegions = [])
        (fun _ => rfl)
        (fun _ _ ih_hd ih_tl hm => by
          simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hm
          simp [LLBC.TyList.allRegions, ih_hd hm.1, ih_tl hm.2])
        (fun _ _ _ _ _ _ _ ih_args hm => by
          simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hm
          simp [LLBC.AdtSpec.allRegions, hm.1, ih_args hm.2])
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ _ ih₀ ih₁ hm => by
          simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hm
          simp [LLBC.Ty.allRegions, ih₀ hm.1, ih₁ hm.2])
        (fun _ _ ih₀ ih₁ hm => by
          simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hm
          simp [LLBC.Ty.allRegions, ih₀ hm.1, ih₁ hm.2])
        (fun _ _ _ hm => by simp [LLBC.Ty.hasBorrows] at hm)
        (fun _ _ _ hm => by simp [LLBC.Ty.hasBorrows] at hm)
        (fun _ _ _ => rfl)
        (fun _ ih hm => by simpa [LLBC.Ty.allRegions] using ih hm)
        (fun _ ih hm => by simpa [LLBC.Ty.allRegions] using ih hm) τ_l
    exact hadt (.adt s) h

theorem abortExternFlat_wf {Eff : LeanDev.ITree.Effect}
    (τ_R : LLBC.Ty := .unit) (name : String := "abort") :
    (abortExternFlat (Eff := Eff) τ_R name).WellFormed :=
  ⟨abortPLDecl_matchesLLBCSig τ_R name, .nil⟩

theorem abortExternFlat_isFlatWF {Eff : LeanDev.ITree.Effect}
    (τ_R : LLBC.Ty := .unit) (name : String := "abort")
    (hnb : (LLBCSharp.toSymbolicTy τ_R).hasBorrows = Bool.false := by decide)
    (hshape : (LLBCSharp.toSymbolicTy τ_R).staticShapeOk = Bool.true := by decide) :
    (abortExternFlat (Eff := Eff) τ_R name).isFlatWF = Bool.true := by
  have har : (LLBCSharp.toSymbolicTy τ_R).allRegions = [] := allRegions_eq_nil_of_hasBorrows_false hnb
  have hns : (LLBCSharp.toSymbolicTy τ_R).nonStaticRegions = [] := by simp [LLBCSharp.Ty.nonStaticRegions, har]
  have hself : (LLBCSharp.toSymbolicTy τ_R).hasSelfNestedMut = Bool.false :=
    hasSelfNestedMut_false_of_flatMut (flatMut_of_hasBorrows_false hnb)
  dsimp only [ExternFun.isFlatWF, abortExternFlat, abortSig, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.FunDecl.regionsStaticWF,
    LLBCSharp.hasSelfNestedMut, LLBCSharp.Stmt.staticShapeOk]
  simp [hshape, hns, hself]

/-- Stage 1b `ExternFunNested.WellFormed` for `abortExtern`. -/
theorem abortExtern_wf {Eff : LeanDev.ITree.Effect}
    (τ_R : LLBC.Ty := .unit) (name : String := "abort")
    (hnb : (LLBCSharp.toSymbolicTy τ_R).hasBorrows = Bool.false := by decide)
    (hshape : (LLBCSharp.toSymbolicTy τ_R).staticShapeOk = Bool.true := by decide) :
    (abortExtern (Eff := Eff) τ_R name).WellFormed :=
  ExternFun.toNested_wellFormed (abortExternFlat_wf τ_R name) (abortExternFlat_isFlatWF τ_R name hnb hshape)

/-- Stage 2b DAG `ExternFunNested.WellFormedDag` for `abortExtern`. -/
theorem abortExtern_wfDag {Eff : LeanDev.ITree.Effect}
    (τ_R : LLBC.Ty := .unit) (name : String := "abort")
    (hnb : (LLBCSharp.toSymbolicTy τ_R).hasBorrows = Bool.false := by decide)
    (hshape : (LLBCSharp.toSymbolicTy τ_R).staticShapeOk = Bool.true := by decide) :
    (abortExtern (Eff := Eff) τ_R name).WellFormedDag :=
  (abortExtern_wf τ_R name hnb hshape).to_wellFormedDag

/-- Stage 1a `ExternFnBodySound` for `abortExternFlat`. -/
theorem abortExternFlat_sound {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProg Eff) (τ_R : LLBC.Ty := .unit) (name : String := "abort")
    (hab_sem : lp.fnEnv name = some (abortExternFlat (Eff := Eff) τ_R name).fSem) :
    ExternFnBodySound st MSpecs lp (abortExternFlat (Eff := Eff) τ_R name) := by
  apply externFnBodySound_of_fSem hab_sem
  intro _ γt E _hsub i _ _ _ _ _ _
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  iintro #_Hprog #_HAll _ _ Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock _ _ _ _
  dsimp only [abortExternFlat, abortPLDecl, PL.Iris.toRuntimeStmt]
  iapply LLBC.Iris.lwp_callWrap_abort
  iintro !>; irevert Hwp
  dsimp only [LeanDev.ITree.Iris.wpMWithFail, abortExternFlat, abortSem, LLBCSharp.IrisWP.funSpecPost]
  rw [LeanDev.ITree.Iris.wpWithFail_abort]; iintro Hwp; iexact Hwp

/-- Convenience `_of_mem` wrapper for `abortExternFlat_sound`. -/
theorem abortExternFlat_sound_of_mem {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProg Eff) (τ_R : LLBC.Ty := .unit) (name : String := "abort")
    (hnd_ext : (lp.externFuns.map (·.sig.name)).Nodup)
    (hmem : abortExternFlat (Eff := Eff) τ_R name ∈ lp.externFuns) :
    ExternFnBodySound st MSpecs lp (abortExternFlat (Eff := Eff) τ_R name) :=
  abortExternFlat_sound st MSpecs lp τ_R name (lp.fnEnv_extern hnd_ext hmem)

/-- Stage 1b/2b `ExternFnBodySoundNested` for `abortExtern`:
    steps `PL.Stmt.abort` via `lwp_callWrap_abort` and unfolds `wpMWithFail` on `ITree.abort`
    directly to `|={E}=> i.Φ_fail.onAbort = funSpecPostNested γt E i (.eff .abort)`. -/
theorem abortExtern_sound {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProgNested Eff) (τ_R : LLBC.Ty := .unit) (name : String := "abort")
    (hab_sem : lp.fnEnv name = some (abortExtern (Eff := Eff) τ_R name).fSem) :
    ExternFnBodySoundNested st MSpecs lp (abortExtern (Eff := Eff) τ_R name) := by
  let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  intro γt E _hsub i hfn_eq _hfd_eq
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  iintro #_Hprog #_HAll Hpre
  iunfold LLBCSharp.IrisWP.funSpecPreBodyNested at Hpre
  icases Hpre with ⟨%f_sem, ⟨%hf_sem, -⟩, -, -, Hwp⟩
  rw [hfn_eq] at hf_sem
  dsimp only [abortExtern, ExternFun.toNested, abortExternFlat, abortSig] at hf_sem
  rw [hab_sem] at hf_sem; injection hf_sem with hf_eq; subst hf_eq
  iintro %calleeEnv %paramBlocks %localBlocks' %retBlock _ _ _ _
  dsimp only [abortExtern, ExternFun.toNested, abortExternFlat, abortPLDecl, PL.Iris.toRuntimeStmt]
  iapply LLBC.Iris.lwp_callWrap_abort
  iintro !>; irevert Hwp
  dsimp only [LeanDev.ITree.Iris.wpMWithFail, abortExtern, ExternFun.toNested,
    abortExternFlat, abortSem, LLBCSharp.IrisWP.funSpecPostNested]
  rw [LeanDev.ITree.Iris.wpWithFail_abort]; iintro Hwp; iexact Hwp

/-- Convenience `_of_mem` wrapper for `abortExtern_sound`. -/
theorem abortExtern_sound_of_mem {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProgNested Eff) (τ_R : LLBC.Ty := .unit) (name : String := "abort")
    (hnd_ext : (lp.externFuns.map (·.sig.name)).Nodup)
    (hmem : abortExtern (Eff := Eff) τ_R name ∈ lp.externFuns) :
    ExternFnBodySoundNested st MSpecs lp (abortExtern (Eff := Eff) τ_R name) :=
  abortExtern_sound st MSpecs lp τ_R name (lp.fnEnv_extern hnd_ext hmem)

theorem wpWithFail_abortSem_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (argVals : List DataVal) (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (abortSem argVals) Ψ =
      iprop(|={M}=> Φ_fail.onAbort) :=
  LeanDev.ITree.Iris.wpWithFail_abort Ψ

theorem wpWithFail_abortSem {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (argVals : List DataVal) (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    (|={M}=> Φ_fail.onAbort) ⊢
      LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (abortSem argVals) Ψ := by
  rw [wpWithFail_abortSem_eq]

end LeanDev.LLBC.PanicUnwindLib
