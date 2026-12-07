import LeanDev.Examples.UnsafeAtomicAndMutex
import Iris.Instances.Lib.GhostVar
import LeanDev.UnsafeAutomation

namespace LeanDev.LLBC.UnsafeSpawnAndScope

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.UnsafeAutomation
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp (SpecE SpecCall SpecRetShape)
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeAtomicAndMutex
open _root_.Iris _root_.Iris.Std _root_.Iris.Std.LawfulSet _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-!
# Concurrency: `spawn`, `JoinHandle<T>`, and `thread::scope` (`UnsafeSpawnAndScope.lean`)

Implements and verifies Rust-style structured and unstructured thread concurrency on top of
`PL.Iris` (`Stmt.fork`, `Expr.threadRoot`, 1-step atomics), `LLBCThread γt`, RustBelt
`Send`/`Sync` (`ownVal_send`, `shrValCells_sync`, `absMutBorrowOutputs_send`, `shrTokMatch_send`),
`ThreadMagicSpecs`, `MagicSpecs.ofDomainsFix`, and `UnsafeAtomicAndMutex.Mutex<T>`:

1. **Ghost State & `SemAdtEnv` (`SpawnScopeGpreS`, `SpawnScopeS`, `JoinHandle<T>`)**:
   - `JRegF` (`Agree` on `(bi_chan, γ_chan)`), `ChanF` (`chanTok` + `chanPending`/`chanShot`),
     `PanicF` (`panicTok`), and `GhostVarF Int` (for client concurrent contributions).
   - `joinHandleSpec τ` (`isFreeze := true`, `isSend := τ.isSend`, `isSync := τ.isSend`),
     with `[Timeless]`, `MSpecs`-independent `adtOwn` and `Send + Sync` by `rfl`.
2. **Thread-Indexed `SpecE` (`MagicSpecs.ofDomainsFix`)**:
   - Non-recursive `base` domains (`"atomic"`, `"mutex"`, `"join"`).
   - Contractive recursive `extra` domains (`"spawn"`, `"scope"`), contractive via
     `ThreadMagicSpecs.instContractiveLaterWpWithThread`.
3. **Three Concurrent Abstractions + End-to-End `PL` Adequacy**:
   - **Part A**: Detached `spawn_detached_<cb>` (`PL.Stmt.fork fn args none`).
   - **Part B**: Joinable `spawn_joinable_<cb>` + `join(h : JoinHandle<T>) -> T`.
   - **Part C**: Scoped `scope2_<cb1, cb2><'r_env>` sharing `&'env Int`, `&'env mut Int`,
     and `&'env Mutex<Int>` across two concurrent threads.
-/

/-! ## Section 1: Ghost State (`SpawnScopeGpreS`, `SpawnScopeS`) -/

section GhostFunctors

/-- Persistent channel registry functor: maps `jid ↦ (bi_chan, γ_chan)`. -/
abbrev JRegF : COFE.OFunctorPre :=
  constOF (Agree (DiscreteO (PL.BlockId × GName)))

/-- Channel completion functor:
    - First slot: exclusive handoff token `chanTok γ_ch` (`Excl ()`).
    - Second slot: one-shot result `chanPending γ_ch` (`inl (Excl ())`) ⇝
      persistent `chanShot γ_ch opt_r` (`inr (toAgree opt_r)`). -/
abbrev ChanF : COFE.OFunctorPre :=
  ProdOF
    (constOF (Option (Excl (DiscreteO Unit))))
    (constOF (Option (Csum (Excl (DiscreteO Unit))
      (Agree (DiscreteO (Option (LLBC.DataVal × List LLBC.DataVal)))))))

/-- Oneshot exclusive panic token functor (`panicTok γ_pan`). -/
abbrev PanicF : COFE.OFunctorPre :=
  constOF (Option (Excl (DiscreteO Unit)))

/-- Pre-initialization ghost-state class for `AtomicI32`, `Mutex<T>`, `JoinHandle<T>`,
    `spawn`, and `thread::scope`. -/
class SpawnScopeGpreS (GF : BundledGFunctors) extends AtomicMutexGpreS GF where
  jregElem : ElemG GF JRegF
  chanElem : ElemG GF ChanF
  panicElem : ElemG GF PanicF
  ghostInt : GhostVarG GF Int

attribute [reducible, instance] SpawnScopeGpreS.jregElem SpawnScopeGpreS.chanElem
  SpawnScopeGpreS.panicElem SpawnScopeGpreS.ghostInt

/-- Canonical `BundledGFunctors` extending `AtomicMutexS` (slots `0..14`) with
    `JRegF` (`15`), `ChanF` (`16`), `PanicF` (`17`), and `GhostVarF Int` (`18`). -/
def SpawnScopeS : BundledGFunctors :=
  extendLLBCS [⟨AtomicModelF⟩, ⟨MutexF⟩, ⟨JRegF⟩, ⟨ChanF⟩, ⟨PanicF⟩, ⟨GhostVarF Int⟩]

instance instLLBCBaseGpreS_SpawnScopeS : LLBC.Iris.LLBCBaseGpreS .hasLC SpawnScopeS :=
  instLLBCBaseGpreS_extendLLBCS _

instance instAtomicMutexGpreS_SpawnScopeS : AtomicMutexGpreS SpawnScopeS where
  atomicElem := ⟨13, rfl⟩
  mutexElem := ⟨14, rfl⟩

instance instSpawnScopeGpreS_SpawnScopeS : SpawnScopeGpreS SpawnScopeS where
  jregElem := ⟨15, rfl⟩
  chanElem := ⟨16, rfl⟩
  panicElem := ⟨17, rfl⟩
  ghostInt := @GhostVarG.mk _ _ ⟨18, rfl⟩

end GhostFunctors

section SpawnScopeTokens

variable {GF : BundledGFunctors} [S : SpawnScopeGpreS GF]

/-! ### `JoinHandle` Registry Tokens (`jid ↦jreg (bi_chan, γ_chan)`) -/

/-- Persistent registry token recording the channel block `bi_chan` and `cinv` name `γ_chan`
    for `JoinHandle` id `jid`. -/
def jregTok (jid : Nat) (bi_chan : PL.BlockId) (γ_chan : GName) : IProp GF :=
  iOwn (E := S.jregElem) jid (toAgree (DiscreteO.mk (bi_chan, γ_chan)))

notation:50 jid:50 " ↦jreg " p:50 => jregTok jid p.1 p.2

instance instTimelessJRegTok (jid : Nat) (bi_chan : PL.BlockId) (γ_chan : GName) :
    BI.Timeless (PROP := IProp GF) (jregTok jid bi_chan γ_chan) := by
  unfold jregTok; infer_instance

instance instPersistentJRegTok (jid : Nat) (bi_chan : PL.BlockId) (γ_chan : GName) :
    BI.Persistent (PROP := IProp GF) (jregTok jid bi_chan γ_chan) := by
  unfold jregTok; infer_instance

theorem jregTok_alloc (bi_chan : PL.BlockId) (γ_chan : GName) :
    ⊢@{IProp GF} |==> ∃ jid : Nat, jregTok jid bi_chan γ_chan :=
  iOwn_alloc (E := S.jregElem) (toAgree (DiscreteO.mk (bi_chan, γ_chan))) Agree.toAgree_valid

theorem jregTok_agree {jid : Nat} {bi₁ bi₂ : PL.BlockId} {γ₁ γ₂ : GName} :
    ⊢@{IProp GF} jregTok jid bi₁ γ₁ -∗ jregTok jid bi₂ γ₂ -∗ ⌜bi₁ = bi₂ ∧ γ₁ = γ₂⌝ := by
  unfold jregTok
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  have heq := DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hv)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-! ### Channel Handoff & One-Shot Tokens (`chanTok`, `chanPending`, `chanShot`) -/

/-- Exclusive channel-completion token transferred from `P_res` to `P_chan` when the child finishes. -/
def chanTok (γ_ch : GName) : IProp GF :=
  iOwn (E := S.chanElem) γ_ch (some (Excl.excl (DiscreteO.mk ())), none)

/-- Exclusive pending token held by the child thread until it writes the result/panic shot. -/
def chanPending (γ_ch : GName) : IProp GF :=
  iOwn (E := S.chanElem) γ_ch (none, some (.inl (Excl.excl (DiscreteO.mk ()))))

/-- Persistent one-shot channel result token (`some (r_hv, retHVs)` on return, `none` on panic). -/
def chanShot (γ_ch : GName) (opt_r : Option (LLBC.DataVal × List LLBC.DataVal)) : IProp GF :=
  iOwn (E := S.chanElem) γ_ch (none, some (.inr (toAgree (DiscreteO.mk opt_r))))

instance instTimelessChanTok (γ_ch : GName) :
    BI.Timeless (PROP := IProp GF) (chanTok γ_ch) := by
  unfold chanTok; infer_instance

instance instTimelessChanPending (γ_ch : GName) :
    BI.Timeless (PROP := IProp GF) (chanPending γ_ch) := by
  unfold chanPending; infer_instance

instance instTimelessChanShot (γ_ch : GName)
    (opt_r : Option (LLBC.DataVal × List LLBC.DataVal)) :
    BI.Timeless (PROP := IProp GF) (chanShot γ_ch opt_r) := by
  unfold chanShot; infer_instance

instance instPersistentChanShot (γ_ch : GName)
    (opt_r : Option (LLBC.DataVal × List LLBC.DataVal)) :
    BI.Persistent (PROP := IProp GF) (chanShot γ_ch opt_r) := by
  unfold chanShot; infer_instance

theorem chan_alloc :
    ⊢@{IProp GF} |==> ∃ γ_ch : GName, chanTok γ_ch ∗ chanPending γ_ch := by
  let a_tok : ChanF.ap (IProp GF) := (some (Excl.excl (DiscreteO.mk ())), none)
  let a_pend : ChanF.ap (IProp GF) := (none, some (.inl (Excl.excl (DiscreteO.mk ()))))
  have hv : ✓ (a_tok • a_pend) := ⟨trivial, trivial⟩
  imod iOwn_alloc (E := S.chanElem) (a_tok • a_pend) hv with ⟨%γ_ch, Hown⟩
  imodintro
  iexists γ_ch
  unfold chanTok chanPending
  icases iOwn_op.mp $$ Hown with ⟨Ht, Hp⟩
  iframe Ht Hp

theorem chanTok_excl {γ_ch : GName} :
    ⊢@{IProp GF} chanTok γ_ch -∗ chanTok γ_ch -∗ False := by
  unfold chanTok
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  iexfalso
  ipureintro
  exact hv.1

theorem chanPending_shot_excl {γ_ch : GName}
    {opt_r : Option (LLBC.DataVal × List LLBC.DataVal)} :
    ⊢@{IProp GF} chanPending γ_ch -∗ chanShot γ_ch opt_r -∗ False := by
  unfold chanPending chanShot
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  iexfalso
  ipureintro
  exact hv.2

theorem chanShot_agree {γ_ch : GName}
    {opt₁ opt₂ : Option (LLBC.DataVal × List LLBC.DataVal)} :
    ⊢@{IProp GF} chanShot γ_ch opt₁ -∗ chanShot γ_ch opt₂ -∗ ⌜opt₁ = opt₂⌝ := by
  unfold chanShot
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  exact DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hv.2)

theorem chan_shoot {γ_ch : GName} (opt_r : Option (LLBC.DataVal × List LLBC.DataVal)) :
    ⊢@{IProp GF} chanPending γ_ch ==∗ chanShot γ_ch opt_r := by
  unfold chanPending chanShot
  iintro Hp
  have hupd_inner :
      (some (.inl (Excl.excl (DiscreteO.mk ()))) :
        Option (Csum (Excl (DiscreteO Unit))
          (Agree (DiscreteO (Option (LLBC.DataVal × List LLBC.DataVal)))))) ~~>
      some (.inr (toAgree (DiscreteO.mk opt_r))) := by
    refine Update.discrete.mpr fun mz hv => ?_
    match mz with
    | none => exact Agree.toAgree_valid
    | some z =>
      cases z with
      | none => exact Agree.toAgree_valid
      | some w =>
        cases w with
        | inl _ => exact False.elim hv
        | inr _ => exact False.elim hv
        | invalid => exact False.elim hv
  have hupd :
      ((none, some (.inl (Excl.excl (DiscreteO.mk ())))) : ChanF.ap (IProp GF)) ~~>
      (none, some (.inr (toAgree (DiscreteO.mk opt_r)))) :=
    Update.prod _ .id hupd_inner
  iapply iOwn_update hupd $$ Hp

/-! ### Oneshot Panic Token (`panicTok γ_pan`) -/

/-- Exclusive oneshot panic token `panicTok γ_pan`. -/
def panicTok (γ_pan : GName) : IProp GF :=
  iOwn (E := S.panicElem) γ_pan (some (Excl.excl (DiscreteO.mk ())))

instance instTimelessPanicTok (γ_pan : GName) :
    BI.Timeless (PROP := IProp GF) (panicTok γ_pan) := by
  unfold panicTok; infer_instance

theorem panicTok_alloc :
    ⊢@{IProp GF} |==> ∃ γ_pan : GName, panicTok γ_pan :=
  iOwn_alloc (E := S.panicElem) (some (Excl.excl (DiscreteO.mk ()))) trivial

theorem panicTok_excl {γ_pan : GName} :
    ⊢@{IProp GF} panicTok γ_pan -∗ panicTok γ_pan -∗ False := by
  unfold panicTok
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  iexfalso
  ipureintro
  exact hv

end SpawnScopeTokens

/-! ## Section 2: `JoinHandle<T>` (`SemAdtEntry`, `Timeless` `adtOwn`, `Send + Sync`) and `SemAdtEnv` -/

section JoinHandleAdt

/-- `LLBC.AdtSpec` for `JoinHandle<T>`: 1-cell `Freeze` wrapper with `Nat` model (`jid`),
    `isSend := τ.isSend`, `isSync := τ.isSend`. -/
@[reducible] def joinHandleSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "JoinHandle" (.cons τ .nil) 0 .nat
    { isFreeze := Bool.true, isSend := τ.isSend, isSync := τ.isSend }

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]

local instance instInvGS_jhadt [inst : PL.Iris.PLGS hlc GF] : InvGS_gen hlc GF := inst.invGS

private theorem half_add_half_eq_half_one :
    ((1 : Qp).half).half + ((1 : Qp).half).half = (1 : Qp).half :=
  Qp.half_add_half (1 : Qp).half

private theorem half_half_eq_half_of_add (p q : Qp) :
    (p + q).half = p.half + q.half := by
  apply Subtype.ext
  simp only [Qp.val_half, Qp.val_add]
  grind

/-- `MSpecs`-independent `SemAdtEntry` for `JoinHandle<T>`:
    - `adtOwn`: `Timeless`, `γt`-independent (`Send` by `rfl`), owns `jregTok`,
      `bi_chan ↦sz{.own 1} (1 + τ.sizeof)`, and `cinv.own γ_chan (1 : Qp).half`.
    - `adtShr`: `γt`-independent (`Sync` by `rfl`), splits `a ↦slice{.own q}`,
      `bi_chan ↦sz{.own q}`, and `cinv.own γ_chan q.half` across shared references. -/
def joinHandleSemAdtEntry (τ : LLBC.Ty) :
    LLBC.Iris.SemAdtEntry hlc GF (joinHandleSpec τ) where
  adtOwn _ mv aux vs :=
    match mv, aux with
    | .nat jid, .prod (.nat bi_chan) (.nat γ_chan) =>
      iprop(⌜vs = [.ptr ⟨bi_chan, 0⟩]⌝ ∗
        jregTok jid bi_chan γ_chan ∗
        (bi_chan ↦sz{.own 1} (1 + τ.sizeof)) ∗
        CancelableInvariant.own γ_chan (1 : Qp).half)
    | _, _ => iprop(False)
  adtShr _ q a mv aux :=
    match mv, aux with
    | .nat jid, .prod (.nat bi_chan) (.nat γ_chan) =>
      iprop(
        (a ↦slice{.own q} [.ptr ⟨bi_chan, 0⟩]) ∗
        jregTok jid bi_chan γ_chan ∗
        (bi_chan ↦sz{.own q} (1 + τ.sizeof)) ∗
        CancelableInvariant.own γ_chan q.half)
    | _, _ => iprop(False)
  timeless_own _ mv aux _ := by
    cases mv with
    | nat _ =>
      cases aux with
      | prod a b => cases a <;> cases b <;> infer_instance
      | _ => infer_instance
    | _ => infer_instance
  fractional_shr _ a mv aux := by
    cases mv with
    | nat jid =>
      cases aux with
      | prod a1 b1 =>
        cases a1 with
        | nat bi_chan =>
          cases b1 with
          | nat γ_chan =>
            dsimp only
            refine ⟨fun p q => ⟨?_, ?_⟩⟩
            · iintro ⟨Hsl, #Hreg, Hsz, Ho⟩
              icases (Fractional.fractional
                (Φ := fun r => (a ↦slice{.own r} ([.ptr ⟨bi_chan, 0⟩] : PL.PLVal) : IProp GF)) p q).mp
                $$ Hsl with ⟨Hsl1, Hsl2⟩
              icases (PL.Iris.instFractionalBlockSize (GF := GF) bi_chan (1 + τ.sizeof)).fractional p q |>.mp
                $$ Hsz with ⟨Hsz1, Hsz2⟩
              rw [half_half_eq_half_of_add p q]
              icases (Fractional.fractional
                (Φ := fun r => CancelableInvariant.own (GF := GF) γ_chan r) p.half q.half).mp
                $$ Ho with ⟨Ho1, Ho2⟩
              isplitl [Hsl1 Hsz1 Ho1] <;> (iframe Hreg; iframe)
            · iintro ⟨⟨Hsl1, #Hreg, Hsz1, Ho1⟩, ⟨Hsl2, _, Hsz2, Ho2⟩⟩
              iframe Hreg
              isplitl [Hsl1 Hsl2]
              · iapply (Fractional.fractional
                  (Φ := fun r => (a ↦slice{.own r} ([.ptr ⟨bi_chan, 0⟩] : PL.PLVal) : IProp GF)) p q).mpr
                iframe Hsl1 Hsl2
              isplitl [Hsz1 Hsz2]
              · iapply ((PL.Iris.instFractionalBlockSize (GF := GF) bi_chan (1 + τ.sizeof)).fractional p q).mpr
                iframe Hsz1 Hsz2
              · rw [half_half_eq_half_of_add p q]
                iapply (Fractional.fractional
                  (Φ := fun r => CancelableInvariant.own (GF := GF) γ_chan r) p.half q.half).mpr
                iframe Ho1 Ho2
          | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
        | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
      | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
    | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
  share := by
    intro E γt a mv ownAux vs _
    cases mv with
    | nat jid =>
      cases ownAux with
      | prod a1 b1 =>
        cases a1 with
        | nat bi_chan =>
          cases b1 with
          | nat γ_chan =>
            iintro ⟨Hsl, %hvs, #Hreg, Hsz, Ho⟩
            subst hvs
            imodintro
            iexists (.prod (.nat bi_chan) (.nat γ_chan))
            dsimp only
            iframe Hsl Hreg Hsz Ho
          | _ => iintro ⟨_, H⟩; iexfalso; iexact H
        | _ => iintro ⟨_, H⟩; iexfalso; iexact H
      | _ => iintro ⟨_, H⟩; iexfalso; iexact H
    | _ => iintro ⟨_, H⟩; iexfalso; iexact H
  unshare := by
    intro E γt a mv shrAux _
    cases mv with
    | nat jid =>
      cases shrAux with
      | prod a1 b1 =>
        cases a1 with
        | nat bi_chan =>
          cases b1 with
          | nat γ_chan =>
            iintro ⟨Hsl, #Hreg, Hsz, Ho⟩
            imodintro
            iexists (.prod (.nat bi_chan) (.nat γ_chan)), [.ptr ⟨bi_chan, 0⟩]
            isplit; · ipureintro; rfl
            iframe Hsl
            dsimp only
            isplit; · ipureintro; rfl
            iframe Hreg Hsz Ho
          | _ => iintro H; iexfalso; iexact H
        | _ => iintro H; iexfalso; iexact H
      | _ => iintro H; iexfalso; iexact H
    | _ => iintro H; iexfalso; iexact H
  hSend _ _ _ _ _ _ _ := BI.entails_refl
  hSync _ _ _ _ _ _ _ _ := BI.entails_refl

/-- Combined `SemAdtEnv` supporting `AtomicI32`, `Mutex<T>`, and `JoinHandle<T>`. -/
def spawnScopeAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF
  | s, args =>
    if h : s = atomicI32Spec then
      cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) h.symm) atomicSemAdtEntry
    else match args with
    | [(_, I_T)] =>
      match s.typeArgs with
      | .cons τ .nil =>
        if hμ : s = mutexSpec τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hμ.symm) (mutexSemAdtEntry τ I_T)
        else if hj : s = joinHandleSpec τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hj.symm) (joinHandleSemAdtEntry τ)
        else
          LLBC.Iris.SemAdtEntry.empty s
      | _ => LLBC.Iris.SemAdtEntry.empty s
    | _ => LLBC.Iris.SemAdtEntry.empty s

theorem spawnScopeAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (spawnScopeAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

@[simp]
theorem evalAdtSpecSem_ss_atomicI32 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] :
    LLBC.Iris.evalAdtSpecSem (spawnScopeAdtEnv (hlc := hlc) (GF := GF)) atomicI32Spec =
      atomicSemAdtEntry := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [spawnScopeAdtEnv]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

@[simp]
theorem evalAdtSpecSem_ss_mutex {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] (τ : LLBC.Ty) :
    LLBC.Iris.evalAdtSpecSem (spawnScopeAdtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (spawnScopeAdtEnv (hlc := hlc) (GF := GF)) τ) := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [spawnScopeAdtEnv, LLBC.Iris.evalTyListSem]
  have hne : mutexSpec τ ≠ atomicI32Spec := by
    intro h
    have hname : ("Mutex" : String) = "AtomicI32" := congrArg LLBC.AdtSpec.name h
    exact absurd hname (by decide)
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  have hta : (mutexSpec τ).typeArgs = .cons τ .nil := rfl
  rw [hta]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

@[simp]
theorem evalAdtSpecSem_ss_joinHandle {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] (τ : LLBC.Ty) :
    LLBC.Iris.evalAdtSpecSem (spawnScopeAdtEnv (hlc := hlc) (GF := GF)) (joinHandleSpec τ) =
      joinHandleSemAdtEntry τ := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [spawnScopeAdtEnv, LLBC.Iris.evalTyListSem]
  have hne_a : joinHandleSpec τ ≠ atomicI32Spec := by
    intro h
    have hname : ("JoinHandle" : String) = "AtomicI32" := congrArg LLBC.AdtSpec.name h
    exact absurd hname (by decide)
  have hne_m : joinHandleSpec τ ≠ mutexSpec τ := by
    intro h
    have hname : ("JoinHandle" : String) = "Mutex" := congrArg LLBC.AdtSpec.name h
    exact absurd hname (by decide)
  rw [dite_eq_right_of_eq_false (eq_false hne_a)]
  have hta : (joinHandleSpec τ).typeArgs = .cons τ .nil := rfl
  rw [hta]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_right_of_eq_false (eq_false hne_m)]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

/-- Canonical `SpawnScopeGpreS GF` picked from `Nonempty (SpawnScopeGpreS GF)`. -/
@[instance_reducible]
noncomputable def chosenSpawnScopeGpreS (GF : BundledGFunctors)
    (h : Nonempty (SpawnScopeGpreS GF)) : SpawnScopeGpreS GF :=
  Classical.choice h

/-- `SemAdtEnv` adapter for `LinkedProg.adtEnv`: dispatches to `spawnScopeAdtEnv`
    whenever `SpawnScopeGpreS GF` is inhabited. -/
noncomputable def dynSpawnScopeAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (SpawnScopeGpreS GF)) (Classical.propDecidable _)
    (fun h => @spawnScopeAdtEnv hlc GF _ (chosenSpawnScopeGpreS GF h))
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem dynSpawnScopeAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (dynSpawnScopeAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold dynSpawnScopeAdtEnv
  by_cases h : Nonempty (SpawnScopeGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @spawnScopeAdtEnv_wf hlc GF _ (chosenSpawnScopeGpreS GF h)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem dynSpawnScopeAdtEnv_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (SpawnScopeGpreS GF)) :
    dynSpawnScopeAdtEnv (hlc := hlc) (GF := GF) =
      @spawnScopeAdtEnv hlc GF _ (chosenSpawnScopeGpreS GF h) := by
  unfold dynSpawnScopeAdtEnv
  exact dite_eq_left_of_eq_true (eq_true h)

end JoinHandleAdt

/-! ## Section 3: Channel Invariants, `JoinToken`, `ScopeToken`, and `MagicSpecs.ofDomainsFix` -/

section ContSpecHelpers

/-- Per-call `MagicSpecs` record for a single `i : E.I`, avoiding repeated pattern-matching
    across `ne`/`wand_fupd`/`fupd_absorb`/`mask_mono`. -/
private structure ContSpec {hlc : HasLC} (GF : BundledGFunctors) [InvGS_gen hlc GF]
    (E : LeanDev.ITree.Effect.{0}) (i : E.I) where
  run : CoPset → (E.O i → IProp GF) → IProp GF
  ne : ∀ M n {Ψ₁ Ψ₂}, (∀ o, Ψ₁ o ≡{n}≡ Ψ₂ o) → run M Ψ₁ ≡{n}≡ run M Ψ₂
  wand_fupd : ∀ M Ψ₁ Ψ₂, ⊢ (∀ o, Ψ₁ o ={M}=∗ Ψ₂ o) -∗ run M Ψ₁ ={M}=∗ run M Ψ₂
  fupd_absorb : ∀ M Ψ, iprop(|={M}=> run M Ψ) ⊢ run M Ψ
  mask_mono : ∀ {M₁ M₂}, M₁ ⊆ M₂ → ∀ Ψ, run M₁ Ψ ⊢ run M₂ Ψ

private def contSpecEmpty {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} (i : E.I) : ContSpec GF E i where
  run M _ := iprop(|={M}=> False)
  ne _ _ _ := fun _ => .rfl
  wand_fupd _ _ _ :=
    wand_intro (sep_elim_right.trans (wand_intro (sep_elim_right.trans fupd_intro)))
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono hsub _ := fupd_mask_mono hsub

private def magicSpecsOfCont {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} (tbl : ∀ i : E.I, ContSpec GF E i) :
    MagicSpecs GF E where
  run i M Ψ := (tbl i).run M Ψ
  ne i M n _ _ h := (tbl i).ne M n h
  wand_fupd i M Ψ₁ Ψ₂ := (tbl i).wand_fupd M Ψ₁ Ψ₂
  fupd_absorb i M Ψ := (tbl i).fupd_absorb M Ψ
  mask_mono i _ _ hsub Ψ := (tbl i).mask_mono hsub Ψ

private def condContSpec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {i : E.I} (p : Prop) [Decidable p]
    (cs : ContSpec GF E i) : ContSpec GF E i where
  run M Ψ := if p then cs.run M Ψ else iprop(|={M}=> False)
  ne M n {Ψ₁ Ψ₂} hΨ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.ne M n hΨ
    · simp only [hp, ↓reduceIte]; exact .rfl
  wand_fupd M Ψ₁ Ψ₂ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.wand_fupd M Ψ₁ Ψ₂
    · simp only [hp, ↓reduceIte]; exact (contSpecEmpty i).wand_fupd M Ψ₁ Ψ₂
  fupd_absorb M Ψ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.fupd_absorb M Ψ
    · simp only [hp, ↓reduceIte]; exact (contSpecEmpty i).fupd_absorb M Ψ
  mask_mono {_ _} hsub Ψ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.mask_mono hsub Ψ
    · simp only [hp, ↓reduceIte]; exact (contSpecEmpty i).mask_mono hsub Ψ

private def optContSpec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {i : E.I} {α : Type _} (o : Option α)
    (cs : α → ContSpec GF E i) : ContSpec GF E i where
  run M Ψ := match o with | some a => (cs a).run M Ψ | none => iprop(|={M}=> False)
  ne M n {Ψ₁ Ψ₂} hΨ := by
    cases o with
    | none => exact .rfl
    | some a => exact (cs a).ne M n hΨ
  wand_fupd M Ψ₁ Ψ₂ := by
    cases o with
    | none => exact (contSpecEmpty i).wand_fupd M Ψ₁ Ψ₂
    | some a => exact (cs a).wand_fupd M Ψ₁ Ψ₂
  fupd_absorb M Ψ := by
    cases o with
    | none => exact (contSpecEmpty i).fupd_absorb M Ψ
    | some a => exact (cs a).fupd_absorb M Ψ
  mask_mono {_ _} hsub Ψ := by
    cases o with
    | none => exact (contSpecEmpty i).mask_mono hsub Ψ
    | some a => exact (cs a).mask_mono hsub Ψ

private theorem condContSpec_run {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {i : E.I} (p : Prop) [Decidable p]
    (cs : ContSpec GF E i) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (condContSpec p cs).run M Ψ = if p then cs.run M Ψ else iprop(|={M}=> False) := rfl

private theorem optContSpec_run {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {i : E.I} {α : Type _} (o : Option α)
    (cs : α → ContSpec GF E i) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (optContSpec o cs).run M Ψ =
      match o with | some a => (cs a).run M Ψ | none => iprop(|={M}=> False) := rfl

end ContSpecHelpers

section ChannelInvariantsAndSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]

local instance instInvGS_chan : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS

/-- `Timeless` physical channel invariant body shared by `JoinHandle` and `thread::scope` channels:
    - `tag = 0`: `⟨bi_chan, 0⟩ ↦cell .lit (.int 0)` (waiting for child).
    - `tag = 1`: child stored `vs_ret` in `⟨bi_chan, 1⟩`, transferred `ownVal γt_src v_ret vs_ret`,
      `chanTok γ_ch`, `chanShot γ_ch (some (r_hv, retHVs))`, and `cinv.own γ_chan Qp.quarter`.
    - `tag = -1`: child panicked, returning `⟨bi_chan, 1⟩ ↦slice vs_pad`, `chanTok γ_ch`,
      `chanShot γ_ch none`, and `cinv.own γ_chan Qp.quarter`. -/
def chanPhysInv (τ_R : LLBC.Ty) (bi_chan : PL.BlockId) (γ_chan γ_ch : GName) : IProp GF :=
  iprop(
    (⟨bi_chan, 0⟩ ↦cell .lit (.int 0)) ∨
    (∃ (vs_ret : PL.PLVal) (v_ret : LLBC.Val) (r_hv : LLBC.DataVal)
       (retHVs : List LLBC.DataVal) (γt_src : LLBC.ThreadId),
      ⌜LLBC.OwnPlainValTyLLBC τ_R v_ret r_hv ∧ vs_ret.length = τ_R.sizeof⌝ ∗
      (⟨bi_chan, 0⟩ ↦cell .lit (.int 1)) ∗
      (⟨bi_chan, 1⟩ ↦slice{.own 1} vs_ret) ∗
      LLBC.Iris.ownVal γt_src v_ret vs_ret ∗
      CancelableInvariant.own γ_chan Qp.quarter ∗
      chanTok γ_ch ∗
      chanShot γ_ch (some (r_hv, retHVs))) ∨
    (∃ (vs_pad : PL.PLVal),
      ⌜vs_pad.length = τ_R.sizeof⌝ ∗
      (⟨bi_chan, 0⟩ ↦cell .lit (.int (-1))) ∗
      (⟨bi_chan, 1⟩ ↦slice{.own 1} vs_pad) ∗
      CancelableInvariant.own γ_chan Qp.quarter ∗
      chanTok γ_ch ∗
      chanShot γ_ch none))

instance instTimelessChanPhysInv (τ_R : LLBC.Ty) (bi_chan : PL.BlockId) (γ_chan γ_ch : GName) :
    BI.Timeless (PROP := IProp GF) (chanPhysInv τ_R bi_chan γ_chan γ_ch) := by
  unfold chanPhysInv; infer_instance

/-- Result-predicate handoff invariant for a channel:
    - Initially holds `chanTok γ_ch`
    - When child finishes/panics, transitions to `chanShot γ_ch opt_r ∗ cinv.own γ_res (1/2) ∗ Φ_child opt_r`. -/
def chanResInv (γ_ch γ_res : GName)
    (Φ_child : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF) : IProp GF :=
  iprop(
    chanTok γ_ch ∨
    (∃ opt_r, chanShot γ_ch opt_r ∗ CancelableInvariant.own γ_res (1 : Qp).half ∗ Φ_child opt_r))

/-- Abstract join capability token for `JoinHandle<T>` (`jid`).
    Stores `cinv ((chanN .@ jid) .@ 0)`, `cinv ((chanN .@ jid) .@ 1)`, `⌜τ.isSend = true⌝`,
    and the parent's `cinv.own` shares (`Qp.quarter` on `γ_chan`, `(1 : Qp).half` on `γ_res`). -/
def joinToken (jid : Nat) (τ : LLBC.Ty)
    (Φ_child : Option LLBC.DataVal → IProp GF) : IProp GF :=
  iprop(∃ (bi_chan : PL.BlockId) (γ_chan γ_ch γ_res : GName),
    ⌜τ.isSend = Bool.true⌝ ∗
    jregTok jid bi_chan γ_chan ∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)) γ_chan
      (chanPhysInv τ bi_chan γ_chan γ_ch) ∗
    CancelableInvariant.own γ_chan Qp.quarter ∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)) γ_res
      (chanResInv γ_ch γ_res
        (fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r))) ∗
    CancelableInvariant.own γ_res (1 : Qp).half)

/-! ### Pure `LLBC.Ty` <-> `LLBC.DataVal` Codec (for exact type agreement across `"spawn"` / `"join"`) -/

def encodeModelTy : LLBC.ModelTy → LLBC.DataVal
  | .nat => .int 0
  | .int => .int 1
  | .bool => .int 2
  | .unit => .int 3
  | .prod a b => .inl (.pair (encodeModelTy a) (encodeModelTy b))
  | .sum a b => .inr (.inl (.pair (encodeModelTy a) (encodeModelTy b)))
  | .list a => .inr (.inr (encodeModelTy a))

def decodeModelTy : LLBC.DataVal → Option LLBC.ModelTy
  | .int 0 => some .nat
  | .int 1 => some .int
  | .int 2 => some .bool
  | .int 3 => some .unit
  | .inl (.pair a b) => do return .prod (← decodeModelTy a) (← decodeModelTy b)
  | .inr (.inl (.pair a b)) => do return .sum (← decodeModelTy a) (← decodeModelTy b)
  | .inr (.inr a) => do return .list (← decodeModelTy a)
  | _ => none

theorem decodeModelTy_encode : ∀ m : LLBC.ModelTy, decodeModelTy (encodeModelTy m) = some m
  | .nat | .int | .bool | .unit => rfl
  | .prod a b => by simp [encodeModelTy, decodeModelTy, decodeModelTy_encode a, decodeModelTy_encode b]
  | .sum a b => by simp [encodeModelTy, decodeModelTy, decodeModelTy_encode a, decodeModelTy_encode b]
  | .list a => by simp [encodeModelTy, decodeModelTy, decodeModelTy_encode a]

def encodeAdtFlags (f : LLBC.AdtFlags) : LLBC.DataVal :=
  .pair (.bool f.isFreeze) (.pair (.bool f.isSend) (.pair (.bool f.isSync) (.bool f.isCopy)))

def decodeAdtFlags : LLBC.DataVal → Option LLBC.AdtFlags
  | .pair (.bool fr) (.pair (.bool se) (.pair (.bool sy) (.bool cp))) => some ⟨fr, se, sy, cp⟩
  | _ => none

theorem decodeAdtFlags_encode (f : LLBC.AdtFlags) :
    decodeAdtFlags (encodeAdtFlags f) = some f := by
  cases f; rfl

def encodeRegionList : List LLBC.RegionVar → LLBC.DataVal
  | [] => .unit
  | r :: rs => .pair (.cellId r) (encodeRegionList rs)

def decodeRegionList : LLBC.DataVal → Option (List LLBC.RegionVar)
  | .unit => some []
  | .pair (.cellId r) rs => do return r :: (← decodeRegionList rs)
  | _ => none

theorem decodeRegionList_encode : ∀ rs : List LLBC.RegionVar,
    decodeRegionList (encodeRegionList rs) = some rs
  | [] => rfl
  | r :: rs => by simp [encodeRegionList, decodeRegionList, decodeRegionList_encode rs]

def encodeBackModelList : List (Option LLBC.ModelTy) → LLBC.DataVal
  | [] => .unit
  | none :: bms => .pair (.inl .unit) (encodeBackModelList bms)
  | (some m) :: bms => .pair (.inr (encodeModelTy m)) (encodeBackModelList bms)

def decodeBackModelList : LLBC.DataVal → Option (List (Option LLBC.ModelTy))
  | .unit => some []
  | .pair (.inl .unit) bms => do return none :: (← decodeBackModelList bms)
  | .pair (.inr m) bms => do return (some (← decodeModelTy m)) :: (← decodeBackModelList bms)
  | _ => none

theorem decodeBackModelList_encode : ∀ bms : List (Option LLBC.ModelTy),
    decodeBackModelList (encodeBackModelList bms) = some bms
  | [] => rfl
  | none :: bms => by simp [encodeBackModelList, decodeBackModelList, decodeBackModelList_encode bms]
  | (some m) :: bms => by
    simp [encodeBackModelList, decodeBackModelList, decodeModelTy_encode m,
      decodeBackModelList_encode bms]

mutual
def encodeTy : LLBC.Ty → LLBC.DataVal
  | .bool => .int 0
  | .int => .int 1
  | .unit => .int 2
  | .pair t0 t1 => .pair (encodeTy t0) (encodeTy t1)
  | .sum t0 t1 => .inl (.pair (encodeTy t0) (encodeTy t1))
  | .ref r t => .inr (.inl (.pair (.cellId r) (encodeTy t)))
  | .refMut r t => .inr (.inr (.inl (.pair (.cellId r) (encodeTy t))))
  | .rawPtr t => .inr (.inr (.inr (.inl (encodeTy t))))
  | .unsafeCell t => .inr (.inr (.inr (.inr (.inl (encodeTy t)))))
  | .adt s => .inr (.inr (.inr (.inr (.inr (encodeAdtSpec s)))))

def encodeTyList : LLBC.TyList → LLBC.DataVal
  | .nil => .unit
  | .cons hd tl => .pair (encodeTy hd) (encodeTyList tl)

def encodeAdtSpec : LLBC.AdtSpec → LLBC.DataVal
  | .mk nm args sz m fl rs bms =>
    .pair (.adt nm (.nat sz))
      (.pair (encodeTyList args)
        (.pair (encodeModelTy m)
          (.pair (encodeAdtFlags fl)
            (.pair (encodeRegionList rs) (encodeBackModelList bms)))))
end

mutual
def decodeTy : LLBC.DataVal → Option LLBC.Ty
  | .int 0 => some .bool
  | .int 1 => some .int
  | .int 2 => some .unit
  | .pair t0 t1 => do return .pair (← decodeTy t0) (← decodeTy t1)
  | .inl (.pair t0 t1) => do return .sum (← decodeTy t0) (← decodeTy t1)
  | .inr (.inl (.pair (.cellId r) t)) => do return .ref r (← decodeTy t)
  | .inr (.inr (.inl (.pair (.cellId r) t))) => do return .refMut r (← decodeTy t)
  | .inr (.inr (.inr (.inl t))) => do return .rawPtr (← decodeTy t)
  | .inr (.inr (.inr (.inr (.inl t)))) => do return .unsafeCell (← decodeTy t)
  | .inr (.inr (.inr (.inr (.inr s)))) => do return .adt (← decodeAdtSpec s)
  | _ => none

def decodeTyList : LLBC.DataVal → Option LLBC.TyList
  | .unit => some .nil
  | .pair hd tl => do return .cons (← decodeTy hd) (← decodeTyList tl)
  | _ => none

def decodeAdtSpec : LLBC.DataVal → Option LLBC.AdtSpec
  | .pair (.adt nm (.nat sz)) (.pair args (.pair m (.pair fl (.pair rs bms)))) => do
    return .mk nm (← decodeTyList args) sz (← decodeModelTy m) (← decodeAdtFlags fl)
      (← decodeRegionList rs) (← decodeBackModelList bms)
  | _ => none
end

mutual
theorem decodeTy_encode : ∀ τ : LLBC.Ty, decodeTy (encodeTy τ) = some τ
  | .bool | .int | .unit => rfl
  | .pair t0 t1 => by simp [encodeTy, decodeTy, decodeTy_encode t0, decodeTy_encode t1]
  | .sum t0 t1 => by simp [encodeTy, decodeTy, decodeTy_encode t0, decodeTy_encode t1]
  | .ref r t => by simp [encodeTy, decodeTy, decodeTy_encode t]
  | .refMut r t => by simp [encodeTy, decodeTy, decodeTy_encode t]
  | .rawPtr t => by simp [encodeTy, decodeTy, decodeTy_encode t]
  | .unsafeCell t => by simp [encodeTy, decodeTy, decodeTy_encode t]
  | .adt s => by simp [encodeTy, decodeTy, decodeAdtSpec_encode s]

theorem decodeTyList_encode : ∀ ts : LLBC.TyList, decodeTyList (encodeTyList ts) = some ts
  | .nil => rfl
  | .cons hd tl => by simp [encodeTyList, decodeTyList, decodeTy_encode hd, decodeTyList_encode tl]

theorem decodeAdtSpec_encode : ∀ s : LLBC.AdtSpec, decodeAdtSpec (encodeAdtSpec s) = some s
  | .mk nm args sz m fl rs bms => by
    simp [encodeAdtSpec, decodeAdtSpec, decodeTyList_encode args,
      decodeModelTy_encode m, decodeAdtFlags_encode fl,
      decodeRegionList_encode rs, decodeBackModelList_encode bms]
end

private def joinContSpec (jid : Nat) (τ : LLBC.Ty) (τ_D : LLBC.DataTy) (op : String)
    (args : List LLBC.DataVal) (extra : Option (Qp × LLBC.Val)) :
    ContSpec GF SpecE ⟨"join", op, args, extra, .optData τ_D⟩ where
  run M Ψ :=
    iprop(|={M}=> ∃ (Φ_child : Option LLBC.DataVal → IProp GF),
      ⌜LLBC.eraseTyDataLLBC τ = τ_D⌝ ∗
      joinToken jid τ Φ_child ∗
      (∀ opt_r : Option (LLBC.eraseDataTy τ_D),
        Φ_child (opt_r.map (LLBC.toDataValD τ_D)) ={M}=∗ Ψ opt_r))
  ne M n _ _ hΨ := by
    refine BIFUpdate.ne.ne (exists_ne fun Φ_child =>
      sep_ne.ne .rfl (sep_ne.ne .rfl ?_))
    exact forall_ne fun o => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ o))
  wand_fupd M _ _ := by
    iintro Hw H
    imod H
    icases H with ⟨%Φ_child, %hτ, Htok, Hk⟩
    imodintro
    imodintro
    iexists Φ_child
    isplit; · ipureintro; exact hτ
    iframe Htok
    iintro %o HΦ
    imod Hk $$ %o HΦ with HΨ₁
    iapply Hw $$ %o HΨ₁
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono {_ _} hsub _ := by
    refine (fupd_mask_mono hsub).trans (fupd_mono (exists_mono fun Φ_child =>
      sep_mono_right (sep_mono_right ?_)))
    exact forall_mono fun o => wand_mono_right (fupd_mask_mono hsub)

private def joinMagicSpecsTbl : ∀ c : SpecCall, ContSpec GF SpecE c
  | ⟨"join", op, [.adt nm (.nat jid), encτ], none, .optData τ_D⟩ =>
    condContSpec (op = "join" ∧ nm = "JoinHandle") <|
      optContSpec (decodeTy encτ) fun τ =>
        joinContSpec jid τ τ_D op [.adt nm (.nat jid), encτ] none
  | _ => contSpecEmpty _

/-- Non-recursive `join` domain spec (`MagicSpecs GF SpecE`) for `"join"` / `"join"`. -/
def joinMagicSpecs : MagicSpecs GF SpecE :=
  magicSpecsOfCont joinMagicSpecsTbl

/-- ITree wrapper for a single scoped-thread callback `cb_sem`:
    calls `cb_sem [hv_env]` and, if `hasMut = true`, eagerly invokes the `'r_env` backward closure. -/
def scopeBranchITree (hasMut : Bool) (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal) :
    ITree (BaseE ⊕ₑ SpecE) (LLBC.DataVal × List LLBC.DataVal) :=
  ITree.bind (cb_sem [hv_env]) fun (r, backs) =>
    if hasMut then
      match backs with
      | [back] => ITree.bind (back []) fun retHVs => .ret (r, retHVs)
      | _ => ITree.panic
    else
      .ret (r, [])

/-- Non-recursive `base` domains (`"atomic"`, `"mutex"`, `"join"`) parameterized by `mutexSpecs`
    for `MagicSpecs.ofDomainsFix`. -/
def spawnScopeBaseWith (mutexSpecs : MagicSpecs GF SpecE) :
    LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun _ dom =>
    if dom = "atomic" then atomicMagicSpecs
    else if dom = "mutex" then mutexSpecs
    else if dom = "join" then joinMagicSpecs
    else MagicSpecs.empty

/-- Non-recursive `base` domains (`"atomic"`, `"mutex"`, `"join"`) for `MagicSpecs.ofDomainsFix`. -/
def spawnScopeBase : LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  spawnScopeBaseWith mutexMagicSpecs

private def spawnDetachedContSpec (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (self : ThreadMagicSpecs GF SpecE) (dom op : String) (args : List LLBC.DataVal)
    (extra : Option (Qp × LLBC.Val)) :
    ContSpec GF SpecE ⟨dom, op, args, extra, .data .unit⟩ where
  run M Ψ :=
    iprop(|={M}=>
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (self γt_child) ⊤ iprop(True) (cb_sem [hv_env]) (fun _ => iprop(True))) ∗
      Ψ ())
  ne M n _ _ hΨ := BIFUpdate.ne.ne (sep_ne.ne .rfl (hΨ ()))
  wand_fupd M _ _ := by
    iintro Hw H
    imod H; icases H with ⟨Hchild, HΨ⟩
    imod Hw $$ %() HΨ with HΨ'
    imodintro; iframe Hchild HΨ'
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono {_ _} hsub _ := fupd_mask_mono hsub

private def spawnJoinableContSpec (τ_R : LLBC.Ty) (aname : String)
    (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (self : ThreadMagicSpecs GF SpecE) (dom op : String) (args : List LLBC.DataVal)
    (extra : Option (Qp × LLBC.Val)) :
    ContSpec GF SpecE ⟨dom, op, args, extra, .data (.adt aname .nat)⟩ where
  run M Ψ :=
    iprop(|={M}=> ∃ (Φ_child : Option LLBC.DataVal → IProp GF),
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (self γt_child) ⊤ (Φ_child none) (cb_sem [hv_env])
          (fun (r_hv, _) => Φ_child (some r_hv))) ∗
      (∀ jid : Nat, joinToken jid τ_R Φ_child ={M}=∗ Ψ jid))
  ne M n _ _ hΨ := by
    refine BIFUpdate.ne.ne (exists_ne fun Φ_child => sep_ne.ne .rfl ?_)
    exact forall_ne fun jid => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ jid))
  wand_fupd M _ _ := by
    iintro Hw H
    imod H; icases H with ⟨%Φ_child, Hchild, Hk⟩
    imodintro; imodintro
    iexists Φ_child; iframe Hchild
    iintro %jid Htok
    imod Hk $$ %jid Htok with HΨ
    iapply Hw $$ %jid HΨ
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono {_ _} hsub _ := by
    refine (fupd_mask_mono hsub).trans (fupd_mono (exists_mono fun Φ_child =>
      sep_mono_right (forall_mono fun jid => wand_mono_right (fupd_mask_mono hsub))))

private theorem wand_and_l_iprop {PROP : Type} [BI PROP] {A B C : PROP} :
    ⊢ (A -∗ C) -∗ (A ∧ B) -∗ C :=
  BI.wand_intro (sep_elim_right.trans (BI.wand_intro
    ((BI.sep_mono_right BI.and_elim_l).trans (BI.wand_elim .rfl))))

private theorem wand_and_r_iprop {PROP : Type} [BI PROP] {A B C : PROP} :
    ⊢ (B -∗ C) -∗ (A ∧ B) -∗ C :=
  BI.wand_intro (sep_elim_right.trans (BI.wand_intro
    ((BI.sep_mono_right BI.and_elim_r).trans (BI.wand_elim .rfl))))

private def scope2ContSpec (hm1 hm2 : Bool) (cb1_sem cb2_sem : LLBCSharp.FnSem SpecE)
    (hv1 hv2 : LLBC.DataVal) (self : ThreadMagicSpecs GF SpecE) (dom op : String)
    (args : List LLBC.DataVal) (extra : Option (Qp × LLBC.Val)) :
    ContSpec GF SpecE ⟨dom, op, args, extra, .scopeJoin⟩ where
  run M Ψ :=
    iprop(|={M}=> ∃ (Φ1 Φ2 : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF),
      (∀ γt1 : LLBC.ThreadId,
        ▷ wpWith (self γt1) ⊤ (Φ1 none) (scopeBranchITree hm1 cb1_sem hv1)
          (fun res => Φ1 (some res))) ∗
      (∀ γt2 : LLBC.ThreadId,
        ▷ wpWith (self γt2) ⊤ (Φ2 none) (scopeBranchITree hm2 cb2_sem hv2)
          (fun res => Φ2 (some res))) ∗
      ((∀ r1 retHVs1 r2 retHVs2,
          Φ1 (some (r1, retHVs1)) -∗ Φ2 (some (r2, retHVs2)) ={M}=∗
          Ψ (some [(r1, retHVs1), (r2, retHVs2)])) ∧
       (∀ r1 retHVs1, Φ1 (some (r1, retHVs1)) -∗ Φ2 none ={M}=∗ Ψ none) ∧
       (∀ r2 retHVs2, Φ1 none -∗ Φ2 (some (r2, retHVs2)) ={M}=∗ Ψ none) ∧
       (Φ1 none -∗ Φ2 none ={M}=∗ Ψ none)))
  ne M n _ _ hΨ := by
    refine BIFUpdate.ne.ne (exists_ne fun Φ1 => exists_ne fun Φ2 =>
      sep_ne.ne .rfl (sep_ne.ne .rfl (and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ ?_)))))
    · exact forall_ne fun r1 => forall_ne fun retHVs1 => forall_ne fun r2 => forall_ne fun retHVs2 =>
        wand_ne.ne .rfl (wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ _)))
    · exact forall_ne fun r1 => forall_ne fun retHVs1 =>
        wand_ne.ne .rfl (wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ none)))
    · exact forall_ne fun r2 => forall_ne fun retHVs2 =>
        wand_ne.ne .rfl (wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ none)))
    · exact wand_ne.ne .rfl (wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ none)))
  wand_fupd M _ Ψ₂ := by
    iintro Hw H
    imod H; icases H with ⟨%Φ1, %Φ2, Hc1, Hc2, Hk⟩
    imodintro; imodintro
    iexists Φ1, Φ2; iframe Hc1 Hc2
    isplit
    · irevert Hk
      iapply wand_and_l_iprop
      iintro Hk1 %r1 %retHVs1 %r2 %retHVs2 H1 H2
      imod Hk1 $$ %r1 %retHVs1 %r2 %retHVs2 H1 H2 with HΨ
      iapply Hw $$ %(some [(r1, retHVs1), (r2, retHVs2)]) HΨ
    isplit
    · irevert Hk
      iapply wand_and_r_iprop
      iapply wand_and_l_iprop
      iintro Hk2 %r1 %retHVs1 H1 H2
      imod Hk2 $$ %r1 %retHVs1 H1 H2 with HΨ
      iapply Hw $$ %none HΨ
    isplit
    · irevert Hk
      iapply wand_and_r_iprop
      iapply wand_and_r_iprop
      iapply wand_and_l_iprop
      iintro Hk3 %r2 %retHVs2 H1 H2
      imod Hk3 $$ %r2 %retHVs2 H1 H2 with HΨ
      iapply Hw $$ %none HΨ
    · irevert Hk
      iapply wand_and_r_iprop
      iapply wand_and_r_iprop
      iapply wand_and_r_iprop
      iintro Hk4 H1 H2
      imod Hk4 $$ H1 H2 with HΨ
      iapply Hw $$ %none HΨ
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono {_ _} hsub _ := by
    refine (fupd_mask_mono hsub).trans (fupd_mono (exists_mono fun Φ1 => exists_mono fun Φ2 =>
      sep_mono_right (sep_mono_right (and_mono ?_ (and_mono ?_ (and_mono ?_ ?_))))))
    · exact forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
        wand_mono_right (wand_mono_right (fupd_mask_mono hsub))
    · exact forall_mono fun _ => forall_mono fun _ =>
        wand_mono_right (wand_mono_right (fupd_mask_mono hsub))
    · exact forall_mono fun _ => forall_mono fun _ =>
        wand_mono_right (wand_mono_right (fupd_mask_mono hsub))
    · exact wand_mono_right (wand_mono_right (fupd_mask_mono hsub))

private def spawnContTbl (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
    ∀ c : SpecCall, ContSpec GF SpecE c
  | ⟨dom, op, args, extra, ret⟩ =>
    match extra with
    | some _ => contSpecEmpty _
    | none =>
      match ret with
      | .data retD =>
        match retD with
        | .unit =>
          condContSpec (op = "detached") <|
            match args with
            | [a0, hv_env] =>
              match a0 with
              | .adt cbName .unit =>
                optContSpec (fnEnv cbName) fun cb_sem =>
                  spawnDetachedContSpec cb_sem hv_env self dom op [.adt cbName .unit, hv_env] none
              | _ => contSpecEmpty _
            | _ => contSpecEmpty _
        | .adt aname amodel =>
          match amodel with
          | .nat =>
            condContSpec (aname = "JoinHandle" ∧ op = "joinable") <|
              match args with
              | [a0, hv_env, encτ] =>
                match a0 with
                | .adt cbName .unit =>
                  optContSpec (decodeTy encτ) fun τ_R =>
                    optContSpec (fnEnv cbName) fun cb_sem =>
                      spawnJoinableContSpec τ_R aname cb_sem hv_env self dom op
                        [.adt cbName .unit, hv_env, encτ] none
                | _ => contSpecEmpty _
              | _ => contSpecEmpty _
          | _ => contSpecEmpty _
        | _ => contSpecEmpty _
      | _ => contSpecEmpty _

private def scopeContTbl (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
    ∀ c : SpecCall, ContSpec GF SpecE c
  | ⟨dom, op, args, extra, ret⟩ =>
    match extra with
    | some _ => contSpecEmpty _
    | none =>
      match ret with
      | .scopeJoin =>
        condContSpec (op = "scope2") <|
          match args with
          | [a0, hv1, a2, hv2] =>
            match a0 with
            | .adt cb1 (.bool hm1) =>
              match a2 with
              | .adt cb2 (.bool hm2) =>
                optContSpec (fnEnv cb1) fun cb1_sem =>
                  optContSpec (fnEnv cb2) fun cb2_sem =>
                    scope2ContSpec hm1 hm2 cb1_sem cb2_sem hv1 hv2 self dom op
                      [.adt cb1 (.bool hm1), hv1, .adt cb2 (.bool hm2), hv2] none
              | _ => contSpecEmpty _
            | _ => contSpecEmpty _
          | _ => contSpecEmpty _
      | _ => contSpecEmpty _

private def spawnExtraSpecs (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
    MagicSpecs GF SpecE :=
  magicSpecsOfCont (spawnContTbl fnEnv self)

private def scopeExtraSpecs (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
    MagicSpecs GF SpecE :=
  magicSpecsOfCont (scopeContTbl fnEnv self)

private theorem spawnExtraSpecs_run (fnEnv : LLBCSharp.FnEnv SpecE)
    (self : ThreadMagicSpecs GF SpecE) (c : SpecCall) (M : CoPset)
    (Ψ : c.ret.TypeOf → IProp GF) :
    (spawnExtraSpecs (hlc := hlc) (GF := GF) fnEnv self).run c M Ψ =
      (spawnContTbl fnEnv self c).run M Ψ := rfl

omit [SpawnScopeGpreS GF] in
private theorem scopeExtraSpecs_run (fnEnv : LLBCSharp.FnEnv SpecE)
    (self : ThreadMagicSpecs GF SpecE) (c : SpecCall) (M : CoPset)
    (Ψ : c.ret.TypeOf → IProp GF) :
    (scopeExtraSpecs (hlc := hlc) (GF := GF) fnEnv self).run c M Ψ =
      (scopeContTbl fnEnv self c).run M Ψ := rfl

/-- Recursive `extra` domains (`"spawn"`, `"scope"`) for `MagicSpecs.ofDomainsFix`. -/
def spawnScopeExtra (fnEnv : LLBCSharp.FnEnv SpecE) :
    ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun self _ dom =>
    if dom = "spawn" then spawnExtraSpecs fnEnv self
    else if dom = "scope" then scopeExtraSpecs fnEnv self
    else MagicSpecs.empty

instance instContractiveSpawnScopeExtra (fnEnv : LLBCSharp.FnEnv SpecE) :
    OFE.Contractive (spawnScopeExtra (hlc := hlc) (GF := GF) fnEnv) where
  distLater_dist {n x y} h γt dom c M Ψ := by
    dsimp only [spawnScopeExtra]
    by_cases hsp : dom = "spawn"
    · simp only [hsp, ↓reduceIte, spawnExtraSpecs_run]
      rcases c with ⟨cdom, op, args, extra, ret⟩
      dsimp only [spawnContTbl]
      cases extra with
      | some _ => dsimp only; exact .rfl
      | none =>
      cases ret with
      | data retD =>
        cases retD with
        | unit =>
          rw [condContSpec_run, condContSpec_run]
          by_cases hop : op = "detached"
          · simp only [hop, ↓reduceIte]
            rcases args with _ | ⟨a0, _ | ⟨hv_env, _ | _⟩⟩
            · dsimp only; exact .rfl
            · dsimp only; exact .rfl
            · cases a0 with
              | adt cbName mv =>
                cases mv with
                | unit =>
                  rw [optContSpec_run, optContSpec_run]
                  cases fnEnv cbName with
                  | none => dsimp only; exact .rfl
                  | some cb_sem =>
                    dsimp only [spawnDetachedContSpec]
                    refine BIFUpdate.ne.ne (sep_ne.ne (forall_ne fun γt_child => ?_) .rfl)
                    exact (ThreadMagicSpecs.instContractiveLaterWpWithThread γt_child ⊤ iprop(True)
                      (cb_sem [hv_env]) (fun _ => iprop(True))).distLater_dist h
                | _ => dsimp only; exact .rfl
              | _ => dsimp only; exact .rfl
            · dsimp only; exact .rfl
          · simp only [hop, ↓reduceIte]; exact .rfl
        | adt aname amodel =>
          cases amodel with
          | nat =>
            rw [condContSpec_run, condContSpec_run]
            by_cases hcond : aname = "JoinHandle" ∧ op = "joinable"
            · simp only [hcond]
              rcases args with _ | ⟨a0, _ | ⟨hv_env, _ | ⟨encτ, _ | _⟩⟩⟩
              · dsimp only; exact .rfl
              · dsimp only; exact .rfl
              · dsimp only; exact .rfl
              · cases a0 with
                | adt cbName mv =>
                  cases mv with
                  | unit =>
                    rw [optContSpec_run, optContSpec_run]
                    cases decodeTy encτ with
                    | none => dsimp only; exact .rfl
                    | some τ_R =>
                      dsimp only
                      rw [optContSpec_run, optContSpec_run]
                      cases fnEnv cbName with
                      | none => dsimp only; exact .rfl
                      | some cb_sem =>
                        dsimp only [spawnJoinableContSpec]
                        refine BIFUpdate.ne.ne (exists_ne fun Φ_child =>
                          sep_ne.ne (forall_ne fun γt_child => ?_) .rfl)
                        exact (ThreadMagicSpecs.instContractiveLaterWpWithThread γt_child ⊤
                          (Φ_child none) (cb_sem [hv_env])
                          (fun (r_hv, _) => Φ_child (some r_hv))).distLater_dist h
                  | _ => dsimp only; exact .rfl
                | _ => dsimp only; exact .rfl
              · dsimp only; exact .rfl
            · simp only [hcond, ↓reduceIte]; exact .rfl
          | _ => dsimp only; exact .rfl
        | _ => dsimp only; exact .rfl
      | _ => dsimp only; exact .rfl
    · by_cases hsc : dom = "scope"
      · simp only [eq_false hsp, eq_true hsc, ↓reduceIte, scopeExtraSpecs_run]
        rcases c with ⟨cdom, op, args, extra, ret⟩
        dsimp only [scopeContTbl]
        cases extra with
        | some _ => dsimp only; exact .rfl
        | none =>
        cases ret with
        | scopeJoin =>
          rw [condContSpec_run, condContSpec_run]
          by_cases hop : op = "scope2"
          · simp only [hop, ↓reduceIte]
            rcases args with _ | ⟨a0, _ | ⟨hv1, _ | ⟨a2, _ | ⟨hv2, _ | _⟩⟩⟩⟩
            · dsimp only; exact .rfl
            · dsimp only; exact .rfl
            · dsimp only; exact .rfl
            · dsimp only; exact .rfl
            · cases a0 with
              | adt cb1 mv1 =>
                cases mv1 with
                | bool hm1 =>
                  cases a2 with
                  | adt cb2 mv2 =>
                    cases mv2 with
                    | bool hm2 =>
                      rw [optContSpec_run, optContSpec_run]
                      cases fnEnv cb1 with
                      | none => dsimp only; exact .rfl
                      | some cb1_sem =>
                        dsimp only
                        rw [optContSpec_run, optContSpec_run]
                        cases fnEnv cb2 with
                        | none => dsimp only; exact .rfl
                        | some cb2_sem =>
                          dsimp only [scope2ContSpec]
                          refine BIFUpdate.ne.ne (exists_ne fun Φ1 => exists_ne fun Φ2 =>
                            sep_ne.ne (forall_ne fun γt1 => ?_)
                              (sep_ne.ne (forall_ne fun γt2 => ?_) .rfl))
                          · exact (ThreadMagicSpecs.instContractiveLaterWpWithThread γt1 ⊤
                              (Φ1 none) (scopeBranchITree hm1 cb1_sem hv1)
                              (fun res => Φ1 (some res))).distLater_dist h
                          · exact (ThreadMagicSpecs.instContractiveLaterWpWithThread γt2 ⊤
                              (Φ2 none) (scopeBranchITree hm2 cb2_sem hv2)
                              (fun res => Φ2 (some res))).distLater_dist h
                    | _ => dsimp only; exact .rfl
                  | _ => dsimp only; exact .rfl
                | _ => dsimp only; exact .rfl
              | _ => dsimp only; exact .rfl
            · dsimp only; exact .rfl
          · simp only [hop, ↓reduceIte]; exact .rfl
        | _ => dsimp only; exact .rfl
      · simp only [eq_false hsp, eq_false hsc, ↓reduceIte]; exact .rfl

/-- Combined thread-indexed `MagicSpecs GF SpecE` built via `MagicSpecs.ofDomainsFix`. -/
noncomputable def spawnScopeMSpecs (fnEnv : LLBCSharp.FnEnv SpecE) :
    ThreadMagicSpecs GF SpecE :=
  MagicSpecs.ofDomainsFix spawnScopeBase (spawnScopeExtra fnEnv)

theorem spawnScopeMSpecs_domain_atomic (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "atomic") :
    (spawnScopeMSpecs fnEnv γt).run c M Ψ ⊢ atomicMagicSpecs.run c M Ψ := by
  rw [spawnScopeMSpecs, MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, spawnScopeBase, spawnScopeBaseWith, spawnScopeExtra]
  rw [hc]
  simp only [↓reduceIte, show ¬ (("atomic" : String) = "spawn") by decide,
    show ¬ (("atomic" : String) = "scope") by decide, MagicSpecs.empty_run]
  iintro H
  iapply atomicMagicSpecs.fupd_absorb
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

theorem spawnScopeMSpecs_domain_mutex (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "mutex") :
    (spawnScopeMSpecs fnEnv γt).run c M Ψ ⊢ mutexMagicSpecs.run c M Ψ := by
  rw [spawnScopeMSpecs, MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, spawnScopeBase, spawnScopeBaseWith, spawnScopeExtra]
  rw [hc]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte,
    show ¬ (("mutex" : String) = "spawn") by decide,
    show ¬ (("mutex" : String) = "scope") by decide, MagicSpecs.empty_run]
  iintro H
  iapply mutexMagicSpecs.fupd_absorb
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

theorem spawnScopeMSpecs_domain_join (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "join") :
    (spawnScopeMSpecs fnEnv γt).run c M Ψ ⊢ joinMagicSpecs.run c M Ψ := by
  rw [spawnScopeMSpecs, MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, spawnScopeBase, spawnScopeBaseWith, spawnScopeExtra]
  rw [hc]
  simp only [show ¬ (("join" : String) = "atomic") by decide,
    show ¬ (("join" : String) = "mutex") by decide, ↓reduceIte,
    show ¬ (("join" : String) = "spawn") by decide,
    show ¬ (("join" : String) = "scope") by decide, MagicSpecs.empty_run]
  iintro H
  iapply joinMagicSpecs.fupd_absorb
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

theorem spawnScopeMSpecs_domain_spawn (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "spawn") :
    (spawnScopeMSpecs fnEnv γt).run c M Ψ ⊢
      (spawnExtraSpecs fnEnv (spawnScopeMSpecs fnEnv)).run c M Ψ := by
  have hunf : (spawnScopeMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ =
      (MagicSpecs.ofDomains fun dom => MagicSpecs.or (spawnScopeBase γt dom)
        (spawnScopeExtra fnEnv (spawnScopeMSpecs fnEnv) γt dom)).run c M Ψ := by
    conv => rhs; unfold spawnScopeMSpecs
    conv => lhs; rw [spawnScopeMSpecs, MagicSpecs.ofDomainsFix_unfold]
  rw [hunf]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, spawnScopeBase, spawnScopeBaseWith, spawnScopeExtra]
  rw [hc]
  simp only [show ¬ (("spawn" : String) = "atomic") by decide,
    show ¬ (("spawn" : String) = "mutex") by decide,
    show ¬ (("spawn" : String) = "join") by decide, ↓reduceIte, MagicSpecs.empty_run]
  iintro H
  iapply (spawnExtraSpecs fnEnv (spawnScopeMSpecs fnEnv)).fupd_absorb
  imod H
  icases H with (H | H)
  · imod H; iexfalso; iexact H
  · imodintro; iexact H

theorem spawnScopeMSpecs_domain_scope (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "scope") :
    (spawnScopeMSpecs fnEnv γt).run c M Ψ ⊢
      (scopeExtraSpecs fnEnv (spawnScopeMSpecs fnEnv)).run c M Ψ := by
  have hunf : (spawnScopeMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ =
      (MagicSpecs.ofDomains fun dom => MagicSpecs.or (spawnScopeBase γt dom)
        (spawnScopeExtra fnEnv (spawnScopeMSpecs fnEnv) γt dom)).run c M Ψ := by
    conv => rhs; unfold spawnScopeMSpecs
    conv => lhs; rw [spawnScopeMSpecs, MagicSpecs.ofDomainsFix_unfold]
  rw [hunf]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, spawnScopeBase, spawnScopeBaseWith, spawnScopeExtra]
  rw [hc]
  simp only [show ¬ (("scope" : String) = "atomic") by decide,
    show ¬ (("scope" : String) = "mutex") by decide,
    show ¬ (("scope" : String) = "join") by decide,
    show ¬ (("scope" : String) = "spawn") by decide, ↓reduceIte, MagicSpecs.empty_run]
  iintro H
  iapply (scopeExtraSpecs fnEnv (spawnScopeMSpecs fnEnv)).fupd_absorb
  imod H
  icases H with (H | H)
  · imod H; iexfalso; iexact H
  · imodintro; iexact H

/-- Thread-indexed `MagicSpecs GF SpecE` built via `MagicSpecs.ofDomainsFix` with a custom
    `"mutex"` domain specification `mutexSpecs`. -/
noncomputable def spawnScopeMSpecsWith (mutexSpecs : MagicSpecs GF SpecE)
    (fnEnv : LLBCSharp.FnEnv SpecE) : ThreadMagicSpecs GF SpecE :=
  MagicSpecs.ofDomainsFix (spawnScopeBaseWith mutexSpecs) (spawnScopeExtra fnEnv)

theorem spawnScopeMSpecsWith_domain_atomic (mutexSpecs : MagicSpecs GF SpecE)
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "atomic") :
    (spawnScopeMSpecsWith mutexSpecs fnEnv γt).run c M Ψ ⊢ atomicMagicSpecs.run c M Ψ := by
  rw [spawnScopeMSpecsWith, MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, spawnScopeBaseWith, spawnScopeExtra]
  rw [hc]
  simp only [↓reduceIte, show ¬ (("atomic" : String) = "spawn") by decide,
    show ¬ (("atomic" : String) = "scope") by decide, MagicSpecs.empty_run]
  iintro H
  iapply atomicMagicSpecs.fupd_absorb
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

theorem spawnScopeMSpecsWith_domain_mutex (mutexSpecs : MagicSpecs GF SpecE)
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "mutex") :
    (spawnScopeMSpecsWith mutexSpecs fnEnv γt).run c M Ψ ⊢ mutexSpecs.run c M Ψ := by
  rw [spawnScopeMSpecsWith, MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, spawnScopeBaseWith, spawnScopeExtra]
  rw [hc]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte,
    show ¬ (("mutex" : String) = "spawn") by decide,
    show ¬ (("mutex" : String) = "scope") by decide, MagicSpecs.empty_run]
  iintro H
  iapply mutexSpecs.fupd_absorb
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

theorem spawnScopeMSpecsWith_domain_join (mutexSpecs : MagicSpecs GF SpecE)
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "join") :
    (spawnScopeMSpecsWith mutexSpecs fnEnv γt).run c M Ψ ⊢ joinMagicSpecs.run c M Ψ := by
  rw [spawnScopeMSpecsWith, MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, spawnScopeBaseWith, spawnScopeExtra]
  rw [hc]
  simp only [show ¬ (("join" : String) = "atomic") by decide,
    show ¬ (("join" : String) = "mutex") by decide, ↓reduceIte,
    show ¬ (("join" : String) = "spawn") by decide,
    show ¬ (("join" : String) = "scope") by decide, MagicSpecs.empty_run]
  iintro H
  iapply joinMagicSpecs.fupd_absorb
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

theorem spawnScopeMSpecsWith_domain_spawn (mutexSpecs : MagicSpecs GF SpecE)
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "spawn") :
    (spawnScopeMSpecsWith mutexSpecs fnEnv γt).run c M Ψ ⊢
      (spawnExtraSpecs fnEnv (spawnScopeMSpecsWith mutexSpecs fnEnv)).run c M Ψ := by
  have hunf : (spawnScopeMSpecsWith (hlc := hlc) (GF := GF) mutexSpecs fnEnv γt).run c M Ψ =
      (MagicSpecs.ofDomains fun dom => MagicSpecs.or (spawnScopeBaseWith mutexSpecs γt dom)
        (spawnScopeExtra fnEnv (spawnScopeMSpecsWith mutexSpecs fnEnv) γt dom)).run c M Ψ := by
    conv => rhs; unfold spawnScopeMSpecsWith
    conv => lhs; rw [spawnScopeMSpecsWith, MagicSpecs.ofDomainsFix_unfold]
  rw [hunf]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, spawnScopeBaseWith, spawnScopeExtra]
  rw [hc]
  simp only [show ¬ (("spawn" : String) = "atomic") by decide,
    show ¬ (("spawn" : String) = "mutex") by decide,
    show ¬ (("spawn" : String) = "join") by decide, ↓reduceIte, MagicSpecs.empty_run]
  iintro H
  iapply (spawnExtraSpecs fnEnv (spawnScopeMSpecsWith mutexSpecs fnEnv)).fupd_absorb
  imod H
  icases H with (H | H)
  · imod H; iexfalso; iexact H
  · imodintro; iexact H

theorem spawnScopeMSpecsWith_domain_scope (mutexSpecs : MagicSpecs GF SpecE)
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "scope") :
    (spawnScopeMSpecsWith mutexSpecs fnEnv γt).run c M Ψ ⊢
      (scopeExtraSpecs fnEnv (spawnScopeMSpecsWith mutexSpecs fnEnv)).run c M Ψ := by
  have hunf : (spawnScopeMSpecsWith (hlc := hlc) (GF := GF) mutexSpecs fnEnv γt).run c M Ψ =
      (MagicSpecs.ofDomains fun dom => MagicSpecs.or (spawnScopeBaseWith mutexSpecs γt dom)
        (spawnScopeExtra fnEnv (spawnScopeMSpecsWith mutexSpecs fnEnv) γt dom)).run c M Ψ := by
    conv => rhs; unfold spawnScopeMSpecsWith
    conv => lhs; rw [spawnScopeMSpecsWith, MagicSpecs.ofDomainsFix_unfold]
  rw [hunf]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, spawnScopeBaseWith, spawnScopeExtra]
  rw [hc]
  simp only [show ¬ (("scope" : String) = "atomic") by decide,
    show ¬ (("scope" : String) = "mutex") by decide,
    show ¬ (("scope" : String) = "join") by decide,
    show ¬ (("scope" : String) = "spawn") by decide, ↓reduceIte, MagicSpecs.empty_run]
  iintro H
  iapply (scopeExtraSpecs fnEnv (spawnScopeMSpecsWith mutexSpecs fnEnv)).fupd_absorb
  imod H
  icases H with (H | H)
  · imod H; iexfalso; iexact H
  · imodintro; iexact H

end ChannelInvariantsAndSpecs

/-! ## Section 4: Local Pure/Ghost Helpers, Channel Polling, and Child `threadRoot` Runner -/

section SharedHelpersAndChan

private theorem toLLBCTy_toSymbolicTy :
    ∀ (τ : LLBC.Ty), LLBCSharp.IrisWP.toLLBCTy (LLBCSharp.toSymbolicTy τ) = τ
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ₀,
        toLLBCTy_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ₀,
        toLLBCTy_toSymbolicTy τ₁]
  | .ref r τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .refMut r τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .rawPtr τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .adt _ => rfl

private theorem hasBorrows_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
        hasBorrows_toSymbolicTy τ₀, hasBorrows_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
        hasBorrows_toSymbolicTy τ₀, hasBorrows_toSymbolicTy τ₁]
  | .ref _ _ => rfl
  | .refMut _ _ => rfl
  | .rawPtr _ => rfl
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
        hasBorrows_toSymbolicTy τ]
  | .adt _ => rfl

private theorem sizeof_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).sizeof = τ.sizeof
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ₀, sizeof_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ₀, sizeof_toSymbolicTy τ₁]
  | .ref _ _ => rfl
  | .refMut _ _ => rfl
  | .rawPtr _ => rfl
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ]
  | .adt _ => rfl

private theorem isSync_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).isSync = τ.isSync
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .rawPtr _ => rfl
  | .unsafeCell _ => rfl
  | .adt _ => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        isSync_toSymbolicTy τ₀, isSync_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        isSync_toSymbolicTy τ₀, isSync_toSymbolicTy τ₁]
  | .ref _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        isSync_toSymbolicTy τ]
  | .refMut _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        isSync_toSymbolicTy τ]

private theorem isSend_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).isSend = τ.isSend
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .rawPtr _ => rfl
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSend_toSymbolicTy τ]
  | .adt _ => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSend_toSymbolicTy τ₀, isSend_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSend_toSymbolicTy τ₀, isSend_toSymbolicTy τ₁]
  | .ref _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSync_toSymbolicTy τ]
  | .refMut _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSend_toSymbolicTy τ]

private theorem hasMutBorrows_false_of_hasBorrows_false
    {τ : LLBCSharp.Ty} (h : τ.hasBorrows = Bool.false) : τ.hasMutBorrows = Bool.false :=
  LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false h

private theorem tyMatchesLLBC_to_ownPlainValTy
    {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : LLBC.DataVal}
    (hnb : τ.hasBorrows = Bool.false)
    (h : LLBCSharp.IrisWP.TyMatchesLLBC τ v hv) :
    LLBCSharp.IrisWP.OwnPlainValTy τ v hv :=
  LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb h

private theorem tyMatchesLLBC_to_ownPlainValTyLLBC {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBC.DataVal}
    (hnb : τ.hasBorrows = Bool.false)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ) v hv) :
    LLBC.OwnPlainValTyLLBC τ v hv := by
  have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ).trans hnb
  have hown := tyMatchesLLBC_to_ownPlainValTy hnb_sym htm
  have hp_llbc := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hown
  rwa [toLLBCTy_toSymbolicTy τ] at hp_llbc

private theorem llbcLoansAt_eq_nil_of_hasBorrows (ρ : LLBC.RegionVar)
    {τ : LLBCSharp.Ty} {v : LLBC.Val} (hnb : τ.hasBorrows = Bool.false) :
    LLBCSharp.IrisWP.llbcLoansAt ρ τ v = [] := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v <;> simp [LLBCSharp.IrisWP.llbcLoansAt, ih₀ hnb.1, ih₁ hnb.2]
  | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ =>
    cases v <;> rfl

private theorem llbcLoansAt_eq_nil_of_hasMutBorrows_false (ρ : LLBC.RegionVar)
    {τ : LLBCSharp.Ty} {v : LLBC.Val} (hnb : τ.hasMutBorrows = Bool.false) :
    LLBCSharp.IrisWP.llbcLoansAt ρ τ v = [] := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnb
    cases v <;> simp [LLBCSharp.IrisWP.llbcLoansAt, ih₀ hnb.1, ih₁ hnb.2]
  | refMut _ _ => simp [LLBCSharp.Ty.hasMutBorrows] at hnb
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ =>
    cases v <;> rfl

private theorem llbcShrLeaves_eq_nil_aux (τ : LLBCSharp.Ty) (v_llbc : LLBC.Val) (hv : LLBC.DataVal)
    (hnb : τ.hasBorrows = Bool.false) : LLBCSharp.IrisWP.llbcShrLeaves τ v_llbc hv = [] := by
  induction τ generalizing v_llbc hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v_llbc <;> cases hv <;> simp [LLBCSharp.IrisWP.llbcShrLeaves, ih₀, ih₁, hnb.1, hnb.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v_llbc <;> cases hv <;> simp [LLBCSharp.IrisWP.llbcShrLeaves, ih₀, ih₁, hnb.1, hnb.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ =>
    cases v_llbc <;> cases hv <;> rfl

private theorem llbcShrLeaves_eq_nil_of_hasBorrows
    {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : LLBC.DataVal}
    (hnb : τ.hasBorrows = Bool.false)
    (_htm : LLBCSharp.IrisWP.TyMatchesLLBC τ v hv) :
    LLBCSharp.IrisWP.llbcShrLeaves τ v hv = [] :=
  llbcShrLeaves_eq_nil_aux τ v hv hnb

private theorem llbcShrLeaves_isSync_of_isSync_local :
    ∀ {τ : LLBCSharp.Ty}, τ.isSync = Bool.true →
      ∀ {v_llbc : LLBC.Val} {hv : LLBC.DataVal}
        {l : LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBC.DataVal},
        l ∈ LLBCSharp.IrisWP.llbcShrLeaves τ v_llbc hv → l.2.2.1.isSync = Bool.true := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro hs v hv l hl
    simp only [LLBCSharp.Ty.isSync, Bool.and_eq_true] at hs
    cases v <;> cases hv
    all_goals first
      | (simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hl; cases hl)
      | (simp only [LLBCSharp.IrisWP.llbcShrLeaves, List.mem_append] at hl
         exact hl.elim (ih₀ hs.1) (ih₁ hs.2))
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro hs v hv l hl
    simp only [LLBCSharp.Ty.isSync, Bool.and_eq_true] at hs
    cases v <;> cases hv
    all_goals first
      | (simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hl; cases hl)
      | (dsimp only [LLBCSharp.IrisWP.llbcShrLeaves] at hl; exact ih₀ hs.1 hl)
      | (dsimp only [LLBCSharp.IrisWP.llbcShrLeaves] at hl; exact ih₁ hs.2 hl)
  | ref ρ τ' =>
    intro hs v hv l hl
    simp only [LLBCSharp.Ty.isSync] at hs
    cases v with
    | borrowShr _ =>
      simp only [LLBCSharp.IrisWP.llbcShrLeaves, List.mem_singleton] at hl
      subst hl; exact hs
    | _ => simp [LLBCSharp.IrisWP.llbcShrLeaves] at hl
  | refMut _ τ_in ih =>
    intro hs v hv l hl
    simp only [LLBCSharp.Ty.isSync] at hs
    cases v with
    | borrowMut _ v_in =>
      dsimp only [LLBCSharp.IrisWP.llbcShrLeaves] at hl
      split at hl
      · exact ih hs hl
      · cases hl
    | _ => simp [LLBCSharp.IrisWP.llbcShrLeaves] at hl
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ =>
    intro _ v hv _ hl
    cases v <;> cases hv <;> simp [LLBCSharp.IrisWP.llbcShrLeaves] at hl

private theorem shrTokAt_append_local {ρ : LLBC.RegionVar}
    (xs ys : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)) :
    LLBCSharp.IrisWP.shrTokAt ρ (xs ++ ys) =
      LLBCSharp.IrisWP.shrTokAt ρ xs ++ LLBCSharp.IrisWP.shrTokAt ρ ys := by
  simp only [LLBCSharp.IrisWP.shrTokAt, List.filter_append, List.map_append]

private theorem shrTokAt_send {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    {leaves : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBC.DataVal)}
    {ρ : LLBC.RegionVar} {γt γt' : LLBC.ThreadId}
    (hsync : ∀ l ∈ leaves, l.2.2.1.isSync = Bool.true)
    (hsm : LLBCSharp.IrisWP.ShrTokMatch xs leaves) :
    LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt (LLBCSharp.IrisWP.shrTokAt ρ xs) ⊢
      LLBCSharp.IrisWP.rawShrTokBag γt' (LLBCSharp.IrisWP.shrTokAt ρ xs) := by
  suffices hgen : ∀ (n : Nat)
      (xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val))
      (leaves : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBC.DataVal)),
      xs.length ≤ n →
      (∀ l ∈ leaves, l.2.2.1.isSync = Bool.true) →
      LLBCSharp.IrisWP.ShrTokMatch xs leaves →
      LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt (LLBCSharp.IrisWP.shrTokAt ρ xs) ⊢
        LLBCSharp.IrisWP.rawShrTokBag γt' (LLBCSharp.IrisWP.shrTokAt ρ xs) from
    hgen xs.length xs leaves (Nat.le_refl _) hsync hsm
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  intro xs leaves hlen hsync hsm
  cases leaves with
  | nil =>
    rw [LLBCSharp.IrisWP.ShrTokMatch.nil_iff] at hsm; subst hsm
    dsimp only [LLBCSharp.IrisWP.shrTokAt, List.filter, List.map, LLBCSharp.IrisWP.rawShrTokBag]
    iintro $
  | cons hd tl =>
    rcases hd with ⟨r_l, ℓ_leaf, τ', hv'⟩
    cases xs with
    | nil => simp at hsm
    | cons x rest =>
      rcases x with ⟨r_x, ℓ_pl, q, u_pl⟩
      rw [LLBCSharp.IrisWP.ShrTokMatch_cons_cons] at hsm
      rcases hsm with ⟨_, _, hmatch, _, htail⟩
      have hsync_hd : τ'.isSync = Bool.true := hsync _ (.head _)
      have hsync_tl : ∀ l ∈ tl, l.2.2.1.isSync = Bool.true := fun l hl => hsync l (.tail _ hl)
      have hhd_ent : LLBCSharp.IrisWP.rawShrTok (GF := GF) γt ℓ_pl q.toShrFrac u_pl ⊢
          LLBCSharp.IrisWP.rawShrTok γt' ℓ_pl q.toShrFrac u_pl := by
        by_cases hb : τ'.hasBorrows = Bool.true
        · simp only [hb, ↓reduceIte] at hmatch
          exact LLBCSharp.IrisWP.sym_rawShrTok_sync hsync_hd hmatch.2 hmatch.1
        · have hbf : τ'.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hb
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hmatch
          exact LLBCSharp.IrisWP.rawShrTok_sync hsync_hd hmatch
      have hrest_ent :
          LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt (LLBCSharp.IrisWP.shrTokAt ρ rest) ⊢
            LLBCSharp.IrisWP.rawShrTokBag γt' (LLBCSharp.IrisWP.shrTokAt ρ rest) := by
        cases hhr : τ'.hasRef
        · simp only [hhr, Bool.false_eq_true, ↓reduceIte] at htail
          exact ih_n rest.length (by simp at hlen; omega) rest tl (Nat.le_refl _) hsync_tl htail
        · simp only [hhr, ↓reduceIte] at htail
          cases hsp : LLBCSharp.IrisWP.splitCallShrFor τ' u_pl rest with
          | none => rw [hsp] at htail; cases htail
          | some p =>
            rcases p with ⟨xs_sub, xs_after⟩
            rw [hsp] at htail; dsimp only at htail
            rcases htail with ⟨hsub, hafter⟩
            have happ := LLBCSharp.IrisWP.splitShrListFor_eq_some_append _ hsp
            have hsub_len : xs_sub.length < n := by
              have : xs_sub.length ≤ rest.length := by rw [← happ.1]; simp
              simp at hlen; omega
            have hafter_len : xs_after.length < n := by
              have := happ.2; simp at hlen; omega
            have hsync_sub : ∀ l ∈ LLBCSharp.IrisWP.llbcShrLeaves τ' u_pl hv',
                l.2.2.1.isSync = Bool.true :=
              fun l hl => llbcShrLeaves_isSync_of_isSync_local hsync_hd hl
            have hsub_ent := ih_n xs_sub.length hsub_len xs_sub
              (LLBCSharp.IrisWP.llbcShrLeaves τ' u_pl hv') (Nat.le_refl _) hsync_sub hsub
            have hafter_ent := ih_n xs_after.length hafter_len xs_after tl
              (Nat.le_refl _) hsync_tl hafter
            rw [← happ.1, shrTokAt_append_local]
            iintro Hrest
            icases (LLBCSharp.IrisWP.rawShrTokBag_append (γt := γt) _ _).mp $$ Hrest with ⟨Hsub, Hafter⟩
            iapply (LLBCSharp.IrisWP.rawShrTokBag_append (γt := γt') _ _).mpr
            isplitl [Hsub]
            · iapply hsub_ent $$ Hsub
            · iapply hafter_ent $$ Hafter
      by_cases hrx : (r_x == ρ) = true
      · have hflt : LLBCSharp.IrisWP.shrTokAt ρ ((r_x, ℓ_pl, q, u_pl) :: rest) =
            (ℓ_pl, q.toShrFrac, u_pl) :: LLBCSharp.IrisWP.shrTokAt ρ rest := by
          simp [LLBCSharp.IrisWP.shrTokAt, hrx]
        rw [hflt]
        dsimp only [LLBCSharp.IrisWP.rawShrTokBag]
        iintro ⟨Hhd, Hrest⟩
        isplitl [Hhd]
        · iapply hhd_ent $$ Hhd
        · iapply hrest_ent $$ Hrest
      · have hrxf : (r_x == ρ) = false := Bool.eq_false_iff.mpr hrx
        have hflt : LLBCSharp.IrisWP.shrTokAt ρ ((r_x, ℓ_pl, q, u_pl) :: rest) =
            LLBCSharp.IrisWP.shrTokAt ρ rest := by
          simp [LLBCSharp.IrisWP.shrTokAt, hrxf]
        rw [hflt]
        exact hrest_ent

private theorem isSend_of_mem_llbcLoansAt {ρ : LLBC.RegionVar} {τ : LLBCSharp.Ty} {v : LLBC.Val}
    (hs : τ.isSend = Bool.true) :
    ∀ p ∈ LLBCSharp.IrisWP.llbcLoansAt ρ τ v, p.2.isSend = Bool.true := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.isSend, Bool.and_eq_true] at hs
    cases v with
    | pair v₀ v₁ =>
      intro p hp
      simp only [LLBCSharp.IrisWP.llbcLoansAt, List.mem_append] at hp
      exact hp.elim (ih₀ hs.1 p) (ih₁ hs.2 p)
    | _ => intro p hp; simp [LLBCSharp.IrisWP.llbcLoansAt] at hp
  | refMut ρ' τ' =>
    simp only [LLBCSharp.Ty.isSend] at hs
    cases v with
    | borrowMut ℓ_pl _ =>
      intro p hp
      dsimp only [LLBCSharp.IrisWP.llbcLoansAt] at hp
      by_cases heq : ρ' == ρ
      · simp only [heq, ↓reduceIte, List.mem_singleton] at hp; subst hp; exact hs
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hp
    | _ => intro p hp; simp [LLBCSharp.IrisWP.llbcLoansAt] at hp
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ =>
    intro p hp; cases v <;> simp [LLBCSharp.IrisWP.llbcLoansAt] at hp

private theorem concreteAbsInterpG_shr_in_trivial {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE)
    {γt : LLBC.ThreadId} (shrIns : List (LLBC.Loan × LLBCSharp.IrisWP.ShrFrac × LLBC.Val)) :
    let _ : HasMagicSpecs GF SpecE := { mspecs := MSpec }
    LLBCSharp.IrisWP.rawShrTokBag γt shrIns ⊢@{IProp GF}
      LLBCSharp.IrisWP.ConcreteAbsInterpG (Eff := SpecE) γt E [] [] [] shrIns
        (LLBCSharp.IrisWP.unitBackITree (Eff := SpecE)) true := by
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpec }
  iintro Hshr_back
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ _; imodintro; iexact Hshr_back
  · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ _
    have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
    subst hnil_l
    irevert Hwp_b
    dsimp only [LLBCSharp.IrisWP.unitBackITree, wpMWith]
    rw [wpWith_ret]
    iintro Hwp_b
    imod Hwp_b; imodintro
    iexists []
    isplit; · ipureintro; rfl
    iframe Hwp_b
    isplitr [Hshr_back]
    · unfold LLBCSharp.IrisWP.absMutBorrowOutputs; ipureintro; trivial
    · iexact Hshr_back

private theorem absMutBorrowOutputs_append {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {s₁ s₂ : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs₁ hvs₂ : List LLBC.DataVal},
      hvs₁.length = s₁.length →
      (LLBCSharp.IrisWP.absMutBorrowOutputs (GF := GF) γt L s₁ hvs₁ ∗
        LLBCSharp.IrisWP.absMutBorrowOutputs (GF := GF) γt L s₂ hvs₂) ⊢
        LLBCSharp.IrisWP.absMutBorrowOutputs (GF := GF) γt L (s₁ ++ s₂) (hvs₁ ++ hvs₂)
  | [], _, [], _, _ => by
    dsimp only [List.nil_append, LLBCSharp.IrisWP.absMutBorrowOutputs]
    iintro ⟨_, H₂⟩; iexact H₂
  | (ℓ, τ) :: s₁', _, hv :: hvs₁', hvs₂, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    dsimp only [List.cons_append, LLBCSharp.IrisWP.absMutBorrowOutputs]
    iintro ⟨⟨Hhd, Htl⟩, H₂⟩
    isplitl [Hhd]; · iexact Hhd
    · iapply absMutBorrowOutputs_append hlen; iframe Htl H₂
  | _ :: _, _, [], _, hlen | [], _, _ :: _, _, hlen => by simp at hlen

private theorem rawShrTokBag_append {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} :
    ∀ (xs ys : List (LLBC.Loan × LLBCSharp.IrisWP.ShrFrac × LLBC.Val)),
      (LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt xs ∗
        LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt ys) ⊢
        LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt (xs ++ ys)
  | [], ys => by
    dsimp only [List.nil_append, LLBCSharp.IrisWP.rawShrTokBag]
    iintro ⟨_, H⟩; iexact H
  | x :: xs, ys => by
    dsimp only [List.cons_append, LLBCSharp.IrisWP.rawShrTokBag]
    iintro ⟨⟨Hhd, Htl⟩, Hy⟩
    isplitl [Hhd]; · iexact Hhd
    · iapply rawShrTokBag_append; iframe Htl Hy

private theorem qp_half_add_quarter : (1 : Qp).half + Qp.quarter = Qp.threeQuarters :=
  Subtype.ext (by grind)

private theorem qp_threeQuarters_add_quarter : Qp.threeQuarters + Qp.quarter = 1 :=
  Subtype.ext (by grind)

private theorem chan_n0_sub {cid : Nat} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    (↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) : CoPset) ⊆ E :=
  CoPset.subseteq_trans (nclose_subseteq _ _)
    (CoPset.subseteq_trans (nclose_subseteq _ _)
      (CoPset.subseteq_trans LLBC.Iris.chanN_sub_syncN hsub))

private theorem syncN_sub_top : (↑LLBC.Iris.syncN : CoPset) ⊆ ⊤ :=
  CoPset.subseteq_top

private theorem chan_n1_sub {cid : Nat} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    (↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) : CoPset) ⊆ E :=
  CoPset.subseteq_trans (nclose_subseteq _ _)
    (CoPset.subseteq_trans (nclose_subseteq _ _)
      (CoPset.subseteq_trans LLBC.Iris.chanN_sub_syncN hsub))

private theorem wp_callWrap_bind {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Iris.Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {e : PL.Iris.Expr} :
    WP e @ s; E {{ w,
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val w)) @ s; E {{ Φ }} }} ⊢
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz e) @ s; E {{ Φ }} :=
  PL.Iris.wp_bind_fillItem (.callWrap lbs retBlock retSz) e

private theorem wp_callWrap_twp_local {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Iris.Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {e : PL.Iris.Expr} :
    WP e @ s; E [{ w,
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val w)) @ s; E {{ Φ }} }] ⊢
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz e) @ s; E {{ Φ }} := by
  iintro H
  iapply wp_callWrap_bind
  iapply _root_.Iris.twp.to_wp
  iexact H

/-- Shared `PL` spin-poll loop statement reading channel tag cell until `tag ≠ 0`. -/
def chanPollLoopStmt (chVar tagVar condVar : PL.Var) : PL.Stmt :=
  .loop
    (.seq (.atomicLoad (.var tagVar) (.copy (.var chVar) 1))
      (.seq (.assign (.var condVar) (.binop .eq (.copy (.var tagVar) 1) (.lit (.int 0))))
        (.ite (.copy (.var condVar) 1) (.cont 0) (.brk 0))))

theorem wp_chan_poll_loop {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {τ_R : LLBC.Ty} {cid : Nat} {bi_chan : PL.BlockId} {γ_chan γ_ch : GName}
    (env : PL.Iris.VarEnv) (chVar tagVar condVar : PL.Var)
    {b_ch b_tag b_cond : PL.BlockId} {c_tag c_cond : PL.Cell}
    (hch : env chVar = some b_ch) (htag : env tagVar = some b_tag) (hcond : env condVar = some b_cond) :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) γ_chan
      (chanPhysInv τ_R bi_chan γ_chan γ_ch) -∗
    CancelableInvariant.own γ_chan Qp.threeQuarters -∗
    (⟨b_ch, 0⟩ ↦cell .ptr ⟨bi_chan, 0⟩) -∗
    (⟨b_tag, 0⟩ ↦cell c_tag) -∗
    (⟨b_cond, 0⟩ ↦cell c_cond) -∗
    WP (PL.Iris.toRuntimeStmt env (chanPollLoopStmt chVar tagVar condVar)) @ st; E {{ w,
      ∃ (tag : Int) (vs_pad : PL.PLVal) (c_cond' : PL.Cell),
        ⌜w = PL.Iris.RtVal.val [.lit .unit] ∧ (tag = 1 ∨ tag = (-1)) ∧ vs_pad.length = τ_R.sizeof⌝ ∗
        (⟨b_ch, 0⟩ ↦cell .ptr ⟨bi_chan, 0⟩) ∗
        (⟨b_tag, 0⟩ ↦cell .lit (.int tag)) ∗
        (⟨b_cond, 0⟩ ↦cell c_cond') ∗
        (⟨bi_chan, 0⟩ ↦cell .lit (.int tag)) ∗
        (⟨bi_chan, 1⟩ ↦slice{.own 1} vs_pad) ∗
        chanTok (GF := GF) γ_ch ∗
        (if tag = 1 then
          ∃ (v_ret : LLBC.Val) (r_hv : LLBC.DataVal) (retHVs : List LLBC.DataVal)
            (γt_src : LLBC.ThreadId),
            ⌜LLBC.OwnPlainValTyLLBC τ_R v_ret r_hv⌝ ∗
            LLBC.Iris.ownVal γt_src v_ret vs_pad ∗
            chanShot γ_ch (some (r_hv, retHVs))
         else chanShot γ_ch none) }} := by
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub0 : (↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) : CoPset) ⊆ E := chan_n0_sub hsub
  dsimp only [chanPollLoopStmt, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hch, htag, hcond]
  dsimp only
  iintro #Hcinv Ho_phys Hch Htag Hcond
  ihave Htag_ex : (iprop(∃ ct : PL.Cell, ⟨b_tag, 0⟩ ↦cell ct) : IProp GF) $$ [Htag]
  · iexists c_tag; iexact Htag
  ihave Hcond_ex : (iprop(∃ cc : PL.Cell, ⟨b_cond, 0⟩ ↦cell cc) : IProp GF) $$ [Hcond]
  · iexists c_cond; iexact Hcond
  iloeb as IH
  icases Htag_ex with ⟨%c_tag, Htag⟩
  icases Hcond_ex with ⟨%c_cond, Hcond⟩
  pl_steps
  iapply _root_.Iris.wp_atomic
  imod (CancelableInvariant.acc_strong E ((LLBC.Iris.chanN .@ cid) .@ (0 : Nat))
      γ_chan Qp.threeQuarters (chanPhysInv τ_R bi_chan γ_chan γ_ch) hsub0) $$ Hcinv Ho_phys
    with ⟨Hphys, Ho_phys, Hclose⟩
  icases Hphys with >Hphys
  iunfold chanPhysInv at Hphys
  icases Hphys with (H0 | H1 | Hm1)
  · icases H0 with Hcell0
    imodintro
    iapply (PL.Iris.wp_atomic_load (s := st) (E := E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)))
      (addr := ⟨bi_chan, 0⟩) (c := .lit (.int 0))) $$ Hcell0
    iintro !> Hcell0'
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat))) [Hcell0'] with -
    · ileft; inext; iunfold chanPhysInv; ileft; iexact Hcell0'
    rw [subset_union_diff hsub0]
    imodintro
    pl_steps
    rw [show (if True then (1 : Int) else 0) = 1 from rfl] at *
    dsimp only [PL.PLVal.int] at *
    pl_steps
    iapply PL.Iris.wp_loop_cont_zero
    iapply IH $$ Ho_phys Hch [Htag] [Hcond]
    · iexists (.lit (.int 0)); iexact Htag
    · iexists PL.Cell.true; iexact Hcond
  · icases H1 with ⟨%vs_ret, %v_ret, %r_hv, %retHVs, %γt_src,
      %⟨hplain_ret, hlen_ret⟩, Hcell1, Hsl_ret, Hown_ret, Ho_q, Htok, #Hshot⟩
    ihave Ho_full : CancelableInvariant.own γ_chan (1 : Qp) $$ [Ho_phys Ho_q]
    · have hcomb := Fractional.fractional
        (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan q) Qp.threeQuarters Qp.quarter
      rw [qp_threeQuarters_add_quarter] at hcomb
      iapply hcomb.mpr; iframe Ho_phys Ho_q
    imodintro
    iapply (PL.Iris.wp_atomic_load (s := st) (E := E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)))
      (addr := ⟨bi_chan, 0⟩) (c := .lit (.int 1))) $$ Hcell1
    iintro !> Hcell1'
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat))) [Ho_full] with -
    · iright; iexact Ho_full
    rw [subset_union_diff hsub0]
    imodintro
    pl_steps
    rw [show (if (1 : Int) = 0 then (1 : Int) else 0) = 0 from rfl] at *
    dsimp only [PL.PLVal.int] at *
    pl_steps
    iapply PL.Iris.wp_loop_brk_zero
    iintro !>
    iexists 1, vs_ret, PL.Cell.false
    isplit; · ipureintro; exact ⟨rfl, Or.inl rfl, hlen_ret⟩
    iframe Hch Htag Hcond Hcell1' Hsl_ret Htok
    simp only [↓reduceIte]
    iexists v_ret, r_hv, retHVs, γt_src
    isplit; · ipureintro; exact hplain_ret
    iframe Hown_ret Hshot
  · icases Hm1 with ⟨%vs_pad, %hlen_pad, Hcellm1, Hsl_pad, Ho_q, Htok, #Hshot⟩
    ihave Ho_full : CancelableInvariant.own γ_chan (1 : Qp) $$ [Ho_phys Ho_q]
    · have hcomb := Fractional.fractional
        (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan q) Qp.threeQuarters Qp.quarter
      rw [qp_threeQuarters_add_quarter] at hcomb
      iapply hcomb.mpr; iframe Ho_phys Ho_q
    imodintro
    iapply (PL.Iris.wp_atomic_load (s := st) (E := E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)))
      (addr := ⟨bi_chan, 0⟩) (c := .lit (.int (-1)))) $$ Hcellm1
    iintro !> Hcellm1'
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat))) [Ho_full] with -
    · iright; iexact Ho_full
    rw [subset_union_diff hsub0]
    imodintro
    pl_steps
    rw [show (if (-1 : Int) = 0 then (1 : Int) else 0) = 0 from rfl] at *
    dsimp only [PL.PLVal.int] at *
    pl_steps
    iapply PL.Iris.wp_loop_brk_zero
    iintro !>
    iexists (-1), vs_pad, PL.Cell.false
    isplit; · ipureintro; exact ⟨rfl, Or.inr rfl, hlen_pad⟩
    iframe Hch Htag Hcond Hcellm1' Hsl_pad Htok
    simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
    iexact Hshot

theorem chan_cancel_res {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {cid : Nat} {γ_ch γ_res : GName}
    {Φ_child : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF}
    {opt_r : Option (LLBC.DataVal × List LLBC.DataVal)} :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) γ_res
      (chanResInv γ_ch γ_res Φ_child) -∗
    CancelableInvariant.own γ_res (1 : Qp).half -∗
    chanTok γ_ch -∗
    chanShot γ_ch opt_r ={E}=∗
    ▷ Φ_child opt_r := by
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub1 : (↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) : CoPset) ⊆ E := chan_n1_sub hsub
  iintro #Hcinv Ho_res Htok #Hshot
  imod (CancelableInvariant.acc_strong E ((LLBC.Iris.chanN .@ cid) .@ (1 : Nat))
      γ_res (1 : Qp).half (chanResInv γ_ch γ_res Φ_child) hsub1) $$ Hcinv Ho_res
    with ⟨Hres, Ho_res, Hclose⟩
  iunfold chanResInv at Hres
  icases Hres with (Hbad | Hdone)
  · icases Hbad with >Htok_bad
    iexfalso
    iapply chanTok_excl $$ Htok Htok_bad
  · icases Hdone with ⟨%opt_r', >Hshot', >Ho_res', HΦ⟩
    icases chanShot_agree $$ Hshot Hshot' with %heq_opt
    subst heq_opt
    icombine_half Ho_res Ho_res' as Ho_full
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat))) [Ho_full] with -
    · iright; iexact Ho_full
    rw [subset_union_diff hsub1]
    imodintro
    iexact HΦ

theorem wp_chan_finish_val {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    {τ_R : LLBC.Ty} {cid : Nat} {bi_chan : PL.BlockId} {γ_chan γ_ch γ_res : GName}
    {Ψ_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF}
    {vs_ret : PL.PLVal} {v_ret : LLBC.Val} {r_hv : LLBC.DataVal} {retHVs : List LLBC.DataVal}
    {γt_src : LLBC.ThreadId}
    (hplain : LLBC.OwnPlainValTyLLBC τ_R v_ret r_hv) (hlen : vs_ret.length = τ_R.sizeof) :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) γ_chan
      (chanPhysInv τ_R bi_chan γ_chan γ_ch) -∗
    CancelableInvariant.own γ_chan Qp.quarter -∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) γ_res
      (chanResInv γ_ch γ_res Ψ_res) -∗
    CancelableInvariant.own γ_res (1 : Qp).half -∗
    chanPending γ_ch -∗
    (⟨bi_chan, 1⟩ ↦slice vs_ret) -∗
    LLBC.Iris.ownVal γt_src v_ret vs_ret -∗
    Ψ_res (some (r_hv, retHVs)) -∗
    WP (PL.Iris.Expr.atomicStore (.val (.val [.ptr ⟨bi_chan, 0⟩])) (.val (.val [.lit (.int 1)])))
      @ st; ⊤ {{ _w, iprop(True) }} := by
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub0 : (↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) : CoPset) ⊆ ⊤ := chan_n0_sub syncN_sub_top
  have hsub1 : (↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) : CoPset) ⊆ ⊤ := chan_n1_sub syncN_sub_top
  iintro #Hcinv0 Ho_chan #Hcinv1 Ho_res Hpend Hsl_ret Hown_ret HΨ_res
  iapply _root_.Iris.fupd_wp
  imod (CancelableInvariant.acc hsub1) $$ Hcinv1 Ho_res with ⟨Hres, Ho_res, Hclose1⟩
  iunfold chanResInv at Hres
  icases Hres with (Htok | Hbad)
  · icases Htok with >Htok
    imod (chan_shoot (some (r_hv, retHVs))) $$ Hpend with #Hshot
    imod Hclose1 $$ [Ho_res HΨ_res] with -
    · inext; iunfold chanResInv; iright
      iexists (some (r_hv, retHVs))
      iframe Hshot Ho_res HΨ_res
    imodintro
    iapply _root_.Iris.wp_atomic
    imod (CancelableInvariant.acc hsub0) $$ Hcinv0 Ho_chan with ⟨Hphys, Ho_chan, Hclose0⟩
    icases Hphys with >Hphys
    iunfold chanPhysInv at Hphys
    icases Hphys with (H0 | H1 | Hm1)
    · icases H0 with Hcell0
      imodintro
      iapply (PL.Iris.wp_atomic_store (s := st)
        (E := ⊤ \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)))
        (addr := ⟨bi_chan, 0⟩) (old_c := .lit (.int 0)) (c := .lit (.int 1))) $$ Hcell0
      iintro !> Hcell1
      imod Hclose0 $$ [Hcell1 Hsl_ret Hown_ret Ho_chan Htok] with -
      · inext; iunfold chanPhysInv; iright; ileft
        iexists vs_ret, v_ret, r_hv, retHVs, γt_src
        isplit; · ipureintro; exact ⟨hplain, hlen⟩
        iframe Hcell1 Hsl_ret Hown_ret Ho_chan Htok Hshot
      imodintro; itrivial
    · icases H1 with ⟨%_, %_, %_, %_, %_, _, _, _, _, _, Htok_bad, _⟩
      iexfalso; iapply chanTok_excl $$ Htok Htok_bad
    · icases Hm1 with ⟨%_, _, _, _, _, Htok_bad, _⟩
      iexfalso; iapply chanTok_excl $$ Htok Htok_bad
  · icases Hbad with ⟨%opt_bad, Hbad''⟩
    icases Hbad'' with ⟨>Hshot_bad, _⟩
    iexfalso; iapply chanPending_shot_excl $$ Hpend Hshot_bad

theorem wp_chan_finish_panic {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    {τ_R : LLBC.Ty} {cid : Nat} {bi_chan : PL.BlockId} {γ_chan γ_ch γ_res : GName}
    {Ψ_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF}
    {vs_pad : PL.PLVal} (hlen : vs_pad.length = τ_R.sizeof) :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) γ_chan
      (chanPhysInv τ_R bi_chan γ_chan γ_ch) -∗
    CancelableInvariant.own γ_chan Qp.quarter -∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) γ_res
      (chanResInv γ_ch γ_res Ψ_res) -∗
    CancelableInvariant.own γ_res (1 : Qp).half -∗
    chanPending γ_ch -∗
    (⟨bi_chan, 1⟩ ↦slice vs_pad) -∗
    Ψ_res none -∗
    WP (PL.Iris.Expr.atomicStore (.val (.val [.ptr ⟨bi_chan, 0⟩])) (.val (.val [.lit (.int (-1))])))
      @ st; ⊤ {{ _w, iprop(True) }} := by
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub0 : (↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) : CoPset) ⊆ ⊤ := chan_n0_sub syncN_sub_top
  have hsub1 : (↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) : CoPset) ⊆ ⊤ := chan_n1_sub syncN_sub_top
  iintro #Hcinv0 Ho_chan #Hcinv1 Ho_res Hpend Hsl_pad HΨ_res
  iapply _root_.Iris.fupd_wp
  imod (CancelableInvariant.acc hsub1) $$ Hcinv1 Ho_res with ⟨Hres, Ho_res, Hclose1⟩
  iunfold chanResInv at Hres
  icases Hres with (Htok | Hbad)
  · icases Htok with >Htok
    imod (chan_shoot none) $$ Hpend with #Hshot
    imod Hclose1 $$ [Ho_res HΨ_res] with -
    · inext; iunfold chanResInv; iright
      iexists none
      iframe Hshot Ho_res HΨ_res
    imodintro
    iapply _root_.Iris.wp_atomic
    imod (CancelableInvariant.acc hsub0) $$ Hcinv0 Ho_chan with ⟨Hphys, Ho_chan, Hclose0⟩
    icases Hphys with >Hphys
    iunfold chanPhysInv at Hphys
    icases Hphys with (H0 | H1 | Hm1)
    · icases H0 with Hcell0
      imodintro
      iapply (PL.Iris.wp_atomic_store (s := st)
        (E := ⊤ \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)))
        (addr := ⟨bi_chan, 0⟩) (old_c := .lit (.int 0)) (c := .lit (.int (-1)))) $$ Hcell0
      iintro !> Hcellm1
      imod Hclose0 $$ [Hcellm1 Hsl_pad Ho_chan Htok] with -
      · inext; iunfold chanPhysInv; iright; iright
        iexists vs_pad
        isplit; · ipureintro; exact hlen
        iframe Hcellm1 Hsl_pad Ho_chan Htok Hshot
      imodintro; itrivial
    · icases H1 with ⟨%_, %_, %_, %_, %_, _, _, _, _, _, Htok_bad, _⟩
      iexfalso; iapply chanTok_excl $$ Htok Htok_bad
    · icases Hm1 with ⟨%_, _, _, _, _, Htok_bad, _⟩
      iexfalso; iapply chanTok_excl $$ Htok Htok_bad
  · icases Hbad with ⟨%opt_bad, Hbad''⟩
    icases Hbad'' with ⟨>Hshot_bad, _⟩
    iexfalso; iapply chanPending_shot_excl $$ Hpend Hshot_bad

theorem wp_threadRoot_chan_child_with {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE)
    {lp : LinkedProg SpecE}
    {cbName : LLBC.FunName} {cb_sig : LLBC.FunSig} {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt}
    {τ_Env τ_R : LLBC.Ty} {regions : List LLBC.RegionVar}
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hsig_eq : cb_sig =
      { name := cbName, params := [("env", τ_Env)], retTy := τ_R, regions := regions, emitBack := false })
    (hreg_cases : regions = [] ∨ ∃ r_env, regions = [r_env])
    (hret_nb : τ_R.hasBorrows = Bool.false)
    (henv_send : τ_Env.isSend = Bool.true)
    (hm_false_of_nil : regions = [] → (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false)
    (henv_noproj : (LLBCSharp.toSymbolicTy τ_Env).hasProjTy = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows,
        LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false])
    {γt_parent γt_child : LLBC.ThreadId}
    {v_env : LLBC.Val} {hv_env : LLBC.DataVal} {vs_env : PL.PLVal}
    {shrArgs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    (hll_env : v_env.isLLBC = Bool.true)
    (htm_env : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env)
    (hsm_env : LLBCSharp.IrisWP.ShrTokMatch shrArgs
      (LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env))
    {cid : Nat} {bi_chan : PL.BlockId} {γ_chan γ_ch γ_res : GName}
    {Φ_child Ψ_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF}
    (hm : Bool := (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows)
    (hm_eq : hm = (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows := by rfl)
    (Hpack_none : Φ_child none ⊢ Ψ_res none)
    (Hpack_some : ∀ r_hv retHVs,
      (if regions.isEmpty then iprop(True)
       else ∀ r_env, ⌜regions = [r_env]⌝ -∗
         LLBCSharp.IrisWP.absMutBorrowOutputs γt_parent id
           (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env) v_env) retHVs ∗
         LLBCSharp.IrisWP.rawShrTokBag γt_parent (LLBCSharp.IrisWP.shrTokAt r_env shrArgs)) -∗
      Φ_child (some (r_hv, retHVs)) -∗ Ψ_res (some (r_hv, retHVs))) :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt_child }
    □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
        @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ SpecE
          { mspecs := MSpecs γt' } lp.toSymbolicProg lp.fnEnv) -∗
    LLBC.Iris.LLBCThread γt_child -∗
    LLBC.Iris.ownVal γt_parent v_env vs_env -∗
    LLBCSharp.IrisWP.rawShrTokBag γt_parent
      (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
    (⟨bi_chan, 1⟩ ↦slice List.replicate τ_R.sizeof .bot) -∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) γ_chan
      (chanPhysInv τ_R bi_chan γ_chan γ_ch) -∗
    CancelableInvariant.own γ_chan Qp.quarter -∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) γ_res
      (chanResInv γ_ch γ_res Ψ_res) -∗
    CancelableInvariant.own γ_res (1 : Qp).half -∗
    chanPending γ_ch -∗
    ▷ LeanDev.ITree.Iris.wpMWith ⊤ (Φ_child none)
        (if regions.isEmpty then
          ITree.bind (cb_sem [hv_env]) fun (r, _) => .ret (r, [])
         else
          scopeBranchITree hm cb_sem hv_env)
        (fun res => Φ_child (some res)) -∗
    WP (PL.Iris.Expr.threadRoot ⟨bi_chan, 0⟩
        (PL.Iris.Expr.call cbName (PL.Iris.EctxItem.valExprs [vs_env]))) @ st; ⊤ {{ _w, iprop(True) }} := by
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt_child }
  iintro #HAll Hth Hown_env Hshr_env Hsl_pad #Hcinv0 Ho_chan #Hcinv1 Ho_res Hpend Hwp_cb
  have henv_send_sym : (LLBCSharp.toSymbolicTy τ_Env).isSend = Bool.true :=
    (isSend_toSymbolicTy τ_Env).trans henv_send
  ihave Hown_env_c : LLBC.Iris.ownVal γt_child v_env vs_env $$ [Hown_env]
  · iapply LLBCSharp.IrisWP.tyMatchesLLBC_send henv_send_sym htm_env $$ Hown_env
  ihave Hshr_env_c : LLBCSharp.IrisWP.rawShrTokBag γt_child
      (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) $$ [Hshr_env]
  · have hsync := LLBCSharp.IrisWP.tyMatchesLLBC_shrLeaves_isSync henv_send_sym htm_env
    iapply LLBCSharp.IrisWP.shrTokMatch_send hsync hsm_env $$ Hshr_env
  have hlen_pls_cb : ([vs_env] : List PL.PLVal).length = cb_sig.toSymbolicStub.params.length := by
    rw [hsig_eq]; rfl
  let idx_cb : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
    { fnName := cbName
      fd := { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body }
      hfd := hcb_fd
      arg_pls := [vs_env]
      arg_llbcs := [v_env]
      arg_hvs := [hv_env]
      shrArgs := shrArgs
      hlen_pls := hlen_pls_cb
      Φ_panic := Φ_child none
      Ψ_itree := fun (r, backs) =>
        wpWith (MSpecs γt_child) ⊤ (Φ_child none)
          (if regions.isEmpty then .ret (r, [])
           else if hm then
             match backs with
             | [back] => ITree.bind (back []) fun retHVs => .ret (r, retHVs)
             | _ => ITree.panic
           else .ret (r, []))
          (fun res => Φ_child (some res)) }
  iapply PL.Iris.wp_threadRoot_bind
  ihave HProg := HAll $$ %γt_child %⊤ []
  · ipureintro; exact syncN_sub_top
  iunfold LLBCSharp.IrisWP.ProgFnSpecs at HProg
  iunfold LLBC.Iris.LAllFnSpecs at HProg
  iunfold LLBC.Iris.LWP at HProg
  ihave Hcb_call := HProg $$ %idx_cb [Hown_env_c Hshr_env_c Hwp_cb] Hth
  · unfold LLBCSharp.IrisWP.funSpecPre
    iexists cb_sem
    have htm_cb : List.Forall₂
        (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        idx_cb.fd.params (idx_cb.arg_llbcs.zip idx_cb.arg_hvs) := by
      dsimp only [idx_cb]; rw [hsig_eq]
      exact .cons htm_env .nil
    have hshr_cb : LLBCSharp.IrisWP.ShrTokMatch idx_cb.shrArgs
        ((idx_cb.fd.params.zip (idx_cb.arg_llbcs.zip idx_cb.arg_hvs)).flatMap
          fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
      dsimp only [idx_cb]; rw [hsig_eq]
      simp only [LLBC.FunSig.toSymbolicStub, List.map, List.zip_cons_cons, List.zip_nil_left,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hsm_env
    have hlen_ll_cb : idx_cb.arg_llbcs.length = idx_cb.fd.params.length := by
      dsimp only [idx_cb]; rw [hsig_eq]; rfl
    have hlen_hv_cb : idx_cb.arg_hvs.length = idx_cb.fd.params.length := by
      dsimp only [idx_cb]; rw [hsig_eq]; rfl
    isplit; · ipureintro; exact ⟨hcb_sem, hlen_ll_cb, hlen_hv_cb, htm_cb, hshr_cb⟩
    isplitl [Hown_env_c]
    · dsimp only [idx_cb, List.zip, List.zipWith]
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hown_env_c]
      · isplit; · ipureintro; exact hll_env
        · iexact Hown_env_c
      · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
    isplitl [Hshr_env_c]
    · dsimp only [idx_cb]; iexact Hshr_env_c
    · iintro !>
      irevert Hwp_cb
      dsimp only [idx_cb]
      cases hre : regions.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [scopeBranchITree, wpMWith]
        erw [LeanDev.ITree.Iris.wpWith_bind_eq]
        iintro H; iexact H
      · simp only [↓reduceIte]
        dsimp only [wpMWith]
        erw [LeanDev.ITree.Iris.wpWith_bind_eq]
        iintro H; iexact H
  irevert Hcb_call
  dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs, idx_cb]
  iintro Hcb_call
  iapply _root_.Iris.wp_wand $$ Hcb_call
  iintro %w_cb ⟨_, Hpost⟩
  cases w_cb with
  | eff eff =>
    cases eff with
    | panic =>
      irevert Hpost
      dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
      iintro Hpanic
      iapply PL.Iris.wp_threadRoot_panic
      iintro !>
      iapply _root_.Iris.fupd_wp
      imod Hpanic
      imodintro
      ihave HΨ := Hpack_none $$ Hpanic
      iapply (wp_chan_finish_panic List.length_replicate) $$
        Hcinv0 Ho_chan Hcinv1 Ho_res Hpend Hsl_pad HΨ
    | ret | brk _ | cont _ =>
      irevert Hpost; dsimp only [LLBCSharp.IrisWP.funSpecPost]; iintro Hbad; iexfalso; iexact Hbad
  | val vs_ret =>
    irevert Hpost
    dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
    iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets,
      ⟨%hlen_ret, %hll_ret, %hol_ret, %hsz_ret, %htm_ret, %hlen_b, %hsm_ret⟩,
      Hown_ret, Hraw_ret, Hfupd_k, Hconc_list⟩
    have hret_nb_sym : (LLBCSharp.toSymbolicTy τ_R).hasBorrows = Bool.false :=
      (hasBorrows_toSymbolicTy τ_R).trans hret_nb
    have hret_sz_sym : (LLBCSharp.toSymbolicTy τ_R).sizeof = τ_R.sizeof := sizeof_toSymbolicTy τ_R
    have hlen_ret' : vs_ret.length = τ_R.sizeof := by
      rw [hsig_eq] at hlen_ret; exact hlen_ret.trans hret_sz_sym
    have hplain_ret : LLBC.OwnPlainValTyLLBC τ_R v_ret_llbc hv_ret := by
      rw [hsig_eq] at htm_ret
      exact tyMatchesLLBC_to_ownPlainValTyLLBC hret_nb htm_ret
    have hshrRets_nil : shrRets = [] := by
      rw [hsig_eq] at htm_ret hsm_ret
      dsimp only [LLBC.FunSig.toSymbolicStub] at htm_ret hsm_ret
      have hleaves := llbcShrLeaves_eq_nil_of_hasBorrows hret_nb_sym htm_ret
      rw [hleaves] at hsm_ret; exact LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hsm_ret
    subst hshrRets_nil
    have hpos : 1 ≤ τ_R.sizeof := LLBC.Ty.sizeof_pos τ_R
    have hne_empty : vs_ret.isEmpty = false := by
      cases hvs : vs_ret with
      | nil => simp [hvs] at hlen_ret'; omega
      | cons _ _ => rfl
    have hne_pad : List.replicate τ_R.sizeof PL.Cell.bot ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hlen_store : vs_ret.length = (List.replicate τ_R.sizeof PL.Cell.bot).length := by
      simp [hlen_ret']
    iapply PL.Iris.wp_threadRoot_val
    iintro !>
    rw [hne_empty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply PL.Iris.wp_seq
    rw [show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
    iapply (PL.Iris.wp_store hne_pad hlen_store) $$ Hsl_pad
    iintro !> Hsl_vs
    iintro !>
    have hret_loans : ∀ ρ, LLBCSharp.IrisWP.llbcLoansAt ρ (LLBCSharp.toSymbolicTy τ_R) v_ret_llbc = [] :=
      fun ρ => llbcLoansAt_eq_nil_of_hasBorrows ρ hret_nb_sym
    rcases hreg_cases with rfl | ⟨r_env, rfl⟩
    · have hcb_mut : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).hasMutSignature = Bool.false := by
        dsimp only [LLBCSharp.FunDecl.hasMutSignature, LLBC.FunSig.toSymbolicStub]
        rw [hsig_eq]
        dsimp only [List.map, List.any]
        rw [hm_false_of_nil rfl, hasMutBorrows_false_of_hasBorrows_false hret_nb_sym]
        decide
      have hcb_regs : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).regions = [] := by
        dsimp only [LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]
      irevert Hfupd_k
      rw [hcb_mut]
      simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
      iintro Hfupd_k
      iapply _root_.Iris.fupd_wp
      imod Hfupd_k
      irevert Hfupd_k
      rw [LeanDev.ITree.Iris.wpWith_ret]
      iintro Hfupd_ret
      imod Hfupd_ret
      imodintro
      ihave HΨ : Ψ_res (some (hv_ret, [])) $$ [Hfupd_ret]
      · iapply (Hpack_some hv_ret [])
        · simp only [List.isEmpty_nil, ↓reduceIte]; ipureintro; trivial
        · iexact Hfupd_ret
      iapply (wp_chan_finish_val hplain_ret hlen_ret') $$
        Hcinv0 Ho_chan Hcinv1 Ho_res Hpend Hsl_vs Hown_ret HΨ
    · have hcb_mut : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).hasMutSignature = hm := by
        dsimp only [LLBCSharp.FunDecl.hasMutSignature, LLBC.FunSig.toSymbolicStub]
        rw [hsig_eq, hm_eq]
        dsimp only [List.map, List.any]
        rw [hasMutBorrows_false_of_hasBorrows_false hret_nb_sym, Bool.or_false, Bool.or_false]
      have hcb_emit : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).emitBack = false := by
        dsimp only [LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]
      have hcb_regs : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).regions = [r_env] := by
        dsimp only [LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]
      have hparams_cb : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).params = [("env", LLBCSharp.toSymbolicTy τ_Env)] := by
        dsimp only [LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]; rfl
      have hret_cb : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).retTy = LLBCSharp.toSymbolicTy τ_R := by
        dsimp only [LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]
      have hcb_noproj : ({ cb_sig.toSymbolicStub with
            locals := cb_locals, retVar := cb_retVar, body := cb_body } :
            LLBCSharp.FunDecl).hasProjSig = Bool.false := by
        dsimp only [LLBCSharp.FunDecl.hasProjSig, LLBC.FunSig.toSymbolicStub]
        rw [hsig_eq]
        dsimp only [List.map, List.any, List.isEmpty]
        rw [henv_noproj, LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hret_nb_sym]
        rfl
      irevert Hfupd_k Hconc_list
      rw [hcb_mut]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases hm with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro Hfupd_k Hconc_list
        irevert Hconc_list
        rw [show cb_sig.toSymbolicStub.regions.zip
              (List.map (fun _ => LLBCSharp.IrisWP.unitBackITree (Eff := SpecE))
                cb_sig.toSymbolicStub.regions) =
              [(r_env, LLBCSharp.IrisWP.unitBackITree)] from by rw [hcb_regs]; rfl]
        rw [show ({ cb_sig.toSymbolicStub with
              locals := cb_locals, retVar := cb_retVar, body := cb_body } :
              LLBCSharp.FunDecl).hasProjSig = Bool.false from hcb_noproj]
        rw [show Bool.not cb_sig.toSymbolicStub.emitBack = Bool.true from by rw [hcb_emit]; rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro Hconc_list
        icases BI.BigSepL.bigSepL_singleton.mp $$ Hconc_list with Hconc
        iunfold LLBCSharp.IrisWP.ConcreteAbsInterpG at Hconc
        icases Hconc with ⟨Hshr_back, -⟩
        iapply _root_.Iris.fupd_wp
        imod Hfupd_k
        irevert Hfupd_k
        rw [LeanDev.ITree.Iris.wpWith_ret]
        iintro HΦ_k
        imod HΦ_k
        have hshr_nil : LLBCSharp.IrisWP.shrTokAt r_env ([] : List _) = [] := rfl
        irevert Hshr_back
        dsimp only
        rw [hshr_nil]
        iintro Hshr_back
        imod Hshr_back $$ [] [] with Hshr_c
        · ipureintro; rfl
        · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
        ihave Hshr_p : LLBCSharp.IrisWP.rawShrTokBag γt_parent (LLBCSharp.IrisWP.shrTokAt r_env shrArgs)
            $$ [Hshr_c]
        · have hsync_all := LLBCSharp.IrisWP.tyMatchesLLBC_shrLeaves_isSync henv_send_sym htm_env
          iapply (shrTokAt_send hsync_all hsm_env)
          iexact Hshr_c
        have hmut_f : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false := hm_eq.symm
        have hloans_nil : LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env) v_env = [] :=
          llbcLoansAt_eq_nil_of_hasMutBorrows_false r_env hmut_f
        imodintro
        ihave HΨ : Ψ_res (some (hv_ret, [])) $$ [Hshr_p HΦ_k]
        · iapply (Hpack_some hv_ret []) $$ [Hshr_p] [HΦ_k]
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            iintro %r' %hr'
            injection hr' with hr_eq
            subst hr_eq
            isplitr [Hshr_p]
            · rw [hloans_nil]; unfold LLBCSharp.IrisWP.absMutBorrowOutputs; ipureintro; trivial
            · iexact Hshr_p
          · iexact HΦ_k
        iapply (wp_chan_finish_val hplain_ret hlen_ret') $$
          Hcinv0 Ho_chan Hcinv1 Ho_res Hpend Hsl_vs Hown_ret HΨ
      | true =>
        simp only [↓reduceIte]
        rw [hcb_mut, hcb_regs] at hlen_b
        dsimp only [List.length] at hlen_b
        rcases backHVs with _ | ⟨back_0, _ | _⟩ <;> try (simp at hlen_b)
        iintro Hfupd_k Hconc_list
        irevert Hconc_list
        rw [show cb_sig.toSymbolicStub.regions.zip [back_0] = [(r_env, back_0)] from by
          rw [hcb_regs]; rfl]
        rw [show ({ cb_sig.toSymbolicStub with
              locals := cb_locals, retVar := cb_retVar, body := cb_body } :
              LLBCSharp.FunDecl).hasProjSig = Bool.false from hcb_noproj]
        rw [show Bool.not cb_sig.toSymbolicStub.emitBack = Bool.true from by rw [hcb_emit]; rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro Hconc_list
        icases BI.BigSepL.bigSepL_singleton.mp $$ Hconc_list with Hconc
        iunfold LLBCSharp.IrisWP.ConcreteAbsInterpG at Hconc
        icases Hconc with ⟨-, Hconc_b⟩
        have hshr_nil : LLBCSharp.IrisWP.shrTokAt r_env ([] : List _) = [] := rfl
        irevert Hconc_b
        rw [hparams_cb, hret_cb]
        dsimp only [List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rw [hret_loans r_env, hshr_nil]
        iintro Hconc_b
        iapply _root_.Iris.fupd_wp
        imod Hfupd_k
        irevert Hfupd_k
        erw [LeanDev.ITree.Iris.wpWith_bind_eq]
        iintro Hwp_b
        imod Hconc_b $$ %(@List.nil LLBC.DataVal) %(Φ_child none)
          %(fun retHVs => wpWith (MSpecs γt_child) ⊤ (Φ_child none)
            (.ret (hv_ret, retHVs)) (fun res => Φ_child (some res)))
          %rfl Hwp_b [] []
          with ⟨%retHVs, %_, Hwp_ret, Hborr_c, Hshr_c⟩
        · unfold LLBCSharp.IrisWP.absMutLoanInputs; ipureintro; trivial
        · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
        have hfm_borr :
            (List.flatMap
              (fun q : (String × LLBCSharp.Ty) × LLBC.Val =>
                LLBCSharp.IrisWP.llbcLoansAt r_env q.fst.snd q.snd)
              [(("env", LLBCSharp.toSymbolicTy τ_Env), v_env)]) =
            LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env) v_env := by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        irevert Hwp_ret Hborr_c
        rw [hfm_borr]
        dsimp only
        rw [LeanDev.ITree.Iris.wpWith_ret]
        iintro HΦ_k Hborr_c
        imod HΦ_k
        ihave Hborr_p : LLBCSharp.IrisWP.absMutBorrowOutputs γt_parent id
            (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env) v_env) retHVs
            $$ [Hborr_c]
        · iapply (LLBCSharp.IrisWP.absMutBorrowOutputs_send (γt := γt_child) (γt' := γt_parent)
            (isSend_of_mem_llbcLoansAt henv_send_sym))
          iexact Hborr_c
        ihave Hshr_p : LLBCSharp.IrisWP.rawShrTokBag γt_parent (LLBCSharp.IrisWP.shrTokAt r_env shrArgs)
            $$ [Hshr_c]
        · have hsync_all := LLBCSharp.IrisWP.tyMatchesLLBC_shrLeaves_isSync henv_send_sym htm_env
          iapply (shrTokAt_send hsync_all hsm_env)
          iexact Hshr_c
        imodintro
        ihave HΨ : Ψ_res (some (hv_ret, retHVs)) $$ [Hborr_p Hshr_p HΦ_k]
        · iapply (Hpack_some hv_ret retHVs) $$ [Hborr_p Hshr_p] [HΦ_k]
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            iintro %r' %hr'
            injection hr' with hr_eq
            subst hr_eq
            iframe Hborr_p Hshr_p
          · iexact HΦ_k
        iapply (wp_chan_finish_val hplain_ret hlen_ret') $$
          Hcinv0 Ho_chan Hcinv1 Ho_res Hpend Hsl_vs Hown_ret HΨ

theorem wp_threadRoot_chan_child {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    {lp : LinkedProg SpecE}
    {cbName : LLBC.FunName} {cb_sig : LLBC.FunSig} {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt}
    {τ_Env τ_R : LLBC.Ty} {regions : List LLBC.RegionVar}
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hsig_eq : cb_sig =
      { name := cbName, params := [("env", τ_Env)], retTy := τ_R, regions := regions, emitBack := false })
    (hreg_cases : regions = [] ∨ ∃ r_env, regions = [r_env])
    (hret_nb : τ_R.hasBorrows = Bool.false)
    (henv_send : τ_Env.isSend = Bool.true)
    (hm_false_of_nil : regions = [] → (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false)
    (henv_noproj : (LLBCSharp.toSymbolicTy τ_Env).hasProjTy = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows,
        LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false])
    {γt_parent γt_child : LLBC.ThreadId}
    {v_env : LLBC.Val} {hv_env : LLBC.DataVal} {vs_env : PL.PLVal}
    {shrArgs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    (hll_env : v_env.isLLBC = Bool.true)
    (htm_env : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env)
    (hsm_env : LLBCSharp.IrisWP.ShrTokMatch shrArgs
      (LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env))
    {cid : Nat} {bi_chan : PL.BlockId} {γ_chan γ_ch γ_res : GName}
    {Φ_child Ψ_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF}
    (hm : Bool := (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows)
    (hm_eq : hm = (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows := by rfl)
    (Hpack_none : Φ_child none ⊢ Ψ_res none)
    (Hpack_some : ∀ r_hv retHVs,
      (if regions.isEmpty then iprop(True)
       else ∀ r_env, ⌜regions = [r_env]⌝ -∗
         LLBCSharp.IrisWP.absMutBorrowOutputs γt_parent id
           (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env) v_env) retHVs ∗
         LLBCSharp.IrisWP.rawShrTokBag γt_parent (LLBCSharp.IrisWP.shrTokAt r_env shrArgs)) -∗
      Φ_child (some (r_hv, retHVs)) -∗ Ψ_res (some (r_hv, retHVs))) :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    letI : HasMagicSpecs GF SpecE := { mspecs := spawnScopeMSpecs lp.fnEnv γt_child }
    □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
        @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ SpecE
          { mspecs := spawnScopeMSpecs lp.fnEnv γt' } lp.toSymbolicProg lp.fnEnv) -∗
    LLBC.Iris.LLBCThread γt_child -∗
    LLBC.Iris.ownVal γt_parent v_env vs_env -∗
    LLBCSharp.IrisWP.rawShrTokBag γt_parent
      (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
    (⟨bi_chan, 1⟩ ↦slice List.replicate τ_R.sizeof .bot) -∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) γ_chan
      (chanPhysInv τ_R bi_chan γ_chan γ_ch) -∗
    CancelableInvariant.own γ_chan Qp.quarter -∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) γ_res
      (chanResInv γ_ch γ_res Ψ_res) -∗
    CancelableInvariant.own γ_res (1 : Qp).half -∗
    chanPending γ_ch -∗
    ▷ LeanDev.ITree.Iris.wpMWith ⊤ (Φ_child none)
        (if regions.isEmpty then
          ITree.bind (cb_sem [hv_env]) fun (r, _) => .ret (r, [])
         else
          scopeBranchITree hm cb_sem hv_env)
        (fun res => Φ_child (some res)) -∗
    WP (PL.Iris.Expr.threadRoot ⟨bi_chan, 0⟩
        (PL.Iris.Expr.call cbName (PL.Iris.EctxItem.valExprs [vs_env]))) @ st; ⊤ {{ _w, iprop(True) }} :=
  wp_threadRoot_chan_child_with (spawnScopeMSpecs lp.fnEnv)
    hcb_fd hcb_sem hsig_eq hreg_cases hret_nb henv_send hm_false_of_nil henv_noproj
    hll_env htm_env hsm_env hm hm_eq Hpack_none Hpack_some

end SharedHelpersAndChan

/-! ## Section 5: Part A — Detached `spawn` (`PL.Stmt.fork fn args none`) -/

section DetachedSpawn

/-- `LLBC` signature for `spawn_detached_<cb>(env : τ_Env) -> ()`. -/
@[reducible] def spawnDetachedSig (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_detached_" ++ cbName) : LLBC.FunSig :=
  { name := name
    regions := []
    params := [("env", τ_Env)]
    retTy := .unit
    emitBack := Bool.false }

/-- `PL` body for `spawn_detached_<cb>`: forks `cbName` with `PL.Stmt.fork ... none` and returns `()`. -/
def spawnDetachedPLDecl (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_detached_" ++ cbName) : PL.FunDecl :=
  { name := name
    params := ["env"]
    locals := []
    retVar := "ret"
    retSz := LLBC.Ty.unit.sizeof
    body :=
      .seq
        (.fork cbName [.copy (.var "env") τ_Env.sizeof] none)
        (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret) }

/-- Monadic ITree semantics for `spawn_detached_<cb>`. -/
def spawnDetachedSem (cbName : LLBC.FunName) : LLBCSharp.FnSem SpecE
  | [hv_env] =>
    ITree.bind
      (SpecE.call "spawn" "detached" [.adt cbName .unit, hv_env] (.data .unit))
      (fun _ => .ret (.unit, []))
  | _ => ITree.panic

/-- Packaged `ExternFun` for detached thread spawning (`spawn_detached`). -/
@[reducible] def spawnDetachedExtern (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_detached_" ++ cbName) : ExternFun SpecE :=
  { sig := spawnDetachedSig cbName τ_Env name
    plDecl := spawnDetachedPLDecl cbName τ_Env name
    fSem := spawnDetachedSem cbName }

theorem spawnDetachedExtern_wf (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_detached_" ++ cbName) :
    (spawnDetachedExtern cbName τ_Env name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [spawnDetachedExtern, spawnDetachedPLDecl, List.map]
    decide⟩, List.nodup_nil⟩

/-- Canonical `LLBCGS` induced by a `LinkedProg`. Defeq to `LinkedProg.lpGS`. -/
@[reducible] def lpLLBCGS {hlc : HasLC} {GF : BundledGFunctors}
    [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff) :
    LLBC.Iris.LLBCGS hlc GF where
  toLLBCBaseGS := base
  adtEnv := lp.adtEnv
  adtEnv_wf := lp.adtEnv_wf

/-- Soundness of `spawn_detached_<cb>`: allocates fresh `γt_child` via `llbcThread_alloc_empty`,
    transfers `env` via `tyMatchesLLBC_send` (`henv_send`), forks via `PL.Iris.wp_fork_detached`,
    and verifies the child thread at `(γt_child, ⊤)` using `HAll`. -/
theorem spawnDetached_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    {lp : LinkedProg SpecE}
    {cbName : LLBC.FunName} {cb_sig : LLBC.FunSig} {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt}
    {τ_Env : LLBC.Ty} {name : String}
    (hfind_sem : lp.fnEnv name = some (spawnDetachedExtern cbName τ_Env name).fSem)
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hsig_eq : cb_sig =
      { name := cbName, regions := [], params := [("env", τ_Env)], retTy := .unit, emitBack := Bool.false })
    (henv_nb : τ_Env.hasBorrows = Bool.false)
    (henv_send : τ_Env.isSend = Bool.true) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => spawnScopeMSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (spawnDetachedExtern cbName τ_Env name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  have henv_nb_sym : (LLBCSharp.toSymbolicTy τ_Env).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_Env).trans henv_nb
  have henv_send_sym : (LLBCSharp.toSymbolicTy τ_Env).isSend = Bool.true :=
    (isSend_toSymbolicTy τ_Env).trans henv_send
  have henv_mut_sym : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false henv_nb_sym
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := spawnDetachedExtern cbName τ_Env name) hfind_sem rfl henv_nb_sym rfl ?_
  intro _ γt E hsub i hi_fn hi_fd hv_env vs_env v_env hvs_eq hv_eq hhv_eq hshr_nil
    hplain_sym calleeEnv b_env localBlocks' retBlock hlb_len hcal
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := spawnScopeMSpecs lp.fnEnv γt }
  have hplain_env : LLBC.OwnPlainValTyLLBC τ_Env v_env hv_env := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [toLLBCTy_toSymbolicTy τ_Env] at h
  have htm_env : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env :=
    .plain henv_nb_sym hplain_sym
  have hleaves_env :
      LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env = [] :=
    llbcShrLeaves_eq_nil_of_hasBorrows henv_nb_sym htm_env
  have hll_env : v_env.isLLBC = true ∧ v_env.hasOuterLoan = false :=
    ⟨hplain_env.to_ownPlainValLLBC.isLLBC, hplain_env.to_ownPlainValLLBC.hasOuterLoan_false⟩
  iintro #Hprog #HAll Hown_env Hwp Hret_sz Hret_sl Hbenv_sz Hbenv_sl Hloc
  unpack_callee_frame
  iunfold LLBC.Iris.ownVal at Hown_env
  icases Hown_env with ⟨Hc_env, Hno_env⟩
  ihave %hlen_v := LLBC.Iris.HasValConcretizes.length_eq $$ Hc_env
  ihave Hown_env : LLBC.Iris.ownVal γt v_env vs_env $$ [Hc_env Hno_env]
  · iunfold LLBC.Iris.ownVal; iframe Hc_env Hno_env
  have hlen_env : vs_env.length = τ_Env.sizeof := hlen_v.trans hplain_env.sizeof_eq
  have hpos_env : 1 ≤ τ_Env.sizeof := LLBC.Ty.sizeof_pos τ_Env
  have hne_env : vs_env ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen_env; omega
  irevert Hwp
  dsimp only [spawnDetachedExtern, spawnDetachedSem]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
  iintro Hwp
  ihave Hspec := (spawnScopeMSpecs_domain_spawn lp.fnEnv γt
    (SpecCall.mk "spawn" "detached" [.adt cbName .unit, hv_env] none (.data .unit))
    E _ rfl) $$ Hwp
  irevert Hspec
  dsimp only [spawnExtraSpecs, magicSpecsOfCont, spawnContTbl]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb_sem]
  dsimp only [spawnDetachedContSpec]
  iintro Hspec
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_bind (lbs := [b_env]) (retBlock := retBlock) (retSz := LLBC.Ty.unit.sizeof))
  dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_env, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  rw [show [(PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof] =
      PL.Iris.EctxItem.valExprs [] ++ [(PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof] from rfl]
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
  irevert Hwp_ret
  rw [LeanDev.ITree.Iris.wpWith_ret]
  iintro HΨ
  imod HΨ
  imodintro
  iapply (PL.Iris.wp_fork_detached)
    $$ [HΨ Hret_sz Hret_sl Hbenv_sz Hbenv_sl] [Hth_c Hown_env_c Hchild_it]
  · iintro !> !>
    pl_steps
    have hplain_u : LLBC.OwnPlainValTyLLBC .unit (.lit .unit) .unit := .unit
    have htm_u : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy .unit) (.lit .unit) .unit :=
      .plain rfl (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr hplain_u)
    iapply (@extern_post_plain hlc GF _ SpecE { mspecs := spawnScopeMSpecs lp.fnEnv γt }
      γt E lp.toSymbolicProg i [.lit .unit] (.lit .unit) .unit
      (by rw [hi_fd]; simp [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
        LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, henv_mut_sym])
      (by rw [hi_fd]; rfl) rfl rfl (by rw [hi_fd]; rfl) (by rw [hi_fd]; exact htm_u)
      (by rw [hi_fd]; rfl))
      $$ [] [HΨ] []
    · rw [show [PL.Cell.lit PL.Lit.unit] = [PL.Cell.lit (PL.compileLit .unit)] from rfl]
      iapply (ownVal_lit_intro γt .unit)
    · imodintro; iexact HΨ
    · rw [hi_fd]
      dsimp only [spawnDetachedExtern, spawnDetachedSig, LLBC.FunSig.toSymbolicStub, List.map]
      simp only [List.zip_nil_left, BI.BigSepL.bigSepL_nil.to_eq]
      itrivial
  · iintro !>
    ihave Hchild_it_c :
        LeanDev.ITree.Iris.wpWith (spawnScopeMSpecs lp.fnEnv γt_child) ⊤ iprop(True)
          (cb_sem [hv_env]) (fun _ => iprop(True)) $$ [Hchild_it]
    · iapply Hchild_it
    let idx_cb : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
      { fnName := cbName
        fd := { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body }
        hfd := hcb_fd
        arg_pls := [vs_env]
        arg_llbcs := [v_env]
        arg_hvs := [hv_env]
        shrArgs := []
        hlen_pls := by rw [hsig_eq]; rfl
        Φ_panic := iprop(True)
        Ψ_itree := fun _ => iprop(True) }
    ihave HProg := HAll $$ %γt_child %⊤ []
    · ipureintro; exact syncN_sub_top
    iunfold LLBCSharp.IrisWP.ProgFnSpecs at HProg
    iunfold LLBC.Iris.LAllFnSpecs at HProg
    iunfold LLBC.Iris.LWP at HProg
    ihave Hcb_call := HProg $$ %idx_cb [Hown_env_c Hchild_it_c] Hth_c
    · unfold LLBCSharp.IrisWP.funSpecPre
      iexists cb_sem
      have htm_cb : List.Forall₂
          (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
          idx_cb.fd.params (idx_cb.arg_llbcs.zip idx_cb.arg_hvs) := by
        dsimp only [idx_cb]
        rw [hsig_eq]
        exact .cons htm_env .nil
      have hshr_cb : LLBCSharp.IrisWP.ShrTokMatch idx_cb.shrArgs
          ((idx_cb.fd.params.zip (idx_cb.arg_llbcs.zip idx_cb.arg_hvs)).flatMap
            fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
        dsimp only [idx_cb]
        rw [hsig_eq]
        dsimp only [LLBC.FunSig.toSymbolicStub, List.map, List.zip_cons_cons, List.zip_nil_left]
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hleaves_env]
        exact .nil
      isplit
      · ipureintro
        exact ⟨hcb_sem, by dsimp only [idx_cb]; rw [hsig_eq]; rfl,
          by dsimp only [idx_cb]; rw [hsig_eq]; rfl, htm_cb, hshr_cb⟩
      isplitl [Hown_env_c]
      · dsimp only [idx_cb, List.zip, List.zipWith]
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl [Hown_env_c]
        · isplit; · ipureintro; exact hll_env.1
          · iexact Hown_env_c
        · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
      isplitl []
      · unfold LLBCSharp.IrisWP.rawShrTokBag; dsimp only [idx_cb, List.map]; itrivial
      · iintro !>
        dsimp only [idx_cb]
        iexact Hchild_it_c
    irevert Hcb_call
    dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs, idx_cb]
    iintro Hcb_call
    iapply (_root_.Iris.wp_wand) $$ Hcb_call
    iintro %w _; itrivial

end DetachedSpawn

/-! ## Section 6: Part B — `JoinHandle<T>` (`spawn_joinable` + `join`) -/

section JoinHandleSpawnAndJoin

private theorem qp_quarter_add_quarter : Qp.quarter + Qp.quarter = (1 : Qp).half :=
  Subtype.ext (by grind)

private theorem qp_half_add_half : (1 : Qp).half + (1 : Qp).half = 1 :=
  Qp.half_add_half 1

/-- `LLBC` signature for `spawn_joinable_<cb>(env : τ_Env) -> JoinHandle<τ_R>`. -/
@[reducible] def spawnJoinableSig (cbName : LLBC.FunName) (τ_Env τ_R : LLBC.Ty)
    (name : String := "spawn_joinable_" ++ cbName) : LLBC.FunSig :=
  { name := name
    regions := []
    params := [("env", τ_Env)]
    retTy := .adt (joinHandleSpec τ_R)
    emitBack := Bool.false }

/-- `PL` body for `spawn_joinable_<cb>`: allocates a `1 + τ_R.sizeof` channel block, initializes
    `tag := 0`, forks `cbName` via `PL.Stmt.fork ... (some ch)`, and returns `ch`. -/
def spawnJoinablePLDecl (cbName : LLBC.FunName) (τ_Env τ_R : LLBC.Ty)
    (name : String := "spawn_joinable_" ++ cbName) : PL.FunDecl :=
  { name := name
    params := ["env"]
    locals := [("ch", 1)]
    retVar := "ret"
    retSz := (joinHandleSpec τ_R).sizeof
    body :=
      .seq (.alloc (.var "ch") (1 + τ_R.sizeof))
        (.seq (.assign (.deref (.var "ch")) (.op (.lit (.int 0))))
          (.seq (.fork cbName [.copy (.var "env") τ_Env.sizeof] (some (.copy (.var "ch") 1)))
            (.seq (.assign (.var "ret") (.op (.copy (.var "ch") 1))) .ret))) }

/-- Monadic ITree semantics for `spawn_joinable_<cb>`. -/
def spawnJoinableSem (cbName : LLBC.FunName) (τ_R : LLBC.Ty) : LLBCSharp.FnSem SpecE
  | [hv_env] =>
    ITree.bind
      (SpecE.call "spawn" "joinable"
        [.adt cbName .unit, hv_env, encodeTy τ_R] (.data (.adt "JoinHandle" .nat)))
      (fun jid => .ret (.adt "JoinHandle" (.nat jid), []))
  | _ => ITree.panic

/-- Packaged `ExternFun` for `spawn_joinable_<cb>`. -/
@[reducible] def spawnJoinableExtern (cbName : LLBC.FunName) (τ_Env τ_R : LLBC.Ty)
    (name : String := "spawn_joinable_" ++ cbName) : ExternFun SpecE :=
  { sig := spawnJoinableSig cbName τ_Env τ_R name
    plDecl := spawnJoinablePLDecl cbName τ_Env τ_R name
    fSem := spawnJoinableSem cbName τ_R }

theorem spawnJoinableExtern_wf (cbName : LLBC.FunName) (τ_Env τ_R : LLBC.Ty)
    (name : String := "spawn_joinable_" ++ cbName) :
    (spawnJoinableExtern cbName τ_Env τ_R name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [spawnJoinableExtern, spawnJoinablePLDecl, List.map]
    decide⟩, List.nodup_nil⟩

/-- `LLBC` signature for `join(h : JoinHandle<τ_R>) -> τ_R`. -/
@[reducible] def joinSig (τ_R : LLBC.Ty) (name : String := "join") : LLBC.FunSig :=
  { name := name
    regions := []
    params := [("h", .adt (joinHandleSpec τ_R))]
    retTy := τ_R
    emitBack := Bool.false }

/-- `PL` body for `join(h : JoinHandle<τ_R>) -> τ_R`: spin-polls `tag` via `chanPollLoopStmt`,
    reads payload `vs_ret` on `tag = 1` (or frees + panics on `tag = -1`), and frees `bi_chan`. -/
def joinPLDecl (τ_R : LLBC.Ty) (name : String := "join") : PL.FunDecl :=
  { name := name
    params := ["h"]
    locals := [("tag", 1), ("cond", 1), ("ok", 1)]
    retVar := "ret"
    retSz := τ_R.sizeof
    body :=
      .seq (chanPollLoopStmt "h" "tag" "cond")
        (.seq (.assign (.var "ok") (.binop .eq (.copy (.var "tag") 1) (.lit (.int 1))))
          (.ite (.copy (.var "ok") 1)
            (.seq (.assign (.var "ret") (.op (.copy (.proj (.deref (.var "h")) 1) τ_R.sizeof)))
              (.seq (.free (.copy (.var "h") 1)) .ret))
            (.seq (.free (.copy (.var "h") 1)) .panic))) }

/-- Monadic ITree semantics for `join(h : JoinHandle<τ_R>) -> τ_R`. -/
def joinSem (τ_R : LLBC.Ty) : LLBCSharp.FnSem SpecE
  | [LLBC.DataVal.adt "JoinHandle" (.nat jid)] =>
    let τ_D := LLBC.eraseTyDataLLBC τ_R
    ITree.bind
      (SpecE.call "join" "join" [.adt "JoinHandle" (.nat jid), encodeTy τ_R] (.optData τ_D))
      (fun
        | some r => .ret (LLBC.toDataValD τ_D r, [])
        | none => ITree.panic)
  | _ => ITree.panic

/-- Packaged `ExternFun` for `join`. -/
@[reducible] def joinExtern (τ_R : LLBC.Ty) (name : String := "join") : ExternFun SpecE :=
  { sig := joinSig τ_R name
    plDecl := joinPLDecl τ_R name
    fSem := joinSem τ_R }

theorem joinExtern_wf (τ_R : LLBC.Ty) (name : String := "join") :
    (joinExtern τ_R name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [joinExtern, joinPLDecl, List.map]
    decide⟩, List.nodup_nil⟩

/-- Soundness of `spawn_joinable_<cb>`: allocates the heap channel `bi_chan`, initializes `tag := 0`,
    allocates `chanTok`/`chanPending` + `CancelableInvariant`s `γ_res`/`γ_chan` + `jregTok jid`,
    forks via `PL.Iris.wp_fork_chan` + `wp_threadRoot_chan_child`, and returns `JoinHandle<τ_R>`. -/
theorem spawnJoinable_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    {lp : LinkedProg SpecE}
    {cbName : LLBC.FunName} {cb_sig : LLBC.FunSig} {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt}
    {τ_Env τ_R : LLBC.Ty} {name : String}
    (hfind_sem : lp.fnEnv name = some (spawnJoinableExtern cbName τ_Env τ_R name).fSem)
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hsig_eq : cb_sig =
      { name := cbName, regions := [], params := [("env", τ_Env)], retTy := τ_R, emitBack := Bool.false })
    (henv_nb : τ_Env.hasBorrows = Bool.false)
    (hret_nb : τ_R.hasBorrows = Bool.false)
    (henv_send : τ_Env.isSend = Bool.true)
    (hret_send : τ_R.isSend = Bool.true)
    (hadt_jh :
      LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (joinHandleSpec τ_R) =
        joinHandleSemAdtEntry τ_R) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => spawnScopeMSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (spawnJoinableExtern cbName τ_Env τ_R name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  have henv_nb_sym : (LLBCSharp.toSymbolicTy τ_Env).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_Env).trans henv_nb
  have henv_send_sym : (LLBCSharp.toSymbolicTy τ_Env).isSend = Bool.true :=
    (isSend_toSymbolicTy τ_Env).trans henv_send
  have henv_mut_sym : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false henv_nb_sym
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := spawnJoinableExtern cbName τ_Env τ_R name) hfind_sem rfl henv_nb_sym rfl ?_
  intro _ γt E hsub i hi_fn hi_fd hv_env vs_env v_env hvs_eq hv_eq hhv_eq hshr_nil
    hplain_sym calleeEnv b_env localBlocks' retBlock hlb_len hcal
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := spawnScopeMSpecs lp.fnEnv γt }
  have hplain_env : LLBC.OwnPlainValTyLLBC τ_Env v_env hv_env := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [toLLBCTy_toSymbolicTy τ_Env] at h
  have htm_env : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env :=
    .plain henv_nb_sym hplain_sym
  have hleaves_env :
      LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env = [] :=
    llbcShrLeaves_eq_nil_of_hasBorrows henv_nb_sym htm_env
  dsimp only [spawnJoinableExtern, spawnJoinablePLDecl, List.length] at hlb_len
  obtain ⟨b_ch, rfl⟩ := list_exists_1_of_len_eq hlb_len
  iintro #Hprog #HAll Hown_env Hwp Hret_sz Hret_sl Hbenv_sz Hbenv_sl Hloc
  irevert Hloc
  dsimp only [spawnJoinableExtern, spawnJoinablePLDecl, List.zip, List.zipWith, List.map,
    List.replicate]
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbch_sz, Hbch_sl, _⟩
  unpack_callee_frame
  iunfold LLBC.Iris.ownVal at Hown_env
  icases Hown_env with ⟨Hc_env, Hno_env⟩
  ihave %hlen_v := LLBC.Iris.HasValConcretizes.length_eq $$ Hc_env
  ihave Hown_env : LLBC.Iris.ownVal γt v_env vs_env $$ [Hc_env Hno_env]
  · iunfold LLBC.Iris.ownVal; iframe Hc_env Hno_env
  have hlen_env : vs_env.length = τ_Env.sizeof := hlen_v.trans hplain_env.sizeof_eq
  have hpos_env : 1 ≤ τ_Env.sizeof := LLBC.Ty.sizeof_pos τ_Env
  have hne_env : vs_env ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen_env; omega
  irevert Hwp
  dsimp only [spawnJoinableExtern, spawnJoinableSem]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
  iintro Hwp
  ihave Hspec := (spawnScopeMSpecs_domain_spawn lp.fnEnv γt
    (SpecCall.mk "spawn" "joinable" [.adt cbName .unit, hv_env, encodeTy τ_R]
      none (.data (.adt "JoinHandle" .nat)))
    E _ rfl) $$ Hwp
  irevert Hspec
  dsimp only [spawnExtraSpecs, magicSpecsOfCont, spawnContTbl]
  rw [condContSpec_run]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only
  rw [optContSpec_run, hcb_sem]
  dsimp only [spawnJoinableContSpec]
  iintro Hspec
  icases (PL.Iris.pointsToSlice_singleton ⟨b_ch, 0⟩ (.own 1) .bot).mp $$ Hbch_sl with Hbch_cell
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_bind (lbs := [b_env, b_ch]) (retBlock := retBlock)
    (retSz := (joinHandleSpec τ_R).sizeof))
  dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_env, h_ch, h_ret]
  dsimp only
  pl_steps
  iintro %bi_chan Hbi_sz Hbi_sl
  have hrep_split : List.replicate (1 + τ_R.sizeof) PL.Cell.bot =
      PL.Cell.bot :: List.replicate τ_R.sizeof PL.Cell.bot := by
    rw [Nat.add_comm 1 τ_R.sizeof, List.replicate_succ]
  irevert Hbi_sl
  rw [hrep_split, PL.Iris.pointsToSlice_cons]
  iintro ⟨Hcell0, Hsl_pad⟩
  irevert Hsl_pad
  rw [show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
  iintro Hsl_pad
  pl_steps
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨%Φ_child, Hchild_it, Hk⟩
  imod LLBC.Iris.llbcThread_alloc_empty with ⟨%γt_child, Hth_c⟩
  imod chan_alloc with ⟨%γ_ch, Htok, Hpend⟩
  let Ψ_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF :=
    fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r)
  imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)))
    with ⟨%γ_res, _, Ho_res_full, Halloc_res⟩
  imod Halloc_res $$ %(chanResInv γ_ch γ_res Ψ_res) [Htok] with #Hcinv1
  · inext; iunfold chanResInv; ileft; iexact Htok
  isplit_half Ho_res_full with Ho_res_p Ho_res_c
  imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)))
    with ⟨%γ_chan, _, Ho_chan_full, Halloc_chan⟩
  imod Halloc_chan $$ %(chanPhysInv τ_R bi_chan γ_chan γ_ch) [Hcell0] with #Hcinv0
  · inext; iunfold chanPhysInv; ileft; iexact Hcell0
  isplit_half Ho_chan_full with Ho_chan_jh Ho_chan_h2
  icases (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan q)
      Qp.quarter Qp.quarter).mp $$ [Ho_chan_h2] with ⟨Ho_chan_p, Ho_chan_c⟩
  · rw [qp_quarter_add_quarter]; iexact Ho_chan_h2
  imod (jregTok_alloc bi_chan γ_chan) with ⟨%jid, #Hreg⟩
  ihave Htok_join : joinToken jid τ_R Φ_child $$ [Ho_chan_p Ho_res_p]
  · iunfold joinToken
    iexists bi_chan, γ_chan, γ_ch, γ_res
    isplit; · ipureintro; exact hret_send
    iframe Hreg Hcinv0 Ho_chan_p Hcinv1 Ho_res_p
  imod Hk $$ %jid Htok_join with Hwp_ret
  irevert Hwp_ret
  rw [LeanDev.ITree.Iris.wpWith_ret]
  iintro HΨ
  imod HΨ
  imodintro
  rw [show [PL.Iris.Expr.val (.val vs_env)] = PL.Iris.EctxItem.valExprs [vs_env] from rfl]
  iapply PL.Iris.wp_fork_chan
    $$ [HΨ Hbi_sz Ho_chan_jh Hbch_sz Hbch_cell Hbenv_sz Hbenv_sl Hret_sz Hret_sl]
       [Hth_c Hown_env Hsl_pad Ho_chan_c Ho_res_c Hpend Hchild_it]
  · iintro !> !>
    pl_steps
    let v_ret_llbc : LLBC.Val :=
      .adt (joinHandleSpec τ_R) (.nat jid) (.prod (.nat bi_chan) (.nat γ_chan)) [.ptr ⟨bi_chan, 0⟩]
    have hplain_ret : LLBC.OwnPlainValTyLLBC (.adt (joinHandleSpec τ_R)) v_ret_llbc
        (.adt "JoinHandle" (.nat jid)) :=
      .adt (.nat jid) (by simp [LLBC.AdtSpec.sizeof])
    have hjh_nb_sym :
        (LLBCSharp.toSymbolicTy (.adt (joinHandleSpec τ_R))).hasBorrows = Bool.false := by
      simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, joinHandleSpec,
        LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows] using hret_nb
    have hjh_mut_sym :
        (LLBCSharp.toSymbolicTy (.adt (joinHandleSpec τ_R))).hasMutBorrows = Bool.false :=
      hasMutBorrows_false_of_hasBorrows_false hjh_nb_sym
    have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC
        (LLBCSharp.toSymbolicTy (.adt (joinHandleSpec τ_R))) v_ret_llbc
        (.adt "JoinHandle" (.nat jid)) :=
      .plain hjh_nb_sym
        (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr
          (by simpa [toLLBCTy_toSymbolicTy] using hplain_ret))
    iapply (@extern_post_plain hlc GF _ SpecE { mspecs := spawnScopeMSpecs lp.fnEnv γt }
      γt E lp.toSymbolicProg i [.ptr ⟨bi_chan, 0⟩] v_ret_llbc (.adt "JoinHandle" (.nat jid))
      (by rw [hi_fd]
          dsimp only [spawnJoinableExtern, spawnJoinableSig, LLBC.FunSig.toSymbolicStub,
            LLBCSharp.FunDecl.hasMutSignature, List.map, List.any]
          rw [henv_mut_sym, hjh_mut_sym]
          rfl)
      (by rw [hi_fd]; rfl) rfl rfl (by rw [hi_fd]; rfl) (by rw [hi_fd]; exact htm_ret) (by rw [hi_fd]; rfl))
      $$ [Hbi_sz Ho_chan_jh] [HΨ] []
    · iunfold LLBC.Iris.ownVal
      iunfold LLBC.Iris.HasValConcretizes
      isplit; · ipureintro; exact ⟨rfl, by simp [LLBC.AdtSpec.sizeof]⟩
      iunfold LLBC.Iris.ownValCellsNoAddr
      isplit; · ipureintro; simp [LLBC.AdtSpec.sizeof]
      erw [hadt_jh]
      dsimp only [joinHandleSemAdtEntry]
      isplit; · ipureintro; rfl
      iframe Hreg Hbi_sz Ho_chan_jh
    · imodintro; iexact HΨ
    · rw [hi_fd]; simp [LLBC.FunSig.toSymbolicStub]
      ipureintro; trivial
  · iintro !>
    ihave Hchild_it_c :
        LeanDev.ITree.Iris.wpWith (spawnScopeMSpecs lp.fnEnv γt_child) ⊤ (Φ_child none)
          (cb_sem [hv_env]) (fun (r_hv, _) => Φ_child (some r_hv)) $$ [Hchild_it]
    · iapply Hchild_it
    iapply (wp_threadRoot_chan_child (lp := lp) (cbName := cbName) (cb_sig := cb_sig)
        (cb_sem := cb_sem) (τ_Env := τ_Env) (τ_R := τ_R) (regions := [])
        hcb_fd hcb_sem hsig_eq (Or.inl rfl) hret_nb henv_send (fun _ => henv_mut_sym)
        (henv_noproj := LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false henv_nb_sym)
        hplain_env.to_ownPlainValLLBC.isLLBC htm_env (by rw [hleaves_env]; exact .nil) (cid := γ_ch)
        (bi_chan := bi_chan) (γ_chan := γ_chan) (γ_ch := γ_ch) (γ_res := γ_res)
        (Φ_child := fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r))
        (Ψ_res := Ψ_res)
        (Hpack_none := BI.entails_refl)
        (Hpack_some := fun r_hv retHVs => by iintro _ H; iexact H))
      $$ HAll Hth_c Hown_env [] Hsl_pad Hcinv0 Ho_chan_c Hcinv1 Ho_res_c Hpend [Hchild_it_c]
    · unfold LLBCSharp.IrisWP.rawShrTokBag; dsimp only [List.map]; itrivial
    · iintro !>
      simp only [List.isEmpty_nil, ↓reduceIte]
      dsimp only [wpMWith, Ψ_res]
      rw [LeanDev.ITree.Iris.wpWith_bind_eq]
      iapply (LeanDev.ITree.Iris.wpWith_wand_fupd (MSpecs := spawnScopeMSpecs lp.fnEnv γt_child) (M := ⊤))
        $$ [] [] Hchild_it_c
      · iintro Hpn; imodintro; iexact Hpn
      · iintro %res Hr
        rcases res with ⟨r, backs⟩
        rw [LeanDev.ITree.Iris.wpWith_ret]
        imodintro; iexact Hr

/-- Soundness of `join(h : JoinHandle<τ_R>) -> τ_R`: spin-polls `tag` via `wp_chan_poll_loop`,
    cancels `γ_res` via `chan_cancel_res`, transfers `ownVal γt_src v_ret vs_pad` to `γt` via
    `LLBC.Iris.ownVal_send` (on `tag = 1`), frees `bi_chan`, and returns `τ_R` (or panics on `-1`). -/
theorem join_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    {lp : LinkedProg SpecE} {τ_R : LLBC.Ty} {name : String}
    (hfind_sem : lp.fnEnv name = some (joinExtern τ_R name).fSem)
    (hret_nb : τ_R.hasBorrows = Bool.false)
    (hadt_jh :
      LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (joinHandleSpec τ_R) =
        joinHandleSemAdtEntry τ_R) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => spawnScopeMSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (joinExtern τ_R name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  have hret_nb_sym : (LLBCSharp.toSymbolicTy τ_R).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_R).trans hret_nb
  have hret_mut_sym : (LLBCSharp.toSymbolicTy τ_R).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false hret_nb_sym
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := joinExtern τ_R name) hfind_sem rfl
    (by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, joinHandleSpec,
      LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, hret_nb])
    rfl ?_
  intro _ γt E hsub i hi_fn hi_fd hv_h vs_h v_h hvs_eq hv_eq hhv_eq hshr_nil
    hplain_sym calleeEnv b_h localBlocks' retBlock hlb_len hcal
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := spawnScopeMSpecs lp.fnEnv γt }
  have hplain_h : LLBC.OwnPlainValTyLLBC (.adt (joinHandleSpec τ_R)) v_h hv_h := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [toLLBCTy_toSymbolicTy (.adt (joinHandleSpec τ_R))] at h
  cases hplain_h with
  | adt hmv hlen_jh =>
  rename_i ownAux_h vs_jh
  obtain ⟨jid, rfl⟩ := ModelValHasTy.inv_nat hmv
  dsimp only [joinExtern, joinPLDecl, List.length] at hlb_len
  obtain ⟨b_tag, b_cond, b_ok, rfl⟩ := list_exists_3_of_len_eq hlb_len
  iintro #Hprog #HAll Hown_h Hwp Hret_sz Hret_sl Hbh_sz Hbh_sl Hloc
  irevert Hloc
  dsimp only [joinExtern, joinPLDecl, List.zip, List.zipWith, List.map, List.replicate]
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Htag_sz, Htag_sl, Hcond_sz, Hcond_sl, Hok_sz, Hok_sl, _⟩
  unpack_callee_frame
  iunfold LLBC.Iris.ownVal at Hown_h
  iunfold LLBC.Iris.HasValConcretizes at Hown_h
  iunfold LLBC.Iris.ownValCellsNoAddr at Hown_h
  icases Hown_h with ⟨%hconc_jh, _, Hown_h⟩
  obtain ⟨hvs_jh_eq, _⟩ := hconc_jh
  subst hvs_jh_eq
  irevert Hown_h
  erw [hadt_jh]
  iintro Hown_h
  decode_model_val ownAux_h using [joinHandleSemAdtEntry]
  rename_i bi_reg γ_chan_reg
  dsimp only [joinHandleSemAdtEntry]
  icases Hown_h with ⟨%hvs_h_eq, #Hreg_h, Hbi_sz, Ho_chan_jh⟩
  irevert Hwp
  dsimp only [joinExtern, joinSem]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
  iintro Hwp
  ihave Hspec := (spawnScopeMSpecs_domain_join lp.fnEnv γt
    (SpecCall.mk "join" "join" [.adt "JoinHandle" (.nat jid), encodeTy τ_R]
      none (.optData (LLBC.eraseTyDataLLBC τ_R)))
    E _ rfl) $$ Hwp
  irevert Hspec
  erw [show joinMagicSpecs.run
      ⟨"join", "join", [.adt "JoinHandle" (.nat jid), encodeTy τ_R], none,
        .optData (LLBC.eraseTyDataLLBC τ_R)⟩ E _ =
      (condContSpec (("join" : String) = "join" ∧ ("JoinHandle" : String) = "JoinHandle")
        (optContSpec (decodeTy (encodeTy τ_R)) fun τ =>
          joinContSpec jid τ (LLBC.eraseTyDataLLBC τ_R) "join"
            [.adt "JoinHandle" (.nat jid), encodeTy τ_R] none)).run E _ from rfl]
  rw [condContSpec_run]
  simp only [and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only [joinContSpec]
  iintro Hspec
  injection hvs_h_eq with h_elem
  subst h_elem
  icases (PL.Iris.pointsToSlice_singleton ⟨b_h, 0⟩ (.own 1) (.ptr ⟨bi_reg, 0⟩)).mp
    $$ Hbh_sl with Hbh_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_tag, 0⟩ (.own 1) .bot).mp
    $$ Htag_sl with Htag_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp
    $$ Hcond_sl with Hcond_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_ok, 0⟩ (.own 1) .bot).mp
    $$ Hok_sl with Hok_cell
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_bind (lbs := [b_h, b_tag, b_cond, b_ok]) (retBlock := retBlock)
    (retSz := τ_R.sizeof))
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨%Φ_child, -, Htok_join, Hk⟩
  iunfold joinToken at Htok_join
  icases Htok_join with ⟨%bi_chan, %γ_chan, %γ_ch, %γ_res, %hsend_τ, #Hreg_j, #Hcinv0, Ho_chan_q, #Hcinv1, Ho_res_h⟩
  icases jregTok_agree $$ Hreg_h Hreg_j with ⟨%hbi_eq, %hgc_eq⟩
  subst bi_reg; subst γ_chan_reg
  ihave Ho_chan_3q : CancelableInvariant.own γ_chan Qp.threeQuarters $$ [Ho_chan_jh Ho_chan_q]
  · have hcomb := Fractional.fractional
      (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan q) (1 : Qp).half Qp.quarter
    rw [qp_half_add_quarter] at hcomb
    iapply hcomb.mpr; iframe Ho_chan_jh Ho_chan_q
  imodintro
  dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_h, h_tag, h_ok, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  iapply (_root_.Iris.wp_wand) $$ [Ho_chan_3q Hbh_cell Htag_cell Hcond_cell]
  · iapply (wp_chan_poll_loop hsub calleeEnv "h" "tag" "cond" h_h h_tag h_cond)
      $$ Hcinv0 Ho_chan_3q Hbh_cell Htag_cell Hcond_cell
  iintro %w ⟨%tag, %vs_pad, %c_cond', %⟨rfl, htag_cases, hlen_pad⟩,
    Hbh_cell, Htag_cell, Hcond_cell, Hbi_cell0, Hbi_sl1, Htok_ch, Hres_branch⟩
  dsimp only
  iintro !>
  pl_steps
  rcases htag_cases with rfl | rfl
  · simp only [↓reduceIte]
    icases Hres_branch with ⟨%v_ret, %r_hv, %retHVs, %γt_src, %hplain_ret, Hown_ret, #Hshot⟩
    have hpos_r : 1 ≤ τ_R.sizeof := LLBC.Ty.sizeof_pos τ_R
    have hne_pad : vs_pad ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hlen_pad; omega
    have hne_rep_r : List.replicate τ_R.sizeof PL.Cell.bot ≠ [] := by
      intro h; have h1 := congrArg List.length h; simp at h1; omega
    have hlen_ret_eq : vs_pad.length = (List.replicate τ_R.sizeof PL.Cell.bot).length := by
      simpa [List.length_replicate] using hlen_pad
    pl_steps
    dsimp only [PL.PLVal.int, ↓reduceIte]
    pl_steps
    iapply _root_.Iris.fupd_wp
    imod (chan_cancel_res hsub (cid := γ_ch) (γ_ch := γ_ch) (γ_res := γ_res)
        (Φ_child := fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r))
        (opt_r := some (r_hv, retHVs))) $$ Hcinv1 Ho_res_h Htok_ch Hshot with HΦ_child
    imodintro
    ihave Hbi_sl_full : (⟨bi_chan, 0⟩ ↦slice{.own 1} (.lit (.int 1) :: vs_pad)) $$ [Hbi_cell0 Hbi_sl1]
    · rw [PL.Iris.pointsToSlice_cons, show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
      iframe Hbi_cell0 Hbi_sl1
    iapply (PL.Iris.wp_free (bi := bi_chan) (sz := 1 + τ_R.sizeof) (vs := .lit (.int 1) :: vs_pad)
        (by simp only [List.length_cons, hlen_pad, Nat.add_comm])) $$ Hbi_sz Hbi_sl_full
    iintro !> !>
    obtain ⟨r_raw, hr_raw_eq⟩ := LLBC.exists_of_dataValHasTy hplain_ret.valHasType
    iapply _root_.Iris.fupd_wp
    irevert Hk HΦ_child
    dsimp only [Option.map]
    rw [← hr_raw_eq]
    iintro Hk HΦ_child
    imod Hk $$ %(some r_raw) HΦ_child with Hwp_ret
    irevert Hwp_ret
    dsimp only
    rw [LeanDev.ITree.Iris.wpWith_ret]
    iintro HΨ
    imod HΨ
    imodintro
    pl_steps
    have hown_send : LLBC.Iris.ownVal (GF := GF) γt_src v_ret vs_pad ⊢
        LLBC.Iris.ownVal (GF := GF) γt v_ret vs_pad :=
      LLBC.Iris.ownVal_send hsend_τ hplain_ret
    ihave Hown_ret_p : LLBC.Iris.ownVal γt v_ret vs_pad $$ [Hown_ret]
    · iapply hown_send; iexact Hown_ret
    have hsz_sym : (LLBCSharp.toSymbolicTy τ_R).sizeof = τ_R.sizeof := sizeof_toSymbolicTy τ_R
    have hplain_sym := (@LLBCSharp.IrisWP.OwnPlainValTy.to_llbc
      (LLBCSharp.toSymbolicTy τ_R) v_ret (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw)).mpr
      (by rw [toLLBCTy_toSymbolicTy τ_R, hr_raw_eq]; exact hplain_ret)
    have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_R) v_ret
        (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw) :=
      .plain hret_nb_sym hplain_sym
    have hleaves_ret : LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_R) v_ret
        (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw) = [] :=
      llbcShrLeaves_eq_nil_of_hasBorrows hret_nb_sym htm_ret
    have hjh_nb_sym :
        (LLBCSharp.toSymbolicTy (.adt (joinHandleSpec τ_R))).hasBorrows = Bool.false := by
      simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, joinHandleSpec,
        LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows] using hret_nb
    have hjh_mut_sym :
        (LLBCSharp.toSymbolicTy (.adt (joinHandleSpec τ_R))).hasMutBorrows = Bool.false :=
      hasMutBorrows_false_of_hasBorrows_false hjh_nb_sym
    iapply (@extern_post_plain hlc GF _ SpecE { mspecs := spawnScopeMSpecs lp.fnEnv γt }
      γt E lp.toSymbolicProg i vs_pad v_ret (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw)
      (by rw [hi_fd]
          dsimp only [joinExtern, joinSig, LLBC.FunSig.toSymbolicStub,
            LLBCSharp.FunDecl.hasMutSignature, List.map, List.any]
          rw [hjh_mut_sym, hret_mut_sym]
          rfl)
      (by rw [hi_fd]; exact hlen_pad.trans hsz_sym.symm)
      hplain_ret.to_ownPlainValLLBC.isLLBC hplain_ret.to_ownPlainValLLBC.hasOuterLoan_false
      (by rw [hi_fd]; exact hplain_ret.sizeof_eq.trans hsz_sym.symm)
      (by rw [hi_fd]; exact htm_ret)
      (by rw [hi_fd]; exact hleaves_ret))
      $$ Hown_ret_p [HΨ] []
    · imodintro; iexact HΨ
    · rw [hi_fd]; dsimp only [joinExtern, joinSig, LLBC.FunSig.toSymbolicStub, List.map]
      simp only [List.zip_nil_left, BI.BigSepL.bigSepL_nil.to_eq]; itrivial
  · simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
    pl_steps
    dsimp only [PL.PLVal.int, ↓reduceIte]
    pl_steps
    iapply _root_.Iris.fupd_wp
    imod (chan_cancel_res hsub (cid := γ_ch) (γ_ch := γ_ch) (γ_res := γ_res)
        (Φ_child := fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r))
        (opt_r := none)) $$ Hcinv1 Ho_res_h Htok_ch Hres_branch with HΦ_none
    imodintro
    ihave Hbi_sl_full : (⟨bi_chan, 0⟩ ↦slice{.own 1} (.lit (.int (-1)) :: vs_pad)) $$ [Hbi_cell0 Hbi_sl1]
    · rw [PL.Iris.pointsToSlice_cons, show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
      iframe Hbi_cell0 Hbi_sl1
    iapply (PL.Iris.wp_free (bi := bi_chan) (sz := 1 + τ_R.sizeof) (vs := .lit (.int (-1)) :: vs_pad)
        (by simp only [List.length_cons, hlen_pad, Nat.add_comm])) $$ Hbi_sz Hbi_sl_full
    iintro !> !>
    iapply _root_.Iris.fupd_wp
    irevert Hk HΦ_none
    dsimp only [Option.map]
    iintro Hk HΦ_none
    imod Hk $$ %none HΦ_none with Hwp_pan
    irevert Hwp_pan
    dsimp only
    rw [LeanDev.ITree.Iris.wpWith_panic]
    iintro Hpan
    imodintro
    pl_steps
    unfold LLBCSharp.IrisWP.funSpecPost
    iexact Hpan

end JoinHandleSpawnAndJoin

/-! ## Section 7: Part C — Scoped Threads `thread::scope` (`scope2`) -/

section ScopedThreads2

private theorem absMutBorrowOutputs_length {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {s : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List LLBC.DataVal},
      LLBCSharp.IrisWP.absMutBorrowOutputs (GF := GF) γt L s hvs ⊢ ⌜hvs.length = s.length⌝
  | [], [] => by iintro _; ipureintro; rfl
  | [], _ :: _ => by
    dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]; iintro H; iexfalso; iexact H
  | _ :: _, [] => by
    dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]; iintro H; iexfalso; iexact H
  | _ :: s', _ :: hvs' => by
    dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]
    iintro ⟨_, Htl⟩
    icases absMutBorrowOutputs_length $$ Htl with %hlen
    ipureintro; simp [hlen]

private theorem shrTokAt_append (ρ : LLBC.RegionVar)
    (xs₁ xs₂ : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)) :
    LLBCSharp.IrisWP.shrTokAt ρ (xs₁ ++ xs₂) =
      LLBCSharp.IrisWP.shrTokAt ρ xs₁ ++ LLBCSharp.IrisWP.shrTokAt ρ xs₂ := by
  simp only [LLBCSharp.IrisWP.shrTokAt, List.filter_append, List.map_append]

private theorem rawShrTokBag_split_append {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} :
    ∀ (xs ys : List (LLBC.Loan × LLBCSharp.IrisWP.ShrFrac × LLBC.Val)),
      LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt (xs ++ ys) ⊢
        LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt xs ∗
        LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt ys
  | [], ys => by
    dsimp only [List.nil_append, LLBCSharp.IrisWP.rawShrTokBag]
    iintro H; isplitr [H]; · ipureintro; trivial
    · iexact H
  | x :: xs, ys => by
    dsimp only [List.cons_append, LLBCSharp.IrisWP.rawShrTokBag]
    iintro ⟨Hhd, Htl⟩
    icases rawShrTokBag_split_append xs ys $$ Htl with ⟨Hx, Hy⟩
    iframe Hhd Hx Hy

local macro "pl_s" : tactic => `(tactic| ((repeat iapply _root_.Iris.BI.later_intro); pl_step))

private theorem wp_free_two_channels_panic {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {E : CoPset}
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    {b_ch2 bi_chan2 : PL.BlockId}
    {sz2 : Nat} {tag2 : Int} {vs2 : PL.PLVal}
    (hlen2 : vs2.length = sz2)
    (P : IProp GF) :
    (⟨b_ch2, 0⟩ ↦cell .ptr ⟨bi_chan2, 0⟩) -∗
    (bi_chan2 ↦sz{.own 1} (1 + sz2)) -∗
    (⟨bi_chan2, 0⟩ ↦cell .lit (.int tag2)) -∗
    (⟨bi_chan2, 1⟩ ↦slice{.own 1} vs2) -∗
    P -∗
    (P -∗ |={E}=> Φ (.eff .panic)) -∗
    WP (PL.Iris.Expr.seq (PL.Iris.Expr.free ((PL.Iris.Expr.val (.val [.ptr ⟨b_ch2, 0⟩])).load 1))
          (.val (.eff .panic)))
      @ st; E {{ w, WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val w)) @ st; E {{ Φ }} }} := by
  iintro Hch2 Hbi2_sz Hbi2_c0 Hbi2_sl1 HP Hdone
  ihave Hbi2_sl : (⟨bi_chan2, 0⟩ ↦slice{.own 1} (.lit (.int tag2) :: vs2)) $$ [Hbi2_c0 Hbi2_sl1]
  · rw [PL.Iris.pointsToSlice_cons, show ({ blockId := bi_chan2 } : PL.Addr).shift 1 = ⟨bi_chan2, 1⟩ from rfl]
    iframe Hbi2_c0 Hbi2_sl1
  have hlen_f2 : (PL.Cell.lit (.int tag2) :: vs2).length = 1 + sz2 := by
    simp only [List.length_cons, hlen2, Nat.add_comm]
  iapply _root_.Iris.fupd_wp
  ihave HΦf := Hdone $$ HP
  imod HΦf with HΦ
  imodintro
  repeat (first | iintro !> | pl_step | dsimp only)
  iexact HΦ

/-- `LLBC` signature for `scope2_<cb1>_<cb2><'r_env>(env1 : τ_Env1, env2 : τ_Env2) -> (τ_R1, τ_R2)`. -/
@[reducible] def scope2Sig (r_env : LLBC.RegionVar)
    (cb1Name cb2Name : LLBC.FunName) (τ_Env1 τ_Env2 τ_R1 τ_R2 : LLBC.Ty)
    (name : String := "scope2_" ++ cb1Name ++ "_" ++ cb2Name) : LLBC.FunSig :=
  { name := name
    regions := [r_env]
    params := [("env1", τ_Env1), ("env2", τ_Env2)]
    retTy := .pair τ_R1 τ_R2
    emitBack := Bool.false }

/-- `PL` body for `scope2`: allocates two channel blocks (`ch1`, `ch2`), initializes both tags
    to `0`, forks `cb1Name` and `cb2Name` concurrently, spin-polls both channels via
    `chanPollLoopStmt`, checks both tags `= 1`, splats `(r1, r2)` into `ret` (or propagates panic),
    and frees both channel blocks before returning or panicking. -/
def scope2PLDecl (cb1Name cb2Name : LLBC.FunName) (τ_Env1 τ_Env2 τ_R1 τ_R2 : LLBC.Ty)
    (name : String := "scope2_" ++ cb1Name ++ "_" ++ cb2Name) : PL.FunDecl :=
  { name := name
    params := ["env1", "env2"]
    locals :=
      [ ("ch1", 1), ("ch2", 1), ("tag1", 1), ("cond1", 1), ("ok1", 1),
        ("tag2", 1), ("cond2", 1), ("ok2", 1) ]
    retVar := "ret"
    retSz := (LLBC.Ty.pair τ_R1 τ_R2).sizeof
    body :=
      .seq (.alloc (.var "ch1") (1 + τ_R1.sizeof))
        (.seq (.assign (.deref (.var "ch1")) (.op (.lit (.int 0))))
          (.seq (.alloc (.var "ch2") (1 + τ_R2.sizeof))
            (.seq (.assign (.deref (.var "ch2")) (.op (.lit (.int 0))))
              (.seq (.fork cb1Name [.copy (.var "env1") τ_Env1.sizeof] (some (.copy (.var "ch1") 1)))
                (.seq (.fork cb2Name [.copy (.var "env2") τ_Env2.sizeof] (some (.copy (.var "ch2") 1)))
                  (.seq (chanPollLoopStmt "ch1" "tag1" "cond1")
                    (.seq (chanPollLoopStmt "ch2" "tag2" "cond2")
                      (.seq (.assign (.var "ok1") (.binop .eq (.copy (.var "tag1") 1) (.lit (.int 1))))
                        (.seq (.assign (.var "ok2") (.binop .eq (.copy (.var "tag2") 1) (.lit (.int 1))))
                          (.ite (.copy (.var "ok1") 1)
                            (.ite (.copy (.var "ok2") 1)
                              (.seq
                                (.assign (.var "ret")
                                  (.op (.pair
                                    (.copy (.proj (.deref (.var "ch1")) 1) τ_R1.sizeof)
                                    (.copy (.proj (.deref (.var "ch2")) 1) τ_R2.sizeof))))
                                (.seq (.free (.copy (.var "ch1") 1))
                                  (.seq (.free (.copy (.var "ch2") 1)) .ret)))
                              (.seq (.free (.copy (.var "ch1") 1))
                                (.seq (.free (.copy (.var "ch2") 1)) .panic)))
                            (.seq (.free (.copy (.var "ch1") 1))
                              (.seq (.free (.copy (.var "ch2") 1)) .panic)))))))))))) }

/-- Monadic ITree semantics for `scope2_<cb1>_<cb2>`. -/
def scope2Sem (cb1Name cb2Name : LLBC.FunName) (hm1 hm2 : Bool) : LLBCSharp.FnSem SpecE
  | [hv1, hv2] =>
    ITree.bind
      (SpecE.call "scope" "scope2"
        [.adt cb1Name (.bool hm1), hv1, .adt cb2Name (.bool hm2), hv2] .scopeJoin)
      fun
      | none => ITree.panic
      | some [(r1, retHVs1), (r2, retHVs2)] =>
        .ret (.pair r1 r2, if hm1 || hm2 then [fun _ => .ret (retHVs1 ++ retHVs2)] else [])
      | _ => ITree.panic
  | _ => ITree.panic

/-- Packaged `ExternFun` for 2-branch `thread::scope` (`scope2`). -/
@[reducible] def scope2Extern (r_env : LLBC.RegionVar)
    (cb1Name cb2Name : LLBC.FunName) (τ_Env1 τ_Env2 τ_R1 τ_R2 : LLBC.Ty)
    (name : String := "scope2_" ++ cb1Name ++ "_" ++ cb2Name) : ExternFun SpecE :=
  { sig := scope2Sig r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name
    plDecl := scope2PLDecl cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name
    fSem := scope2Sem cb1Name cb2Name
      (LLBCSharp.toSymbolicTy τ_Env1).hasMutBorrows
      (LLBCSharp.toSymbolicTy τ_Env2).hasMutBorrows }

theorem scope2Extern_wf (r_env : LLBC.RegionVar)
    (cb1Name cb2Name : LLBC.FunName) (τ_Env1 τ_Env2 τ_R1 τ_R2 : LLBC.Ty)
    (name : String := "scope2_" ++ cb1Name ++ "_" ++ cb2Name) :
    (scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [scope2Extern, scope2PLDecl, List.map]
    decide⟩, by simp⟩

/-- Soundness of `scope2`: allocates two heap channels (`ch1`, `ch2`) with two pairs of
    `CancelableInvariant`s (`(chanN .@ γ_ch_k) .@ 0/1`), forks both children onto fresh
    `LLBCThread`s via `wp_fork_chan` + `wp_threadRoot_chan_child` (eagerly returning `'r_env`
    `absMutBorrowOutputs` and `rawShrTokBag` back to `γt`), spin-polls both channels via
    `wp_chan_poll_loop`, cancels both result invariants via `chan_cancel_res`, frees both
    channel blocks, and constructs `ConcreteAbsInterpG γt E` with pure backward closures
    when both threads return (or propagates panic cleanly otherwise). -/
theorem scope2_sound_with {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    (mutexSpecs : MagicSpecs GF SpecE)
    {lp : LinkedProg SpecE} {r_env : LLBC.RegionVar}
    {cb1Name cb2Name : LLBC.FunName} {τ_Env1 τ_Env2 τ_R1 τ_R2 : LLBC.Ty} {name : String}
    {cb1_sig cb2_sig : LLBC.FunSig} {cb1_sem cb2_sem : LLBCSharp.FnSem SpecE}
    {cb1_locals cb2_locals : List (LLBCSharp.Var × LLBCSharp.Ty)}
    {cb1_retVar cb2_retVar : LLBCSharp.Var} {cb1_body cb2_body : LLBCSharp.Stmt}
    (hfind_sem : lp.fnEnv name =
      some (scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name).fSem)
    (hcb1_fd : (lp.toSymbolicProg.findFun? cb1Name) =
      some { cb1_sig.toSymbolicStub with locals := cb1_locals, retVar := cb1_retVar, body := cb1_body })
    (hcb2_fd : (lp.toSymbolicProg.findFun? cb2Name) =
      some { cb2_sig.toSymbolicStub with locals := cb2_locals, retVar := cb2_retVar, body := cb2_body })
    (hcb1_sem : lp.fnEnv cb1Name = some cb1_sem)
    (hcb2_sem : lp.fnEnv cb2Name = some cb2_sem)
    (hsig1_eq : cb1_sig =
      { name := cb1Name, regions := [r_env], params := [("env", τ_Env1)],
        retTy := τ_R1, emitBack := Bool.false })
    (hsig2_eq : cb2_sig =
      { name := cb2Name, regions := [r_env], params := [("env", τ_Env2)],
        retTy := τ_R2, emitBack := Bool.false })
    (hret1_nb : τ_R1.hasBorrows = Bool.false)
    (hret2_nb : τ_R2.hasBorrows = Bool.false)
    (henv1_send : τ_Env1.isSend = Bool.true)
    (henv2_send : τ_Env2.isSend = Bool.true)
    (hret1_send : τ_R1.isSend = Bool.true)
    (hret2_send : τ_R2.isSend = Bool.true)
    (henv1_noproj : (LLBCSharp.toSymbolicTy τ_Env1).hasProjTy = Bool.false := by decide)
    (henv2_noproj : (LLBCSharp.toSymbolicTy τ_Env2).hasProjTy = Bool.false := by decide) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => spawnScopeMSpecsWith mutexSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  refine externFnBodySound_of_fSem (hlc := hlc) (st := st) (GF := GF)
    (ef := scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name) hfind_sem ?_
  intro instGS γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : HasMagicSpecs GF SpecE := { mspecs := spawnScopeMSpecsWith mutexSpecs lp.fnEnv γt }
  let hm1 := (LLBCSharp.toSymbolicTy τ_Env1).hasMutBorrows
  let hm2 := (LLBCSharp.toSymbolicTy τ_Env2).hasMutBorrows
  have hret1_nb_sym : (LLBCSharp.toSymbolicTy τ_R1).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_R1).trans hret1_nb
  have hret2_nb_sym : (LLBCSharp.toSymbolicTy τ_R2).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_R2).trans hret2_nb
  have hret1_mut_sym : (LLBCSharp.toSymbolicTy τ_R1).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false hret1_nb_sym
  have hret2_mut_sym : (LLBCSharp.toSymbolicTy τ_R2).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false hret2_nb_sym
  dsimp only [scope2Extern, scope2Sig, LLBC.FunSig.toSymbolicStub] at hl_llbc hl_hvs
  have hlen_llbc : i.arg_llbcs.length = 2 := by simpa using hl_llbc
  have hlen_hvs : i.arg_hvs.length = 2 := by simpa using hl_hvs
  have hlen_pls : i.arg_pls.length = 2 := by
    simpa [hi_fd, scope2Extern, scope2Sig] using i.hlen_pls
  obtain ⟨vs1, vs2, hvs_eq⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v1, v2, hv_eq⟩ := list_exists_2_of_len_eq hlen_llbc
  obtain ⟨hv1, hv2, hhv_eq⟩ := list_exists_2_of_len_eq hlen_hvs
  rw [hv_eq, hhv_eq] at htm hshr
  dsimp only [scope2Extern, scope2Sig, LLBC.FunSig.toSymbolicStub, List.map,
    List.zip_cons_cons, List.zip_nil_left] at htm hshr
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hshr
  cases htm with
  | cons htm1 htm_rest =>
    cases htm_rest with
    | cons htm2 htm_nil =>
      cases htm_nil
      obtain ⟨shrArgs1, shrArgs2, hshr_eq, hsm1, hsm2⟩ :=
        LLBCSharp.IrisWP.ShrTokMatch.split_append hshr
      rw [hvs_eq, hv_eq, hshr_eq, List.map_append]
      simp only [List.zip_cons_cons, List.zip_nil_left,
        BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_nil.to_eq]
      iintro #Hprog #HAll ⟨⟨%hll1, Hown1⟩, ⟨%hll2, Hown2⟩, -⟩ Htoks Hwp
        %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks
      obtain ⟨hpb_len, hlb_len, hcal⟩ := hframe
      have hpb_eq : paramBlocks.length = 2 := by simpa using hpb_len
      have hlb_eq : localBlocks'.length = 8 := by simpa [scope2Extern, scope2PLDecl] using hlb_len
      rcases paramBlocks with _ | ⟨b_env1, _ | ⟨b_env2, _ | _⟩⟩ <;> try cases hpb_eq
      rcases localBlocks' with _ | ⟨b_ch1, _ | ⟨b_ch2, _ | ⟨b_tag1, _ | ⟨b_cond1, _ | ⟨b_ok1,
          _ | ⟨b_tag2, _ | ⟨b_cond2, _ | ⟨b_ok2, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases hlb_eq
      have henv1 : calleeEnv "env1" = some b_env1 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "env1"
      have henv2 : calleeEnv "env2" = some b_env2 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "env2"
      have hch1 : calleeEnv "ch1" = some b_ch1 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "ch1"
      have hch2 : calleeEnv "ch2" = some b_ch2 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "ch2"
      have htag1 : calleeEnv "tag1" = some b_tag1 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "tag1"
      have hcond1 : calleeEnv "cond1" = some b_cond1 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "cond1"
      have hok1 : calleeEnv "ok1" = some b_ok1 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "ok1"
      have htag2 : calleeEnv "tag2" = some b_tag2 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "tag2"
      have hcond2 : calleeEnv "cond2" = some b_cond2 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "cond2"
      have hok2 : calleeEnv "ok2" = some b_ok2 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "ok2"
      have hret : calleeEnv "ret" = some retBlock := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "ret"
      iunfold LLBC.Iris.ownVal at Hown1
      icases Hown1 with ⟨Hc1, Hno1⟩
      ihave %hlen_v1 := LLBC.Iris.HasValConcretizes.length_eq $$ Hc1
      ihave Hown1 : LLBC.Iris.ownVal γt v1 vs1 $$ [Hc1 Hno1]
      · iunfold LLBC.Iris.ownVal; iframe Hc1 Hno1
      iunfold LLBC.Iris.ownVal at Hown2
      icases Hown2 with ⟨Hc2, Hno2⟩
      ihave %hlen_v2 := LLBC.Iris.HasValConcretizes.length_eq $$ Hc2
      ihave Hown2 : LLBC.Iris.ownVal γt v2 vs2 $$ [Hc2 Hno2]
      · iunfold LLBC.Iris.ownVal; iframe Hc2 Hno2
      have hlen_env1 : vs1.length = τ_Env1.sizeof :=
        hlen_v1.trans (htm1.sizeof_eq.trans (sizeof_toSymbolicTy τ_Env1))
      have hlen_env2 : vs2.length = τ_Env2.sizeof :=
        hlen_v2.trans (htm2.sizeof_eq.trans (sizeof_toSymbolicTy τ_Env2))
      have hpos1 : 1 ≤ τ_Env1.sizeof := LLBC.Ty.sizeof_pos τ_Env1
      have hpos2 : 1 ≤ τ_Env2.sizeof := LLBC.Ty.sizeof_pos τ_Env2
      have hne1 : vs1 ≠ [] := by intro h; rw [h, List.length_nil] at hlen_env1; omega
      have hne2 : vs2 ≠ [] := by intro h; rw [h, List.length_nil] at hlen_env2; omega
      icases rawShrTokBag_split_append _ _ $$ Htoks with ⟨Htoks1, Htoks2⟩
      irevert Hwp
      rw [hhv_eq]
      dsimp only [scope2Extern, scope2Sem]
      erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
      iintro Hwp
      ihave Hspec := (spawnScopeMSpecsWith_domain_scope mutexSpecs lp.fnEnv γt
        (SpecCall.mk "scope" "scope2"
          [.adt cb1Name (.bool hm1), hv1, .adt cb2Name (.bool hm2), hv2] none .scopeJoin)
        E _ rfl) $$ Hwp
      irevert Hspec
      dsimp only [scopeExtraSpecs, magicSpecsOfCont, scopeContTbl]
      rw [condContSpec_run]
      simp only [↓reduceIte]
      rw [optContSpec_run, hcb1_sem]
      dsimp only
      rw [optContSpec_run, hcb2_sem]
      dsimp only [scope2ContSpec]
      iintro Hspec
      irevert Hblocks
      simp only [scope2PLDecl, List.zip_cons_cons, List.zip_nil_left, List.map, List.replicate,
        List.cons_append, List.nil_append, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
      iintro ⟨Hbenv1_sz, Hbenv1_sl, Hbenv2_sz, Hbenv2_sl,
        Hbch1_sz, Hbch1_sl, Hbch2_sz, Hbch2_sl,
        Hbtag1_sz, Hbtag1_sl, Hbcond1_sz, Hbcond1_sl, Hbok1_sz, Hbok1_sl,
        Hbtag2_sz, Hbtag2_sl, Hbcond2_sz, Hbcond2_sl, Hbok2_sz, Hbok2_sl, _⟩
      icases (PL.Iris.pointsToSlice_singleton ⟨b_ch1, 0⟩ (.own 1) .bot).mp $$ Hbch1_sl with Hbch1_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_ch2, 0⟩ (.own 1) .bot).mp $$ Hbch2_sl with Hbch2_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_tag1, 0⟩ (.own 1) .bot).mp $$ Hbtag1_sl with Hbtag1_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_cond1, 0⟩ (.own 1) .bot).mp $$ Hbcond1_sl with Hbcond1_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_ok1, 0⟩ (.own 1) .bot).mp $$ Hbok1_sl with Hbok1_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_tag2, 0⟩ (.own 1) .bot).mp $$ Hbtag2_sl with Hbtag2_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_cond2, 0⟩ (.own 1) .bot).mp $$ Hbcond2_sl with Hbcond2_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_ok2, 0⟩ (.own 1) .bot).mp $$ Hbok2_sl with Hbok2_cell
      iapply LLBC.Iris.lwp_of_wp
      iapply (wp_callWrap_bind
        (lbs := [b_env1, b_env2, b_ch1, b_ch2, b_tag1, b_cond1, b_ok1, b_tag2, b_cond2, b_ok2])
        (retBlock := retBlock) (retSz := (LLBC.Ty.pair τ_R1 τ_R2).sizeof))
      dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
        PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
      rw [henv1, henv2, hch1, hch2, htag1, hok1, htag2, hok2, hret]
      dsimp only
      -- 1. Allocate ch1 and init tag := 0
      pl_steps
      iintro %bi_chan1 Hbi1_sz Hbi_sl
      have hrep_split1 : List.replicate (1 + τ_R1.sizeof) PL.Cell.bot =
          PL.Cell.bot :: List.replicate τ_R1.sizeof PL.Cell.bot := by
        rw [Nat.add_comm 1 τ_R1.sizeof, List.replicate_succ]
      irevert Hbi_sl
      rw [hrep_split1, PL.Iris.pointsToSlice_cons]
      iintro ⟨Hcell1_0, Hsl1_pad⟩
      irevert Hsl1_pad
      rw [show ({ blockId := bi_chan1 } : PL.Addr).shift 1 = ⟨bi_chan1, 1⟩ from rfl]
      iintro Hsl1_pad
      -- 2. Allocate ch2 and init tag := 0
      pl_steps
      iintro %bi_chan2 Hbi2_sz Hbi_sl
      have hrep_split2 : List.replicate (1 + τ_R2.sizeof) PL.Cell.bot =
          PL.Cell.bot :: List.replicate τ_R2.sizeof PL.Cell.bot := by
        rw [Nat.add_comm 1 τ_R2.sizeof, List.replicate_succ]
      irevert Hbi_sl
      rw [hrep_split2, PL.Iris.pointsToSlice_cons]
      iintro ⟨Hcell2_0, Hsl2_pad⟩
      irevert Hsl2_pad
      rw [show ({ blockId := bi_chan2 } : PL.Addr).shift 1 = ⟨bi_chan2, 1⟩ from rfl]
      iintro Hsl2_pad
      -- 3. Fork child 1
      pl_steps
      iapply _root_.Iris.fupd_wp
      imod Hspec with ⟨%Φ1, %Φ2, Hchild1_it, Hchild2_it, Hks⟩
      imod LLBC.Iris.llbcThread_alloc_empty with ⟨%γt1, Hth1⟩
      imod chan_alloc with ⟨%γ_ch1, Htok1, Hpend1⟩
      let Ψ1_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF
        | none => Φ1 none
        | some (r, retHVs) => iprop(
          ⌜retHVs.length =
              (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env1) v1).length⌝ ∗
          LLBCSharp.IrisWP.absMutBorrowOutputs γt id
            (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env1) v1) retHVs ∗
          LLBCSharp.IrisWP.rawShrTokBag γt (LLBCSharp.IrisWP.shrTokAt r_env shrArgs1) ∗
          Φ1 (some (r, retHVs)))
      imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch1) .@ (1 : Nat)))
        with ⟨%γ_res1, _, Ho_res1_full, Halloc_res1⟩
      imod Halloc_res1 $$ %(chanResInv γ_ch1 γ_res1 Ψ1_res) [Htok1] with #Hcinv1_1
      · inext; iunfold chanResInv; ileft; iexact Htok1
      isplit_half Ho_res1_full with Ho_res1_p Ho_res1_c
      imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch1) .@ (0 : Nat)))
        with ⟨%γ_chan1, _, Ho_chan1_full, Halloc_chan1⟩
      imod Halloc_chan1 $$ %(chanPhysInv τ_R1 bi_chan1 γ_chan1 γ_ch1) [Hcell1_0] with #Hcinv1_0
      · inext; iunfold chanPhysInv; ileft; iexact Hcell1_0
      icases (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan1 q)
          Qp.threeQuarters Qp.quarter).mp $$ [Ho_chan1_full] with ⟨Ho_chan1_p, Ho_chan1_c⟩
      · rw [qp_threeQuarters_add_quarter]; iexact Ho_chan1_full
      imod LLBC.Iris.llbcThread_alloc_empty with ⟨%γt2, Hth2⟩
      imod chan_alloc with ⟨%γ_ch2, Htok2, Hpend2⟩
      let Ψ2_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF
        | none => Φ2 none
        | some (r, retHVs) => iprop(
          ⌜retHVs.length =
              (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env2) v2).length⌝ ∗
          LLBCSharp.IrisWP.absMutBorrowOutputs γt id
            (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env2) v2) retHVs ∗
          LLBCSharp.IrisWP.rawShrTokBag γt (LLBCSharp.IrisWP.shrTokAt r_env shrArgs2) ∗
          Φ2 (some (r, retHVs)))
      imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch2) .@ (1 : Nat)))
        with ⟨%γ_res2, _, Ho_res2_full, Halloc_res2⟩
      imod Halloc_res2 $$ %(chanResInv γ_ch2 γ_res2 Ψ2_res) [Htok2] with #Hcinv2_1
      · inext; iunfold chanResInv; ileft; iexact Htok2
      isplit_half Ho_res2_full with Ho_res2_p Ho_res2_c
      imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch2) .@ (0 : Nat)))
        with ⟨%γ_chan2, _, Ho_chan2_full, Halloc_chan2⟩
      imod Halloc_chan2 $$ %(chanPhysInv τ_R2 bi_chan2 γ_chan2 γ_ch2) [Hcell2_0] with #Hcinv2_0
      · inext; iunfold chanPhysInv; ileft; iexact Hcell2_0
      icases (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan2 q)
          Qp.threeQuarters Qp.quarter).mp $$ [Ho_chan2_full] with ⟨Ho_chan2_p, Ho_chan2_c⟩
      · rw [qp_threeQuarters_add_quarter]; iexact Ho_chan2_full
      imodintro
      rw [show [PL.Iris.Expr.val (.val vs1)] = PL.Iris.EctxItem.valExprs [vs1] from rfl]
      iapply PL.Iris.wp_fork_chan
        $$ [Hchild2_it Hks Hth2 Hown2 Htoks2 Hsl2_pad Ho_chan2_p Ho_chan2_c Ho_res2_p Ho_res2_c
             Hpend2 Ho_chan1_p Ho_res1_p
             Hbenv1_sz Hbenv1_sl Hbenv2_sz Hbenv2_sl Hbch1_sz Hbch1_cell Hbch2_sz Hbch2_cell
             Hbtag1_sz Hbtag1_cell Hbcond1_sz Hbcond1_cell Hbok1_sz Hbok1_cell
             Hbtag2_sz Hbtag2_cell Hbcond2_sz Hbcond2_cell Hbok2_sz Hbok2_cell
             Hbi1_sz Hbi2_sz Hret_sz Hret_sl]
           [Hth1 Hown1 Htoks1 Hsl1_pad Ho_chan1_c Ho_res1_c Hpend1 Hchild1_it]
      · iintro !>
        iintro !>
        -- 4. Fork child 2
        iapply PL.Iris.wp_seq
        iapply PL.Iris.wp_fork_chan_bind
        iapply PL.Iris.wp_load_cell $$ Hbch2_cell
        iintro !> Hbch2_cell
        dsimp only [PL.Iris.ForkChanArgsWP]
        iapply (PL.Iris.wp_load hlen_env2 hne2) $$ Hbenv2_sl
        iintro !> Hbenv2_sl
        dsimp only [PL.Iris.ForkChanArgsWP, List.nil_append]
        iapply PL.Iris.wp_fork_chan
          $$ [Hks Ho_chan2_p Ho_res2_p Ho_chan1_p Ho_res1_p
               Hbenv1_sz Hbenv1_sl Hbenv2_sz Hbenv2_sl Hbch1_sz Hbch1_cell Hbch2_sz Hbch2_cell
               Hbtag1_sz Hbtag1_cell Hbcond1_sz Hbcond1_cell Hbok1_sz Hbok1_cell
               Hbtag2_sz Hbtag2_cell Hbcond2_sz Hbcond2_cell Hbok2_sz Hbok2_cell
               Hbi1_sz Hbi2_sz Hret_sz Hret_sl]
             [Hth2 Hown2 Htoks2 Hsl2_pad Ho_chan2_c Ho_res2_c Hpend2 Hchild2_it]
        · iintro !>
          iintro !>
          -- 5. Poll ch1
          iapply PL.Iris.wp_seq
          iapply (_root_.Iris.wp_wand) $$ [Ho_chan1_p Hbch1_cell Hbtag1_cell Hbcond1_cell]
          · iapply (wp_chan_poll_loop hsub calleeEnv "ch1" "tag1" "cond1" hch1 htag1 hcond1)
              $$ Hcinv1_0 Ho_chan1_p Hbch1_cell Hbtag1_cell Hbcond1_cell
          iintro %w1 ⟨%tag1, %vs_pad1, %c_cond1', %⟨rfl, htag1_cases, hlen_pad1⟩,
            Hbch1_cell, Hbtag1_cell, Hbcond1_cell, Hbi1_cell0, Hbi1_sl1, Htok1_ch, Hres1_branch⟩
          dsimp only
          iintro !>
          -- 6. Poll ch2
          iapply PL.Iris.wp_seq
          iapply (_root_.Iris.wp_wand) $$ [Ho_chan2_p Hbch2_cell Hbtag2_cell Hbcond2_cell]
          · iapply (wp_chan_poll_loop hsub calleeEnv "ch2" "tag2" "cond2" hch2 htag2 hcond2)
              $$ Hcinv2_0 Ho_chan2_p Hbch2_cell Hbtag2_cell Hbcond2_cell
          iintro %w2 ⟨%tag2, %vs_pad2, %c_cond2', %⟨rfl, htag2_cases, hlen_pad2⟩,
            Hbch2_cell, Hbtag2_cell, Hbcond2_cell, Hbi2_cell0, Hbi2_sl1, Htok2_ch, Hres2_branch⟩
          dsimp only
          iintro !>
          -- 7. Compute ok1 := (tag1 == 1)
          pl_steps
          dsimp only [PL.PLVal.int, ↓reduceIte]
          pl_steps
          have hpos_r1 : 1 ≤ τ_R1.sizeof := LLBC.Ty.sizeof_pos τ_R1
          have hpos_r2 : 1 ≤ τ_R2.sizeof := LLBC.Ty.sizeof_pos τ_R2
          have hlen_full1 : (.lit (.int tag1) :: vs_pad1).length = 1 + τ_R1.sizeof := by
            simp only [List.length_cons, hlen_pad1, Nat.add_comm]
          have hlen_full2 : (.lit (.int tag2) :: vs_pad2).length = 1 + τ_R2.sizeof := by
            simp only [List.length_cons, hlen_pad2, Nat.add_comm]
          rcases htag1_cases with rfl | rfl
          · -- tag1 = 1
            simp only [↓reduceIte]
            icases Hres1_branch with ⟨%v_ret1, %r_hv1, %retHVs1, %γt_src1, %hplain1, Hown_ret1, #Hshot1⟩
            -- 8. Compute ok2 := (tag2 == 1)
            pl_steps
            dsimp only [PL.PLVal.int, ↓reduceIte]
            pl_steps
            rcases htag2_cases with rfl | rfl
            · -- (tag1 = 1, tag2 = 1)
              simp only [↓reduceIte]
              icases Hres2_branch with ⟨%v_ret2, %r_hv2, %retHVs2, %γt_src2, %hplain2, Hown_ret2, #Hshot2⟩
              -- Cancel both result invariants now so ok2 store strips ▷
              iapply _root_.Iris.fupd_wp
              imod (chan_cancel_res hsub (cid := γ_ch1) (γ_ch := γ_ch1) (γ_res := γ_res1)
                  (Φ_child := Ψ1_res) (opt_r := some (r_hv1, retHVs1)))
                $$ Hcinv1_1 Ho_res1_p Htok1_ch Hshot1 with HΨ1_res
              imod (chan_cancel_res hsub (cid := γ_ch2) (γ_ch := γ_ch2) (γ_res := γ_res2)
                  (Φ_child := Ψ2_res) (opt_r := some (r_hv2, retHVs2)))
                $$ Hcinv2_1 Ho_res2_p Htok2_ch Hshot2 with HΨ2_res
              have hne_pad1 : vs_pad1 ≠ [] := by
                intro h; rw [h, List.length_nil] at hlen_pad1; omega
              have hne_pad2 : vs_pad2 ≠ [] := by
                intro h; rw [h, List.length_nil] at hlen_pad2; omega
              have hne_rep_pair : List.replicate (LLBC.Ty.pair τ_R1 τ_R2).sizeof PL.Cell.bot ≠ [] := by
                intro h; have h1 := congrArg List.length h
                simp only [List.length_replicate, LLBC.Ty.sizeof] at h1
                exact absurd h1 (Nat.ne_of_gt (Nat.add_pos_left hpos_r1 _))
              have hlen_pair : (vs_pad1 ++ vs_pad2).length = (LLBC.Ty.pair τ_R1 τ_R2).sizeof := by
                simp only [List.length_append, hlen_pad1, hlen_pad2, LLBC.Ty.sizeof]
              have hlen_store_pair : (vs_pad1 ++ vs_pad2).length =
                  (List.replicate (LLBC.Ty.pair τ_R1 τ_R2).sizeof PL.Cell.bot).length := by
                simpa [List.length_replicate] using hlen_pair
              imodintro
              repeat iapply _root_.Iris.BI.later_intro
              pl_steps
              repeat iapply _root_.Iris.BI.later_intro
              pl_steps
              dsimp only [Ψ1_res, Ψ2_res]
              icases HΨ1_res with ⟨%hlen_r1, Hborr1, Hshr1, HΦ1⟩
              icases HΨ2_res with ⟨%hlen_r2, Hborr2, Hshr2, HΦ2⟩
              -- Free ch1 and ch2
              ihave Hbi1_sl_full' : (⟨bi_chan1, 0⟩ ↦slice{.own 1} (.lit (.int 1) :: vs_pad1))
                  $$ [Hbi1_cell0 Hbi1_sl1]
              · rw [PL.Iris.pointsToSlice_cons,
                  show ({ blockId := bi_chan1 } : PL.Addr).shift 1 = ⟨bi_chan1, 1⟩ from rfl]
                iframe Hbi1_cell0 Hbi1_sl1
              ihave Hbi2_sl_full' : (⟨bi_chan2, 0⟩ ↦slice{.own 1} (.lit (.int 1) :: vs_pad2))
                  $$ [Hbi2_cell0 Hbi2_sl1]
              · rw [PL.Iris.pointsToSlice_cons,
                  show ({ blockId := bi_chan2 } : PL.Addr).shift 1 = ⟨bi_chan2, 1⟩ from rfl]
                iframe Hbi2_cell0 Hbi2_sl1
              pl_steps
              repeat iapply _root_.Iris.BI.later_intro
              -- Execute fupd continuation for (some [(r_hv1, retHVs1), (r_hv2, retHVs2)])
              iapply _root_.Iris.fupd_wp
              irevert Hks
              iapply wand_and_l_iprop
              iintro Hk1
              imod Hk1 $$ %r_hv1 %retHVs1 %r_hv2 %retHVs2 HΦ1 HΦ2 with Hwp_ret
              irevert Hwp_ret
              rw [LeanDev.ITree.Iris.wpWith_ret]
              iintro HΨ
              imod HΨ
              imodintro
              repeat iapply _root_.Iris.BI.later_intro
              pl_steps
              repeat iapply _root_.Iris.BI.later_intro
              pl_steps
              have hown_send1 : LLBC.Iris.ownVal (GF := GF) γt_src1 v_ret1 vs_pad1 ⊢
                  LLBC.Iris.ownVal (GF := GF) γt v_ret1 vs_pad1 :=
                LLBC.Iris.ownVal_send hret1_send hplain1
              have hown_send2 : LLBC.Iris.ownVal (GF := GF) γt_src2 v_ret2 vs_pad2 ⊢
                  LLBC.Iris.ownVal (GF := GF) γt v_ret2 vs_pad2 :=
                LLBC.Iris.ownVal_send hret2_send hplain2
              ihave Hown_ret1_p : LLBC.Iris.ownVal γt v_ret1 vs_pad1 $$ [Hown_ret1]
              · iapply hown_send1; iexact Hown_ret1
              ihave Hown_ret2_p : LLBC.Iris.ownVal γt v_ret2 vs_pad2 $$ [Hown_ret2]
              · iapply hown_send2; iexact Hown_ret2
              ihave Hown_pair : LLBC.Iris.ownVal γt (.pair v_ret1 v_ret2) (vs_pad1 ++ vs_pad2)
                  $$ [Hown_ret1_p Hown_ret2_p]
              · iunfold LLBC.Iris.ownVal at Hown_ret1_p
                iunfold LLBC.Iris.ownVal at Hown_ret2_p
                iunfold LLBC.Iris.ownVal
                icases Hown_ret1_p with ⟨Hc1, Hnc1⟩
                icases Hown_ret2_p with ⟨Hc2, Hnc2⟩
                isplitl [Hc1 Hc2]
                · dsimp only [LLBC.Iris.HasValConcretizes]
                  iexists vs_pad1, vs_pad2
                  isplit; · ipureintro; rfl
                  iframe Hc1 Hc2
                · dsimp only [LLBC.Iris.ownValCellsNoAddr]
                  iframe Hnc1 Hnc2
              have hsz1 : (LLBCSharp.toSymbolicTy τ_R1).sizeof = τ_R1.sizeof := sizeof_toSymbolicTy τ_R1
              have hsz2 : (LLBCSharp.toSymbolicTy τ_R2).sizeof = τ_R2.sizeof := sizeof_toSymbolicTy τ_R2
              have hplain1_sym := (@LLBCSharp.IrisWP.OwnPlainValTy.to_llbc
                (LLBCSharp.toSymbolicTy τ_R1) v_ret1 r_hv1).mpr
                (by rw [toLLBCTy_toSymbolicTy τ_R1]; exact hplain1)
              have hplain2_sym := (@LLBCSharp.IrisWP.OwnPlainValTy.to_llbc
                (LLBCSharp.toSymbolicTy τ_R2) v_ret2 r_hv2).mpr
                (by rw [toLLBCTy_toSymbolicTy τ_R2]; exact hplain2)
              have htm_pair : LLBCSharp.IrisWP.TyMatchesLLBC
                  (LLBCSharp.toSymbolicTy (.pair τ_R1 τ_R2))
                  (.pair v_ret1 v_ret2) (.pair r_hv1 r_hv2) :=
                .pair (.plain hret1_nb_sym hplain1_sym) (.plain hret2_nb_sym hplain2_sym)
              have hnb_pair_sym : (LLBCSharp.toSymbolicTy (.pair τ_R1 τ_R2)).hasBorrows = Bool.false := by
                simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, hret1_nb_sym, hret2_nb_sym,
                  Bool.or_self]
              have hmut_pair_sym : (LLBCSharp.toSymbolicTy (.pair τ_R1 τ_R2)).hasMutBorrows = Bool.false :=
                hasMutBorrows_false_of_hasBorrows_false hnb_pair_sym
              have hleaves_pair : LLBCSharp.IrisWP.llbcShrLeaves
                  (LLBCSharp.toSymbolicTy (.pair τ_R1 τ_R2)) (.pair v_ret1 v_ret2) (.pair r_hv1 r_hv2) = [] :=
                llbcShrLeaves_eq_nil_of_hasBorrows hnb_pair_sym htm_pair
              have hplain_pair : LLBC.OwnPlainValLLBC (.pair v_ret1 v_ret2) (.pair r_hv1 r_hv2) :=
                .pair hplain1.to_ownPlainValLLBC hplain2.to_ownPlainValLLBC
              have hsz_pair : (v_ret1.pair v_ret2).sizeof =
                  (LLBCSharp.toSymbolicTy (.pair τ_R1 τ_R2)).sizeof := by
                simp only [LLBC.Val.sizeof, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof,
                  hplain1.sizeof_eq, hplain2.sizeof_eq, hsz1, hsz2]
              ihave Hshr_all : LLBCSharp.IrisWP.rawShrTokBag γt (LLBCSharp.IrisWP.shrTokAt r_env i.shrArgs)
                  $$ [Hshr1 Hshr2]
              · rw [hshr_eq, shrTokAt_append]
                iapply rawShrTokBag_append; iframe Hshr1 Hshr2
              have hret1_noproj : (LLBCSharp.toSymbolicTy τ_R1).hasProjTy = Bool.false :=
                LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hret1_nb_sym
              have hret2_noproj : (LLBCSharp.toSymbolicTy τ_R2).hasProjTy = Bool.false :=
                LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hret2_nb_sym
              have hscope_noproj :
                  (scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name).sig.toSymbolicStub.hasProjSig =
                    Bool.false := by
                dsimp only [scope2Extern, scope2Sig, LLBCSharp.FunDecl.hasProjSig,
                  LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
                  List.isEmpty, List.map, List.any]
                rw [hret1_noproj, hret2_noproj, henv1_noproj, henv2_noproj]
                rfl
              unfold LLBCSharp.IrisWP.funSpecPost
              rw [hi_fd, hscope_noproj]
              dsimp only [scope2Extern, scope2Sig, LLBC.FunSig.toSymbolicStub,
                LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, LLBCSharp.toSymbolicTy,
                LLBCSharp.Ty.hasMutBorrows]
              rw [hret1_mut_sym, hret2_mut_sym]
              simp only [Bool.or_false, Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              cases hmut_any : (hm1 || hm2) with
              | false =>
                dsimp only [hm1, hm2] at hmut_any
                simp only [Bool.false_eq_true, ↓reduceIte]
                iexists (.pair v_ret1 v_ret2), (.pair r_hv1 r_hv2), [], []
                isplit
                · ipureintro
                  refine ⟨by simpa [LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof, hsz1, hsz2] using hlen_pair,
                    hplain_pair.isLLBC, hplain_pair.hasOuterLoan_false,
                    by simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof] using hsz_pair,
                    htm_pair, rfl, ?_⟩
                  rw [show LLBCSharp.IrisWP.llbcShrLeaves (.pair (LLBCSharp.toSymbolicTy τ_R1) (LLBCSharp.toSymbolicTy τ_R2))
                      (.pair v_ret1 v_ret2) (.pair r_hv1 r_hv2) = [] from hleaves_pair]
                  exact .nil
                isplitl [Hown_pair]; · iexact Hown_pair
                isplitl []
                · unfold LLBCSharp.IrisWP.rawShrTokBag; dsimp only [List.map]; itrivial
                isplitl [HΨ]
                · imodintro; iexact HΨ
                rw [hv_eq]
                simp only [List.zip_cons_cons, List.zip_nil_left]
                iapply BI.BigSepL.bigSepL_singleton.mpr
                have hmut_both : hm1 = Bool.false ∧ hm2 = Bool.false := Bool.or_eq_false_iff.mp hmut_any
                have hloans1_nil : LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env1) v1 = [] :=
                  llbcLoansAt_eq_nil_of_hasMutBorrows_false r_env hmut_both.1
                have hloans2_nil : LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env2) v2 = [] :=
                  llbcLoansAt_eq_nil_of_hasMutBorrows_false r_env hmut_both.2
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                rw [show LLBCSharp.IrisWP.llbcLoansAt r_env
                      ((LLBCSharp.toSymbolicTy τ_R1).pair (LLBCSharp.toSymbolicTy τ_R2))
                      (v_ret1.pair v_ret2) = [] from
                      llbcLoansAt_eq_nil_of_hasBorrows r_env hnb_pair_sym,
                    hloans1_nil, hloans2_nil,
                    show LLBCSharp.IrisWP.shrTokAt r_env ([] : List _) = [] from rfl]
                rw [List.nil_append]
                iapply (concreteAbsInterpG_shr_in_trivial (spawnScopeMSpecsWith mutexSpecs lp.fnEnv γt)
                  (LLBCSharp.IrisWP.shrTokAt r_env i.shrArgs))
                iexact Hshr_all
              | true =>
                dsimp only [hm1, hm2] at hmut_any
                simp only [↓reduceIte]
                iexists (.pair v_ret1 v_ret2), (.pair r_hv1 r_hv2),
                  [fun _ => .ret (retHVs1 ++ retHVs2)], []
                isplit
                · ipureintro
                  refine ⟨by simpa [LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof, hsz1, hsz2] using hlen_pair,
                    hplain_pair.isLLBC, hplain_pair.hasOuterLoan_false,
                    by simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof] using hsz_pair,
                    htm_pair, rfl, ?_⟩
                  rw [show LLBCSharp.IrisWP.llbcShrLeaves (.pair (LLBCSharp.toSymbolicTy τ_R1) (LLBCSharp.toSymbolicTy τ_R2))
                      (.pair v_ret1 v_ret2) (.pair r_hv1 r_hv2) = [] from hleaves_pair]
                  exact .nil
                isplitl [Hown_pair]; · iexact Hown_pair
                isplitl []
                · unfold LLBCSharp.IrisWP.rawShrTokBag; dsimp only [List.map]; itrivial
                isplitl [HΨ]
                · imodintro; iexact HΨ
                rw [hv_eq]
                simp only [List.zip_cons_cons, List.zip_nil_left]
                iapply BI.BigSepL.bigSepL_singleton.mpr
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                rw [show LLBCSharp.IrisWP.llbcLoansAt r_env
                      ((LLBCSharp.toSymbolicTy τ_R1).pair (LLBCSharp.toSymbolicTy τ_R2))
                      (v_ret1.pair v_ret2) = [] from
                      llbcLoansAt_eq_nil_of_hasBorrows r_env hnb_pair_sym,
                    show LLBCSharp.IrisWP.shrTokAt r_env ([] : List _) = [] from rfl]
                ihave Hborr_all : LLBCSharp.IrisWP.absMutBorrowOutputs γt id
                    (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env1) v1 ++
                      LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env2) v2)
                    (retHVs1 ++ retHVs2)
                    $$ [Hborr1 Hborr2]
                · iapply absMutBorrowOutputs_append hlen_r1
                  iframe Hborr1 Hborr2
                iunfold LLBCSharp.IrisWP.ConcreteAbsInterpG
                isplit
                · iintro _ _; imodintro; iexact Hshr_all
                · iintro %loanHVs %Φ_panic %Ψ_b %hlen_l Hwp_b _ _
                  have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
                  subst hnil_l
                  irevert Hwp_b
                  dsimp only [LeanDev.ITree.Iris.wpMWith]
                  rw [LeanDev.ITree.Iris.wpWith_ret]
                  iintro Hwp_b
                  imod Hwp_b
                  imodintro
                  iexists (retHVs1 ++ retHVs2)
                  isplit; · ipureintro; simp only [List.length_append, hlen_r1, hlen_r2]
                  iframe Hwp_b Hborr_all Hshr_all
            · -- (tag1 = 1, tag2 = -1)
              simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
              pl_steps
              iapply _root_.Iris.fupd_wp
              imod (chan_cancel_res hsub (cid := γ_ch1) (γ_ch := γ_ch1) (γ_res := γ_res1)
                  (Φ_child := Ψ1_res) (opt_r := some (r_hv1, retHVs1)))
                $$ Hcinv1_1 Ho_res1_p Htok1_ch Hshot1 with HΨ1_res
              imod (chan_cancel_res hsub (cid := γ_ch2) (γ_ch := γ_ch2) (γ_res := γ_res2)
                  (Φ_child := Ψ2_res) (opt_r := none))
                $$ Hcinv2_1 Ho_res2_p Htok2_ch Hres2_branch with HΨ2_res
              imodintro
              ihave Hbi1_sl_f : (⟨bi_chan1, 0⟩ ↦slice{.own 1} (.lit (.int 1) :: vs_pad1)) $$ [Hbi1_cell0 Hbi1_sl1]
              · rw [PL.Iris.pointsToSlice_cons,
                  show ({ blockId := bi_chan1 } : PL.Addr).shift 1 = ⟨bi_chan1, 1⟩ from rfl]
                iframe Hbi1_cell0 Hbi1_sl1
              iapply (PL.Iris.wp_free (bi := bi_chan1) (sz := 1 + τ_R1.sizeof)
                  (vs := .lit (.int 1) :: vs_pad1) hlen_full1) $$ Hbi1_sz Hbi1_sl_f
              iintro !> !>
              ihave Hlat : iprop(Ψ1_res (some (r_hv1, retHVs1)) ∗ Ψ2_res none) $$ [HΨ1_res HΨ2_res]
              · iframe HΨ1_res HΨ2_res
              iapply (wp_free_two_channels_panic hlen_pad2
                  iprop(Ψ1_res (some (r_hv1, retHVs1)) ∗ Ψ2_res none))
                $$ Hbch2_cell Hbi2_sz Hbi2_cell0 Hbi2_sl1 Hlat [Hks]
              iintro ⟨H1, H2⟩
              dsimp only [Ψ1_res, Ψ2_res, LLBCSharp.IrisWP.funSpecPost]
              icases H1 with ⟨-, -, -, HΦ1⟩
              irevert Hks
              iapply wand_and_r_iprop
              iapply wand_and_l_iprop
              iintro Hk2
              imod Hk2 $$ %r_hv1 %retHVs1 HΦ1 H2 with Hwp_pan
              irevert Hwp_pan
              rw [LeanDev.ITree.Iris.wpWith_panic]
              iintro Hpan; iexact Hpan
          · -- tag1 = -1
            simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
            pl_steps
            dsimp only [PL.PLVal.int, ↓reduceIte]
            pl_steps
            rcases htag2_cases with rfl | rfl
            · -- (tag1 = -1, tag2 = 1)
              irevert Hres2_branch
              simp only [↓reduceIte]
              iintro Hres2_branch
              icases Hres2_branch with ⟨%v_ret2, %r_hv2, %retHVs2, %γt_src2, %hplain2, Hown_ret2, #Hshot2⟩
              pl_steps
              iapply _root_.Iris.fupd_wp
              imod (chan_cancel_res hsub (cid := γ_ch1) (γ_ch := γ_ch1) (γ_res := γ_res1)
                  (Φ_child := Ψ1_res) (opt_r := none))
                $$ Hcinv1_1 Ho_res1_p Htok1_ch Hres1_branch with HΨ1_res
              imod (chan_cancel_res hsub (cid := γ_ch2) (γ_ch := γ_ch2) (γ_res := γ_res2)
                  (Φ_child := Ψ2_res) (opt_r := some (r_hv2, retHVs2)))
                $$ Hcinv2_1 Ho_res2_p Htok2_ch Hshot2 with HΨ2_res
              imodintro
              ihave Hbi1_sl_f : (⟨bi_chan1, 0⟩ ↦slice{.own 1} (.lit (.int (-1)) :: vs_pad1)) $$ [Hbi1_cell0 Hbi1_sl1]
              · rw [PL.Iris.pointsToSlice_cons,
                  show ({ blockId := bi_chan1 } : PL.Addr).shift 1 = ⟨bi_chan1, 1⟩ from rfl]
                iframe Hbi1_cell0 Hbi1_sl1
              iapply (PL.Iris.wp_free (bi := bi_chan1) (sz := 1 + τ_R1.sizeof)
                  (vs := .lit (.int (-1)) :: vs_pad1) hlen_full1) $$ Hbi1_sz Hbi1_sl_f
              iintro !> !>
              ihave Hlat : iprop(Ψ1_res none ∗ Ψ2_res (some (r_hv2, retHVs2))) $$ [HΨ1_res HΨ2_res]
              · iframe HΨ1_res HΨ2_res
              iapply (wp_free_two_channels_panic hlen_pad2
                  iprop(Ψ1_res none ∗ Ψ2_res (some (r_hv2, retHVs2))))
                $$ Hbch2_cell Hbi2_sz Hbi2_cell0 Hbi2_sl1 Hlat [Hks]
              iintro ⟨H1, H2⟩
              dsimp only [Ψ1_res, Ψ2_res, LLBCSharp.IrisWP.funSpecPost]
              icases H2 with ⟨-, -, -, HΦ2⟩
              irevert Hks
              iapply wand_and_r_iprop
              iapply wand_and_r_iprop
              iapply wand_and_l_iprop
              iintro Hk3
              imod Hk3 $$ %r_hv2 %retHVs2 H1 HΦ2 with Hwp_pan
              irevert Hwp_pan
              rw [LeanDev.ITree.Iris.wpWith_panic]
              iintro Hpan; iexact Hpan
            · -- (tag1 = -1, tag2 = -1)
              simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
              pl_steps
              iapply _root_.Iris.fupd_wp
              imod (chan_cancel_res hsub (cid := γ_ch1) (γ_ch := γ_ch1) (γ_res := γ_res1)
                  (Φ_child := Ψ1_res) (opt_r := none))
                $$ Hcinv1_1 Ho_res1_p Htok1_ch Hres1_branch with HΨ1_res
              imod (chan_cancel_res hsub (cid := γ_ch2) (γ_ch := γ_ch2) (γ_res := γ_res2)
                  (Φ_child := Ψ2_res) (opt_r := none))
                $$ Hcinv2_1 Ho_res2_p Htok2_ch Hres2_branch with HΨ2_res
              imodintro
              ihave Hbi1_sl_f : (⟨bi_chan1, 0⟩ ↦slice{.own 1} (.lit (.int (-1)) :: vs_pad1)) $$ [Hbi1_cell0 Hbi1_sl1]
              · rw [PL.Iris.pointsToSlice_cons,
                  show ({ blockId := bi_chan1 } : PL.Addr).shift 1 = ⟨bi_chan1, 1⟩ from rfl]
                iframe Hbi1_cell0 Hbi1_sl1
              iapply (PL.Iris.wp_free (bi := bi_chan1) (sz := 1 + τ_R1.sizeof)
                  (vs := .lit (.int (-1)) :: vs_pad1) hlen_full1) $$ Hbi1_sz Hbi1_sl_f
              iintro !> !>
              ihave Hlat : iprop(Ψ1_res none ∗ Ψ2_res none) $$ [HΨ1_res HΨ2_res]
              · iframe HΨ1_res HΨ2_res
              iapply (wp_free_two_channels_panic hlen_pad2
                  iprop(Ψ1_res none ∗ Ψ2_res none))
                $$ Hbch2_cell Hbi2_sz Hbi2_cell0 Hbi2_sl1 Hlat [Hks]
              iintro ⟨H1, H2⟩
              dsimp only [Ψ1_res, Ψ2_res, LLBCSharp.IrisWP.funSpecPost]
              irevert Hks
              iapply wand_and_r_iprop
              iapply wand_and_r_iprop
              iapply wand_and_r_iprop
              iintro Hk4
              imod Hk4 $$ H1 H2 with Hwp_pan
              irevert Hwp_pan
              rw [LeanDev.ITree.Iris.wpWith_panic]
              iintro Hpan; iexact Hpan
        · -- Forked thread 2 root
          iintro !>
          ihave Hchild2_it_c :
              LeanDev.ITree.Iris.wpWith (spawnScopeMSpecsWith mutexSpecs lp.fnEnv γt2) ⊤ (Φ2 none)
                (scopeBranchITree hm2 cb2_sem hv2) (fun res => Φ2 (some res)) $$ [Hchild2_it]
          · iapply Hchild2_it
          iapply (wp_threadRoot_chan_child_with (spawnScopeMSpecsWith mutexSpecs lp.fnEnv)
              (lp := lp) (cbName := cb2Name) (cb_sig := cb2_sig)
              (cb_sem := cb2_sem) (τ_Env := τ_Env2) (τ_R := τ_R2) (regions := [r_env])
              hcb2_fd hcb2_sem hsig2_eq (Or.inr ⟨r_env, rfl⟩) hret2_nb henv2_send
              (fun h => by cases h) (henv_noproj := henv2_noproj) hll2 htm2 hsm2
              (cid := γ_ch2) (bi_chan := bi_chan2) (γ_chan := γ_chan2) (γ_ch := γ_ch2)
              (γ_res := γ_res2) (Φ_child := Φ2) (Ψ_res := Ψ2_res)
              (hm := hm2) (hm_eq := rfl)
              (Hpack_none := BI.entails_refl)
              (Hpack_some := fun r_hv retHVs => by
                dsimp only [Ψ2_res]
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                iintro Hctx HΦ
                ihave ⟨Hborr, Hshr⟩ := Hctx $$ %r_env %rfl
                ihave %hlen_b := absMutBorrowOutputs_length $$ Hborr
                isplit; · ipureintro; exact hlen_b
                iframe Hborr Hshr HΦ))
            $$ HAll Hth2 Hown2 Htoks2 Hsl2_pad Hcinv2_0 Ho_chan2_c Hcinv2_1 Ho_res2_c Hpend2 [Hchild2_it_c]
          · iintro !>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            dsimp only [wpMWith]
            iexact Hchild2_it_c
      · -- Forked thread 1 root
        iintro !>
        ihave Hchild1_it_c :
            LeanDev.ITree.Iris.wpWith (spawnScopeMSpecsWith mutexSpecs lp.fnEnv γt1) ⊤ (Φ1 none)
              (scopeBranchITree hm1 cb1_sem hv1) (fun res => Φ1 (some res)) $$ [Hchild1_it]
        · iapply Hchild1_it
        iapply (wp_threadRoot_chan_child_with (spawnScopeMSpecsWith mutexSpecs lp.fnEnv)
            (lp := lp) (cbName := cb1Name) (cb_sig := cb1_sig)
            (cb_sem := cb1_sem) (τ_Env := τ_Env1) (τ_R := τ_R1) (regions := [r_env])
            hcb1_fd hcb1_sem hsig1_eq (Or.inr ⟨r_env, rfl⟩) hret1_nb henv1_send
            (fun h => by cases h) (henv_noproj := henv1_noproj) hll1 htm1 hsm1
            (cid := γ_ch1) (bi_chan := bi_chan1) (γ_chan := γ_chan1) (γ_ch := γ_ch1)
            (γ_res := γ_res1) (Φ_child := Φ1) (Ψ_res := Ψ1_res)
            (hm := hm1) (hm_eq := rfl)
            (Hpack_none := BI.entails_refl)
            (Hpack_some := fun r_hv retHVs => by
              dsimp only [Ψ1_res]
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              iintro Hctx HΦ
              ihave ⟨Hborr, Hshr⟩ := Hctx $$ %r_env %rfl
              ihave %hlen_b := absMutBorrowOutputs_length $$ Hborr
              isplit; · ipureintro; exact hlen_b
              iframe Hborr Hshr HΦ))
          $$ HAll Hth1 Hown1 Htoks1 Hsl1_pad Hcinv1_0 Ho_chan1_c Hcinv1_1 Ho_res1_c Hpend1 [Hchild1_it_c]
        · iintro !>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          dsimp only [wpMWith]
          iexact Hchild1_it_c

theorem scope2_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    {lp : LinkedProg SpecE} {r_env : LLBC.RegionVar}
    {cb1Name cb2Name : LLBC.FunName} {τ_Env1 τ_Env2 τ_R1 τ_R2 : LLBC.Ty} {name : String}
    {cb1_sig cb2_sig : LLBC.FunSig} {cb1_sem cb2_sem : LLBCSharp.FnSem SpecE}
    {cb1_locals cb2_locals : List (LLBCSharp.Var × LLBCSharp.Ty)}
    {cb1_retVar cb2_retVar : LLBCSharp.Var} {cb1_body cb2_body : LLBCSharp.Stmt}
    (hfind_sem : lp.fnEnv name =
      some (scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name).fSem)
    (hcb1_fd : (lp.toSymbolicProg.findFun? cb1Name) =
      some { cb1_sig.toSymbolicStub with locals := cb1_locals, retVar := cb1_retVar, body := cb1_body })
    (hcb2_fd : (lp.toSymbolicProg.findFun? cb2Name) =
      some { cb2_sig.toSymbolicStub with locals := cb2_locals, retVar := cb2_retVar, body := cb2_body })
    (hcb1_sem : lp.fnEnv cb1Name = some cb1_sem)
    (hcb2_sem : lp.fnEnv cb2Name = some cb2_sem)
    (hsig1_eq : cb1_sig =
      { name := cb1Name, regions := [r_env], params := [("env", τ_Env1)],
        retTy := τ_R1, emitBack := Bool.false })
    (hsig2_eq : cb2_sig =
      { name := cb2Name, regions := [r_env], params := [("env", τ_Env2)],
        retTy := τ_R2, emitBack := Bool.false })
    (hret1_nb : τ_R1.hasBorrows = Bool.false)
    (hret2_nb : τ_R2.hasBorrows = Bool.false)
    (henv1_send : τ_Env1.isSend = Bool.true)
    (henv2_send : τ_Env2.isSend = Bool.true)
    (hret1_send : τ_R1.isSend = Bool.true)
    (hret2_send : τ_R2.isSend = Bool.true)
    (henv1_noproj : (LLBCSharp.toSymbolicTy τ_Env1).hasProjTy = Bool.false := by decide)
    (henv2_noproj : (LLBCSharp.toSymbolicTy τ_Env2).hasProjTy = Bool.false := by decide) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => spawnScopeMSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name) :=
  scope2_sound_with mutexMagicSpecs hfind_sem hcb1_fd hcb2_fd hcb1_sem hcb2_sem
    hsig1_eq hsig2_eq hret1_nb hret2_nb henv1_send henv2_send hret1_send hret2_send
    henv1_noproj henv2_noproj

end ScopedThreads2

/-! ## Section 8: Verified `LLBC` Clients & End-to-End `PL` Adequacy -/

section ClientsAndAdequacy

/-! ### Part 8.1: Detached `spawn` Client (`detached_spawn_main`) + `detached_spawn_adequate` -/

def ENV_DW : TypedVar := Var.of "env" .int
def C_DW : TypedVar := Var.of "c" .bool
def RET_DW : TypedVar := Var.of "ret" .unit

def detachedWorkerDecl : LLBC.FunDecl :=
  { name := "detached_worker"
    regions := []
    params := [ENV_DW.decl]
    locals := [C_DW.decl]
    retVar := RET_DW
    retTy := .unit
    body := seq [
      C_DW.assign_to (ENV_DW.copied.eq (i 41)),
      assert_ C_DW.copied,
      RET_DW.assign_to u,
      ret
    ] }

def U_DM : TypedVar := Var.of "u" .unit
def RET_DM : TypedVar := Var.of "ret" .unit

def spawnDetachedWorkerExtern : ExternFun SpecE :=
  spawnDetachedExtern "detached_worker" .int "spawn_detached_worker"

def detachedMainDecl : LLBC.FunDecl :=
  { name := "detached_spawn_main"
    regions := []
    params := []
    locals := [U_DM.decl]
    retVar := RET_DM
    retTy := .unit
    body := seq [
      call U_DM "spawn_detached_worker" [i 41],
      RET_DM.assign_to u,
      ret
    ] }

def detachedExternFuns : List (ExternFun SpecE) := [spawnDetachedWorkerExtern]

def detachedSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [detachedWorkerDecl, detachedMainDecl] ++
    detachedExternFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("spawn_detached_worker", spawnDetachedWorkerExtern.fSem) ]
    fun _ => none)
  detachedSymProg
  (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl)

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("spawn_detached_worker", spawnDetachedWorkerExtern.fSem),
      ("detached_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl) detached_worker) ]
    fun _ => none)
  detachedSymProg
  (LLBCSharp.toSymbolicFunDecl detachedMainDecl)

noncomputable def detachedLinkedProg : LinkedProg SpecE :=
  { externFuns := detachedExternFuns
    safeFuns := [detachedWorkerDecl, detachedMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("detached_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl) detached_worker),
        ("detached_spawn_main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedMainDecl) detached_spawn_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynSpawnScopeAdtEnv
    adtEnv_wf := fun {_ _ _} => dynSpawnScopeAdtEnv_wf }

theorem detached_worker_borrowChecksSem :
    LLBCSharp.BorrowChecksSem detachedLinkedProg.toSymbolicProg detachedLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl) detached_worker) := by
  prove_borrow_checks detached_worker_borrow_checks

theorem detached_spawn_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem detachedLinkedProg.toSymbolicProg detachedLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl detachedMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedMainDecl) detached_spawn_main) := by
  prove_borrow_checks detached_spawn_main_borrow_checks

theorem wp_detached_worker {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF SpecE) :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp MSpecs ⊤ (detached_worker 41) (fun _ => iprop(True)) := by
  dsimp only [detached_worker]
  itree_steps
  ipureintro; trivial

private theorem wp_spawn_detached {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (cbName : LLBC.FunName) (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (hcb : fnEnv cbName = some cb_sem) :
    ⊢@{IProp GF}
      (∀ γt_child : LLBC.ThreadId,
        ▷ LeanDev.ITree.Iris.wpWith (spawnScopeMSpecs fnEnv γt_child) ⊤ iprop(True)
            (cb_sem [hv_env]) (fun _ => iprop(True))) -∗
        LeanDev.ITree.Iris.wp (spawnScopeMSpecs fnEnv γt) ⊤
          (SpecE.call "spawn" "detached" [.adt cbName .unit, hv_env] (.data .unit))
          (fun _ : Unit => iprop(True)) := by
  iintro Hchild
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecs]
  iapply (MagicSpecs.ofDomainsFix_extra spawnScopeBase (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeExtra]
  simp only [↓reduceIte, spawnExtraSpecs, magicSpecsOfCont, spawnContTbl]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb]
  dsimp only [spawnDetachedContSpec]
  imodintro
  isplitl [Hchild]; · iexact Hchild
  · ipureintro; trivial

theorem wp_detached_spawn_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] (γt : LLBC.ThreadId) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS detachedLinkedProg;
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp (spawnScopeMSpecs detachedLinkedProg.fnEnv γt) ⊤
      (detached_spawn_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS detachedLinkedProg
  dsimp only [detached_spawn_main, spawnDetachedWorkerExtern, spawnDetachedExtern, spawnDetachedSem]
  wp_apply (wp_spawn_detached detachedLinkedProg.fnEnv γt "detached_worker"
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl) detached_worker)
      (.lit (.int 41)) rfl)
  · iintro %γt_child !>
    have hsem : (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl) detached_worker)
        [.lit (.int 41)] =
        ITree.bind (detached_worker 41) (fun () => .ret (.unit, [])) := rfl
    rw [hsem]
    dsimp only [detached_worker]
    itree_steps
    simp only [ite_true]
    itree_steps
  · iintro %_ _
    itree_steps

/-- End-to-end Iris `.NotStuck` `PL` adequacy for the detached `spawn` demo (`detached_spawn_main`). -/
theorem detached_spawn_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "detached_spawn_main" [])
      (initPLProgRtState detachedLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hSS : Nonempty (SpawnScopeGpreS SpawnScopeS) := ⟨instSpawnScopeGpreS_SpawnScopeS⟩
  let instSS : SpawnScopeGpreS SpawnScopeS := chosenSpawnScopeGpreS SpawnScopeS hSS
  refine pl_adequate_unit_of_linkedProg_wp_gen'
    (GF := SpawnScopeS) (lp := detachedLinkedProg) (sig := detachedMainDecl.sig)
    (by decide)
    (fun ef hef => by
      extern_mem_cases
      exact spawnDetachedExtern_wf "detached_worker" .int "spawn_detached_worker")
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, detached_worker_borrowChecksSem⟩
      · exact ⟨_, rfl, detached_spawn_main_borrowChecksSem⟩)
    (fun {inst} γt' =>
      letI : LLBC.Iris.LLBCGS .hasLC SpawnScopeS := @lpLLBCGS .hasLC SpawnScopeS inst SpecE detachedLinkedProg
      @spawnScopeMSpecs .hasLC SpawnScopeS _ instSS detachedLinkedProg.fnEnv γt')
    (fun {inst} ef hef => by
      letI : SpawnScopeGpreS SpawnScopeS := instSS
      letI : LLBC.Iris.LLBCGS .hasLC SpawnScopeS := @lpLLBCGS .hasLC SpawnScopeS inst SpecE detachedLinkedProg
      extern_mem_cases
      exact spawnDetached_sound (lp := detachedLinkedProg) (cbName := "detached_worker")
        (cb_sig := detachedWorkerDecl.sig)
        (cb_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl) detached_worker)
        rfl rfl rfl rfl rfl rfl)
    rfl rfl rfl detached_spawn_main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedMainDecl) detached_spawn_main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun {inst} γt => @wp_detached_spawn_main .hasLC SpawnScopeS inst instSS γt)

/-! ### Part 8.2: Joinable `spawn` + `JoinHandle<Int>` Client (`joinable_spawn_main`) + `joinable_spawn_adequate` -/

def ENV_JW : TypedVar := Var.of "env" .int
def RET_JW : TypedVar := Var.of "ret" .int

def joinWorkerDecl : LLBC.FunDecl :=
  { name := "join_worker"
    regions := []
    params := [ENV_JW.decl]
    locals := []
    retVar := RET_JW
    retTy := .int
    body := seq [
      RET_JW.assign_to (ENV_JW.copied.add (i 1)),
      ret
    ] }

def H_JM : TypedVar := Var.of "h" (.adt (joinHandleSpec .int))
def X_JM : TypedVar := Var.of "x" .int
def C_JM : TypedVar := Var.of "c" .bool
def RET_JM : TypedVar := Var.of "ret" .unit

def spawnJoinableWorkerExtern : ExternFun SpecE :=
  spawnJoinableExtern "join_worker" .int .int "spawn_joinable_worker"

def joinIntExtern : ExternFun SpecE :=
  joinExtern .int "join_int"

def joinableMainDecl : LLBC.FunDecl :=
  { name := "joinable_spawn_main"
    regions := []
    params := []
    locals := [H_JM.decl, X_JM.decl, C_JM.decl]
    retVar := RET_JM
    retTy := .unit
    body := seq [
      call H_JM "spawn_joinable_worker" [i 41],
      call X_JM "join_int" [H_JM.moved],
      C_JM.assign_to (X_JM.copied.eq (i 42)),
      assert_ C_JM.copied,
      RET_JM.assign_to u,
      ret
    ] }

def joinableExternFuns : List (ExternFun SpecE) :=
  [spawnJoinableWorkerExtern, joinIntExtern]

def joinableSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [joinWorkerDecl, joinableMainDecl] ++
    joinableExternFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("spawn_joinable_worker", spawnJoinableWorkerExtern.fSem),
      ("join_int", joinIntExtern.fSem) ]
    fun _ => none)
  joinableSymProg
  (LLBCSharp.toSymbolicFunDecl joinWorkerDecl)

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("spawn_joinable_worker", spawnJoinableWorkerExtern.fSem),
      ("join_int", joinIntExtern.fSem),
      ("join_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinWorkerDecl) join_worker) ]
    fun _ => none)
  joinableSymProg
  (LLBCSharp.toSymbolicFunDecl joinableMainDecl)

noncomputable def joinableLinkedProg : LinkedProg SpecE :=
  { externFuns := joinableExternFuns
    safeFuns := [joinWorkerDecl, joinableMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("join_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinWorkerDecl) join_worker),
        ("joinable_spawn_main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinableMainDecl) joinable_spawn_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynSpawnScopeAdtEnv
    adtEnv_wf := fun {_ _ _} => dynSpawnScopeAdtEnv_wf }

theorem join_worker_borrowChecksSem :
    LLBCSharp.BorrowChecksSem joinableLinkedProg.toSymbolicProg joinableLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl joinWorkerDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinWorkerDecl) join_worker) := by
  prove_borrow_checks join_worker_borrow_checks

theorem joinable_spawn_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem joinableLinkedProg.toSymbolicProg joinableLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl joinableMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinableMainDecl) joinable_spawn_main) := by
  prove_borrow_checks joinable_spawn_main_borrow_checks

theorem wp_join_worker {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF SpecE) (n : Int) :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp MSpecs ⊤ (join_worker n) (fun r => iprop(⌜r = n + 1⌝)) := by
  dsimp only [join_worker]
  itree_steps

private theorem wp_spawn_joinable {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (cbName : LLBC.FunName) (cb_sem : LLBCSharp.FnSem SpecE)
    (hv_env : LLBC.DataVal) (τ_R : LLBC.Ty) (Φ_child : Option LLBC.DataVal → IProp GF)
    (hcb : fnEnv cbName = some cb_sem) :
    ⊢@{IProp GF}
      (∀ γt_child : LLBC.ThreadId,
        ▷ LeanDev.ITree.Iris.wpWith (spawnScopeMSpecs fnEnv γt_child) ⊤ (Φ_child none)
            (cb_sem [hv_env]) (fun (r_hv, _) => Φ_child (some r_hv))) -∗
        LeanDev.ITree.Iris.wp (spawnScopeMSpecs fnEnv γt) ⊤
          (SpecE.call "spawn" "joinable"
            [.adt cbName .unit, hv_env, encodeTy τ_R] (.data (.adt "JoinHandle" .nat)))
          (fun jid : Nat => joinToken jid τ_R Φ_child) := by
  iintro Hchild
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecs]
  iapply (MagicSpecs.ofDomainsFix_extra spawnScopeBase (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeExtra]
  simp only [↓reduceIte, spawnExtraSpecs, magicSpecsOfCont, spawnContTbl]
  rw [condContSpec_run]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only
  rw [optContSpec_run, hcb]
  dsimp only [spawnJoinableContSpec]
  imodintro
  iexists Φ_child
  isplitl [Hchild]; · iexact Hchild
  · iintro %jid Htok; imodintro; iexact Htok

private theorem wp_join_handle {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (jid : Nat) (τ_R : LLBC.Ty) (τ_D : LLBC.DataTy)
    (Φ_child : Option LLBC.DataVal → IProp GF)
    (hτ_D : LLBC.eraseTyDataLLBC τ_R = τ_D := by rfl) :
    ⊢@{IProp GF} joinToken jid τ_R Φ_child -∗
      LeanDev.ITree.Iris.wp (spawnScopeMSpecs fnEnv γt) ⊤
        (SpecE.call "join" "join" [.adt "JoinHandle" (.nat jid), encodeTy τ_R]
          (.optData τ_D))
        (fun opt => iprop(▷ Φ_child (opt.map (LLBC.toDataValD τ_D)))) := by
  iintro Htok
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecs]
  iapply (MagicSpecs.ofDomainsFix_base spawnScopeBase (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeBase, spawnScopeBaseWith]
  simp only [show ¬ (("join" : String) = "atomic") by decide,
    show ¬ (("join" : String) = "mutex") by decide, ↓reduceIte]
  erw [show joinMagicSpecs.run
      ⟨"join", "join", [.adt "JoinHandle" (.nat jid), encodeTy τ_R], none,
        .optData τ_D⟩ ⊤ _ =
      (condContSpec (("join" : String) = "join" ∧ ("JoinHandle" : String) = "JoinHandle")
        (optContSpec (decodeTy (encodeTy τ_R)) fun τ =>
          joinContSpec jid τ τ_D "join"
            [.adt "JoinHandle" (.nat jid), encodeTy τ_R] none)).run ⊤ _ from rfl]
  rw [condContSpec_run]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only [joinContSpec]
  imodintro
  iexists Φ_child
  isplit; · ipureintro; exact hτ_D
  iframe Htok
  iintro %opt HΦ
  imodintro
  iexact HΦ

theorem wp_joinable_spawn_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] (γt : LLBC.ThreadId) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS joinableLinkedProg;
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp (spawnScopeMSpecs joinableLinkedProg.fnEnv γt) ⊤
      (joinable_spawn_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS joinableLinkedProg
  dsimp only [joinable_spawn_main, spawnJoinableWorkerExtern, spawnJoinableExtern,
    spawnJoinableSem, joinIntExtern, joinExtern, joinSem,
    LLBC.eraseTyDataLLBC, LLBCSharp.eraseTyData, LLBCSharp.toSymbolicTy]
  let Φ_child : Option LLBC.DataVal → IProp GF := fun opt => iprop(⌜opt = some (.lit (.int 42))⌝)
  wp_apply (wp_spawn_joinable joinableLinkedProg.fnEnv γt "join_worker"
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinWorkerDecl) join_worker)
      (.lit (.int 41)) .int Φ_child rfl)
  · iintro %γt_child !>
    have hsem : (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinWorkerDecl) join_worker)
        [.lit (.int 41)] =
        ITree.bind (join_worker 41) (fun m => .ret (.lit (.int m), [])) := rfl
    rw [hsem]
    dsimp only [join_worker]
    itree_steps
    imodintro
    ipureintro
    simp
  · iintro %jid Htok_join
    wp_apply (wp_join_handle joinableLinkedProg.fnEnv γt jid .int .int Φ_child) $$ Htok_join
    iintro %opt HΦ
    icases HΦ with >%hopt
    cases opt with
    | none => simp at hopt
    | some m =>
      dsimp only [Φ_child, Option.map, LLBC.toDataValD, LLBC.toModelVal] at hopt
      injection hopt with h1
      injection h1 with h2
      injection h2 with hm
      subst hm
      simp only [↓reduceIte]
      itree_steps

/-- End-to-end Iris `.NotStuck` `PL` adequacy for the joinable `spawn` + `JoinHandle<Int>`
    demo (`joinable_spawn_main`). -/
theorem joinable_spawn_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "joinable_spawn_main" [])
      (initPLProgRtState joinableLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hSS : Nonempty (SpawnScopeGpreS SpawnScopeS) := ⟨instSpawnScopeGpreS_SpawnScopeS⟩
  let instSS : SpawnScopeGpreS SpawnScopeS := chosenSpawnScopeGpreS SpawnScopeS hSS
  refine pl_adequate_unit_of_linkedProg_wp_gen'
    (GF := SpawnScopeS) (lp := joinableLinkedProg) (sig := joinableMainDecl.sig)
    (by decide)
    (fun ef hef => by
      extern_mem_cases
      · exact spawnJoinableExtern_wf "join_worker" .int .int "spawn_joinable_worker"
      · exact joinExtern_wf .int "join_int")
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, join_worker_borrowChecksSem⟩
      · exact ⟨_, rfl, joinable_spawn_main_borrowChecksSem⟩)
    (fun {inst} γt' =>
      letI : LLBC.Iris.LLBCGS .hasLC SpawnScopeS := @lpLLBCGS .hasLC SpawnScopeS inst SpecE joinableLinkedProg
      @spawnScopeMSpecs .hasLC SpawnScopeS _ instSS joinableLinkedProg.fnEnv γt')
    (fun {inst} ef hef => by
      letI : SpawnScopeGpreS SpawnScopeS := instSS
      letI : LLBC.Iris.LLBCGS .hasLC SpawnScopeS := @lpLLBCGS .hasLC SpawnScopeS inst SpecE joinableLinkedProg
      have hadt_jh :
          LLBC.Iris.evalAdtSpecSem (joinableLinkedProg.adtEnv (hlc := .hasLC) (GF := SpawnScopeS))
            (joinHandleSpec .int) = joinHandleSemAdtEntry .int := by
        change LLBC.Iris.evalAdtSpecSem (dynSpawnScopeAdtEnv (hlc := .hasLC) (GF := SpawnScopeS))
            (joinHandleSpec .int) = joinHandleSemAdtEntry .int
        rw [dynSpawnScopeAdtEnv_eq hSS]
        exact evalAdtSpecSem_ss_joinHandle .int
      extern_mem_cases
      · exact spawnJoinable_sound (lp := joinableLinkedProg) (cbName := "join_worker")
          (cb_sig := joinWorkerDecl.sig)
          (cb_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinWorkerDecl) join_worker)
          rfl rfl rfl rfl rfl rfl rfl rfl hadt_jh
      · exact join_sound (lp := joinableLinkedProg) (τ_R := .int) rfl rfl hadt_jh)
    rfl rfl rfl joinable_spawn_main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinableMainDecl) joinable_spawn_main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun {inst} γt => @wp_joinable_spawn_main .hasLC SpawnScopeS inst instSS γt)

/-! ### Part 8.3: Lock-Invariant `"mutex"` Specs + Flagship `thread::scope` + `Mutex<Int>` Client -/

/-- User-level lock-invariant namespace inside `syncN`, disjoint from `libSyncN`, `pcellN`, `chanN`. -/
def userScopeN : Namespace := LLBC.Iris.syncN .@ "user_scope"

theorem userScopeN_sub_syncN : (↑userScopeN : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  nclose_subseteq _ _

theorem userScopeN_mid_sub_syncN (mid : Nat) :
    (↑(userScopeN .@ mid) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (nclose_subseteq _ _) userScopeN_sub_syncN

theorem userScopeN_disj_libSyncN : userScopeN ## LLBC.Iris.libSyncN :=
  ndot_ne_disjoint LLBC.Iris.syncN (by decide)

theorem userScopeN_disj_pcellN : userScopeN ## LLBC.Iris.pcellN :=
  ndot_ne_disjoint LLBC.Iris.syncN (by decide)

theorem libSyncN_mid_sub_syncN (mid : Nat) :
    (↑(LLBC.Iris.libSyncN .@ mid) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (nclose_subseteq _ _) LLBC.Iris.libSyncN_sub_syncN

private theorem pcellN_sub_diff_libSyncN (cid : LLBC.CellId) (mid : Nat) {E : CoPset}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    (↑(LLBC.Iris.pcellN .@ cid) : CoPset) ⊆ E \ ↑(LLBC.Iris.libSyncN .@ mid) := by
  intro x hx
  have hp : x ∈ E := hsub x (LLBC.Iris.pcellN_cid_sub_syncN cid x hx)
  have hnp : x ∉ (↑(LLBC.Iris.libSyncN .@ mid) : CoPset) := by
    intro hbad
    exact LLBC.Iris.pcellN_disj_libSyncN x
      ⟨(nclose_subseteq LLBC.Iris.pcellN _ :
          (↑(LLBC.Iris.pcellN .@ cid) : CoPset) ⊆ ↑LLBC.Iris.pcellN) x hx,
       (nclose_subseteq LLBC.Iris.libSyncN _ :
          (↑(LLBC.Iris.libSyncN .@ mid) : CoPset) ⊆ ↑LLBC.Iris.libSyncN) x hbad⟩
  exact mem_diff.mpr ⟨hp, hnp⟩

local instance instTimelessMutexGhost_scope {GF : BundledGFunctors} [AtomicMutexGpreS GF]
    (mid : Nat) (q : Qp) (st : Option LLBC.DataVal) :
    BI.Timeless (PROP := IProp GF) (mutexGhost mid q st) := by
  unfold mutexGhost; infer_instance

local instance instTimelessMutexModel_scope {GF : BundledGFunctors} [AtomicMutexGpreS GF]
    (mid : Nat) (hv : LLBC.DataVal) :
    BI.Timeless (PROP := IProp GF) (mutexModel mid hv) := by
  unfold mutexModel; infer_instance

/-- Cancelable user invariant body for concurrent `&Mutex<T>`:
    either unlocked with `(mutexModel mid hv ∗ P hv)` or locked with
    `(mutexGhost mid 1.half none ∗ L_inv)`. -/
def scopeMutexBody {GF : BundledGFunctors} [AtomicMutexGpreS GF]
    (mid : Nat) (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF) : IProp GF :=
  iprop((∃ hv, mutexModel mid hv ∗ P hv) ∨ (mutexGhost mid (1 : Qp).half none ∗ L_inv))

/-- Index for `"mutex"."acquire"` in `mutexScopeHoare`: opens `cinv (userScopeN .@ mid)` inside `PL`
    using the caller's timeless invariant `(P, L_inv)` and view-shift `∀ hv, P hv ==∗ L_inv ∗ R hv`. -/
structure MutexLockAcquireIdx (GF : BundledGFunctors) where
  γ_u : GName
  q_u : Qp
  P : LLBC.DataVal → IProp GF
  L_inv : IProp GF
  R : LLBC.DataVal → IProp GF
  ht_P : ∀ hv, BI.Timeless (P hv)
  ht_L : BI.Timeless L_inv

/-- Index for `"mutex"."release"` in `mutexScopeHoare`: closes `cinv (userScopeN .@ mid)` inside `PL`
    using the caller's `Q_rel -∗ L_inv ==∗ P hv' ∗ S_out`. -/
structure MutexLockReleaseIdx (GF : BundledGFunctors) where
  γ_u : GName
  q_u : Qp
  P : LLBC.DataVal → IProp GF
  L_inv : IProp GF
  Q_rel : IProp GF
  S_out : IProp GF
  ht_P : ∀ hv, BI.Timeless (P hv)
  ht_L : BI.Timeless L_inv

/-- Index for `"mutex"."into_inner"` using a cancelable user lock-invariant `cinv`:
    cancels `cinv` inside `mutexIntoInnerInt_sound`, refuting the locked disjunct via
    the owned `mutexGhost mid 1 (some hv_m)` and returning `idx.P hv_m`. -/
structure MutexIntoInnerIdx (GF : BundledGFunctors) where
  γ_u : GName
  P : LLBC.DataVal → IProp GF
  L_inv : IProp GF

/-- Lock-invariant Hoare specifications for `"mutex"` (`new`, `into_inner`, `acquire`, `release`). -/
def mutexScopeHoare {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [CInvG GF]
    [AtomicMutexGpreS GF] :
    ∀ c : LLBCSharp.SpecCall, HoareMagicSpec GF SpecE c
  | ⟨"mutex", "new", [hv], _, .data (.adt "Mutex" .nat)⟩ =>
    { Idx := Unit
      Pre _ := iprop(True)
      Post _ (mid : Nat) := mutexModel mid hv }
  | ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], _, .data τ_D⟩ =>
    { Idx := LLBC.DataVal ⊕ MutexIntoInnerIdx GF
      Pre := Sum.elim
        (fun hv => mutexModel mid hv)
        (fun idx => iprop(
          □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u
              (scopeMutexBody mid idx.P idx.L_inv) ∗
          CancelableInvariant.own idx.γ_u 1))
      Post := fun x r => Sum.elim
        (fun hv => iprop(⌜LLBC.toDataValD τ_D r = hv⌝))
        (fun idx => idx.P (LLBC.toDataValD τ_D r)) x }
  | ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], _, .data τ_D⟩ =>
    { Idx := MutexLockAcquireIdx GF
      Pre idx := iprop(
        □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u (scopeMutexBody mid idx.P idx.L_inv) ∗
        CancelableInvariant.own idx.γ_u idx.q_u ∗
        (∀ hv, idx.P hv ==∗ idx.L_inv ∗ idx.R hv))
      Post idx r := iprop(
        CancelableInvariant.own idx.γ_u idx.q_u ∗
        ∃ hv, ⌜LLBC.toDataValD τ_D r = hv⌝ ∗ idx.R hv) }
  | ⟨"mutex", "release", [.adt "Mutex" (.nat mid), hv'], _, .data .unit⟩ =>
    { Idx := MutexLockReleaseIdx GF
      Pre idx := iprop(
        □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u (scopeMutexBody mid idx.P idx.L_inv) ∗
        CancelableInvariant.own idx.γ_u idx.q_u ∗
        idx.Q_rel ∗
        (idx.Q_rel -∗ idx.L_inv ==∗ idx.P hv' ∗ idx.S_out))
      Post idx _ := iprop(
        CancelableInvariant.own idx.γ_u idx.q_u ∗ idx.S_out) }
  | _ => { Idx := Empty, Pre e := e.elim, Post e _ := e.elim }

/-- Lock-invariant `"mutex"` `MagicSpecs GF SpecE` for concurrent `&'env Mutex<Int>` in `thread::scope`. -/
def mutexScopeMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [CInvG GF]
    [AtomicMutexGpreS GF] : MagicSpecs GF SpecE :=
  MagicSpecs.ofHoareAll mutexScopeHoare

theorem mutexNewInt_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    {lp : LinkedProg SpecE} {name : String}
    (hadt_mutex : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec .int) =
      mutexSemAdtEntry .int (LLBC.Iris.evalTySem (lp.adtEnv (hlc := hlc) (GF := GF)) .int))
    (hfind : lp.fnEnv name = some (mutexNewExtern .int name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (mutexNewExtern .int name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := mutexNewExtern .int name) hfind rfl rfl rfl ?_
  intro _ γt E hsub i _ hfd hv_x vs_x v_x _ _ hhv_eq _ hplain_sym calleeEnv b_x localBlocks' retBlock _ hcal
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : HasMagicSpecs GF SpecE :=
    { mspecs := spawnScopeMSpecsWith mutexScopeMagicSpecs lp.fnEnv γt }
  have hplain_x : LLBC.OwnPlainValTyLLBC .int v_x hv_x := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [toLLBCTy_toSymbolicTy .int] at h
  cases hplain_x with
  | int n_x =>
  iintro _ _ Hown_x Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl Hloc
  unpack_callee_frame
  iunfold LLBC.Iris.ownVal at Hown_x
  irevert Hown_x
  dsimp only [LLBC.Iris.HasValConcretizes]
  iintro ⟨%hvs_x_eq, Hno_x⟩
  subst hvs_x_eq
  irevert Hwp
  dsimp only [mutexNewExtern, mutexNewSem]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
  iintro Hwp
  ihave Hspec := (spawnScopeMSpecsWith_domain_mutex mutexScopeMagicSpecs lp.fnEnv γt
    (SpecCall.mk "mutex" "new" [.lit (.int n_x)] none (.data (.adt "Mutex" .nat))) E _ rfl) $$ Hwp
  irevert Hspec
  dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  erw [show mutexScopeHoare ⟨"mutex", "new", [.lit (.int n_x)], none, .data (.adt "Mutex" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (mid : Nat) => mutexModel mid (.lit (.int n_x)) }
    from rfl]
  dsimp only
  iintro Hspec
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨%_, -, Hk_new⟩
  imod (mutex_alloc (.lit (.int n_x))) with ⟨%mid, Hgh_m, Hmodel_m, Hpark_m⟩
  imod (LLBC.Iris.pcell_alloc [.lit (.int 0)]) with ⟨%cid_lk, Hauth_lk, Hfrag_lk, Hpark_lk⟩
  imod (LLBC.Iris.pcell_alloc [.lit (.int n_x)]) with ⟨%cid_v, Hauth_v, Hfrag_v, Hpark_v⟩
  imod Hk_new $$ %mid Hmodel_m with Hwp_ret
  irevert Hwp_ret
  rw [LeanDev.ITree.Iris.wpWith_ret]
  iintro Hwp_ret
  imod Hwp_ret
  imodintro
  irevert Hbx_sl Hret_sl Hret_sz
  dsimp only [PL.compileLit, List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, LLBC.Ty.sizeof]
  iintro Hbx_sl Hret_sl Hret_sz
  rw [h_x, h_ret]
  dsimp only
  pl_steps
  let v_ret := LLBC.Val.adt (mutexSpec .int) (.nat mid) (.prod (.nat cid_lk) (.nat cid_v))
    [.lit (.int 0), .lit (.int n_x)]
  let hv_ret := LLBC.DataVal.adt "Mutex" (.nat mid)
  have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy (.adt (mutexSpec .int)))
      v_ret hv_ret := by
    refine .plain rfl (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr ?_)
    exact .adt (LLBC.ModelValHasTy.nat mid) (by simp [LLBC.AdtSpec.sizeof, LLBC.Ty.sizeof])
  ihave Hown_ret : LLBC.Iris.ownVal γt v_ret [.lit (.int 0), .lit (.int n_x)]
      $$ [Hauth_lk Hpark_lk Hfrag_lk Hauth_v Hpark_v Hfrag_v Hgh_m Hpark_m]
  · unfold LLBC.Iris.ownVal
    dsimp only [v_ret, LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    rw [show LLBC.Iris.evalAdtSpecSem LLBC.Iris.LLBCGS.adtEnv (mutexSpec .int) =
        LLBC.Iris.evalAdtSpecSem lp.adtEnv (mutexSpec .int) from rfl, hadt_mutex]
    dsimp only [mutexSemAdtEntry]
    isplit; · ipureintro; exact ⟨rfl, by simp [LLBC.AdtSpec.sizeof, LLBC.Ty.sizeof]⟩
    isplit; · ipureintro; simp [LLBC.AdtSpec.sizeof, LLBC.Ty.sizeof]
    iexists (.lit (.int n_x)), (.lit (.int n_x)), [.lit (.int n_x)]
    isplit
    · ipureintro
      exact ⟨rfl, fun _ _ _ _ _ _ => BI.entails_refl, .int n_x, rfl, rfl⟩
    iframe Hauth_lk Hfrag_lk Hauth_v Hgh_m Hpark_m
    isplitl [Hpark_lk]; · iexists 1; iexact Hpark_lk
    isplitl [Hpark_v]; · iexists 1; iexact Hpark_v
    · unfold unsafeCellPermSem
      iexists [.lit (.int n_x)]
      iframe Hfrag_v
      rw [show (LLBC.Iris.evalTySem lp.adtEnv .int).own γt
            (.lit (.int n_x)) [.lit (.int n_x)] =
          iprop(∃ n : Int, ⌜LLBC.Val.lit (.int n_x) = .lit (.int n) ∧
            ([PL.Cell.lit (PL.Lit.int n_x)] : PL.PLVal) = [.lit (PL.compileLit (.int n))]⌝) from rfl]
      iexists n_x; ipureintro; exact ⟨rfl, rfl⟩
  have hmut_m : (LLBCSharp.Ty.adt (mutexSpec .int)).hasMutBorrows = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (by decide)
  iapply (extern_post_plain' v_ret hv_ret
    (by simpa [hfd, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy] using htm_ret)
    (hno_mut := by
      rw [hfd]; dsimp only [mutexNewExtern, mutexNewSig, LLBC.FunSig.toSymbolicStub]
      simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any,
        LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
      exact hmut_m)
    (hlen_vs := by simp [hfd, LLBC.FunSig.toSymbolicStub, LLBC.AdtSpec.sizeof, LLBC.Ty.sizeof])
    (hlen_v := by simp [hfd, LLBC.FunSig.toSymbolicStub, v_ret, LLBC.Val.sizeof, LLBC.AdtSpec.sizeof, LLBC.Ty.sizeof]))
    $$ Hown_ret [Hwp_ret] []
  · imodintro; iexact Hwp_ret
  · rw [hfd]; dsimp only [mutexNewExtern, mutexNewSig, LLBC.FunSig.toSymbolicStub, List.map]
    simp only [List.zip_nil_left, BI.BigSepL.bigSepL_nil.to_eq]; itrivial

theorem mutexIntoInnerInt_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    {lp : LinkedProg SpecE} {name : String}
    (hadt_mutex : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec .int) =
      mutexSemAdtEntry .int (LLBC.Iris.evalTySem (lp.adtEnv (hlc := hlc) (GF := GF)) .int))
    (hfind : lp.fnEnv name = some (mutexIntoInnerExtern .int name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (mutexIntoInnerExtern .int name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := mutexIntoInnerExtern .int name) hfind rfl rfl rfl ?_
  intro _ γt E hsub i _ hfd hv_m vs_m v_m _ _ hhv_eq _ hplain_sym calleeEnv b_m localBlocks' retBlock _ hcal
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : HasMagicSpecs GF SpecE :=
    { mspecs := spawnScopeMSpecsWith mutexScopeMagicSpecs lp.fnEnv γt }
  have hplain_m : LLBC.OwnPlainValTyLLBC (.adt (mutexSpec .int)) v_m hv_m := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [toLLBCTy_toSymbolicTy (.adt (mutexSpec .int))] at h
  cases hplain_m with
  | adt hmv hlen =>
    rename_i ownAux vs_m_0 vs_m_1
    cases hmv with
    | nat mid =>
    iintro _ _ Hown_m Hwp Hret_sz Hret_sl Hbm_sz Hbm_sl Hloc
    unpack_callee_frame
    iunfold LLBC.Iris.ownVal at Hown_m
    irevert Hown_m
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    rw [show LLBC.Iris.evalAdtSpecSem LLBC.Iris.LLBCGS.adtEnv (mutexSpec .int) =
        LLBC.Iris.evalAdtSpecSem lp.adtEnv (mutexSpec .int) from rfl, hadt_mutex]
    iintro ⟨⟨%hvs_m, _⟩, -, Hadt⟩
    irevert Hadt
    decode_model_val ownAux using [mutexSemAdtEntry]
    rename_i cid_lk cid_v
    dsimp only [mutexSemAdtEntry]
    iintro ⟨%v_v, %hv_v, %vs_v, ⟨-, -, %hplain_v, %hvs_eq', %hlen_v⟩,
      _, _, _, Hauth_v, _, Hperm_v, Hgh_m, _⟩
    obtain ⟨c_v, hvs_cv⟩ := list_exists_1_of_len_eq hlen_v
    rw [hvs_cv] at hvs_eq'
    irevert Hauth_v
    rw [hvs_cv]
    iintro Hauth_v
    injection hvs_eq' with hw0 hwtl
    injection hwtl with hw1
    subst hvs_m hw0
    irevert Hbm_sl
    rw [hw1]
    iintro Hbm_sl
    cases hplain_v with
    | int n_v =>
    irevert Hperm_v
    dsimp only [unsafeCellPermSem]
    iintro ⟨%vs_v', Hfrag_v, Hown_v⟩
    icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth_v Hfrag_v with %heq_vs
    injection heq_vs with heq_vs'
    irevert Hown_v
    rw [← heq_vs']
    rw [show (LLBC.Iris.evalTySem lp.adtEnv .int).own γt
          (.lit (.int n_v)) [c_v] =
        iprop(∃ n : Int, ⌜LLBC.Val.lit (.int n_v) = .lit (.int n) ∧
          ([c_v] : PL.PLVal) = [.lit (PL.compileLit (.int n))]⌝) from rfl]
    iintro ⟨%n_v', %heq_nv, %hvs_v_eq⟩
    injection heq_nv with heq_lit
    injection heq_lit with heq_int
    injection hvs_v_eq with hcv_eq
    subst heq_int hcv_eq
    irevert Hwp
    dsimp only [mutexIntoInnerExtern, mutexIntoInnerSem, LLBC.eraseTyDataLLBC]
    erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
    iintro Hwp
    ihave Hspec := (spawnScopeMSpecsWith_domain_mutex mutexScopeMagicSpecs lp.fnEnv γt
      (SpecCall.mk "mutex" "into_inner" [.adt "Mutex" (.nat mid)] none (.data .int))
      E _ rfl) $$ Hwp
    irevert Hspec
    dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
    erw [show mutexScopeHoare ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], none, .data .int⟩ =
        { Idx := LLBC.DataVal ⊕ MutexIntoInnerIdx GF
          Pre := Sum.elim
            (fun hv => mutexModel mid hv)
            (fun idx => iprop(
              □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u
                  (scopeMutexBody mid idx.P idx.L_inv) ∗
              CancelableInvariant.own idx.γ_u 1))
          Post := fun x (r : Int) => Sum.elim
            (fun hv => iprop(⌜LLBC.DataVal.lit (.int r) = hv⌝))
            (fun idx => idx.P (.lit (.int r))) x } from rfl]
    dsimp only
    iintro Hspec
    iapply LLBC.Iris.lwp_of_wp
    iapply _root_.Iris.fupd_wp
    imod Hspec with ⟨%idx, Hpre, Hk_into⟩
    rcases idx with hv_spec | idx
    · irevert Hpre Hk_into
      dsimp only [Sum.elim]
      iintro Hpre Hk_into
      icases mutexGhost_agree $$ Hgh_m Hpre with %heq_hv
      injection heq_hv with heq_hv'
      subst heq_hv'
      imod Hk_into $$ %n_v [//] with Hwp_ret
      irevert Hwp_ret
      rw [LeanDev.ITree.Iris.wpWith_ret]
      iintro Hwp_ret
      imod Hwp_ret
      imodintro
      irevert Hbm_sl Hret_sz Hret_sl
      dsimp only [PL.compileLit, List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
        PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, LLBC.Ty.sizeof]
      iintro Hbm_sl Hret_sz Hret_sl
      rw [h_m, h_ret]
      dsimp only
      pl_steps
      ihave Hown_ret : LLBC.Iris.ownVal γt (.lit (.int n_v)) [.lit (.int n_v)] $$ []
      · iunfold LLBC.Iris.ownVal; dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
        isplit <;> (ipureintro; trivial)
      have hmut_m : (LLBCSharp.Ty.adt (mutexSpec .int)).hasMutBorrows = Bool.false :=
        LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (by decide)
      iapply (extern_post_plain' (.lit (.int n_v)) (.lit (.int n_v))
        (by simp [hfd, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
            exact .plain rfl (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr (.int n_v)))
        (hno_mut := by
          rw [hfd]; dsimp only [mutexIntoInnerExtern, mutexIntoInnerSig, LLBC.FunSig.toSymbolicStub]
          simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any,
            LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
          exact hmut_m))
        $$ Hown_ret [Hwp_ret] []
      · imodintro; dsimp only [LLBC.toDataValD]; iexact Hwp_ret
      · rw [hfd]; dsimp only [mutexIntoInnerExtern, mutexIntoInnerSig, LLBC.FunSig.toSymbolicStub, List.map]
        simp only [List.zip_nil_left, BI.BigSepL.bigSepL_nil.to_eq]; itrivial
    · irevert Hpre Hk_into
      dsimp only [Sum.elim]
      iintro ⟨#Hcinv, Hown_u⟩ Hk_into
      have hsub_u : (↑(userScopeN .@ mid) : CoPset) ⊆ E :=
        CoPset.subseteq_trans (userScopeN_mid_sub_syncN mid) hsub
      imod (CancelableInvariant.acc_strong E (userScopeN .@ mid) idx.γ_u (1 : Qp)
          (scopeMutexBody mid idx.P idx.L_inv) hsub_u) $$ Hcinv Hown_u
        with ⟨Hbody, Hown_u, Hclose⟩
      imod Hclose $$ %(E \ ↑(userScopeN .@ mid)) [Hown_u] with -
      · iright; iexact Hown_u
      rw [subset_union_diff hsub_u]
      imodintro
      irevert Hbm_sl Hret_sz Hret_sl
      dsimp only [PL.compileLit, List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
        PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, LLBC.Ty.sizeof]
      iintro Hbm_sl Hret_sz Hret_sl
      rw [h_m, h_ret]
      dsimp only
      pl_steps
      ihave Hown_ret : LLBC.Iris.ownVal γt (.lit (.int n_v)) [.lit (.int n_v)] $$ []
      · iunfold LLBC.Iris.ownVal; dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
        isplit <;> (ipureintro; trivial)
      have hmut_m : (LLBCSharp.Ty.adt (mutexSpec .int)).hasMutBorrows = Bool.false :=
        LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (by decide)
      iapply (extern_post_plain' (.lit (.int n_v)) (.lit (.int n_v))
        (by simp [hfd, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
            exact .plain rfl (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr (.int n_v)))
        (hno_mut := by
          rw [hfd]; dsimp only [mutexIntoInnerExtern, mutexIntoInnerSig, LLBC.FunSig.toSymbolicStub]
          simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any,
            LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
          exact hmut_m))
        $$ Hown_ret [Hbody Hgh_m Hk_into] []
      · iunfold scopeMutexBody at Hbody
        icases Hbody with (Hfree | Hlocked)
        · icases Hfree with ⟨%hv_body, Hmodel_body, HP_body⟩
          icases mutexGhost_agree $$ Hgh_m Hmodel_body with %heq_hv
          injection heq_hv with heq_hv'
          subst heq_hv'
          imod Hk_into $$ %n_v HP_body with Hwp_ret
          irevert Hwp_ret
          rw [LeanDev.ITree.Iris.wpWith_ret]
          dsimp only [LLBC.toDataValD]
          iintro Hwp_ret
          iexact Hwp_ret
        · icases Hlocked with ⟨Hgh_bad, _⟩
          icases mutexGhost_agree $$ Hgh_m Hgh_bad with %hbad
          cases hbad
      · rw [hfd]; dsimp only [mutexIntoInnerExtern, mutexIntoInnerSig, LLBC.FunSig.toSymbolicStub, List.map]
        simp only [List.zip_nil_left, BI.BigSepL.bigSepL_nil.to_eq]; itrivial

private theorem mutexPark_op_half {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    {mid : Nat} {q : Qp} :
    UnsafeAtomicAndMutex.mutexPark (GF := GF) mid 1 q ⊣⊢
      UnsafeAtomicAndMutex.mutexPark (GF := GF) mid (1 : Qp).half q ∗
      UnsafeAtomicAndMutex.mutexPark (GF := GF) mid (1 : Qp).half q := by
  unfold UnsafeAtomicAndMutex.mutexPark
  have heq : ∀ {α : Type} [CMRA α] {β : Type} [OFE β] (x : β),
      ((none, some ((1 : Qp).half, Iris.toAgree x)) •
       (none, some ((1 : Qp).half, Iris.toAgree x)) : Option α × Option (Qp × Iris.Agree β)) =
      (none, some ((1 : Qp), Iris.toAgree x)) := by
    intro α _ β _ x
    apply Prod.ext
    · rfl
    · change some ((1 : Qp).half + (1 : Qp).half, Iris.toAgree x • Iris.toAgree x) =
          some ((1 : Qp), Iris.toAgree x)
      congr 1
      apply Prod.ext
      · exact Iris.Qp.half_add_half 1
      · exact _root_.Iris.OFE.eq_dist_2 fun _ => _root_.Iris.Agree.idemp.dist
  rw [← heq]
  exact _root_.Iris.iOwn_op

private theorem mutexPark_update_split {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AM : AtomicMutexGpreS GF]
    {E : CoPset} {mid : Nat} {q_i q_p : Qp} :
    UnsafeAtomicAndMutex.mutexPark (GF := GF) mid 1 q_i ⊢@{IProp GF} |={E}=>
      UnsafeAtomicAndMutex.mutexPark (GF := GF) mid (1 : Qp).half q_p ∗
      UnsafeAtomicAndMutex.mutexPark (GF := GF) mid (1 : Qp).half q_p := by
  refine _root_.Iris.BI.entails_trans ?_ _root_.Iris.BIUpdateFUpdate.fupd_of_bupd
  refine _root_.Iris.BI.entails_trans ?_
    (_root_.Iris.BIUpdate.mono (mutexPark_op_half (GF := GF) (mid := mid) (q := q_p)).1)
  unfold UnsafeAtomicAndMutex.mutexPark
  apply _root_.Iris.iOwn_update
  intro n mf hval
  rcases mf with _ | ⟨mf1, mf2⟩
  · refine ⟨trivial, ?_⟩
    exact ⟨(by decide : (1 : Rat) ≤ 1), trivial⟩
  · rcases hval with ⟨h1, h2⟩
    have hmf2 : mf2 = none := by
      rcases mf2 with _ | ⟨qf, agf⟩
      · rfl
      · exfalso
        have hle : ((1 : Qp) + qf).val ≤ 1 := h2.1
        have hpos : (0 : Rat) < qf.val := qf.property
        change (1 : Rat) + qf.val ≤ 1 at hle
        grind
    subst hmf2
    refine ⟨h1, ?_⟩
    exact ⟨(by decide : (1 : Rat) ≤ 1), trivial⟩

private theorem mutexPark_join_agree {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    {mid : Nat} {q1 q2 : Qp} :
    UnsafeAtomicAndMutex.mutexPark (GF := GF) mid (1 : Qp).half q1 ∗
    UnsafeAtomicAndMutex.mutexPark (GF := GF) mid (1 : Qp).half q2 ⊢@{IProp GF}
    ⌜q1 = q2⌝ ∗ UnsafeAtomicAndMutex.mutexPark (GF := GF) mid 1 q1 := by
  unfold UnsafeAtomicAndMutex.mutexPark
  refine (_root_.Iris.iOwn_op.mpr.trans _root_.Iris.iOwn_valid_l).trans ?_
  iintro ⟨%hval, H12⟩
  have heq : q1 = q2 := by
    have hag : _ := hval.2.2
    have hcar := _root_.Iris.toAgree_op_valid_iff_eq.mp hag
    exact congrArg (·.car) hcar
  subst heq
  isplitr; · ipureintro; rfl
  have heq_op : ∀ {α : Type} [CMRA α] {β : Type} [OFE β] (x : β),
      ((none, some ((1 : Qp).half, Iris.toAgree x)) •
       (none, some ((1 : Qp).half, Iris.toAgree x)) : Option α × Option (Qp × Iris.Agree β)) =
      (none, some ((1 : Qp), Iris.toAgree x)) := by
    intro α _ β _ x
    apply Prod.ext; · rfl
    change some ((1 : Qp).half + (1 : Qp).half, Iris.toAgree x • Iris.toAgree x) =
        some ((1 : Qp), Iris.toAgree x)
    congr 1; apply Prod.ext
    · exact Iris.Qp.half_add_half 1
    · exact _root_.Iris.OFE.eq_dist_2 fun _ => _root_.Iris.Agree.idemp.dist
  rw [← heq_op]
  iexact H12

private theorem mutexPark_1_half_conflict {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    {mid : Nat} {q1 q2 : Qp} :
    UnsafeAtomicAndMutex.mutexPark (GF := GF) mid 1 q1 ∗
    UnsafeAtomicAndMutex.mutexPark (GF := GF) mid (1 : Qp).half q2 ⊢@{IProp GF}
    False := by
  unfold UnsafeAtomicAndMutex.mutexPark
  refine (_root_.Iris.iOwn_op.mpr.trans _root_.Iris.iOwn_valid_l).trans ?_
  iintro ⟨%hval, _⟩
  exfalso
  have hle : ((1 : Qp) + (1 : Qp).half).val ≤ 1 := hval.2.1
  have hpos : (0 : Rat) < ((1 : Qp).half).val := ((1 : Qp).half).property
  change (1 : Rat) + ((1 : Qp).half).val ≤ 1 at hle
  grind

private theorem mutexGhost_op_half {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    {mid : Nat} {st : Option LLBC.DataVal} :
    UnsafeAtomicAndMutex.mutexGhost (GF := GF) mid 1 st ⊣⊢
      UnsafeAtomicAndMutex.mutexGhost (GF := GF) mid (1 : Qp).half st ∗
      UnsafeAtomicAndMutex.mutexGhost (GF := GF) mid (1 : Qp).half st := by
  unfold UnsafeAtomicAndMutex.mutexGhost
  have heq : ∀ {β : Type} [OFE β] {α : Type} [CMRA α] (x : β),
      ((some ((1 : Qp).half, Iris.toAgree x), none) •
       (some ((1 : Qp).half, Iris.toAgree x), none) : Option (Qp × Iris.Agree β) × Option α) =
      (some ((1 : Qp), Iris.toAgree x), none) := by
    intro β _ α _ x
    apply Prod.ext
    · change some ((1 : Qp).half + (1 : Qp).half, Iris.toAgree x • Iris.toAgree x) =
          some ((1 : Qp), Iris.toAgree x)
      congr 1; apply Prod.ext
      · exact Iris.Qp.half_add_half 1
      · exact _root_.Iris.OFE.eq_dist_2 fun _ => _root_.Iris.Agree.idemp.dist
    · rfl
  rw [← heq]
  exact _root_.Iris.iOwn_op

private theorem mutexGhost_agree {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    {mid : Nat} {q1 q2 : Qp} {st1 st2 : Option LLBC.DataVal} :
    UnsafeAtomicAndMutex.mutexGhost (GF := GF) mid q1 st1 ∗
    UnsafeAtomicAndMutex.mutexGhost (GF := GF) mid q2 st2 ⊢@{IProp GF}
      ⌜st1 = st2⌝ := by
  unfold UnsafeAtomicAndMutex.mutexGhost
  refine (_root_.Iris.iOwn_op.mpr.trans _root_.Iris.iOwn_cmraValid).trans ?_
  iintro %hval
  ipureintro
  have hag : _ := hval.1.2
  have hcar := _root_.Iris.toAgree_op_valid_iff_eq.mp hag
  exact congrArg (·.car) hcar

private theorem mutexGhost_update_val {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    {mid : Nat} {st1 st3 : Option LLBC.DataVal} :
    UnsafeAtomicAndMutex.mutexGhost (GF := GF) mid 1 st1 ⊢@{IProp GF} |==>
      UnsafeAtomicAndMutex.mutexGhost (GF := GF) mid 1 st3 := by
  unfold UnsafeAtomicAndMutex.mutexGhost
  apply _root_.Iris.iOwn_update
  intro n mf hval
  rcases mf with _ | ⟨mf1, mf2⟩
  · refine ⟨⟨(by decide : (1 : Rat) ≤ 1), trivial⟩, trivial⟩
  · rcases hval with ⟨h1, h2⟩
    have hmf1 : mf1 = none := by
      rcases mf1 with _ | ⟨qf, agf⟩
      · rfl
      · exfalso
        have hle : ((1 : Qp) + qf).val ≤ 1 := h1.1
        have hpos : (0 : Rat) < qf.val := qf.property
        change (1 : Rat) + qf.val ≤ 1 at hle
        grind
    subst hmf1
    refine ⟨⟨(by decide : (1 : Rat) ≤ 1), trivial⟩, h2⟩

private theorem mutexGhost_agree_update {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AM : AtomicMutexGpreS GF]
    {E : CoPset} {mid : Nat} {st1 st2 st3 : Option LLBC.DataVal} :
    UnsafeAtomicAndMutex.mutexGhost (GF := GF) mid (1 : Qp).half st1 ∗
    UnsafeAtomicAndMutex.mutexGhost (GF := GF) mid (1 : Qp).half st2 ⊢@{IProp GF} |={E}=>
      ⌜st1 = st2⌝ ∗
      UnsafeAtomicAndMutex.mutexGhost (GF := GF) mid (1 : Qp).half st3 ∗
      UnsafeAtomicAndMutex.mutexGhost (GF := GF) mid (1 : Qp).half st3 := by
  unfold UnsafeAtomicAndMutex.mutexGhost
  refine (_root_.Iris.iOwn_op.mpr.trans _root_.Iris.iOwn_valid_l).trans ?_
  iintro ⟨%hval, H12⟩
  have heq : st1 = st2 := by
    have hag : _ := hval.1.2
    have hcar := _root_.Iris.toAgree_op_valid_iff_eq.mp hag
    exact congrArg (·.car) hcar
  subst heq
  have heq_op : ∀ {β : Type} [OFE β] {α : Type} [CMRA α] (x : β),
      ((some ((1 : Qp).half, Iris.toAgree x), none) •
       (some ((1 : Qp).half, Iris.toAgree x), none) : Option (Qp × Iris.Agree β) × Option α) =
      (some ((1 : Qp), Iris.toAgree x), none) := by
    intro β _ α _ x
    apply Prod.ext
    · change some ((1 : Qp).half + (1 : Qp).half, Iris.toAgree x • Iris.toAgree x) =
          some ((1 : Qp), Iris.toAgree x)
      congr 1; apply Prod.ext
      · exact Iris.Qp.half_add_half 1
      · exact _root_.Iris.OFE.eq_dist_2 fun _ => _root_.Iris.Agree.idemp.dist
    · rfl
  irevert H12
  rw [heq_op]
  iintro H12
  have h_u := _root_.Iris.BI.entails_trans
      (mutexGhost_update_val (GF := GF) (mid := mid) (st1 := st1) (st3 := st3))
      (_root_.Iris.BIUpdateFUpdate.fupd_of_bupd (E := E))
  unfold UnsafeAtomicAndMutex.mutexGhost at h_u
  imod h_u $$ H12 with Hnew
  imodintro
  isplitr; · ipureintro; rfl
  have hsplit := (mutexGhost_op_half (GF := GF) (mid := mid) (st := st3)).1
  unfold UnsafeAtomicAndMutex.mutexGhost at hsplit
  iapply hsplit
  iexact Hnew

private theorem scopeMutexBody_timeless {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    (mid : Nat) (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv) :
    BI.Timeless (scopeMutexBody (GF := GF) mid P L_inv) := by
  unfold scopeMutexBody
  infer_instance

theorem mutexWithLockInt_lockInv_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    {lp : LinkedProg SpecE} {cbName name : String}
    {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)}
    {cb_retVar : LLBCSharp.Var} {cb_body : LLBCSharp.Stmt}
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { (mutexCallbackSig .int [] .int .int cbName).toSymbolicStub with
        locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hadt_mutex : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec .int) =
      mutexSemAdtEntry .int (LLBC.Iris.evalTySem (lp.adtEnv (hlc := hlc) (GF := GF)) .int))
    (hfind : lp.fnEnv name = some (mutexWithLockExtern .int [] .int .int cbName name cb_sem).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (mutexWithLockExtern .int [] .int .int cbName name cb_sem) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  refine externFnBodySound_of_fSem (hlc := hlc) (st := st) (GF := GF)
    (ef := mutexWithLockExtern .int [] .int .int cbName name cb_sem) hfind ?_
  intro instGS γt E hsub i _ hfd hlen_ll hlen_hv htm hshr
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : HasMagicSpecs GF SpecE :=
    { mspecs := spawnScopeMSpecsWith mutexScopeMagicSpecs lp.fnEnv γt }
  dsimp only [mutexWithLockExtern, mutexWithLockSig, LLBC.FunSig.toSymbolicStub, List.length]
    at hlen_ll hlen_hv
  have hlen_pls : i.arg_pls.length = 2 := by
    simpa [hfd, mutexWithLockExtern, mutexWithLockSig] using i.hlen_pls
  obtain ⟨vs_m, vs_env, hvs_eq⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v_m, v_env, hv_eq⟩ := list_exists_2_of_len_eq hlen_ll
  obtain ⟨hv_m, hv_env, hhv_eq⟩ := list_exists_2_of_len_eq hlen_hv
  rw [hv_eq, hhv_eq] at htm hshr
  dsimp only [mutexWithLockExtern, mutexWithLockSig, LLBC.FunSig.toSymbolicStub, List.map,
    LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm_m htm_rest =>
    cases htm_rest with
    | cons htm_env htm_nil =>
      cases htm_nil
      have hplain_env : LLBC.OwnPlainValTyLLBC .int v_env hv_env :=
        tyMatchesLLBC_to_ownPlainValTyLLBC rfl htm_env
      cases hplain_env with
      | int n_env =>
      obtain ⟨ℓ_m, rfl, -⟩ := htm_m.inv_shr_ref
      have hleaves_env : LLBCSharp.IrisWP.llbcShrLeaves .int (.lit (.int n_env)) (.lit (.int n_env)) = [] := rfl
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, hleaves_env] at hshr
      dsimp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
      obtain ⟨⟨r_m, ℓ_m', F_m', u_m⟩, x_shr, hr_eq, hℓ_eq, hshr_plain, -⟩ :=
        shrTokMatch_singleton_inv hshr
      dsimp only at hr_eq hℓ_eq
      subst hr_eq hℓ_eq
      dsimp only at hshr_plain
      obtain ⟨mv_m, shrAux, h_u_eq, hmv_eq, hmv_ty⟩ := hshr_plain.inv_adt
      subst h_u_eq hmv_eq
      cases hmv_ty with
      | nat mid =>
            rw [hvs_eq, hv_eq, x_shr]
            simp only [List.zip_cons_cons, List.zip_nil_left, List.map,
              BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_nil.to_eq]
            iintro #Hprog #HAll ⟨⟨%hll_m, Hown_m⟩, ⟨%hll_env, Hown_env⟩, -⟩ Hshr_bag Hwp
              %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks
            irevert Hshr_bag
            unfold LLBCSharp.IrisWP.rawShrTokBag
            iintro ⟨Hshr_m, -⟩
            obtain ⟨hpb_len, hlb_len, hcal⟩ := hframe
            have hpb_len2 : paramBlocks.length = 2 := by simpa using hpb_len
            have hlb_len2 : localBlocks'.length = 2 := by simpa [mutexWithLockPLDecl] using hlb_len
            obtain ⟨b_m, b_env, rfl⟩ := list_exists_2_of_len_eq hpb_len2
            obtain ⟨b_cas, b_vref, rfl⟩ := list_exists_2_of_len_eq hlb_len2
            have hm_var : calleeEnv "m" = some b_m := by
              simpa [mutexWithLockExtern, mutexWithLockPLDecl, PL.lookupVarBlock] using hcal "m"
            have henv_var : calleeEnv "env" = some b_env := by
              simpa [mutexWithLockExtern, mutexWithLockPLDecl, PL.lookupVarBlock] using hcal "env"
            have hcas_var : calleeEnv "cas_ok" = some b_cas := by
              simpa [mutexWithLockExtern, mutexWithLockPLDecl, PL.lookupVarBlock] using hcal "cas_ok"
            have hvref_var : calleeEnv "v_ref" = some b_vref := by
              simpa [mutexWithLockExtern, mutexWithLockPLDecl, PL.lookupVarBlock] using hcal "v_ref"
            have hret : calleeEnv "ret" = some retBlock := by
              simpa [mutexWithLockExtern, mutexWithLockPLDecl, PL.lookupVarBlock] using hcal "ret"
            iunfold LLBC.Iris.ownVal at Hown_env
            irevert Hown_env
            dsimp only [LLBC.Iris.HasValConcretizes]
            iintro ⟨%hvs_env_eq, _⟩
            subst hvs_env_eq
            iunfold LLBC.Iris.ownVal at Hown_m
            irevert Hown_m
            dsimp only [LLBC.Iris.HasValConcretizes]
            iintro ⟨⟨%a_m, Hℓ_m_pair⟩, _⟩
            icases Hℓ_m_pair with ⟨#Hℓ_m, %hvs_m_eq⟩
            subst hvs_m_eq
            irevert Hshr_m
            unfold LLBCSharp.IrisWP.rawShrTok
            iintro ⟨%a_m', Hshr_tok, #Hℓ_m'⟩
            icases LLBC.Iris.loanAddrTok_agree_wand $$ Hℓ_m Hℓ_m' with %ha_eq
            subst ha_eq
            irevert Hshr_tok
            unfold LLBCSharp.IrisWP.shrLoanTokFrac
            iintro ⟨%a_m'', #Hℓ_m'', Hshr_cells⟩
            icases LLBC.Iris.loanAddrTok_agree_wand $$ Hℓ_m Hℓ_m'' with %ha_eq2
            subst ha_eq2
            irevert Hshr_cells
            dsimp only [LLBCSharp.IrisWP.shrValCellsN, LLBC.Iris.shrValCells]
            have hpos_m : (0 : Rat) < F_m'.toShrFrac.val.here.val := F_m'.property []
            simp only [hpos_m, ↓reduceDIte]
            rw [show LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                (mutexSpec .int) =
                LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec .int) from rfl]
            rw [hadt_mutex]
            decode_model_val shrAux using [mutexSemAdtEntry]
            rename_i cid_lk cid_v γ_sh_lk γ_sh_v γ_m
            dsimp only [mutexSemAdtEntry]
            iintro ⟨-, #Hc_lk, Ho_lk, #Hc_v, Ho_v, #Hc_m, Ho_m⟩
            irevert Hwp
            rw [hhv_eq]
            dsimp only [mutexWithLockExtern, mutexWithLockSem]
            erw [LeanDev.ITree.Iris.wpWith_bind_eq]
            erw [MagicSpecs.wpWith_specE_call]
            dsimp only [LLBC.eraseTyDataLLBC]
            iintro Hwp
            ihave Hspec_acq := (spawnScopeMSpecsWith_domain_mutex mutexScopeMagicSpecs lp.fnEnv γt
              (SpecCall.mk "mutex" "acquire" [.adt "Mutex" (.nat mid)] none (.data .int))
              E _ rfl) $$ Hwp
            irevert Hspec_acq
            dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
            erw [show mutexScopeHoare ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data .int⟩ =
                { Idx := MutexLockAcquireIdx GF
                  Pre := fun idx => iprop(
                    □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u
                        (scopeMutexBody mid idx.P idx.L_inv) ∗
                    CancelableInvariant.own idx.γ_u idx.q_u ∗
                    (∀ hv, idx.P hv ==∗ idx.L_inv ∗ idx.R hv))
                  Post := fun idx (r : Int) => iprop(
                    CancelableInvariant.own idx.γ_u idx.q_u ∗
                    ∃ hv, ⌜LLBC.DataVal.lit (.int r) = hv⌝ ∗ idx.R hv) } from rfl]
            dsimp only
            iintro Hspec_acq
            irevert Hblocks
            dsimp only [mutexWithLockExtern, mutexWithLockPLDecl, List.zip, List.zipWith, List.map]
            simp only [List.cons_append, List.nil_append, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil,
              List.replicate]
            iintro ⟨Hbm_sz, Hbm_sl, Hbenv_sz, Hbenv_sl, Hbcas_sz, Hbcas_sl, Hbvref_sz, Hbvref_sl, _⟩
            icases (PL.Iris.pointsToSlice_singleton ⟨b_m, 0⟩ (.own 1) (.ptr a_m)).mp $$ Hbm_sl with Hbm_c
            icases (PL.Iris.pointsToSlice_singleton ⟨b_cas, 0⟩ (.own 1) .bot).mp $$ Hbcas_sl with Hbcas_c
            icases (PL.Iris.pointsToSlice_singleton ⟨b_vref, 0⟩ (.own 1) .bot).mp $$ Hbvref_sl with Hbvref_c
            iunfold LLBC.Iris.LWP
            iintro Hth
            iapply (wp_callWrap_bind (lbs := [b_m, b_env, b_cas, b_vref])
              (retBlock := retBlock) (retSz := LLBC.Ty.int.sizeof))
            dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
              PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
            rw [hm_var, henv_var, hcas_var, hvref_var, hret]
            dsimp only
            -- 1. Spin-loop CAS until lock is acquired (lk = 0 -> 1)
            have hsub_m : (↑(LLBC.Iris.libSyncN .@ mid) : CoPset) ⊆ E :=
              CoPset.subseteq_trans (libSyncN_mid_sub_syncN mid) hsub
            have hsub_lk : (↑(LLBC.Iris.pcellN .@ cid_lk) : CoPset) ⊆ E \ ↑(LLBC.Iris.libSyncN .@ mid) :=
              pcellN_sub_diff_libSyncN cid_lk mid hsub
            have hsub_v : (↑(LLBC.Iris.pcellN .@ cid_v) : CoPset) ⊆ E :=
              CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub
            let casBody : PL.Iris.Expr :=
              .seq
                ((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).store
                  (((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1).cas
                    (.val (.val [.lit (.int 0)]))
                    (.val (.val [.lit (.int 1)]))))
                (((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).load 1).ite
                  (.val (.eff (.brk 0)))
                  (.val (.eff (.cont 0))))
            let q_m : Qp := ⟨F_m'.toShrFrac.val.here.val, hpos_m⟩
            isplit_half Ho_m with Ho_m_inv Ho_m_mine
            isplit_half Ho_v with Ho_v_inv Ho_v_mine
            iapply PL.Iris.wp_seq
            ihave Hloop_res :
                (∀ (c_cas0 : PL.Cell),
                  (⟨b_m, 0⟩ ↦cell .ptr a_m) -∗
                  (⟨b_cas, 0⟩ ↦cell c_cas0) -∗
                  CancelableInvariant.own γ_sh_lk q_m -∗
                  CancelableInvariant.own γ_m q_m.half -∗
                  CancelableInvariant.own γ_m q_m.half -∗
                  CancelableInvariant.own γ_sh_v q_m.half -∗
                  WP (PL.Iris.Expr.loop casBody casBody) @ st; E
                    {{ w,
                      ∃ (c_cas : PL.Cell) (n_phys : Int) (vs_phys : PL.PLVal),
                        ⌜w = .unit⌝ ∗
                        (⟨b_m, 0⟩ ↦cell .ptr a_m) ∗
                        (⟨b_cas, 0⟩ ↦cell c_cas) ∗
                        CancelableInvariant.own γ_sh_lk q_m ∗
                        CancelableInvariant.own γ_m q_m.half ∗
                        UnsafeAtomicAndMutex.mutexPark mid (1 : Qp).half q_m.half ∗
                        UnsafeAtomicAndMutex.mutexGhost mid (1 : Qp).half (some (.lit (.int n_phys))) ∗
                        LLBC.Iris.pcellFrag cid_v (some vs_phys) ∗
                        ⌜vs_phys = [.lit (.int n_phys)]⌝ }}) $$ []
            · iapply (_root_.Iris.BI.loeb (PROP := IProp GF))
              iintro Hih %c_cas0 Hbm_c Hbcas_c Ho_lk Ho_m_inv Ho_m_mine Ho_v_inv
              rw [← show (PL.Iris.EctxItem.loop casBody).fillItem casBody = PL.Iris.Expr.loop casBody casBody from rfl]
              iapply (PL.Iris.wp_bind_fillItem (.loop casBody) casBody)
              dsimp only [casBody]
              iapply PL.Iris.wp_seq
              rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_cas, 0⟩]))).fillItem
                  (((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1).cas
                    (.val (.val [.lit (.int 0)]))
                    (.val (.val [.lit (.int 1)]))) =
                  (PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).store
                    (((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1).cas
                      (.val (.val [.lit (.int 0)]))
                      (.val (.val [.lit (.int 1)]))) from rfl]
              iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_cas, 0⟩]))))
              rw [← show (PL.Iris.EctxItem.casPtrCtx (.val (.val [.lit (.int 0)]))
                  (.val (.val [.lit (.int 1)]))).fillItem
                  ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1) =
                  ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1).cas
                    (.val (.val [.lit (.int 0)]))
                    (.val (.val [.lit (.int 1)])) from rfl]
              iapply (PL.Iris.wp_bind_fillItem (.casPtrCtx (.val (.val [.lit (.int 0)]))
                (.val (.val [.lit (.int 1)]))))
              iapply PL.Iris.wp_load_cell $$ Hbm_c
              iintro !> Hbm_c
              dsimp only [PL.Iris.EctxItem.fillItem]
              iapply (_root_.Iris.wp_atomic
                (E2 := (E \ ↑(LLBC.Iris.libSyncN .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk)))
              imod (CancelableInvariant.acc hsub_m) $$ Hc_m Ho_m_inv with ⟨Hsync, Ho_m_inv, Hclose_m⟩
              iunfold mutexSyncInv at Hsync
              icases Hsync with (>Hunlock | >Hlock)
              · icases Hunlock with ⟨Hfrag_lk, %v_u, %hv_u, %γt_u, %hplain_u, Hcell_u, Hmg_u, %q_i, Hpark_u⟩
                imod (LLBC.Iris.pcell_atomic_acc hsub_lk) $$ Hc_lk Ho_lk Hfrag_lk with ⟨%hlen_lk, Hal_lk, Hclose_lk⟩
                icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 0))).mp $$ Hal_lk with Hal_lk_c
                imodintro
                iapply (PL.Iris.wp_cas (addr := a_m) (c := .lit (.int 0))
                  (c_exp := .lit (.int 0)) (c_des := .lit (.int 1))) $$ Hal_lk_c
                iintro !> Hal_lk_c
                simp only [↓reduceIte]
                icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 1))).mpr $$ Hal_lk_c with Hal_lk_sl
                ihave Hclose_lk1 := (_root_.Iris.BI.forall_elim ([PL.Cell.lit (.int 1)] : PL.PLVal)) $$ Hclose_lk
                ihave Hclose_fupd :
                    (|={(E \ ↑(LLBC.Iris.libSyncN .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk),
                        E \ ↑(LLBC.Iris.libSyncN .@ mid)}=>
                      (LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 1)]) ∗
                       CancelableInvariant.own γ_sh_lk q_m))
                    $$ [Hclose_lk1 Hal_lk_sl]
                · iapply Hclose_lk1
                  · ipureintro; rfl
                  · iexact Hal_lk_sl
                imod Hclose_fupd with ⟨Hfrag_lk', Ho_lk⟩
                imod (mutexPark_update_split (q_p := q_m.half)) $$ Hpark_u with ⟨Hpark_inv, Hpark_mine⟩
                imod (Hclose_m) $$ [Hfrag_lk' Hpark_inv Ho_m_mine Ho_v_inv] with -
                · inext
                  iunfold UnsafeAtomicAndMutex.mutexSyncInv
                  iapply _root_.Iris.BI.or_intro_r
                  isplitl [Hfrag_lk']; · iexact Hfrag_lk'
                  iexists q_m.half
                  isplitl [Hpark_inv]; · iexact Hpark_inv
                  isplitl [Ho_m_mine]; · iexact Ho_m_mine
                  iexact Ho_v_inv
                imodintro
                pl_steps
                iapply PL.Iris.wp_loop_brk_zero
                iintro !>
                cases hplain_u with
                | int n_phys =>
                iunfold UnsafeAtomicAndMutex.unsafeCellPermSem at Hcell_u
                icases Hcell_u with ⟨%vs_phys, Hfrag_v, Hown_phys⟩
                icases (LLBC.Iris.evalTySem_own_iff_ownVal (LLBC.OwnPlainValTyLLBC.int n_phys)).mp $$
                  Hown_phys with Hown_phys'
                irevert Hown_phys'
                dsimp only [LLBC.Iris.ownVal, LLBC.Iris.HasValConcretizes]
                iintro ⟨%hvs_phys_eq, -⟩
                iexists PL.Cell.true, n_phys, vs_phys
                isplitr; · ipureintro; rfl
                isplitl [Hbm_c]; · iexact Hbm_c
                isplitl [Hbcas_c]; · iexact Hbcas_c
                isplitl [Ho_lk]; · iexact Ho_lk
                isplitl [Ho_m_inv]; · iexact Ho_m_inv
                isplitl [Hpark_mine]; · iexact Hpark_mine
                isplitl [Hmg_u]; · iexact Hmg_u
                isplitl [Hfrag_v]; · iexact Hfrag_v
                ipureintro; exact hvs_phys_eq
              · icases Hlock with ⟨Hfrag_lk, %q_p, Hpark_l, Ho_m_l, Ho_v_l⟩
                imod (LLBC.Iris.pcell_atomic_acc hsub_lk) $$ Hc_lk Ho_lk Hfrag_lk with ⟨%hlen_lk, Hal_lk, Hclose_lk⟩
                icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 1))).mp $$ Hal_lk with Hal_lk_c
                imodintro
                iapply (PL.Iris.wp_cas (addr := a_m) (c := .lit (.int 1))
                  (c_exp := .lit (.int 0)) (c_des := .lit (.int 1))) $$ Hal_lk_c
                iintro !> Hal_lk_c
                have hne10 : (PL.Cell.lit (.int 1) : PL.Cell) ≠ .lit (.int 0) := by intro h; cases h
                simp only [hne10, ↓reduceIte]
                icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 1))).mpr $$ Hal_lk_c with Hal_lk_sl
                ihave Hclose_lk1 := (_root_.Iris.BI.forall_elim ([PL.Cell.lit (.int 1)] : PL.PLVal)) $$ Hclose_lk
                ihave Hclose_fupd :
                    (|={(E \ ↑(LLBC.Iris.libSyncN .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk),
                        E \ ↑(LLBC.Iris.libSyncN .@ mid)}=>
                      (LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 1)]) ∗
                       CancelableInvariant.own γ_sh_lk q_m))
                    $$ [Hclose_lk1 Hal_lk_sl]
                · iapply Hclose_lk1
                  · ipureintro; rfl
                  · iexact Hal_lk_sl
                imod Hclose_fupd with ⟨Hfrag_lk', Ho_lk⟩
                imod (Hclose_m) $$ [Hfrag_lk' Hpark_l Ho_m_l Ho_v_l] with -
                · inext
                  iunfold UnsafeAtomicAndMutex.mutexSyncInv
                  iapply _root_.Iris.BI.or_intro_r
                  isplitl [Hfrag_lk']; · iexact Hfrag_lk'
                  iexists q_p
                  isplitl [Hpark_l]; · iexact Hpark_l
                  isplitl [Ho_m_l]; · iexact Ho_m_l
                  iexact Ho_v_l
                imodintro
                pl_steps
                iapply PL.Iris.wp_loop_cont_zero
                inext
                ihave Hih' := (_root_.Iris.BI.forall_elim PL.Cell.false) $$ Hih
                iapply Hih' $$ Hbm_c Hbcas_c Ho_lk Ho_m_inv Ho_m_mine Ho_v_inv
            · ihave Hloop0 := (_root_.Iris.BI.forall_elim PL.Cell.bot) $$ Hloop_res
              ihave Hloop_wp := Hloop0 $$ Hbm_c Hbcas_c Ho_lk Ho_m_inv Ho_m_mine Ho_v_inv
              iapply _root_.Iris.wp_wand $$ Hloop_wp
              iintro %w ⟨%c_cas, %n_phys, %vs_phys, %hw_eq, Hbm_c, Hbcas_c, Ho_lk, Ho_m_inv,
                  Hpark_mine, Hmg_phys, Hfrag_v, %hvs_phys⟩
              subst hw_eq hvs_phys
              dsimp only
              inext
              -- 2. Checkout cid_v (a_m.shift 1 ↦na_slice [.lit (.int n_phys)])
              iapply _root_.Iris.fupd_wp
              imod (LLBC.Iris.pcell_checkout hsub_v) $$ Hc_v Ho_v_mine Hfrag_v with
                ⟨-, Ha_v, Hfrag_v_none, Hpark_v, Ho_v_mine⟩
              imodintro
              -- 3. Execute v_ref := &((*m).1.0)
              pl_steps
              -- 4. Eliminate "acquire" in Hspec_acq and allocate loan ℓ_v
              iapply _root_.Iris.fupd_wp
              imod Hspec_acq with ⟨%idx_acq, ⟨#Hc_u_acq, Ho_u_acq, Hfupd_acq⟩, Hcont_acq⟩
              have hsub_u : (↑(userScopeN .@ mid) : CoPset) ⊆ E :=
                CoPset.subseteq_trans (userScopeN_mid_sub_syncN mid) hsub
              imod (CancelableInvariant.acc hsub_u) $$ Hc_u_acq Ho_u_acq with
                ⟨Hbody_acq, Ho_u_acq, Hclose_u_acq⟩
              haveI : BI.Timeless (scopeMutexBody (GF := GF) mid idx_acq.P idx_acq.L_inv) :=
                scopeMutexBody_timeless mid idx_acq.P idx_acq.L_inv idx_acq.ht_P idx_acq.ht_L
              imod Hbody_acq with Hbody_acq
              iunfold scopeMutexBody at Hbody_acq
              icases Hbody_acq with (Hfree_acq | Hlocked_acq)
              · icases Hfree_acq with ⟨%hv_m, Hmodel_m, HP_acq⟩
                imod (mutexGhost_agree_update (st3 := none)) $$ [Hmodel_m Hmg_phys] with
                  ⟨%hst_eq, Hmg_u1, Hmg_u2⟩
                · isplitl [Hmodel_m]; · iexact Hmodel_m
                  iexact Hmg_phys
                injection hst_eq with hhv_m_eq
                subst hhv_m_eq
                ihave Hfupd_run :=
                  (_root_.Iris.BI.forall_elim (LLBC.DataVal.lit (.int n_phys))) $$ Hfupd_acq
                imod Hfupd_run $$ HP_acq with ⟨HL_acq, HR_acq⟩
                imod Hclose_u_acq $$ [Hmg_u1 HL_acq] with -
                · inext
                  iunfold scopeMutexBody
                  iapply _root_.Iris.BI.or_intro_r
                  isplitl [Hmg_u1]; · iexact Hmg_u1
                  iexact HL_acq
                ihave Hcont1 := (_root_.Iris.BI.forall_elim n_phys) $$ Hcont_acq
                imod Hcont1 $$ [Ho_u_acq HR_acq] with Hwp_cb
                · isplitl [Ho_u_acq]; · iexact Ho_u_acq
                  iexists (.lit (.int n_phys))
                  isplitr; · ipureintro; rfl
                  iexact HR_acq
                -- 5. Allocate fresh loan ℓ_v and evaluate args for call cbName
                ihave Hℓ_fupd : (|={E}=> ∃ ℓ : LLBC.Loan, LLBC.Iris.loanAddrTok ℓ (a_m.shift 1)) $$ []
                · iapply _root_.Iris.BIUpdateFUpdate.fupd_of_bupd
                  iapply LLBC.Iris.loanAddrTok_alloc
                imod Hℓ_fupd with ⟨%ℓ_v, #Hℓ_v⟩
                imodintro
                icases (PL.Iris.pointsToSlice_singleton ⟨b_env, 0⟩ (.own 1)
                  (.lit (PL.compileLit (.int n_env)))).mp $$ Hbenv_sl with Hbenv_c
                dsimp only [LLBC.Ty.sizeof]
                repeat (first | iapply _root_.Iris.BI.later_intro | pl_step |
                  dsimp only [PL.Iris.EctxItem.valExprs, List.map, List.nil_append, List.cons_append])
                rw [← show PL.Iris.Expr.call cbName
                    (PL.Iris.EctxItem.valExprs [[PL.Cell.ptr (a_m.shift 1)],
                      [.lit (PL.compileLit (.int n_env))]]) =
                    PL.Iris.Expr.call cbName
                      [.val (.val [.ptr (a_m.shift 1)]),
                       .val (.val [.lit (PL.compileLit (.int n_env))])] from rfl]
                -- 6. Invoke #HAll for cbName
                let cb_fd : LLBCSharp.FunDecl :=
                  { (mutexCallbackSig .int [] .int .int cbName).toSymbolicStub with
                    locals := cb_locals, retVar := cb_retVar, body := cb_body }
                have hlen_cb_ll : [LLBC.Val.borrowMut ℓ_v (.lit (.int n_phys)),
                    LLBC.Val.lit (.int n_env)].length = cb_fd.params.length := rfl
                have hlen_cb_pl : [[PL.Cell.ptr (a_m.shift 1)],
                    [PL.Cell.lit (PL.compileLit (.int n_env))]].length = cb_fd.params.length := rfl
                let cb_idx : FunSpecIdx lp.toSymbolicProg :=
                  { fnName := cbName
                    fd := cb_fd
                    hfd := hcb_fd
                    arg_pls := [[PL.Cell.ptr (a_m.shift 1)], [PL.Cell.lit (PL.compileLit (.int n_env))]]
                    arg_llbcs := [.borrowMut ℓ_v (.lit (.int n_phys)), .lit (.int n_env)]
                    arg_hvs := [LLBC.toDataValD .int n_phys, .lit (.int n_env)]
                    shrArgs := []
                    hlen_pls := hlen_cb_pl
                    Φ_panic := i.Φ_panic
                    Ψ_itree := fun x =>
                      LeanDev.ITree.Iris.wpWith
                        (spawnScopeMSpecsWith mutexScopeMagicSpecs lp.fnEnv γt) E i.Φ_panic
                        (match x.snd with
                        | back_0 :: backs_env =>
                          (back_0 []).bind fun outs_0 =>
                            match outs_0 with
                            | [hv_val'] =>
                              (SpecE.call "mutex" "release"
                                    [LLBC.DataVal.adt "Mutex" (.nat mid), hv_val']
                                    (.data .unit)).bind
                                fun _ =>
                                  ITree.ret
                                    (x.fst,
                                      if (LLBCSharp.toSymbolicTy Ty.int).hasMutBorrows = true
                                      then unitBackITree :: backs_env
                                      else [])
                            | _ => ITree.panic
                        | [] => ITree.panic) i.Ψ_itree }
                irevert Hwp_cb
                erw [LeanDev.ITree.Iris.wpWith_bind_eq]
                iintro Hwp_cb
                ihave Hpre_cb : funSpecPre γt E lp.fnEnv cb_idx
                    $$ [Hwp_cb Ha_v]
                · unfold funSpecPre
                  dsimp only [cb_idx]
                  iexists cb_sem
                  isplitr
                  · ipureintro
                    refine ⟨hcb_sem, rfl, rfl, ?_, .nil⟩
                    refine .cons ?_ (.cons htm_env .nil)
                    exact TyMatchesLLBC.mut rfl (.int n_phys)
                  isplitl [Ha_v]
                  · simp only [List.zip_cons_cons, List.zip_nil_left,
                      BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_nil.to_eq]
                    isplitl [Ha_v]
                    · isplitr; · ipureintro; rfl
                      iunfold LLBC.Iris.ownVal
                      dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
                      isplit
                      · iexists (a_m.shift 1)
                        isplit; · iexact Hℓ_v
                        ipureintro; rfl
                      · iexists (a_m.shift 1)
                        isplit; · iexact Hℓ_v
                        iunfold LLBC.Iris.ownValCells
                        dsimp only [PL.compileLit]
                        iapply (PL.Iris.pointsToSlice_singleton (a_m.shift 1) (.own 1)
                          (.lit (.int n_phys))).mp
                        iexact Ha_v
                    · isplitl []
                      · isplitr; · ipureintro; rfl
                        iunfold LLBC.Iris.ownVal
                        dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
                        isplit <;> (ipureintro; trivial)
                      · itrivial
                  isplitl []
                  · dsimp only [List.map]; unfold LLBCSharp.IrisWP.rawShrTokBag; itrivial
                  · iintro !>
                    irevert Hwp_cb
                    dsimp only [LeanDev.ITree.Iris.wpMWith]
                    erw [show (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (hlc := hlc) (GF := GF) (E := SpecE)) =
                      spawnScopeMSpecsWith mutexScopeMagicSpecs lp.fnEnv γt from rfl]
                    dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
                    iintro Hwp_cb
                    iexact Hwp_cb
                ihave HAll1 := (_root_.Iris.BI.forall_elim γt) $$ HAll
                ihave HAll2 := (_root_.Iris.BI.forall_elim E) $$ HAll1
                ihave HProgSpec : ProgFnSpecs γt st E lp.toSymbolicProg lp.fnEnv $$ [HAll2]
                · iapply HAll2
                  ipureintro; exact hsub
                iunfold ProgFnSpecs at HProgSpec
                iunfold LLBC.Iris.LAllFnSpecs at HProgSpec
                ihave Hlwp_cb0 := (_root_.Iris.BI.forall_elim cb_idx) $$ HProgSpec
                ihave Hlwp_cb := Hlwp_cb0 $$ Hpre_cb
                irevert Hlwp_cb
                unfold LLBC.Iris.LWP
                dsimp only [funSpecFn, funSpecArgs, cb_idx]
                iintro Hlwp_cb
                ihave Hwp_call := Hlwp_cb $$ Hth
                iapply _root_.Iris.wp_wand $$ Hwp_call
                iintro %w_call ⟨Hth, Hpost⟩
                cases w_call with
                | eff eff =>
                  cases eff with
                  | panic =>
                    irevert Hpost
                    dsimp only [LLBCSharp.IrisWP.funSpecPost, cb_idx]
                    iintro Hpanic
                    iapply _root_.Iris.fupd_wp
                    imod Hpanic
                    imodintro
                    rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
                        (.val (.eff .panic)) =
                      (PL.Iris.Expr.val (.val [.ptr ⟨retBlock, 0⟩])).store (.val (.eff .panic)) from rfl]
                    iapply (PL.Iris.wp_bubble_eff (Ki := .storeR _) rfl)
                    iintro !>
                    dsimp only
                    iintro !>
                    iapply PL.Iris.wp_callWrap_panic
                    iintro !>
                    isplitl [Hth]; · iexact Hth
                    dsimp only
                    imodintro; iexact Hpanic
                  | ret | brk _ | cont _ =>
                    irevert Hpost; dsimp only [funSpecPost]; iintro Hpost; iexfalso; iexact Hpost
                | val vs_ret =>
                  irevert Hpost
                  dsimp only [funSpecPost, cb_idx, cb_fd]
                  iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets,
                    ⟨%hlen_ret, %his_ret, %hno_ret, %hsz_ret, %hty_ret, %hlen_b, %hsm_ret⟩,
                    Hown_ret, Hraw_ret, Hfupd_post, Hconc_list⟩
                  have hplain_ret : LLBC.OwnPlainValTyLLBC .int v_ret_llbc hv_ret :=
                    tyMatchesLLBC_to_ownPlainValTyLLBC rfl hty_ret
                  cases hplain_ret with
                  | int n_ret =>
                  have hshrRets_nil : shrRets = [] := by
                    dsimp only [mutexCallbackSig, LLBC.FunSig.toSymbolicStub,
                      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves] at hsm_ret
                    exact LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hsm_ret
                  subst hshrRets_nil
                  iunfold LLBC.Iris.ownVal at Hown_ret
                  irevert Hown_ret
                  dsimp only [LLBC.Iris.HasValConcretizes]
                  iintro ⟨%hvs_ret_eq, Hown_ret_no⟩
                  subst hvs_ret_eq
                  have hmut_cb : cb_fd.hasMutSignature = Bool.true := by
                    simp [cb_fd, LLBC.FunSig.toSymbolicStub,
                      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy,
                      LLBCSharp.Ty.hasMutBorrows]
                  rw [hmut_cb] at hlen_b
                  simp only [eq_self, ↓reduceIte, LLBC.FunSig.toSymbolicStub,
                    List.length] at hlen_b
                  rcases backHVs with _ | ⟨back_0, tl_b⟩
                  · cases hlen_b
                  rcases tl_b with _ | ⟨_, _⟩
                  rotate_left 1
                  · cases hlen_b
                  irevert Hconc_list
                  simp only [Bool.false_eq_true, LLBC.FunSig.toSymbolicStub,
                    LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.FunDecl.hasProjSig,
                    LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBCSharp.Ty.hasProjTy,
                    LLBCSharp.Ty.hasBorrows,
                    List.map, List.any, Bool.or_false, Bool.or_true,
                    ↓reduceIte, List.zip_cons_cons, List.zip_nil_left,
                    BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_nil.to_eq,
                    llbcLoansAt, shrTokAt]
                  iintro ⟨Hconc, -⟩
                  -- 7. Run back_0 [] via ConcreteAbsInterpG, eliminate "release", and checkin cid_v
                  iapply _root_.Iris.fupd_wp
                  imod Hfupd_post with Hwp_back
                  irevert Hwp_back
                  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
                  iintro Hwp_back
                  irevert Hconc
                  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    LLBCSharp.IrisWP.llbcLoansAt, beq_self_eq_true, ↓reduceIte,
                    List.filter_nil, List.map_nil]
                  iintro Hconc
                  iunfold LLBCSharp.IrisWP.ConcreteAbsInterpG at Hconc
                  icases Hconc with ⟨-, Hconc_elim⟩
                  ihave Hconc_a := (_root_.Iris.BI.forall_elim ([] : List LLBC.DataVal)) $$ Hconc_elim
                  ihave Hconc_b := (_root_.Iris.BI.forall_elim i.Φ_panic) $$ Hconc_a
                  ihave Hconc1 :=
                    (_root_.Iris.BI.forall_elim
                      (fun (outs_0 : List LLBC.DataVal) =>
                        LeanDev.ITree.Iris.wpWith
                          (spawnScopeMSpecsWith mutexScopeMagicSpecs lp.fnEnv γt) E i.Φ_panic
                          (match outs_0 with
                          | [hv_val'] =>
                            (SpecE.call "mutex" "release"
                                  [LLBC.DataVal.adt "Mutex" (.nat mid), hv_val']
                                  (.data .unit)).bind
                              fun _ =>
                                ITree.ret (LLBC.DataVal.lit (.int n_ret), [])
                          | _ => ITree.panic) i.Ψ_itree)) $$ Hconc_b
                  ihave Hback_fupd :
                      (|={E}=>
                        ∃ retHVs,
                          ⌜retHVs.length = [(ℓ_v, LLBCSharp.Ty.int)].length⌝ ∗
                          LeanDev.ITree.Iris.wpWith
                            (spawnScopeMSpecsWith mutexScopeMagicSpecs lp.fnEnv γt) E i.Φ_panic
                            (match retHVs with
                            | [hv_val'] =>
                              (SpecE.call "mutex" "release"
                                    [LLBC.DataVal.adt "Mutex" (.nat mid), hv_val']
                                    (.data .unit)).bind
                                fun _ =>
                                  ITree.ret (LLBC.DataVal.lit (.int n_ret), [])
                            | _ => ITree.panic) i.Ψ_itree ∗
                          LLBCSharp.IrisWP.absMutBorrowOutputs γt id [(ℓ_v, LLBCSharp.Ty.int)] retHVs ∗
                          LLBCSharp.IrisWP.rawShrTokBag γt []) $$ [Hconc1 Hwp_back]
                  · irevert Hconc1
                    dsimp only [LeanDev.ITree.Iris.wpMWith]
                    iintro Hconc1
                    iapply Hconc1 $$ %rfl Hwp_back
                    · unfold LLBCSharp.IrisWP.absMutLoanInputs
                      itrivial
                    · unfold LLBCSharp.IrisWP.rawShrTokBag; itrivial
                  imod Hback_fupd with ⟨%retHVs, %hlen_rHVs, Hwp_rel, Hmut_outs, -⟩
                  rcases retHVs with _ | ⟨hv_val', tl_r⟩
                  · cases hlen_rHVs
                  rcases tl_r with _ | ⟨_, _⟩
                  rotate_left 1
                  · cases hlen_rHVs
                  irevert Hmut_outs
                  unfold LLBCSharp.IrisWP.absMutBorrowOutputs
                  dsimp only [List.zip_cons_cons, List.zip_nil_left,
                    BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_nil.to_eq]
                  iintro ⟨⟨%v_new, Hmut_new, %hplain_new_sym⟩, -⟩
                  have hplain_new : LLBC.OwnPlainValTyLLBC .int v_new hv_val' :=
                    LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_new_sym
                  cases hplain_new with
                  | int n_new =>
                  icases (LLBC.Iris.mutLoanTok_iff_ownVal rfl).mp $$ Hmut_new with
                    ⟨%a_v', %vs_new, #Hℓ_v', Ha_v_new, Hown_new⟩
                  irevert Hℓ_v'
                  dsimp only [id]
                  iintro #Hℓ_v'
                  icases LLBC.Iris.loanAddrTok_agree_wand $$ Hℓ_v Hℓ_v' with %ha_v_eq
                  subst ha_v_eq
                  iunfold LLBC.Iris.ownVal at Hown_new
                  irevert Hown_new
                  dsimp only [LLBC.Iris.HasValConcretizes]
                  iintro ⟨%hvs_new_eq, -⟩
                  subst hvs_new_eq
                  -- Eliminate "release" in Hwp_rel
                  irevert Hwp_rel
                  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
                  erw [MagicSpecs.wpWith_specE_call]
                  iintro Hwp_rel
                  ihave Hspec_rel := (spawnScopeMSpecsWith_domain_mutex mutexScopeMagicSpecs lp.fnEnv γt
                    (SpecCall.mk "mutex" "release"
                      [.adt "Mutex" (.nat mid), .lit (.int n_new)] none (.data .unit))
                    E _ rfl) $$ Hwp_rel
                  irevert Hspec_rel
                  dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
                  erw [show mutexScopeHoare ⟨"mutex", "release",
                        [.adt "Mutex" (.nat mid), .lit (.int n_new)], none, .data .unit⟩ =
                      { Idx := MutexLockReleaseIdx GF
                        Pre := fun idx => iprop(
                          □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u
                              (scopeMutexBody mid idx.P idx.L_inv) ∗
                          CancelableInvariant.own idx.γ_u idx.q_u ∗
                          idx.Q_rel ∗
                          (idx.Q_rel -∗ idx.L_inv ==∗ idx.P (.lit (.int n_new)) ∗ idx.S_out))
                        Post := fun idx (_ : Unit) =>
                          iprop(CancelableInvariant.own idx.γ_u idx.q_u ∗ idx.S_out) } from rfl]
                  dsimp only
                  iintro Hspec_rel
                  imod Hspec_rel with ⟨%idx_rel, ⟨#Hc_u_rel, Ho_u_rel, HQ_rel, Hfupd_rel⟩, Hcont_rel⟩
                  imod (CancelableInvariant.acc hsub_u) $$ Hc_u_rel Ho_u_rel with
                    ⟨Hbody_rel, Ho_u_rel, Hclose_u_rel⟩
                  haveI : BI.Timeless (scopeMutexBody (GF := GF) mid idx_rel.P idx_rel.L_inv) :=
                    scopeMutexBody_timeless mid idx_rel.P idx_rel.L_inv idx_rel.ht_P idx_rel.ht_L
                  imod Hbody_rel with Hbody_rel
                  iunfold scopeMutexBody at Hbody_rel
                  icases Hbody_rel with (Hfree_rel | Hlocked_rel)
                  · icases Hfree_rel with ⟨%hv_bad, Hmod_bad, -⟩
                    icases mutexGhost_agree $$ [Hmod_bad Hmg_u2] with %hbad
                    · isplitl [Hmod_bad]; · iexact Hmod_bad
                      iexact Hmg_u2
                    cases hbad
                  · icases Hlocked_rel with ⟨Hmg_rel, HL_rel⟩
                    imod (mutexGhost_agree_update (st3 := some (.lit (.int n_new)))) $$
                      [Hmg_rel Hmg_u2] with ⟨-, Hmodel_new, Hmg_new⟩
                    · isplitl [Hmg_rel]; · iexact Hmg_rel
                      iexact Hmg_u2
                    imod Hfupd_rel $$ HQ_rel HL_rel with ⟨HP_new, HS_out⟩
                    imod Hclose_u_rel $$ [Hmodel_new HP_new] with -
                    · inext
                      iunfold scopeMutexBody
                      iapply _root_.Iris.BI.or_intro_l
                      iexists (.lit (.int n_new))
                      isplitl [Hmodel_new]; · iexact Hmodel_new
                      iexact HP_new
                    ihave Hcont_rel1 := (_root_.Iris.BI.forall_elim ()) $$ Hcont_rel
                    imod Hcont_rel1 $$ [Ho_u_rel HS_out] with Hwp_ret
                    · isplitl [Ho_u_rel]; · iexact Ho_u_rel
                      iexact HS_out
                    -- Checkin cid_v
                    imod (LLBC.Iris.pcell_checkin hsub_v) $$ Hc_v %rfl Ha_v_new
                      Hfrag_v_none Hpark_v Ho_v_mine with ⟨Hfrag_v', Ho_v_mine⟩
                    imodintro
                    -- Store n_ret in retBlock
                    irevert Hret_sl
                    dsimp only [List.replicate]
                    iintro Hret_sl
                    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$
                      Hret_sl with Hret_c
                    iapply PL.Iris.wp_store_cell $$ Hret_c
                    iintro !> Hret_c
                    inext
                    -- 8. Execute *m :=atomic 0
                    iapply PL.Iris.wp_seq
                    rw [← show (PL.Iris.EctxItem.atomicStorePtrCtx
                          (.val (.val [.lit (.int 0)]))).fillItem
                        ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1) =
                        ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1).atomicStore
                          (.val (.val [.lit (.int 0)])) from rfl]
                    iapply (PL.Iris.wp_bind_fillItem (.atomicStorePtrCtx
                      (.val (.val [.lit (.int 0)]))))
                    iapply PL.Iris.wp_load_cell $$ Hbm_c
                    iintro !> Hbm_c
                    dsimp only [PL.Iris.EctxItem.fillItem]
                    iapply (_root_.Iris.wp_atomic
                      (E2 := (E \ ↑(LLBC.Iris.libSyncN .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk)))
                    imod (CancelableInvariant.acc hsub_m) $$ Hc_m Ho_m_inv with
                      ⟨Hsync_rel, Ho_m_inv, Hclose_m⟩
                    iunfold mutexSyncInv at Hsync_rel
                    icases Hsync_rel with (>Hunlock_rel | >Hlock_rel)
                    · icases Hunlock_rel with ⟨-, %v_u, %hv_u, %γt_u, -, -, -, %q_i, Hpark_u⟩
                      iexfalso
                      iapply (mutexPark_1_half_conflict (GF := GF) (mid := mid)
                        (q1 := q_i) (q2 := q_m.half))
                      isplitl [Hpark_u]; · iexact Hpark_u
                      iexact Hpark_mine
                    · icases Hlock_rel with ⟨Hfrag_lk, %q_p, Hpark_l, Ho_m_l, Ho_v_l⟩
                      icases mutexPark_join_agree $$ [Hpark_mine Hpark_l] with ⟨%hq_eq, Hpark_1⟩
                      · isplitl [Hpark_mine]; · iexact Hpark_mine
                        iexact Hpark_l
                      subst hq_eq
                      imod (LLBC.Iris.pcell_atomic_acc hsub_lk) $$ Hc_lk Ho_lk Hfrag_lk with
                        ⟨-, Hal_lk, Hclose_lk⟩
                      icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 1))).mp $$
                        Hal_lk with Hal_lk_c
                      imodintro
                      iapply (PL.Iris.wp_atomic_store (addr := a_m)
                        (old_c := .lit (.int 1)) (c := .lit (.int 0))) $$ Hal_lk_c
                      iintro !> Hal_lk_c
                      icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 0))).mpr $$
                        Hal_lk_c with Hal_lk_sl
                      ihave Hclose_lk0 :=
                        (_root_.Iris.BI.forall_elim ([PL.Cell.lit (.int 0)] : PL.PLVal)) $$ Hclose_lk
                      ihave Hclose_fupd0 :
                          (|={(E \ ↑(LLBC.Iris.libSyncN .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk),
                              E \ ↑(LLBC.Iris.libSyncN .@ mid)}=>
                            (LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 0)]) ∗
                             CancelableInvariant.own γ_sh_lk q_m))
                          $$ [Hclose_lk0 Hal_lk_sl]
                      · iapply Hclose_lk0
                        · ipureintro; rfl
                        · iexact Hal_lk_sl
                      imod Hclose_fupd0 with ⟨Hfrag_lk', Ho_lk⟩
                      imod (Hclose_m) $$ [Hfrag_lk' Hfrag_v' Hmg_new Hpark_1] with -
                      · inext
                        iunfold UnsafeAtomicAndMutex.mutexSyncInv
                        iapply _root_.Iris.BI.or_intro_l
                        isplitl [Hfrag_lk']; · iexact Hfrag_lk'
                        iexists (.lit (.int n_new)), (.lit (.int n_new)), γt
                        isplitr; · ipureintro; exact LLBC.OwnPlainValTyLLBC.int n_new
                        isplitl [Hfrag_v']
                        · iunfold UnsafeAtomicAndMutex.unsafeCellPermSem
                          iexists [.lit (.int n_new)]
                          isplitl [Hfrag_v']
                          · irevert Hfrag_v'
                            dsimp only [PL.compileLit]
                            iintro Hfrag_v'
                            iexact Hfrag_v'
                          iapply (LLBC.Iris.evalTySem_own_iff_ownVal
                            (LLBC.OwnPlainValTyLLBC.int n_new)).mpr
                          iunfold LLBC.Iris.ownVal
                          dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
                          isplit <;> (ipureintro; trivial)
                        isplitl [Hmg_new]; · iexact Hmg_new
                        iexists q_m.half; iexact Hpark_1
                      imodintro
                      inext
                      -- 9. Return PL.Stmt.ret
                      irevert Hbenv_c Hret_sz
                      dsimp only [PL.compileLit]
                      rw [show (1 : Nat) = ([PL.Cell.lit (PL.Lit.int n_ret)] : PL.PLVal).length from rfl]
                      iintro Hbenv_c Hret_sz
                      pl_steps
                      isplitl [Hth]; · iexact Hth
                      have hm_mut : (mutexSpec .int).hasMutBorrowsIn (mutexSpec .int).allRegions = Bool.false :=
                        hasMutBorrows_false_of_hasBorrows_false (τ := .adt (mutexSpec .int)) (by decide)
                      have hm_bor : (mutexSpec .int).hasBorrows = Bool.false := by decide
                      rw [hfd]
                      simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
                        LLBCSharp.Ty.hasMutBorrows, LLBCSharp.Ty.hasProjTy,
                        LLBCSharp.Ty.hasBorrows, List.map, List.any,
                        hm_mut, hm_bor, Bool.or_false,
                        Bool.false_eq_true, ↓reduceIte]
                      iexists (.lit (.int n_ret)), (.lit (.int n_ret)), [], []
                      isplitr
                      · ipureintro
                        refine ⟨rfl, rfl, rfl, rfl,
                          LLBCSharp.IrisWP.TyMatchesLLBC.plain rfl
                            ((LLBCSharp.IrisWP.OwnPlainValTy.to_llbc
                              (τ := LLBCSharp.Ty.int)).mpr
                              (LLBC.OwnPlainValTyLLBC.int n_ret)),
                          rfl, .nil⟩
                      isplitl [Hown_ret_no]
                      · iunfold LLBC.Iris.ownVal
                        iunfold LLBC.Iris.HasValConcretizes
                        isplitr; · ipureintro; rfl
                        iexact Hown_ret_no
                      isplitl []
                      · dsimp only [List.map]; unfold LLBCSharp.IrisWP.rawShrTokBag; itrivial
                      isplitl [Hwp_ret]
                      · irevert Hwp_ret
                        rw [LeanDev.ITree.Iris.wpWith_ret]
                        iintro Hwp_ret
                        iexact Hwp_ret
                      · icombine_half Ho_v_mine Ho_v_l as Ho_v
                        icombine_half Ho_m_inv Ho_m_l as Ho_m
                        ihave Hshr_m_back : LLBCSharp.IrisWP.rawShrTok γt ℓ_m' F_m'.toShrFrac
                            (LLBC.Val.adtShr (mutexSpec .int) (.nat mid)
                              (.prod (.nat cid_lk) (.prod (.nat cid_v)
                                (.prod (.nat γ_sh_lk) (.prod (.nat γ_sh_v) (.nat γ_m))))))
                            $$ [Ho_lk Ho_v Ho_m]
                        · unfold LLBCSharp.IrisWP.rawShrTok
                          iexists a_m
                          isplitl [Ho_lk Ho_v Ho_m]
                          · unfold LLBCSharp.IrisWP.shrLoanTokFrac
                            iexists a_m
                            isplitl []; · iexact Hℓ_m
                            dsimp only [LLBCSharp.IrisWP.shrValCellsN, LLBC.Iris.shrValCells]
                            simp only [hpos_m, ↓reduceDIte]
                            rw [show LLBC.Iris.evalAdtSpecSem
                                (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                                (mutexSpec .int) =
                                LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF))
                                  (mutexSpec .int) from rfl]
                            rw [hadt_mutex]
                            dsimp only [mutexSemAdtEntry]
                            isplitr; · ipureintro; exact ⟨rfl, fun _ _ _ _ _ _ => BI.entails_refl⟩
                            isplitl []; · iexact Hc_lk
                            isplitl [Ho_lk]; · iexact Ho_lk
                            isplitl []; · iexact Hc_v
                            isplitl [Ho_v]; · iexact Ho_v
                            isplitl []; · iexact Hc_m
                            iexact Ho_m
                          · iexact Hℓ_m
                        rw [hv_eq, x_shr]
                        simp only [List.zip_cons_cons, List.zip_nil_left,
                          List.flatMap_cons, List.flatMap_nil, List.append_nil,
                          LLBCSharp.IrisWP.llbcLoansAt]
                        iapply BI.BigSepL.bigSepL_singleton.mpr
                        dsimp only [Prod.fst, Prod.snd, LLBCSharp.IrisWP.shrTokAt]
                        simp only [List.filter_cons, List.filter_nil, beq_self_eq_true,
                          ↓reduceIte, List.map_cons, List.map_nil, Bool.not_false]
                        iunfold LLBCSharp.IrisWP.ConcreteAbsInterpG
                        isplit
                        · iintro _ _
                          imodintro
                          unfold LLBCSharp.IrisWP.rawShrTokBag
                          isplitl [Hshr_m_back]; · iexact Hshr_m_back
                          unfold LLBCSharp.IrisWP.rawShrTokBag; itrivial
                        · iintro %loanHVs %Φ_panic %Ψ %hlen Hwp_u _ _
                          cases loanHVs
                          · dsimp only [LLBCSharp.IrisWP.unitBackITree]
                            irevert Hwp_u
                            dsimp only [LeanDev.ITree.Iris.wpMWith]
                            erw [LeanDev.ITree.Iris.wpWith_ret]
                            iintro Hwp_u
                            imod Hwp_u
                            imodintro
                            iexists []
                            isplit; · ipureintro; rfl
                            isplitl [Hwp_u]; · iexact Hwp_u
                            isplitl []
                            · unfold LLBCSharp.IrisWP.absMutBorrowOutputs; itrivial
                            · unfold LLBCSharp.IrisWP.rawShrTokBag
                              isplitl [Hshr_m_back]; · iexact Hshr_m_back
                              unfold LLBCSharp.IrisWP.rawShrTokBag; itrivial
                          · cases hlen
              · icases Hlocked_acq with ⟨Hmg_bad, -⟩
                icases mutexGhost_agree $$ [Hmg_bad Hmg_phys] with %hbad
                · isplitl [Hmg_bad]; · iexact Hmg_bad
                  iexact Hmg_phys
                cases hbad

/-! ### Part 8.3: Scoped Threads Sharing `&'env Int`, `&'env mut Int`, and `&'env Mutex<Int>` (`scope_mutex_main`) + `scope_mutex_adequate` -/

abbrev scopeEnv1Ty : LLBC.Ty :=
  .pair (.ref 0 .int) (.pair (.refMut 0 .int) (.ref 0 (.adt (mutexSpec .int))))

abbrev scopeEnv2Ty : LLBC.Ty :=
  .pair (.ref 0 .int) (.ref 0 (.adt (mutexSpec .int)))

def ENV_SW1 : TypedVar := Var.of "env" scopeEnv1Ty
def RX_SW1 : TypedVar := Var.of "rx" (.ref 0 .int)
def RY_SW1 : TypedVar := Var.of "ry" (.refMut 0 .int)
def RM_SW1 : TypedVar := Var.of "rm" (.ref 0 (.adt (mutexSpec .int)))
def XV_SW1 : TypedVar := Var.of "x_val" .int
def YV_SW1 : TypedVar := Var.of "y_val" .int
def BUMP_SW1 : TypedVar := Var.of "bump_res" .int
def RET_SW1 : TypedVar := Var.of "ret" .int

/-- Scoped worker 1: receives `(&'0 Int, (&'0 mut Int, &'0 Mutex<Int>))`, reads `x`,
    mutates `*y += x`, increments the shared `Mutex<Int>` by `7`, and returns the result. -/
def scopeWorker1Decl : LLBC.FunDecl :=
  { name := "scope_worker1"
    regions := [0]
    params := [ENV_SW1.decl]
    locals := [RX_SW1.decl, RY_SW1.decl, RM_SW1.decl, XV_SW1.decl, YV_SW1.decl, BUMP_SW1.decl]
    retVar := RET_SW1
    retTy := .int
    body := seq [
      RX_SW1.assign_to ((ENV_SW1.field Fst).moved),
      RY_SW1.assign_to (((ENV_SW1.field Snd).field Fst).moved),
      RM_SW1.assign_to (((ENV_SW1.field Snd).field Snd).moved),
      XV_SW1.assign_to (RX_SW1.deref.copied),
      YV_SW1.assign_to (RY_SW1.deref.copied),
      RY_SW1.deref.assign_to (YV_SW1.copied.add XV_SW1.copied),
      call BUMP_SW1 "mutex_with_lock_bump" [RM_SW1.moved, i 7],
      RET_SW1.assign_to (i 1),
      ret
    ] }

def ENV_SW2 : TypedVar := Var.of "env" scopeEnv2Ty
def RX_SW2 : TypedVar := Var.of "rx" (.ref 0 .int)
def RM_SW2 : TypedVar := Var.of "rm" (.ref 0 (.adt (mutexSpec .int)))
def XV_SW2 : TypedVar := Var.of "x_val" .int
def C_SW2 : TypedVar := Var.of "c" .bool
def BUMP_SW2 : TypedVar := Var.of "bump_res" .int
def RET_SW2 : TypedVar := Var.of "ret" .int

/-- Scoped worker 2: receives `(&'0 Int, &'0 Mutex<Int>)`, asserts `*x == 10`,
    concurrently increments the shared `Mutex<Int>` by `23`, and returns the result. -/
def scopeWorker2Decl : LLBC.FunDecl :=
  { name := "scope_worker2"
    regions := [0]
    params := [ENV_SW2.decl]
    locals := [RX_SW2.decl, RM_SW2.decl, XV_SW2.decl, C_SW2.decl, BUMP_SW2.decl]
    retVar := RET_SW2
    retTy := .int
    body := seq [
      RX_SW2.assign_to ((ENV_SW2.field Fst).moved),
      RM_SW2.assign_to ((ENV_SW2.field Snd).moved),
      XV_SW2.assign_to (RX_SW2.deref.copied),
      C_SW2.assign_to (XV_SW2.copied.eq (i 10)),
      assert_ C_SW2.copied,
      call BUMP_SW2 "mutex_with_lock_bump" [RM_SW2.moved, i 23],
      RET_SW2.assign_to (i 2),
      ret
    ] }

def scopeWorkersExtern : ExternFun SpecE :=
  scope2Extern 0 "scope_worker1" "scope_worker2" scopeEnv1Ty scopeEnv2Ty .int .int "scope_workers"

def scopeMutexExternFuns : List (ExternFun SpecE) :=
  [ scopeWorkersExtern,
    mutexNewExtern .int,
    mutexIntoInnerExtern .int,
    UnsafeAtomicAndMutex.mutexWithLockBumpExtern ]

def X_SM : TypedVar := Var.of "x" .int
def Y_SM : TypedVar := Var.of "y" .int
def M_SM : TypedVar := Var.of "m" (.adt (mutexSpec .int))
def RX1_SM : TypedVar := Var.of "rx1" (.ref 0 .int)
def RY_SM : TypedVar := Var.of "ry" (.refMut 0 .int)
def RM1_SM : TypedVar := Var.of "rm1" (.ref 0 (.adt (mutexSpec .int)))
def RX2_SM : TypedVar := Var.of "rx2" (.ref 0 .int)
def RM2_SM : TypedVar := Var.of "rm2" (.ref 0 (.adt (mutexSpec .int)))
def P_INNER_SM : TypedVar := Var.of "p_inner" (.pair (.refMut 0 .int) (.ref 0 (.adt (mutexSpec .int))))
def ENV1_SM : TypedVar := Var.of "env1" scopeEnv1Ty
def ENV2_SM : TypedVar := Var.of "env2" scopeEnv2Ty
def PAIR_SM : TypedVar := Var.of "pair_res" (.pair .int .int)
def C_SM : TypedVar := Var.of "c" .bool
def FIN_SM : TypedVar := Var.of "fin" .int
def RET_SM : TypedVar := Var.of "ret" .unit

/-- Main client for `thread::scope`: shares `&x` (`10`), `&mut y` (`20`), and `&Mutex::new(100)`
    across two concurrent scoped threads, then checks `y == 30`, `x == 10`, and `fin == 130`. -/
def scopeMutexMainDecl : LLBC.FunDecl :=
  { name := "scope_mutex_main"
    regions := []
    params := []
    locals := [X_SM.decl, Y_SM.decl, M_SM.decl, RX1_SM.decl, RY_SM.decl, RM1_SM.decl,
      RX2_SM.decl, RM2_SM.decl, P_INNER_SM.decl, ENV1_SM.decl, ENV2_SM.decl,
      PAIR_SM.decl, C_SM.decl, FIN_SM.decl]
    retVar := RET_SM
    retTy := .unit
    body := seq [
      X_SM.assign_to (i 10),
      Y_SM.assign_to (i 20),
      call M_SM "mutex_new" [i 100],
      RX1_SM.assign_to (X_SM.borrowed Shr),
      RY_SM.assign_to (Y_SM.borrowed Mut),
      RM1_SM.assign_to (M_SM.borrowed Shr),
      P_INNER_SM.assign_to (p RY_SM.moved RM1_SM.moved),
      ENV1_SM.assign_to (p RX1_SM.moved P_INNER_SM.moved),
      RX2_SM.assign_to (X_SM.borrowed Shr),
      RM2_SM.assign_to (M_SM.borrowed Shr),
      ENV2_SM.assign_to (p RX2_SM.moved RM2_SM.moved),
      call PAIR_SM "scope_workers" [ENV1_SM.moved, ENV2_SM.moved],
      C_SM.assign_to (Y_SM.copied.eq (i 30)),
      assert_ C_SM.copied,
      C_SM.assign_to (X_SM.copied.eq (i 10)),
      assert_ C_SM.copied,
      call FIN_SM "mutex_into_inner" [M_SM.moved],
      C_SM.assign_to (FIN_SM.copied.eq (i 130)),
      assert_ C_SM.copied,
      RET_SM.assign_to u,
      ret
    ] }

def scopeMutexSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg
      [UnsafeAtomicAndMutex.bumpLockedDecl, scopeWorker1Decl, scopeWorker2Decl, scopeMutexMainDecl] ++
    scopeMutexExternFuns.map (fun ef => ef.sig.toSymbolicStub)

noncomputable def scopeExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("scope_workers", scopeWorkersExtern.fSem),
      ("mutex_new", (mutexNewExtern .int).fSem),
      ("mutex_into_inner", (mutexIntoInnerExtern .int).fSem),
      ("mutex_with_lock_bump", UnsafeAtomicAndMutex.mutexWithLockBumpExtern.fSem) ]
    fun _ => none

theorem scopeWorker1Sem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
      scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeWorker1Decl) 200).isSome = Bool.true := by
  rfl

noncomputable def scopeWorker1Sem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
    scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeWorker1Decl) 200).get
    scopeWorker1Sem_isSome

theorem scopeWorker2Sem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
      scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeWorker2Decl) 200).isSome = Bool.true := by
  rfl

noncomputable def scopeWorker2Sem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
    scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeWorker2Decl) 200).get
    scopeWorker2Sem_isSome

theorem scopeMutexMainSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
      scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeMutexMainDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def scopeMutexMainSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
    scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeMutexMainDecl) 200).get
    scopeMutexMainSem_isSome

noncomputable def scopeMutexLinkedProg : LinkedProg SpecE :=
  { externFuns := scopeMutexExternFuns
    safeFuns :=
      [UnsafeAtomicAndMutex.bumpLockedDecl, scopeWorker1Decl, scopeWorker2Decl, scopeMutexMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("bump_locked",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl UnsafeAtomicAndMutex.bumpLockedDecl)
            UnsafeAtomicAndMutex.bump_locked),
        ("scope_worker1", scopeWorker1Sem),
        ("scope_worker2", scopeWorker2Sem),
        ("scope_mutex_main", scopeMutexMainSem) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynSpawnScopeAdtEnv
    adtEnv_wf := fun {_ _ _} => dynSpawnScopeAdtEnv_wf }

mutual

private theorem symEvalStmtITree_congr_noCalls {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {Ω : LLBCSharp.State} {s : LLBCSharp.Stmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {R : Type}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (hno : ∀ fn, s.callsFun? fn = Bool.false)
    (heval : LLBCSharp.SymEvalStmtITree prog₀ fnEnv₀ Ω s S K k) :
    LLBCSharp.SymEvalStmtITree prog₁ fnEnv₁ Ω s S K k :=
  match heval with
  | .reorg hreorg heval' => .reorg hreorg (symEvalStmtITree_congr_noCalls hno heval')
  | .skip Ω k => .skip Ω k
  | .seq heval₀ hcont =>
    .seq
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval₀)
      (symEvalContITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) hcont)
  | .ifTrue hcond heval' htys =>
    .ifTrue hcond (symEvalStmtITree_congr_noCalls (fun fn => by
      have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval') htys
  | .ifFalse hcond heval' htys =>
    .ifFalse hcond (symEvalStmtITree_congr_noCalls (fun fn => by
      have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) heval') htys
  | .ifSymbolic hcond hsym heval₀ heval₁ htys =>
    .ifSymbolic hcond hsym
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval₀)
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) heval₁) htys
  | .matchSum hread hbranch heval' =>
    .matchSum hread hbranch (symEvalStmtITree_congr_noCalls (fun fn => by
      have h := hno fn
      rcases hbranch with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h
      · exact h.1
      · exact h.2) heval')
  | .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁ =>
    .matchSymbolic hread hsym hfresh₀ hfresh₁
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval₀)
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) heval₁)
  | .output hread hcopy => .output hread hcopy
  | .assign hrv hres hlook hover hupd hfresh hszp hszv htyrv htyv htyp htyb =>
    .assign hrv hres hlook hover hupd hfresh hszp hszv htyrv htyv htyp htyb
  | .ret Ω k => .ret Ω k
  | .panic Ω k => .panic Ω k
  | .brk Ω i k => .brk Ω i k
  | .cont Ω i k => .cont Ω i k
  | .loop hbody hcont =>
    .loop
      (symEvalStmtITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hbody)
      (symEvalLoopContITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hcont)
  | .callSymbolic (fnName := fnName) .. => by
    have h := hno fnName
    simp [LLBCSharp.Stmt.callsFun?] at h
  | .callSymbolicDag (fnName := fnName) .. => by
    have h := hno fnName
    simp [LLBCSharp.Stmt.callsFun?] at h
  | .expandSymSum hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq heval₀ heval₁ habsShr =>
    .expandSymSum hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq
      (symEvalStmtITree_congr_noCalls hno heval₀)
      (symEvalStmtITree_congr_noCalls hno heval₁) habsShr
  | .join heval' hlen₀ hlen hjoin hback =>
    .join (symEvalStmtITree_congr_noCalls hno heval') hlen₀ hlen hjoin hback
  | .loopFixpoint hinit hbody hlen hinv hexit hcont =>
    .loopFixpoint hinit
      (symEvalStmtITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hbody)
      hlen hinv hexit
      (symEvalLoopContITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hcont)
  | .postReorg heval' hlen₀ hlen hreorg hback =>
    .postReorg (symEvalStmtITree_congr_noCalls hno heval') hlen₀ hlen hreorg hback
  | .congr heval' heq => .congr (symEvalStmtITree_congr_noCalls hno heval') heq
termination_by structural heval

private theorem symEvalContITree_congr_noCalls {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {S₀ S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {s₁ : LLBCSharp.Stmt} {R : Type} {K K₀ : List (LLBCSharp.ContITree E R)}
    (hno : ∀ fn, s₁.callsFun? fn = Bool.false)
    (hcont : LLBCSharp.SymEvalContITree prog₀ fnEnv₀ S₀ s₁ S K K₀) :
    LLBCSharp.SymEvalContITree prog₁ fnEnv₁ S₀ s₁ S K K₀ :=
  match hcont with
  | .nil s₁ => .nil s₁
  | .consUnit heval₁ hrest =>
    .consUnit (symEvalStmtITree_congr_noCalls hno heval₁) (symEvalContITree_congr_noCalls hno hrest)
  | .consNonUnit hr hrest => .consNonUnit hr (symEvalContITree_congr_noCalls hno hrest)
termination_by structural hcont

private theorem symEvalLoopContITree_congr_noCalls {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {S_exit S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {s : LLBCSharp.Stmt} {R : Type} {K K_exit : List (LLBCSharp.ContITree E R)}
    (hno : ∀ fn, s.callsFun? fn = Bool.false)
    (hcont : LLBCSharp.SymEvalLoopContITree prog₀ fnEnv₀ S_exit s S K K_exit) :
    LLBCSharp.SymEvalLoopContITree prog₁ fnEnv₁ S_exit s S K K_exit :=
  match hcont with
  | .nil s => .nil s
  | .consBreakInner hrest => .consBreakInner (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consBreakOuter hrest => .consBreakOuter (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consContinueInner hloop hrest =>
    .consContinueInner
      (symEvalStmtITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hloop)
      (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consContinueOuter hrest => .consContinueOuter (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consPanic hrest => .consPanic (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consReturn hrest => .consReturn (symEvalLoopContITree_congr_noCalls hno hrest)
termination_by structural hcont

end

private theorem borrowChecksSem_congr_prog_noCalls {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {fd : LLBCSharp.FunDecl} {fnSem : LLBCSharp.FnSem E}
    (hno : fd.body.calledFuns = [])
    (_hnosh : fd.params.any (fun (_, τ) => τ.hasShrBorrows) = Bool.false)
    (h : LLBCSharp.BorrowChecksSem prog₀ fnEnv₀ fd fnSem) :
    LLBCSharp.BorrowChecksSem prog₁ fnEnv₁ fd fnSem := by
  have hnc : ∀ fn, fd.body.callsFun? fn = Bool.false := by
    intro fn
    cases hc : fd.body.callsFun? fn
    · rfl
    · have hm := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
      rw [hno] at hm; cases hm
  rcases h with ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hpr, hrr, hfn, hbr, hflat⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit,
    symEvalStmtITree_congr_noCalls hnc heval, hlen, hpr, hrr, hfn, hbr, hflat⟩

theorem bump_locked_scope_borrowChecksSem :
    LLBCSharp.BorrowChecksSem scopeMutexLinkedProg.toSymbolicProg scopeMutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl UnsafeAtomicAndMutex.bumpLockedDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl UnsafeAtomicAndMutex.bumpLockedDecl)
        UnsafeAtomicAndMutex.bump_locked) :=
  borrowChecksSem_congr_prog_noCalls (by decide) (by decide)
    UnsafeAtomicAndMutex.bump_locked_borrow_checks.to_borrowChecksSem

theorem scope_worker1_borrowChecksSem :
    LLBCSharp.BorrowChecksSem scopeMutexLinkedProg.toSymbolicProg scopeMutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl scopeWorker1Decl) scopeWorker1Sem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get scopeWorker1Sem_isSome).symm)
  have hfn : fn = "mutex_with_lock_bump" := by
    have hmem := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
    have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl scopeWorker1Decl).body.calledFuns,
        x = "mutex_with_lock_bump" := by decide
    exact hall fn hmem
  subst hfn; rfl

theorem scope_worker2_borrowChecksSem :
    LLBCSharp.BorrowChecksSem scopeMutexLinkedProg.toSymbolicProg scopeMutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl scopeWorker2Decl) scopeWorker2Sem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get scopeWorker2Sem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl scopeWorker2Decl).body.calledFuns,
      x = "mutex_with_lock_bump" := by decide
  rw [hall fn hfn]; rfl

theorem scope_mutex_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem scopeMutexLinkedProg.toSymbolicProg scopeMutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl scopeMutexMainDecl) scopeMutexMainSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get scopeMutexMainSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl scopeMutexMainDecl).body.calledFuns,
      x = "mutex_new" ∨ x = "scope_workers" ∨ x = "mutex_into_inner" := by decide
  rcases hall fn hfn with rfl | rfl | rfl <;> rfl

/-- GhostVar invariant predicate for unlocked `Mutex<Int>` in `scope_mutex_main`. -/
def scopeMutexPred {GF : BundledGFunctors} [SpawnScopeGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) (hv : LLBC.DataVal) : IProp GF :=
  iprop(∃ c1 c2 sum : Int,
    ⌜hv = .lit (.int sum) ∧ sum = 100 + c1 + c2⌝ ∗
    (γ_c1 ↪VAR{.own (1 : Qp).half} c1) ∗
    (γ_c2 ↪VAR{.own (1 : Qp).half} c2) ∗
    (γ_sum ↪VAR{.own (1 : Qp)} sum))

/-- GhostVar invariant predicate while `Mutex<Int>` is locked in `scope_mutex_main`. -/
def scopeMutexLockInv {GF : BundledGFunctors} [SpawnScopeGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) : IProp GF :=
  iprop(∃ c1 c2 sum : Int,
    ⌜sum = 100 + c1 + c2⌝ ∗
    (γ_c1 ↪VAR{.own (1 : Qp).half} c1) ∗
    (γ_c2 ↪VAR{.own (1 : Qp).half} c2) ∗
    (γ_sum ↪VAR{.own (1 : Qp).half} sum))

local instance instTimelessScopeMutexPred {GF : BundledGFunctors} [SpawnScopeGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) (hv : LLBC.DataVal) :
    BI.Timeless (PROP := IProp GF) (scopeMutexPred γ_c1 γ_c2 γ_sum hv) := by
  unfold scopeMutexPred; infer_instance

local instance instTimelessScopeMutexLockInv {GF : BundledGFunctors} [SpawnScopeGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) :
    BI.Timeless (PROP := IProp GF) (scopeMutexLockInv γ_c1 γ_c2 γ_sum) := by
  unfold scopeMutexLockInv; infer_instance

private theorem ghost_var_split_half {GF : BundledGFunctors} {A : Type} [GhostVarG GF A]
    (γ : GName) (a : A) :
    (γ ↪VAR{.own (1 : Qp)} a : IProp GF) ⊣⊢
      (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) :=
  fractional_half_split (fun q : Qp => (γ ↪VAR{.own q} a : IProp GF)) (1 : Qp)

private theorem wp_mutex_new_scope {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) (hv : LLBC.DataVal) :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp
      (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
      (SpecE.call "mutex" "new" [hv] (.data (.adt "Mutex" .nat)))
      (fun mid : Nat => mutexModel mid hv) := by
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_base (spawnScopeBaseWith mutexScopeMagicSpecs)
    (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeBaseWith, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
  erw [show mutexScopeHoare ⟨"mutex", "new", [hv], none, .data (.adt "Mutex" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (mid : Nat) => mutexModel mid hv } from rfl]
  dsimp only
  imodintro
  iexists ()
  isplitl []; · itrivial
  iintro %mid Hmod
  imodintro
  iexact Hmod

private theorem wp_mutex_into_inner_scope {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u : GName) (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF)
    (τ_D : LLBC.DataTy) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u 1 -∗
      LeanDev.ITree.Iris.wp
        (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "mutex" "into_inner" [.adt "Mutex" (.nat mid)] (.data τ_D))
        (fun r => P (LLBC.toDataValD τ_D r)) := by
  iintro #Hcinv Ho_u
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_base (spawnScopeBaseWith mutexScopeMagicSpecs)
    (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeBaseWith, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
  erw [show mutexScopeHoare ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ =
      { Idx := LLBC.DataVal ⊕ MutexIntoInnerIdx GF
        Pre := Sum.elim
          (fun hv => mutexModel mid hv)
          (fun idx => iprop(
            □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u
                (scopeMutexBody mid idx.P idx.L_inv) ∗
            CancelableInvariant.own idx.γ_u 1))
        Post := fun x r => Sum.elim
          (fun hv => iprop(⌜LLBC.toDataValD τ_D r = hv⌝))
          (fun idx => idx.P (LLBC.toDataValD τ_D r)) x } from rfl]
  dsimp only
  let idx_into : MutexIntoInnerIdx GF := { γ_u := γ_u, P := P, L_inv := L_inv }
  imodintro
  iexists (.inr idx_into)
  isplitl [Ho_u]
  · dsimp only [Sum.elim, idx_into]
    isplitl []; · iexact Hcinv
    iexact Ho_u
  · iintro %r_fin Hpost
    irevert Hpost; dsimp only [Sum.elim, idx_into]; iintro Hpost
    imodintro; iexact Hpost

private theorem wp_mutex_acquire_scope {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF) (R : LLBC.DataVal → IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv)
    (τ_D : LLBC.DataTy) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      (∀ hv, P hv ==∗ L_inv ∗ R hv) -∗
      LeanDev.ITree.Iris.wp
        (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "mutex" "acquire" [.adt "Mutex" (.nat mid)] (.data τ_D))
        (fun r => iprop(CancelableInvariant.own γ_u q_u ∗ ∃ hv, ⌜LLBC.toDataValD τ_D r = hv⌝ ∗ R hv)) := by
  iintro #Hcinv Ho_u Hvs
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_base (spawnScopeBaseWith mutexScopeMagicSpecs)
    (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeBaseWith, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
  erw [show mutexScopeHoare ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ =
      { Idx := MutexLockAcquireIdx GF
        Pre := fun idx => iprop(
          □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u (scopeMutexBody mid idx.P idx.L_inv) ∗
          CancelableInvariant.own idx.γ_u idx.q_u ∗
          (∀ hv, idx.P hv ==∗ idx.L_inv ∗ idx.R hv))
        Post := fun idx r => iprop(
          CancelableInvariant.own idx.γ_u idx.q_u ∗
          ∃ hv, ⌜LLBC.toDataValD τ_D r = hv⌝ ∗ idx.R hv) } from rfl]
  dsimp only
  let idx_acq : MutexLockAcquireIdx GF :=
    { γ_u := γ_u, q_u := q_u, P := P, L_inv := L_inv, R := R, ht_P := ht_P, ht_L := ht_L }
  imodintro
  iexists idx_acq
  isplitl [Ho_u Hvs]
  · isplitl []; · iexact Hcinv
    iframe Ho_u Hvs
  · iintro %r_old Hpost
    imodintro; iexact Hpost

private theorem wp_mutex_release_scope {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv Q_rel S_out : IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv)
    (hv' : LLBC.DataVal) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      Q_rel -∗
      (Q_rel -∗ L_inv ==∗ P hv' ∗ S_out) -∗
      LeanDev.ITree.Iris.wp
        (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "mutex" "release" [.adt "Mutex" (.nat mid), hv'] (.data .unit))
        (fun _ : Unit => iprop(CancelableInvariant.own γ_u q_u ∗ S_out)) := by
  iintro #Hcinv Ho_u HQ Hvs
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_base (spawnScopeBaseWith mutexScopeMagicSpecs)
    (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeBaseWith, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
  erw [show mutexScopeHoare ⟨"mutex", "release", [.adt "Mutex" (.nat mid), hv'], none, .data .unit⟩ =
      { Idx := MutexLockReleaseIdx GF
        Pre := fun idx => iprop(
          □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u (scopeMutexBody mid idx.P idx.L_inv) ∗
          CancelableInvariant.own idx.γ_u idx.q_u ∗
          idx.Q_rel ∗
          (idx.Q_rel -∗ idx.L_inv ==∗ idx.P hv' ∗ idx.S_out))
        Post := fun idx (_ : Unit) => iprop(
          CancelableInvariant.own idx.γ_u idx.q_u ∗ idx.S_out) } from rfl]
  dsimp only
  let idx_rel : MutexLockReleaseIdx GF :=
    { γ_u := γ_u, q_u := q_u, P := P, L_inv := L_inv, Q_rel := Q_rel, S_out := S_out,
      ht_P := ht_P, ht_L := ht_L }
  imodintro
  iexists idx_rel
  isplitl [Ho_u HQ Hvs]
  · isplitl []; · iexact Hcinv
    iframe Ho_u HQ Hvs
  · iintro %_ Hpost
    imodintro; iexact Hpost

private theorem wp_scope2_ok {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (mutexSpecs : MagicSpecs GF SpecE) (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (hm1 hm2 : Bool) (cb1 cb2 : LLBC.FunName) (cb1_sem cb2_sem : LLBCSharp.FnSem SpecE)
    (hv1 hv2 : LLBC.DataVal)
    (Φ1_ok Φ2_ok : LLBC.DataVal × List LLBC.DataVal → IProp GF)
    (hcb1 : fnEnv cb1 = some cb1_sem) (hcb2 : fnEnv cb2 = some cb2_sem) :
    ⊢@{IProp GF}
      (∀ γt1 : LLBC.ThreadId,
        ▷ LeanDev.ITree.Iris.wp (spawnScopeMSpecsWith mutexSpecs fnEnv γt1) ⊤
            (scopeBranchITree hm1 cb1_sem hv1) Φ1_ok) -∗
        (∀ γt2 : LLBC.ThreadId,
          ▷ LeanDev.ITree.Iris.wp (spawnScopeMSpecsWith mutexSpecs fnEnv γt2) ⊤
              (scopeBranchITree hm2 cb2_sem hv2) Φ2_ok) -∗
        LeanDev.ITree.Iris.wp (spawnScopeMSpecsWith mutexSpecs fnEnv γt) ⊤
          (SpecE.call "scope" "scope2" [.adt cb1 (.bool hm1), hv1, .adt cb2 (.bool hm2), hv2] .scopeJoin)
          (fun opt => iprop(∃ r1 retHVs1 r2 retHVs2,
            ⌜opt = some [(r1, retHVs1), (r2, retHVs2)]⌝ ∗ Φ1_ok (r1, retHVs1) ∗ Φ2_ok (r2, retHVs2))) := by
  iintro Hw1 Hw2
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_extra (spawnScopeBaseWith mutexSpecs)
    (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeExtra]
  simp only [show ¬ (("scope" : String) = "spawn") by decide, ↓reduceIte]
  dsimp only [scopeExtraSpecs, magicSpecsOfCont, scopeContTbl]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb1]
  dsimp only
  rw [optContSpec_run, hcb2]
  dsimp only [scope2ContSpec]
  let Φ1 : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF := fun opt =>
    match opt with | none => iprop(False) | some x => Φ1_ok x
  let Φ2 : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF := fun opt =>
    match opt with | none => iprop(False) | some x => Φ2_ok x
  imodintro
  iexists Φ1, Φ2
  isplitl [Hw1]; · iexact Hw1
  isplitl [Hw2]; · iexact Hw2
  isplit
  · iintro %r1 %retHVs1 %r2 %retHVs2 H1 H2
    imodintro
    iexists r1, retHVs1, r2, retHVs2
    isplit; · ipureintro; rfl
    iframe H1 H2
  isplit
  · iintro %r1 %retHVs1 _ Hfalse
    iexfalso; iexact Hfalse
  isplit
  · iintro %r2 %retHVs2 Hfalse _
    iexfalso; iexact Hfalse
  · iintro Hfalse _
    iexfalso; iexact Hfalse

private theorem wp_mutex_with_lock_bump_scope {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) (q_u : Qp) (w1 : Bool) :
    let γ_mine := if w1 then γ_c1 else γ_c2
    let delta : Int := if w1 then 7 else 23
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u q_u -∗
      (γ_mine ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      LeanDev.ITree.Iris.wp
        (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (UnsafeAtomicAndMutex.mutexWithLockBumpExtern.fSem [.adt "Mutex" (.nat mid), .lit (.int delta)])
        (fun res => iprop(
          ⌜∃ n : Int, res.1 = .lit (.int n)⌝ ∗
          ⌜res.2 = []⌝ ∗
          CancelableInvariant.own γ_u q_u ∗
          (γ_mine ↪VAR{.own (1 : Qp).half} delta))) := by
  intro γ_mine delta
  iintro #Hcinv Ho_u Hmine
  dsimp only [UnsafeAtomicAndMutex.mutexWithLockBumpExtern, UnsafeAtomicAndMutex.mutexWithLockExtern,
    UnsafeAtomicAndMutex.mutexWithLockSem, LLBC.eraseTyDataLLBC]
  let R : LLBC.DataVal → IProp GF := fun hv =>
    iprop(∃ sum : Int, ⌜hv = .lit (.int sum)⌝ ∗ (γ_sum ↪VAR{.own (1 : Qp).half} sum))
  wp_apply (wp_mutex_acquire_scope fnEnv γt mid γ_u q_u
      (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum) R
      (instTimelessScopeMutexPred γ_c1 γ_c2 γ_sum)
      (instTimelessScopeMutexLockInv γ_c1 γ_c2 γ_sum) .int) $$ Hcinv Ho_u []
  · iintro %hv HP
    iunfold scopeMutexPred at HP
    icases HP with ⟨%c1, %c2, %sum, ⟨%hv_eq, %hsum_eq⟩, Hc1, Hc2, Hsum⟩
    icases (ghost_var_split_half γ_sum sum).mp $$ Hsum with ⟨Hsum1, Hsum2⟩
    imodintro
    isplitl [Hc1 Hc2 Hsum1]
    · iunfold scopeMutexLockInv; iexists c1, c2, sum
      isplit; · ipureintro; exact hsum_eq
      iframe Hc1 Hc2 Hsum1
    · iexists sum; isplit; · ipureintro; exact hv_eq
      iexact Hsum2
  · iintro %r_old ⟨Ho_u, %hv, %hr_eq, %sum, %hv_sum, Hsum_h⟩
    rw [← hr_eq] at hv_sum
    injection hv_sum with hlit
    injection hlit with heq_r
    subst heq_r
    dsimp only
    have hcb_eq :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl UnsafeAtomicAndMutex.bumpLockedDecl)
          UnsafeAtomicAndMutex.bump_locked [LLBC.toDataValD .int r_old, .lit (.int delta)] =
        ITree.bind (UnsafeAtomicAndMutex.bump_locked (r_old, delta)) fun r =>
          .ret (.lit (.int r.1), [fun _ => ITree.bind (r.2 ()) fun v => .ret [.lit (.int v)]]) := rfl
    erw [hcb_eq]
    wp_apply (UnsafeAtomicAndMutex.wp_bump_locked _ r_old delta)
    iintro %res ⟨%hres1, Hk_cb⟩
    rcases res with ⟨v_new, k_cb⟩
    dsimp only at hres1 ⊢
    subst hres1
    try simp only [LLBCSharp.Ty.hasMutBorrows, Bool.false_eq_true, ↓reduceIte]
    wp_apply Hk_cb
    iintro %v' %hv'
    subst hv'
    wp_apply (wp_mutex_release_scope fnEnv γt mid γ_u q_u
        (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)
        iprop((γ_mine ↪VAR{.own (1 : Qp).half} (0 : Int)) ∗ (γ_sum ↪VAR{.own (1 : Qp).half} r_old))
        iprop(γ_mine ↪VAR{.own (1 : Qp).half} delta)
        (instTimelessScopeMutexPred γ_c1 γ_c2 γ_sum)
        (instTimelessScopeMutexLockInv γ_c1 γ_c2 γ_sum) (.lit (.int (r_old + delta))))
      $$ Hcinv Ho_u [Hmine Hsum_h] []
    · iframe Hmine Hsum_h
    · iintro ⟨Hmine_r, Hsum_r⟩ HL
      iunfold scopeMutexLockInv at HL
      icases HL with ⟨%c1, %c2, %sum', %hsum_eq, Hc1_l, Hc2_l, Hsum_l⟩
      icases _root_.Iris.ghost_var_agree $$ Hsum_r Hsum_l with %heq_sum
      subst heq_sum
      imod (_root_.Iris.ghost_var_update_halves (r_old + delta)) $$ Hsum_r Hsum_l with ⟨Hsum_r', Hsum_l'⟩
      ihave Hsum_full : (γ_sum ↪VAR{.own (1 : Qp)} (r_old + delta)) $$ [Hsum_r' Hsum_l']
      · iapply (ghost_var_split_half γ_sum (r_old + delta)).mpr; iframe Hsum_r' Hsum_l'
      cases w1
      · irevert Hmine_r; dsimp only [γ_mine, delta]
        simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hmine_r
        icases _root_.Iris.ghost_var_agree $$ Hmine_r Hc2_l with %heq_c2
        subst heq_c2
        imod (_root_.Iris.ghost_var_update_halves (23 : Int)) $$ Hmine_r Hc2_l with ⟨Hc2_r', Hc2_l'⟩
        imodintro
        isplitl [Hc1_l Hc2_l' Hsum_full]
        · iunfold scopeMutexPred
          iexists c1, 23, (r_old + 23)
          isplit; · ipureintro; exact ⟨rfl, by omega⟩
          iframe Hc1_l Hc2_l' Hsum_full
        · iexact Hc2_r'
      · irevert Hmine_r; dsimp only [γ_mine, delta]
        simp only [↓reduceIte]; iintro Hmine_r
        icases _root_.Iris.ghost_var_agree $$ Hmine_r Hc1_l with %heq_c1
        subst heq_c1
        imod (_root_.Iris.ghost_var_update_halves (7 : Int)) $$ Hmine_r Hc1_l with ⟨Hc1_r', Hc1_l'⟩
        imodintro
        isplitl [Hc1_l' Hc2_l Hsum_full]
        · iunfold scopeMutexPred
          iexists 7, c2, (r_old + 7)
          isplit; · ipureintro; exact ⟨rfl, by omega⟩
          iframe Hc1_l' Hc2_l Hsum_full
        · iexact Hc1_r'
    · iintro %_ ⟨Ho_u, Hmine'⟩
      itree_steps
      imodintro
      isplit; · ipureintro; exact ⟨r_old + delta, rfl⟩
      isplit; · ipureintro; rfl
      iframe Ho_u Hmine'

local macro "llbc_simp" : tactic =>
  `(tactic|
    simp only [LeanDev.ITree.bind_ret, LeanDev.ITree.bind_later, LeanDev.ITree.bind_vis,
      LeanDev.ITree.bind_ret_right, LeanDev.ITree.bind_assoc,
      LLBCSharp.applyAssignITree, LLBCSharp.applyCallSymbolicITree,
      LLBCSharp.finalContITree, LLBCSharp.translateRvalITree, LLBCSharp.translateOperandITree,
      LLBCSharp.translatePlaceITree, LLBCSharp.translatePlaceUpdateITree,
      LLBCSharp.bindValSymsValITree, LLBCSharp.EvalArgsListITree,
      LLBCSharp.bindCallBacks, LLBCSharp.bindDefaultCallBacks, LLBCSharp.lookupBacksITree,
      LLBCSharp.normalizeFinalBacks, LLBCSharp.normalizeBackIn,
      LLBCSharp.evalLitData, LLBCSharp.evalUnOpData, LLBCSharp.evalBinOpData,
      LLBCSharp.translateUnOpI, LLBCSharp.translateBinOpI,
      LLBCSharp.toSymbolicRval, LLBCSharp.toSymbolicOperand, LLBCSharp.toSymbolicPlace,
      LLBCSharp.toSymbolicField, LLBCSharp.toSymbolicLit,
      LLBCSharp.toSymbolicUnOp, LLBCSharp.toSymbolicBinOp,
      LLBCSharp.toSymbolicTy, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy,
      LLBCSharp.FunDecl.initSymState, LLBCSharp.FunDecl.initAbs, LLBCSharp.FunDecl.extLoanCount,
      LLBCSharp.Ty.projLoanCount, LLBCSharp.Ty.projSymCount,
      LLBCSharp.Val.isBot,
      LLBCSharp.Val.expandShrLoans_lit, LLBCSharp.Val.expandShrLoans_rawPtr,
      LLBCSharp.Val.expandShrLoans_left, LLBCSharp.Val.expandShrLoans_right,
      LLBCSharp.Val.expandShrLoans_pair, LLBCSharp.Val.expandShrLoans_bot,
      LLBCSharp.Val.expandShrLoans_loanMut, LLBCSharp.Val.expandShrLoans_borrowMut,
      LLBCSharp.Val.expandShrLoans_loanShr, LLBCSharp.Val.expandShrLoans_borrowRes,
      LLBCSharp.Val.expandShrLoans_sym, LLBCSharp.Val.expandShrLoans_symB,
      LLBCSharp.Val.expandShrLoans_ignored, LLBCSharp.Val.expandShrLoans_mkSym,
      LLBCSharp.Val.expandShrLoans_borrowShr,
      LLBCSharp.withStateIf, LLBCSharp.projStateIfNeeded, LLBCSharp.Ty.hasUnfoldableRef,
      LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
      LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, LLBCSharp.Place.rootVar,
      LLBCSharp.applyReorgEndAbsITree, LLBCSharp.bindEndAbsPairs,
      LLBCSharp.applyReorgEndShrLoanITree, LLBCSharp.applyReorgEndMutITree,
      LLBCSharp.holeToITreeState, LLBCSharp.holeUpdateITree,
      LLBCSharp.synthesizeToAbsMutBorrowITree, LLBCSharp.synthesizeToAbsSharedLoanITree,
      LLBCSharp.synthesizeToAbsSymBITree, LLBCSharp.synthesizeToAbsWithBorrowsITree,
      LLBCSharp.synthesizeMergeAbsITree, LLBCSharp.synthesizeAbsPermITree,
      LLBCSharp.synthesizeAbsPermProjsITree, LLBCSharp.cancelProjOutTable,
      LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.outSlotData,
      LLBCSharp.lookupSlotDataVal, LLBCSharp.giveBackDataTy?, LLBCSharp.projMaskMatch,
      LLBCSharp.RegionAbs.borrowMutDataTys,
      LLBCSharp.RegionAbs.borrowsMutData,
      LLBCSharp.projOutputAbs, LLBCSharp.projLoanCountList, LLBCSharp.Val.flattenProjInput,
      LLBCSharp.projInputsMap, LLBCSharp.projInputs?, LLBCSharp.projInput?,
      LLBCSharp.Val.activeBorrowsMutData, LLBCSharp.defaultValOfDataTy, List.flatten, Function.comp,
      LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.hasBorrows, LLBCSharp.Val.ty,
      LLBCSharp.Ty.canUnfoldShared, LLBCSharp.Ty.hasTopRef, LLBCSharp.Ty.flatMut,
      LLBCSharp.Ty.noRefInRef, LLBCSharp.State.findSharedLoanVal?, LLBCSharp.Val.hasNoBorrows,
      LLBC.Ty.hasBorrows, LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions, LLBC.Ty.flatMut, LLBC.Ty.containsRegion,
      LLBC.AdtSpec.sizeof, LLBC.AdtSpec.flags, LLBC.AdtFlags.isSend, LLBC.AdtFlags.isSync,
      LLBC.AdtSpec.hasMutBorrowsIn, LLBC.AdtSpec.allRegions, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.hasBorrows,
      LLBC.AdtSpec.flatMut, LLBC.AdtSpec.containsRegion,
      LLBC.TyList.allRegions, LLBC.TyList.hasMutBorrowsIn, LLBC.TyList.hasBorrows,
      LLBC.TyList.flatMut, LLBC.TyList.containsRegion,
      UnsafeAtomicAndMutex.mutexSpec,
      LLBCSharp.VarKey.prog.injEq, LLBCSharp.VarKey.sym.injEq, LLBCSharp.VarKey.anon.injEq,
      Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      _root_.and_self, decide_eq_true_eq, List.isEmpty, reduceCtorEq,
      TypedVar.field, TypedVar.moved, TypedVar.copied, TypedVar.deref,
      TypedVar.toPlace, TypedVar.name, TypedVar.ty, TypedVar.decl,
      Place.field, Place.moved, Place.copied, Place.deref,
      Operand.add, Operand.eq, Var.of, scopeEnv1Ty, scopeEnv2Ty,
      ENV_SW1, RX_SW1, RY_SW1, RM_SW1, XV_SW1, YV_SW1, BUMP_SW1, RET_SW1,
      ENV_SW2, RX_SW2, RM_SW2, XV_SW2, C_SW2, BUMP_SW2, RET_SW2,
      scopeWorker1Decl, scopeWorker2Decl,
      List.foldl, List.foldr, List.map, List.zip, List.zipWith, List.any, ↓reduceIte])

local macro "llbc_conv_simp" : conv =>
  `(conv|
    simp [LeanDev.ITree.bind_ret, LeanDev.ITree.bind_later, LeanDev.ITree.bind_vis,
      LeanDev.ITree.bind_ret_right, LeanDev.ITree.bind_assoc,
      LLBCSharp.applyAssignITree, LLBCSharp.applyCallSymbolicITree,
      LLBCSharp.finalContITree, LLBCSharp.translateRvalITree, LLBCSharp.translateOperandITree,
      LLBCSharp.translatePlaceITree, LLBCSharp.translatePlaceUpdateITree,
      LLBCSharp.bindValSymsValITree, LLBCSharp.EvalArgsListITree,
      LLBCSharp.bindCallBacks, LLBCSharp.bindDefaultCallBacks, LLBCSharp.lookupBacksITree,
      LLBCSharp.normalizeFinalBacks, LLBCSharp.normalizeBackIn,
      LLBCSharp.evalLitData, LLBCSharp.evalUnOpData, LLBCSharp.evalBinOpData,
      LLBCSharp.translateUnOpI, LLBCSharp.translateBinOpI,
      LLBCSharp.toSymbolicRval, LLBCSharp.toSymbolicOperand, LLBCSharp.toSymbolicPlace,
      LLBCSharp.toSymbolicField, LLBCSharp.toSymbolicLit,
      LLBCSharp.toSymbolicUnOp, LLBCSharp.toSymbolicBinOp,
      LLBCSharp.toSymbolicTy, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy,
      LLBCSharp.FunDecl.initSymState, LLBCSharp.FunDecl.initAbs, LLBCSharp.FunDecl.extLoanCount,
      LLBCSharp.Ty.projLoanCount, LLBCSharp.Ty.projSymCount,
      LLBCSharp.Val.isBot,
      LLBCSharp.Val.substSym, LLBCSharp.RegionAbs.substSym, LLBCSharp.Val.true,
      LLBCSharp.withStateIf, LLBCSharp.projStateIfNeeded, LLBCSharp.Ty.hasUnfoldableRef,
      LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
      LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, LLBCSharp.Place.rootVar,
      LLBCSharp.applyReorgEndAbsITree, LLBCSharp.bindEndAbsPairs,
      LLBCSharp.applyReorgEndShrLoanITree, LLBCSharp.applyReorgEndMutITree,
      LLBCSharp.holeToITreeState, LLBCSharp.holeUpdateITree,
      LLBCSharp.synthesizeToAbsMutBorrowITree, LLBCSharp.synthesizeToAbsSharedLoanITree,
      LLBCSharp.synthesizeToAbsSymBITree, LLBCSharp.synthesizeToAbsWithBorrowsITree,
      LLBCSharp.synthesizeMergeAbsITree, LLBCSharp.synthesizeAbsPermITree,
      LLBCSharp.synthesizeAbsPermProjsITree, LLBCSharp.cancelProjOutTable,
      LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.outSlotData,
      LLBCSharp.lookupSlotDataVal, LLBCSharp.giveBackDataTy?, LLBCSharp.projMaskMatch,
      LLBCSharp.RegionAbs.borrowMutDataTys,
      LLBCSharp.RegionAbs.borrowsMutData,
      LLBCSharp.projOutputAbs, LLBCSharp.projLoanCountList, LLBCSharp.Val.flattenProjInput,
      LLBCSharp.projInputsMap, LLBCSharp.projInputs?, LLBCSharp.projInput?,
      LLBCSharp.Val.activeBorrowsMutData, LLBCSharp.defaultValOfDataTy, List.flatten, Function.comp,
      LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.hasBorrows, LLBCSharp.Val.ty,
      LLBCSharp.Ty.canUnfoldShared, LLBCSharp.Ty.hasTopRef, LLBCSharp.Ty.flatMut,
      LLBCSharp.Ty.noRefInRef, LLBCSharp.State.findSharedLoanVal?, LLBCSharp.Val.hasNoBorrows,
      LLBC.Ty.hasBorrows, LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions, LLBC.Ty.flatMut, LLBC.Ty.containsRegion,
      LLBC.AdtSpec.sizeof, LLBC.AdtSpec.flags, LLBC.AdtFlags.isSend, LLBC.AdtFlags.isSync,
      LLBC.AdtSpec.hasMutBorrowsIn, LLBC.AdtSpec.allRegions, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.hasBorrows,
      LLBC.AdtSpec.flatMut, LLBC.AdtSpec.containsRegion,
      LLBC.TyList.allRegions, LLBC.TyList.hasMutBorrowsIn, LLBC.TyList.hasBorrows,
      LLBC.TyList.flatMut, LLBC.TyList.containsRegion,
      UnsafeAtomicAndMutex.mutexSpec,
      Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      _root_.and_self, decide_eq_true_eq, List.isEmpty,
      LLBCSharp.VarKey.prog.injEq, LLBCSharp.VarKey.sym.injEq, LLBCSharp.VarKey.anon.injEq,
      LLBC.FunSig.toSymbolicStub,
      UnsafeAtomicAndMutex.mutexWithLockBumpExtern, UnsafeAtomicAndMutex.mutexWithLockExtern,
      UnsafeAtomicAndMutex.mutexWithLockSig,
      mutexNewSig, mutexIntoInnerSig, scope2Sig,
      TypedVar.field, TypedVar.moved, TypedVar.copied, TypedVar.deref, TypedVar.borrowed,
      TypedVar.toPlace, TypedVar.name, TypedVar.ty, TypedVar.decl,
      Place.field, Place.moved, Place.copied, Place.deref, Place.borrowed,
      Operand.add, Operand.eq, Var.of, scopeEnv1Ty, scopeEnv2Ty,
      ENV_SW1, RX_SW1, RY_SW1, RM_SW1, XV_SW1, YV_SW1, BUMP_SW1, RET_SW1,
      ENV_SW2, RX_SW2, RM_SW2, XV_SW2, C_SW2, BUMP_SW2, RET_SW2,
      X_SM, Y_SM, M_SM, RX1_SM, RY_SM, RM1_SM, RX2_SM, RM2_SM,
      P_INNER_SM, ENV1_SM, ENV2_SM, PAIR_SM, C_SM, FIN_SM, RET_SM,
      scopeWorker1Decl, scopeWorker2Decl, scopeMutexMainDecl])

private theorem wp_scope_worker1 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (xv y_in : Int) (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) (q_u : Qp) :
    let MSpecs := spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u q_u -∗
      (γ_c1 ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      LeanDev.ITree.Iris.wp MSpecs ⊤
        (scopeWorker1Sem [.pair (.lit (.int xv)) (.pair (.lit (.int y_in)) (.adt "Mutex" (.nat mid)))])
        (fun res => iprop(
          ⌜res.1 = .lit (.int 1)⌝ ∗
          (∃ b, ⌜res.2 = [b]⌝ ∗
            ∀ vs, LeanDev.ITree.Iris.wp MSpecs ⊤ (b vs)
              (fun outs => iprop(⌜outs = [.lit (.int (y_in + xv))]⌝))) ∗
          CancelableInvariant.own γ_u q_u ∗
          (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)))) := by
  intro MSpecs
  iintro #Hcinv Ho_u Hc1
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  llbc_simp
  rw [LeanDev.ITree.Iris.wpWith_ret]
  imodintro
  conv => arg 2; arg 4; llbc_conv_simp
  rw [show scopeExternFnEnv "mutex_with_lock_bump" =
      some UnsafeAtomicAndMutex.mutexWithLockBumpExtern.fSem from rfl]
  dsimp only
  rw [LeanDev.ITree.Iris.wpWith_later]
  imodintro
  inext
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  iapply (LeanDev.ITree.Iris.wpWith_wand
      (Φ₁ := fun res : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) => iprop(
        ⌜∃ n : Int, res.1 = .lit (.int n)⌝ ∗
        ⌜res.2 = []⌝ ∗
        CancelableInvariant.own γ_u q_u ∗
        (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int))))) $$ [] [Ho_u Hc1]
  · iintro %res ⟨⟨%n, %hres1⟩, %hres2, Ho_u, Hc1'⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres1 hres2 ⊢
    subst hres1; subst hres2
    conv => arg 2; arg 4; llbc_conv_simp
    erw [LeanDev.ITree.Iris.wpWith_bind_eq]
    erw [LeanDev.ITree.Iris.wpWith_ret]
    imodintro
    conv => arg 2; arg 4; llbc_conv_simp
    erw [LeanDev.ITree.Iris.wpWith_bind_eq]
    erw [LeanDev.ITree.Iris.wpWith_ret]
    imodintro
    conv => arg 2; arg 4; llbc_conv_simp
    try erw [LeanDev.ITree.Iris.wpWith_bind_eq]
    erw [LeanDev.ITree.Iris.wpWith_ret]
    imodintro
    try ((conv => arg 2; arg 4; llbc_conv_simp); erw [LeanDev.ITree.Iris.wpWith_ret]; imodintro)
    isplit; · ipureintro; rfl
    isplitl []
    · iexists _
      isplit; · ipureintro; rfl
      · iintro %vs
        conv => arg 2; arg 4; llbc_conv_simp
        try erw [LeanDev.ITree.Iris.wpWith_bind_eq]
        try (erw [LeanDev.ITree.Iris.wpWith_ret]; imodintro)
        conv => arg 2; arg 4; llbc_conv_simp
        erw [LeanDev.ITree.Iris.wpWith_ret]
        imodintro
        ipureintro
        dsimp only [LLBCSharp.lookupLoanDataVal, LLBCSharp.Val.activeBorrowsMutData,
          LLBCSharp.RegionAbs.loansMutData, LLBCSharp.FunDecl.outParamAbs,
          LLBCSharp.FunDecl.extAbs, LLBCSharp.Ty.mutBorrowDataTysAt,
          LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicTy,
          LLBCSharp.toSymbolicStmt, scopeWorker1Decl, List.take, List.drop,
          List.flatMap, List.map, List.zip]
        rfl
    iframe Ho_u Hc1'
  · have h_w1 := wp_mutex_with_lock_bump_scope (hlc := hlc) (GF := GF)
      fnEnv γt mid γ_u γ_c1 γ_c2 γ_sum q_u true
    dsimp only at h_w1
    simp only [↓reduceIte] at h_w1
    ihave Hw1 := h_w1 $$ Hcinv Ho_u Hc1
    iexact Hw1

private theorem wp_scope_worker2 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) (q_u : Qp) :
    let MSpecs := spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u q_u -∗
      (γ_c2 ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      LeanDev.ITree.Iris.wp MSpecs ⊤
        (scopeWorker2Sem [.pair (.lit (.int 10)) (.adt "Mutex" (.nat mid))])
        (fun res => iprop(
          ⌜res.1 = .lit (.int 2)⌝ ∗
          ⌜res.2 = []⌝ ∗
          CancelableInvariant.own γ_u q_u ∗
          (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int)))) := by
  intro MSpecs
  iintro #Hcinv Ho_u Hc2
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  llbc_simp
  rw [LeanDev.ITree.Iris.wpWith_ret]
  imodintro
  conv => arg 2; arg 4; llbc_conv_simp
  rw [show scopeExternFnEnv "mutex_with_lock_bump" =
      some UnsafeAtomicAndMutex.mutexWithLockBumpExtern.fSem from rfl]
  dsimp only
  rw [LeanDev.ITree.Iris.wpWith_later]
  imodintro
  inext
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  iapply (LeanDev.ITree.Iris.wpWith_wand
      (Φ₁ := fun res : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) => iprop(
        ⌜∃ n : Int, res.1 = .lit (.int n)⌝ ∗
        ⌜res.2 = []⌝ ∗
        CancelableInvariant.own γ_u q_u ∗
        (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int))))) $$ [] [Ho_u Hc2]
  · iintro %res ⟨⟨%n, %hres1⟩, %hres2, Ho_u, Hc2'⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres1 hres2 ⊢
    subst hres1; subst hres2
    conv => arg 2; arg 4; llbc_conv_simp
    try erw [LeanDev.ITree.Iris.wpWith_bind_eq]
    erw [LeanDev.ITree.Iris.wpWith_ret]
    imodintro
    try ((conv => arg 2; arg 4; llbc_conv_simp); erw [LeanDev.ITree.Iris.wpWith_ret]; imodintro)
    isplit; · ipureintro; rfl
    isplit; · ipureintro; rfl
    iframe Ho_u Hc2'
  · have h_w2 := wp_mutex_with_lock_bump_scope (hlc := hlc) (GF := GF)
      fnEnv γt mid γ_u γ_c1 γ_c2 γ_sum q_u false
    dsimp only at h_w2
    simp only [Bool.false_eq_true, ↓reduceIte] at h_w2
    ihave Hw2 := h_w2 $$ Hcinv Ho_u Hc2
    iexact Hw2

private theorem wp_scope_branch1 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS scopeMutexLinkedProg;
    ⊢@{IProp GF}
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      (γ_c1 ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      (∀ γt1 : LLBC.ThreadId,
        ▷ LeanDev.ITree.Iris.wp
            (spawnScopeMSpecsWith mutexScopeMagicSpecs scopeMutexLinkedProg.fnEnv γt1) ⊤
            (scopeBranchITree
              (LLBCSharp.toSymbolicTy scopeEnv1Ty).hasMutBorrows
              scopeWorker1Sem
              (.pair (.lit (.int 10)) (.pair (.lit (.int 20)) (.adt "Mutex" (.nat mid)))))
            (fun (r, hvs) => iprop(⌜r = .lit (.int 1) ∧ hvs = [.lit (.int 30)]⌝ ∗
              CancelableInvariant.own γ_u (1 : Qp).half ∗
              (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int))))) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS scopeMutexLinkedProg
  iintro #Hcinv Ho_u1 Hc1_w1 %γt1 !>
  dsimp only [scopeBranchITree]
  have hm1 : (LLBCSharp.toSymbolicTy scopeEnv1Ty).hasMutBorrows = Bool.true := by decide
  simp only [hm1, ↓reduceIte]
  have hw1 := wp_scope_worker1 (hlc := hlc) (GF := GF)
    scopeMutexLinkedProg.fnEnv γt1 10 20 mid γ_u γ_c1 γ_c2 γ_sum (1 : Qp).half
  rw [show (20 : Int) + 10 = 30 from rfl] at hw1
  wp_bind
  wp_apply_wand hw1 $$ Hcinv Ho_u1 Hc1_w1
  iintro %res1 ⟨%hr1, ⟨%b1, %hbs1, Hb1⟩, Ho_u1', Hc1'⟩
  rcases res1 with ⟨r1, bs1⟩
  dsimp only at hr1 hbs1 ⊢
  subst hr1; subst hbs1
  dsimp only
  wp_bind
  iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 30)]⌝)))
    $$ [Ho_u1' Hc1'] [Hb1]
  · iintro %outs %houts
    subst houts
    itree_steps
    imodintro
    isplit; · ipureintro; exact ⟨trivial, trivial⟩
    iframe Ho_u1' Hc1'
  · iapply Hb1

private theorem wp_scope_branch2 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS scopeMutexLinkedProg;
    ⊢@{IProp GF}
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      (γ_c2 ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      (∀ γt2 : LLBC.ThreadId,
        ▷ LeanDev.ITree.Iris.wp
            (spawnScopeMSpecsWith mutexScopeMagicSpecs scopeMutexLinkedProg.fnEnv γt2) ⊤
            (scopeBranchITree
              (LLBCSharp.toSymbolicTy scopeEnv2Ty).hasMutBorrows
              scopeWorker2Sem
              (.pair (.lit (.int 10)) (.adt "Mutex" (.nat mid))))
            (fun (r, hvs) => iprop(⌜r = .lit (.int 2) ∧ hvs = []⌝ ∗
              CancelableInvariant.own γ_u (1 : Qp).half ∗
              (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int))))) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS scopeMutexLinkedProg
  iintro #Hcinv Ho_u2 Hc2_w2 %γt2 !>
  dsimp only [scopeBranchITree]
  have hm2 : (LLBCSharp.toSymbolicTy scopeEnv2Ty).hasMutBorrows = Bool.false := by decide
  simp only [hm2, Bool.false_eq_true, ↓reduceIte]
  have hw2 := wp_scope_worker2 (hlc := hlc) (GF := GF)
    scopeMutexLinkedProg.fnEnv γt2 mid γ_u γ_c1 γ_c2 γ_sum (1 : Qp).half
  wp_bind
  wp_apply_wand hw2 $$ Hcinv Ho_u2 Hc2_w2
  iintro %res2 ⟨%hr2, %hbs2, Ho_u2', Hc2'⟩
  rcases res2 with ⟨r2, bs2⟩
  dsimp only at hr2 hbs2 ⊢
  subst hr2; subst hbs2
  itree_steps
  imodintro
  isplit; · ipureintro; exact ⟨trivial, trivial⟩
  iframe Ho_u2' Hc2'

private theorem scopeMutexLinkedProg_fnEnv_w1 :
    scopeMutexLinkedProg.fnEnv "scope_worker1" = some scopeWorker1Sem := by
  dsimp only [LinkedProg.fnEnv, scopeMutexLinkedProg, scopeMutexExternFuns,
    scopeWorkersExtern, scope2Extern, scope2Sig,
    mutexNewExtern, mutexNewSig, mutexIntoInnerExtern, mutexIntoInnerSig,
    UnsafeAtomicAndMutex.mutexWithLockBumpExtern, UnsafeAtomicAndMutex.mutexWithLockExtern,
    UnsafeAtomicAndMutex.mutexWithLockSig, LLBCSharp.buildFnEnv]
  rfl

private theorem scopeMutexLinkedProg_fnEnv_w2 :
    scopeMutexLinkedProg.fnEnv "scope_worker2" = some scopeWorker2Sem := by
  dsimp only [LinkedProg.fnEnv, scopeMutexLinkedProg, scopeMutexExternFuns,
    scopeWorkersExtern, scope2Extern, scope2Sig,
    mutexNewExtern, mutexNewSig, mutexIntoInnerExtern, mutexIntoInnerSig,
    UnsafeAtomicAndMutex.mutexWithLockBumpExtern, UnsafeAtomicAndMutex.mutexWithLockExtern,
    UnsafeAtomicAndMutex.mutexWithLockSig, LLBCSharp.buildFnEnv]
  rfl

theorem wp_scope_mutex_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] (γt : LLBC.ThreadId) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS scopeMutexLinkedProg;
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp
      (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF)
        scopeMutexLinkedProg.fnEnv γt) ⊤
      (scopeMutexMainSem []) (fun r => iprop(⌜r.1 = .lit .unit⌝)) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS scopeMutexLinkedProg
  istart
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; llbc_conv_simp
  itree_steps
  conv =>
    arg 2; arg 4
    simp only [mutexNewExtern, mutexIntoInnerExtern, scopeWorkersExtern, scope2Extern]
    llbc_conv_simp
  rw [show scopeExternFnEnv "mutex_new" = some (mutexNewExtern .int).fSem from rfl]
  dsimp only [mutexNewSem, LLBC.eraseTyDataLLBC]
  itree_steps
  wp_bind
  wp_apply_wand (wp_mutex_new_scope scopeMutexLinkedProg.fnEnv γt (.lit (.int 100)))
  iintro %mid Hmod
  itree_steps
  iapply LeanDev.ITree.Iris.fupd_wpWith
  imod (_root_.Iris.ghost_var_alloc (0 : Int)) with ⟨%γ_c1, Hc1_full⟩
  imod (_root_.Iris.ghost_var_alloc (0 : Int)) with ⟨%γ_c2, Hc2_full⟩
  imod (_root_.Iris.ghost_var_alloc (100 : Int)) with ⟨%γ_sum, Hsum_full⟩
  icases (ghost_var_split_half γ_c1 (0 : Int)).mp $$ Hc1_full with ⟨Hc1_inv, Hc1_w1⟩
  icases (ghost_var_split_half γ_c2 (0 : Int)).mp $$ Hc2_full with ⟨Hc2_inv, Hc2_w2⟩
  imod (CancelableInvariant.alloc_cofinite (GF := GF) [] ⊤ (userScopeN .@ mid))
    with ⟨%γ_u, _, Ho_u_full, Halloc_u⟩
  imod Halloc_u $$ %(scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum)
      (scopeMutexLockInv γ_c1 γ_c2 γ_sum))
    [Hmod Hc1_inv Hc2_inv Hsum_full] with #Hcinv
  · inext; iunfold scopeMutexBody; ileft; iexists (.lit (.int 100))
    isplitl [Hmod]; · iexact Hmod
    iunfold scopeMutexPred; iexists 0, 0, 100
    isplit; · ipureintro; exact ⟨rfl, by omega⟩
    iframe Hc1_inv Hc2_inv Hsum_full
  isplit_half Ho_u_full with Ho_u1 Ho_u2
  imodintro
  conv => arg 2; arg 4; llbc_conv_simp
  dsimp only [scopeWorkersExtern, scope2Extern, scope2Sem, LLBC.eraseTyDataLLBC]
  wp_bind
  iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun opt => iprop(∃ r1 retHVs1 r2 retHVs2,
    ⌜opt = some [(r1, retHVs1), (r2, retHVs2)]⌝ ∗
    (⌜r1 = .lit (.int 1) ∧ retHVs1 = [.lit (.int 30)]⌝ ∗
      CancelableInvariant.own γ_u (1 : Qp).half ∗
      (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int))) ∗
    (⌜r2 = .lit (.int 2) ∧ retHVs2 = []⌝ ∗
      CancelableInvariant.own γ_u (1 : Qp).half ∗
      (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int)))))) $$ [] [Ho_u1 Hc1_w1 Ho_u2 Hc2_w2]
  · iintro %opt ⟨%r1, %retHVs1, %r2, %retHVs2, %hopt,
      ⟨⟨%hr1, %hhvs1⟩, Ho_u1', Hc1_fin⟩, ⟨⟨%hr2, %hhvs2⟩, Ho_u2', Hc2_fin⟩⟩
    subst hopt; subst hr1; subst hhvs1; subst hr2; subst hhvs2
    icombine_half Ho_u1' Ho_u2' as Ho_u_full
    itree_steps
    conv => arg 2; arg 4; llbc_conv_simp
    try erw [LeanDev.ITree.Iris.wpWith_bind_eq]
    try (erw [LeanDev.ITree.Iris.wpWith_ret]; imodintro)
    conv => arg 2; arg 4; llbc_conv_simp
    itree_steps
    try (erw [LeanDev.ITree.Iris.wpWith_bind_eq]; erw [LeanDev.ITree.Iris.wpWith_ret]; imodintro)
    conv => arg 2; arg 4; llbc_conv_simp
    try rw [show scopeExternFnEnv "mutex_into_inner" = some (mutexIntoInnerExtern .int).fSem from rfl]
    dsimp only [mutexIntoInnerExtern, mutexIntoInnerSem, LLBC.eraseTyDataLLBC]
    conv =>
      arg 2; arg 4
      simp only [UnsafeAtomicAndMutex.mutexSpec, LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.hasMutBorrows, List.map, List.any, Bool.false_or, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, LeanDev.ITree.bind_ret, LeanDev.ITree.bind_assoc]
    itree_steps
    wp_bind
    wp_apply_wand (wp_mutex_into_inner_scope scopeMutexLinkedProg.fnEnv γt mid γ_u
      (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum) .int) $$ Hcinv Ho_u_full
    iintro %r_fin HP
    iunfold scopeMutexPred at HP
    icases HP with ⟨%c1, %c2, %sum, ⟨%hr_eq, %hsum_eq⟩, Hc1_p, Hc2_p, _⟩
    icases _root_.Iris.ghost_var_agree $$ Hc1_fin Hc1_p with %hc1_eq
    icases _root_.Iris.ghost_var_agree $$ Hc2_fin Hc2_p with %hc2_eq
    subst hc1_eq; subst hc2_eq
    dsimp only [LLBC.toDataValD, LLBC.toModelVal, SpecRetShape.TypeOf, LLBCSharp.eraseDataTy] at r_fin hr_eq
    injection hr_eq with hlit_eq
    injection hlit_eq with hr_int_eq
    have h130 : r_fin = 130 := by omega
    subst h130
    itree_steps
    conv => arg 2; arg 4; llbc_conv_simp
    try erw [LeanDev.ITree.Iris.wpWith_bind_eq]
    try (erw [LeanDev.ITree.Iris.wpWith_ret]; imodintro)
    try (conv => arg 2; arg 4; llbc_conv_simp)
    itree_steps
  · ihave Hw1_pf := wp_scope_branch1 (hlc := hlc) (GF := GF) mid γ_u γ_c1 γ_c2 γ_sum $$
      Hcinv Ho_u1 Hc1_w1
    ihave Hw2_pf := wp_scope_branch2 (hlc := hlc) (GF := GF) mid γ_u γ_c1 γ_c2 γ_sum $$
      Hcinv Ho_u2 Hc2_w2
    iapply (wp_scope2_ok mutexScopeMagicSpecs scopeMutexLinkedProg.fnEnv γt
        (LLBCSharp.toSymbolicTy scopeEnv1Ty).hasMutBorrows
        (LLBCSharp.toSymbolicTy scopeEnv2Ty).hasMutBorrows
        "scope_worker1" "scope_worker2" scopeWorker1Sem scopeWorker2Sem
        (.pair (.lit (.int 10)) (.pair (.lit (.int 20)) (.adt "Mutex" (.nat mid))))
        (.pair (.lit (.int 10)) (.adt "Mutex" (.nat mid)))
        (fun (r, hvs) => iprop(⌜r = .lit (.int 1) ∧ hvs = [.lit (.int 30)]⌝ ∗
          CancelableInvariant.own γ_u (1 : Qp).half ∗
          (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int))))
        (fun (r, hvs) => iprop(⌜r = .lit (.int 2) ∧ hvs = []⌝ ∗
          CancelableInvariant.own γ_u (1 : Qp).half ∗
          (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int))))
        scopeMutexLinkedProg_fnEnv_w1 scopeMutexLinkedProg_fnEnv_w2) $$ Hw1_pf Hw2_pf

private noncomputable def scopeMutexMSpecsFor {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS .hasLC GF] (instSS : SpawnScopeGpreS GF) :
    LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF SpecE :=
  letI : AtomicMutexGpreS GF := instSS.toAtomicMutexGpreS
  letI : LLBC.Iris.LLBCGS .hasLC GF := lpLLBCGS scopeMutexLinkedProg
  spawnScopeMSpecsWith mutexScopeMagicSpecs scopeMutexLinkedProg.fnEnv

private theorem scopeMutex_extern_sound {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS .hasLC GF] (instSS : SpawnScopeGpreS GF)
    (hadt_mutex :
      let _ : AtomicMutexGpreS GF := instSS.toAtomicMutexGpreS
      LLBC.Iris.evalAdtSpecSem (scopeMutexLinkedProg.adtEnv (hlc := .hasLC) (GF := GF))
          (mutexSpec .int) =
        mutexSemAdtEntry .int
          (LLBC.Iris.evalTySem (scopeMutexLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) .int)) :
    ∀ ef ∈ scopeMutexLinkedProg.externFuns,
      ExternFnBodySound .NotStuck (scopeMutexMSpecsFor instSS) scopeMutexLinkedProg ef := by
  letI : SpawnScopeGpreS GF := instSS
  letI : AtomicMutexGpreS GF := instSS.toAtomicMutexGpreS
  letI : LLBC.Iris.LLBCGS .hasLC GF := lpLLBCGS scopeMutexLinkedProg
  intro ef hef
  extern_mem_cases
  · exact scope2_sound_with mutexScopeMagicSpecs (lp := scopeMutexLinkedProg)
      (r_env := 0) (cb1Name := "scope_worker1") (cb2Name := "scope_worker2")
      (τ_Env1 := scopeEnv1Ty) (τ_Env2 := scopeEnv2Ty) (τ_R1 := .int) (τ_R2 := .int)
      (name := "scope_workers")
      (cb1_sem := scopeWorker1Sem) (cb2_sem := scopeWorker2Sem)
      (hfind_sem := rfl) (hcb1_fd := rfl) (hcb2_fd := rfl)
      (hcb1_sem := rfl) (hcb2_sem := rfl)
      (hsig1_eq := rfl) (hsig2_eq := rfl)
      (hret1_nb := by decide) (hret2_nb := by decide)
      (henv1_send := by decide) (henv2_send := by decide)
      (hret1_send := by decide) (hret2_send := by decide)
  · exact mutexNewInt_sound (lp := scopeMutexLinkedProg) (name := "mutex_new") hadt_mutex rfl
  · exact mutexIntoInnerInt_sound (lp := scopeMutexLinkedProg) (name := "mutex_into_inner")
      hadt_mutex rfl
  · exact mutexWithLockInt_lockInv_sound (lp := scopeMutexLinkedProg)
      (cbName := "bump_locked") (name := "mutex_with_lock_bump")
      (cb_sem := LLBCSharp.wrapFnToSem
        (LLBCSharp.toSymbolicFunDecl UnsafeAtomicAndMutex.bumpLockedDecl)
        UnsafeAtomicAndMutex.bump_locked)
      (hcb_fd := rfl) (hcb_sem := rfl) (hadt_mutex := hadt_mutex) (hfind := rfl)

/-- End-to-end PL adequacy for `thread::scope` sharing `&'env Int`, `&'env mut Int`, and
    `&'env Mutex<Int>` (`scope_mutex_main`). -/
theorem scope_mutex_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "scope_mutex_main" [])
      (initPLProgRtState scopeMutexLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hSS : Nonempty (SpawnScopeGpreS SpawnScopeS) := ⟨instSpawnScopeGpreS_SpawnScopeS⟩
  let instSS : SpawnScopeGpreS SpawnScopeS := chosenSpawnScopeGpreS SpawnScopeS hSS
  letI : SpawnScopeGpreS SpawnScopeS := instSS
  refine pl_adequate_lit_of_linkedProg_wp_gen'
    (GF := SpawnScopeS) (lp := scopeMutexLinkedProg) (sig := scopeMutexMainDecl.sig)
    (l := .unit)
    (by decide)
    (fun ef hef => by
      extern_mem_cases
      · exact scope2Extern_wf 0 "scope_worker1" "scope_worker2" scopeEnv1Ty scopeEnv2Ty .int .int
          "scope_workers"
      · exact mutexNewExtern_wf .int
      · exact mutexIntoInnerExtern_wf .int
      · exact UnsafeAtomicAndMutex.mutexWithLockExtern_wf .int .int .int
          "bump_locked" "mutex_with_lock_bump" _ List.not_mem_nil List.nodup_nil)
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, bump_locked_scope_borrowChecksSem⟩
      · exact ⟨_, rfl, scope_worker1_borrowChecksSem⟩
      · exact ⟨_, rfl, scope_worker2_borrowChecksSem⟩
      · exact ⟨_, rfl, scope_mutex_main_borrowChecksSem⟩)
    (fun {inst} => @scopeMutexMSpecsFor SpawnScopeS inst instSS)
    (fun {inst} => by
      refine @scopeMutex_extern_sound SpawnScopeS inst instSS ?_
      change LLBC.Iris.evalAdtSpecSem (dynSpawnScopeAdtEnv (hlc := .hasLC) (GF := SpawnScopeS))
          (mutexSpec .int) =
        @mutexSemAdtEntry .hasLC SpawnScopeS _ instSS.toAtomicMutexGpreS .int
          (LLBC.Iris.evalTySem (dynSpawnScopeAdtEnv (hlc := .hasLC) (GF := SpawnScopeS)) .int)
      rw [dynSpawnScopeAdtEnv_eq hSS]
      exact @evalAdtSpecSem_ss_mutex .hasLC SpawnScopeS _ instSS .int)
    rfl rfl (by decide) (f_sem := scopeMutexMainSem) rfl
    (fun {inst} γt => by
      letI : AtomicMutexGpreS SpawnScopeS := instSS.toAtomicMutexGpreS
      exact @wp_scope_mutex_main .hasLC SpawnScopeS inst instSS γt)

end ClientsAndAdequacy

/-- Printable summary of all verified LLBC and PL programs in `UnsafeSpawnAndScope`. -/
def example_unsafe_spawn_and_scope : IO Unit := do
  IO.println "=== unsafe_spawn_and_scope (spawn, JoinHandle<T>, thread::scope) ==="
  IO.println ("Detached spawn (LLBC):\n" ++ LLBC.Prog.toStr [detachedWorkerDecl, detachedMainDecl])
  IO.println ("Detached spawn (PL):\n" ++
    PL.Prog.toStr (PL.compileProg [detachedWorkerDecl, detachedMainDecl] ++ detachedExternFuns.map (·.plDecl)))
  IO.println ("JoinHandle<Int> (LLBC):\n" ++ LLBC.Prog.toStr [joinableMainDecl])
  IO.println ("JoinHandle<Int> (PL):\n" ++
    PL.Prog.toStr (PL.compileProg [joinableMainDecl] ++ joinableExternFuns.map (·.plDecl)))
  IO.println ("thread::scope + Mutex<Int> (LLBC):\n" ++
    LLBC.Prog.toStr [UnsafeAtomicAndMutex.bumpLockedDecl, scopeWorker1Decl, scopeWorker2Decl, scopeMutexMainDecl])
  IO.println ("thread::scope + Mutex<Int> (PL):\n" ++
    PL.Prog.toStr
      (PL.compileProg [UnsafeAtomicAndMutex.bumpLockedDecl, scopeWorker1Decl, scopeWorker2Decl, scopeMutexMainDecl] ++
        scopeMutexExternFuns.map (·.plDecl)))

end LeanDev.LLBC.UnsafeSpawnAndScope
