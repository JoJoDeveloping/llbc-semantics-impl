import LeanDev.LinkedProg
import LeanDev.LLBCSharp.SpecE
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.UnsafeAutomationProj

/-!
# Reusable `spawn`, `JoinHandle<T>`, and `thread::scope` Ghost State, ADT, & Specs (`SpawnSpecs`)

Standalone, `Mutex`-independent specification library for Rust-style `JoinHandle<T>`,
`spawn` (detached & joinable), and `thread::scope` (`scope2`):

1. **Ghost State (`SpawnGpreS`, `SpawnS`)**:
   - `JRegF` (`Agree` on `(bi_chan, γ_chan)`), `ChanF` (`chanTok` + `chanPending`/`chanShot`),
     and `PanicF` (`panicTok`).
   - `class SpawnGpreS (GF : BundledGFunctors)` with only 3 fields (`jregElem`, `chanElem`,
     `panicElem`) so `UnsafeSpawnAndScope`, `UnsafeArc`, and `UnsafeMutexGuard` can all
     instantiate it independently of `Mutex<T>` or `GhostVar`.
2. **`JoinHandle<T>` Open `SemAdtEntry` (`joinHandleSpec`, `HasJoinHandleAdtEnv`)**:
   - Pure `JoinHandle<T>` `SemAdtEntry` (`isFreeze := true`, `Send`/`Sync` iff `τ.isSend`),
     standalone `joinHandleAdtEnv`, `HasJoinHandleAdtEnv`, and `joinHandleAdtEnvOrEmpty`.
3. **Channel Invariants, `joinToken`, `encodeTy`/`decodeTy` Codec, & Domain-Parametric `MagicSpecs`**:
   - `chanPhysInv`, `chanResInv`, `joinToken`, `scopeBranchITree`, `encodeTy`/`decodeTy` codec.
   - `joinHoare` / `joinMagicSpecs`, `spawnExtraSpecs`, `scopeExtraSpecs`, `spawnScopeExtra`,
     `Contractive` instances, and `HasJoinMagicSpecs` / `HasSpawnMagicSpecs` / `HasScopeMagicSpecs`
     for `MagicSpecs.ofDomainsFix`.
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

/-! ## Section 1: Standalone Ghost State (`SpawnGpreS`, `SpawnS`) -/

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

/-- Standalone pre-initialization ghost-state class for `JoinHandle<T>`, `spawn`, and
    `thread::scope` (3 fields: `JRegF`, `ChanF`, `PanicF`). -/
class SpawnGpreS (GF : BundledGFunctors) where
  jregElem : ElemG GF JRegF
  chanElem : ElemG GF ChanF
  panicElem : ElemG GF PanicF

attribute [reducible, instance] SpawnGpreS.jregElem SpawnGpreS.chanElem SpawnGpreS.panicElem

/-- Minimal standalone `BundledGFunctors` extending `LLBC` base functors (slots `0..12`) with
    `JRegF` (`13`), `ChanF` (`14`), and `PanicF` (`15`). -/
def SpawnS : BundledGFunctors :=
  extendLLBCS [⟨JRegF⟩, ⟨ChanF⟩, ⟨PanicF⟩]

instance instLLBCBaseGpreS_SpawnS : LLBC.Iris.LLBCBaseGpreS .hasLC SpawnS :=
  instLLBCBaseGpreS_extendLLBCS _

instance instSpawnGpreS_SpawnS : SpawnGpreS SpawnS where
  jregElem := ⟨13, rfl⟩
  chanElem := ⟨14, rfl⟩
  panicElem := ⟨15, rfl⟩

end GhostFunctors

section SpawnTokens

variable {GF : BundledGFunctors} [S : SpawnGpreS GF]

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

/-- Exclusive channel-completion token transferred from `chanResInv` to `chanPhysInv`. -/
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

end SpawnTokens

/-! ## Section 2: `JoinHandle<T>` (`SemAdtEntry`, `HasJoinHandleAdtEnv`, `joinHandleAdtEnv`) -/

section JoinHandleAdt

/-- `LLBC.AdtSpec` for `JoinHandle<T>`: 1-cell `Freeze` wrapper with `Nat` model (`jid`),
    `isSend := τ.isSend`, `isSync := τ.isSend`. -/
@[reducible] def joinHandleSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "JoinHandle" (.cons τ .nil) 0 .nat
    { isFreeze := Bool.true, isSend := τ.isSend, isSync := τ.isSend }

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnGpreS GF]

local instance instInvGS_jhadt : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS

theorem half_add_half_eq_half_one :
    ((1 : Qp).half).half + ((1 : Qp).half).half = (1 : Qp).half :=
  Qp.half_add_half (1 : Qp).half

theorem half_half_eq_half_of_add (p q : Qp) :
    (p + q).half = p.half + q.half := by
  apply Subtype.ext
  simp only [Qp.val_half, Qp.val_add]
  grind

/-- Owned representation of `JoinHandle<T>`. -/
def joinHandleAdtOwn (τ : LLBC.Ty) (_γt : LLBC.ThreadId)
    (mv aux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF :=
  match mv, aux with
  | .nat jid, .prod (.nat bi_chan) (.nat γ_chan) =>
    iprop(⌜vs = [.ptr ⟨bi_chan, 0⟩]⌝ ∗
      jregTok jid bi_chan γ_chan ∗
      (bi_chan ↦sz{.own 1} (1 + τ.sizeof)) ∗
      CancelableInvariant.own γ_chan (1 : Qp).half)
  | _, _ => iprop(False)

/-- Shared representation of `JoinHandle<T>` at fraction `q`. -/
def joinHandleAdtShr (τ : LLBC.Ty) (_γt : LLBC.ThreadId) (q : Qp) (a : PL.Addr)
    (mv aux : LLBC.ModelVal) : IProp GF :=
  match mv, aux with
  | .nat jid, .prod (.nat bi_chan) (.nat γ_chan) =>
    iprop(
      (a ↦slice{.own q} [.ptr ⟨bi_chan, 0⟩]) ∗
      jregTok jid bi_chan γ_chan ∗
      (bi_chan ↦sz{.own q} (1 + τ.sizeof)) ∗
      CancelableInvariant.own γ_chan q.half)
  | _, _ => iprop(False)

/-- `MSpecs`-independent `SemAdtEntry` for `JoinHandle<T>`:
    - `adtOwn`: `Timeless`, `γt`-independent (`Send` by `rfl`), owns `jregTok`,
      `bi_chan ↦sz{.own 1} (1 + τ.sizeof)`, and `cinv.own γ_chan (1 : Qp).half`.
    - `adtShr`: `γt`-independent (`Sync` by `rfl`), splits `a ↦slice{.own q}`,
      `bi_chan ↦sz{.own q}`, and `cinv.own γ_chan q.half` across shared references. -/
def joinHandleSemAdtEntry (τ : LLBC.Ty) :
    LLBC.Iris.SemAdtEntry hlc GF (joinHandleSpec τ) where
  adtOwn := joinHandleAdtOwn τ
  adtShr := joinHandleAdtShr τ
  timeless_own _ mv aux _ := by
    unfold joinHandleAdtOwn
    cases mv with
    | nat _ =>
      cases aux with
      | prod a b => cases a <;> cases b <;> infer_instance
      | _ => infer_instance
    | _ => infer_instance
  fractional_shr _ a mv aux := by
    unfold joinHandleAdtShr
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
    unfold joinHandleAdtOwn joinHandleAdtShr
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
    unfold joinHandleAdtOwn joinHandleAdtShr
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

/-- Standalone open `SemAdtEnv` handling `JoinHandle<T>`. -/
def joinHandleAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnGpreS GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  fun s args =>
    match s.typeArgs, args with
    | .cons τ .nil, [(τ', _)] =>
      if h : s = joinHandleSpec τ ∧ τ' = τ then
        h.1 ▸ joinHandleSemAdtEntry τ
      else LLBC.Iris.SemAdtEntry.empty s
    | _, _ => LLBC.Iris.SemAdtEntry.empty s

/-- Extensible predicate stating `adtEnv` handles `joinHandleSpec τ` via `joinHandleSemAdtEntry τ`. -/
def HasJoinHandleAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnGpreS GF]
    (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  ∀ (τ : LLBC.Ty),
    LLBC.Iris.evalAdtSpecSem adtEnv (joinHandleSpec τ) = joinHandleSemAdtEntry τ

theorem joinHandleAdtEnv_hasJoinHandleAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnGpreS GF] :
    HasJoinHandleAdtEnv (joinHandleAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
    joinHandleSpec, joinHandleAdtEnv]
  exact (dite_eq_left_of_eq_true (eq_true (And.intro rfl rfl : _ ∧ τ = τ))).trans rfl

theorem joinHandleAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (joinHandleAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries joinHandleAdtEnv

/-- Canonical `SpawnGpreS GF` picked from `Nonempty (SpawnGpreS GF)`. -/
@[instance_reducible]
noncomputable def chosenSpawnGpreS (GF : BundledGFunctors)
    (h : Nonempty (SpawnGpreS GF)) : SpawnGpreS GF :=
  Classical.choice h

/-- Adapter lifting `joinHandleAdtEnv` to `∀ {hlc} {GF} [LLBCBaseGS hlc GF], SemAdtEnv hlc GF`. -/
noncomputable def joinHandleAdtEnvOrEmpty {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (SpawnGpreS GF)) (Classical.propDecidable _)
    (fun h => @joinHandleAdtEnv hlc GF _ (chosenSpawnGpreS GF h))
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem joinHandleAdtEnvOrEmpty_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (joinHandleAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  unfold joinHandleAdtEnvOrEmpty
  by_cases h : Nonempty (SpawnGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @joinHandleAdtEnv_wf hlc GF _ (chosenSpawnGpreS GF h)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem joinHandleAdtEnvOrEmpty_hasJoinHandleAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (SpawnGpreS GF)) :
    letI : SpawnGpreS GF := chosenSpawnGpreS GF h
    HasJoinHandleAdtEnv (joinHandleAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  intro τ
  unfold joinHandleAdtEnvOrEmpty
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact @joinHandleAdtEnv_hasJoinHandleAdtEnv hlc GF _ (chosenSpawnGpreS GF h) τ

end JoinHandleAdt

/-! ## Section 3: Channel Invariants, `joinToken`, Codec, & Domain-Parametric `MagicSpecs` -/

section ChannelInvariantsAndSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  [invGS : InvGS_gen hlc GF] [SpawnGpreS GF]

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
    Stores `cinv ((chanN .@ γ_ch) .@ 0)`, `cinv ((chanN .@ γ_ch) .@ 1)`, `⌜τ.isSend = true⌝`,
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

/-- `HoareMagicSpec` for joining a `JoinHandle<T>` (`jid`). -/
def joinHoare (jid : Nat) (τ : LLBC.Ty) (τ_D : LLBC.DataTy) (dom op : String)
    (args : List LLBC.DataVal) (extra : Option (Qp × LLBC.Val)) :
    HoareMagicSpec GF SpecE ⟨dom, op, args, extra, .optData τ_D⟩ where
  Idx := Option LLBC.DataVal → IProp GF
  Pre Φ_child := iprop(⌜LLBC.eraseTyDataLLBC τ = τ_D⌝ ∗ joinToken jid τ Φ_child)
  Post Φ_child opt_r := Φ_child (opt_r.map (LLBC.toDataValD τ_D))

/-- `ContSpec` wrapper for `joinHoare`. -/
def joinContSpec (jid : Nat) (τ : LLBC.Ty) (τ_D : LLBC.DataTy) (op : String)
    (args : List LLBC.DataVal) (extra : Option (Qp × LLBC.Val)) :
    ContSpec GF SpecE ⟨"join", op, args, extra, .optData τ_D⟩ :=
  hoareToContSpec (joinHoare jid τ τ_D "join" op args extra)

def joinMagicSpecsTbl : ∀ c : SpecCall, ContSpec GF SpecE c
  | ⟨"join", op, [.adt nm (.nat jid), encτ], none, .optData τ_D⟩ =>
    condContSpec (op = "join" ∧ nm = "JoinHandle") <|
      optContSpec (decodeTy encτ) fun τ =>
        joinContSpec jid τ τ_D op [.adt nm (.nat jid), encτ] none
  | _ => contSpecEmpty _

/-- Non-recursive `join` domain spec (`MagicSpecs GF SpecE`) for `"join"` / `"join"`. -/
def joinMagicSpecs : MagicSpecs GF SpecE :=
  magicSpecsOfCont joinMagicSpecsTbl

theorem joinMagicSpecs_run (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) :
    (joinMagicSpecs (hlc := hlc) (GF := GF)).run c M Ψ = (joinMagicSpecsTbl c).run M Ψ := rfl

/-- ITree wrapper for a single scoped-thread callback `cb_sem`:
    calls `cb_sem [hv_env]` and, if `hasMut = true`, eagerly invokes the `'r_env` backward closure. -/
def scopeBranchITree (hasMut : Bool) (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal) :
    ITree (BaseE ⊕ₑ SpecE) (LLBC.DataVal × List LLBC.DataVal) :=
  ITree.bind (cb_sem [hv_env]) fun
    | .inl (r, backs) =>
      if hasMut then
        match backs with
        | [back] => ITree.bind (back []) fun retHVs => .ret (r, retHVs)
        | _ => ITree.ub
      else
        .ret (r, [])
    | .inr _ => ITree.unwind

def spawnDetachedContSpec (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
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

def spawnJoinableContSpec (τ_R : LLBC.Ty) (aname : String)
    (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (self : ThreadMagicSpecs GF SpecE) (dom op : String) (args : List LLBC.DataVal)
    (extra : Option (Qp × LLBC.Val)) :
    ContSpec GF SpecE ⟨dom, op, args, extra, .data (.adt aname .nat)⟩ where
  run M Ψ :=
    iprop(|={M}=> ∃ (Φ_child : Option LLBC.DataVal → IProp GF),
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (self γt_child) ⊤ (Φ_child none) (cb_sem [hv_env])
          (fun
            | .inl (r_hv, _) => Φ_child (some r_hv)
            | .inr _         => Φ_child none)) ∗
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

theorem wand_and_l_iprop {PROP : Type} [BI PROP] {A B C : PROP} :
    ⊢ (A -∗ C) -∗ (A ∧ B) -∗ C :=
  BI.wand_intro (sep_elim_right.trans (BI.wand_intro
    ((BI.sep_mono_right BI.and_elim_l).trans (BI.wand_elim .rfl))))

theorem wand_and_r_iprop {PROP : Type} [BI PROP] {A B C : PROP} :
    ⊢ (B -∗ C) -∗ (A ∧ B) -∗ C :=
  BI.wand_intro (sep_elim_right.trans (BI.wand_intro
    ((BI.sep_mono_right BI.and_elim_r).trans (BI.wand_elim .rfl))))

def scope2ContSpec (hm1 hm2 : Bool) (cb1_sem cb2_sem : LLBCSharp.FnSem SpecE)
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
  wand_fupd M _ _ := by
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

def spawnContTbl (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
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

def scopeContTbl (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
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

def spawnExtraSpecs (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
    MagicSpecs GF SpecE :=
  magicSpecsOfCont (spawnContTbl fnEnv self)

def scopeExtraSpecs (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
    MagicSpecs GF SpecE :=
  magicSpecsOfCont (scopeContTbl fnEnv self)

theorem spawnExtraSpecs_run (fnEnv : LLBCSharp.FnEnv SpecE)
    (self : ThreadMagicSpecs GF SpecE) (c : SpecCall) (M : CoPset)
    (Ψ : c.ret.TypeOf → IProp GF) :
    (spawnExtraSpecs (hlc := hlc) (GF := GF) fnEnv self).run c M Ψ =
      (spawnContTbl fnEnv self c).run M Ψ := rfl

omit [LLBC.Iris.LLBCGS hlc GF] [SpawnGpreS GF] in
theorem scopeExtraSpecs_run (fnEnv : LLBCSharp.FnEnv SpecE)
    (self : ThreadMagicSpecs GF SpecE) (c : SpecCall) (M : CoPset)
    (Ψ : c.ret.TypeOf → IProp GF) :
    (scopeExtraSpecs (hlc := hlc) (GF := GF) fnEnv self).run c M Ψ =
      (scopeContTbl fnEnv self c).run M Ψ := rfl

theorem spawnExtraSpecs_distLater_dist (fnEnv : LLBCSharp.FnEnv SpecE)
    {n : Nat} {x y : ThreadMagicSpecs GF SpecE} (h : OFE.DistLater n x y)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) :
    (spawnExtraSpecs (hlc := hlc) (GF := GF) fnEnv x).run c M Ψ ≡{n}≡
      (spawnExtraSpecs (hlc := hlc) (GF := GF) fnEnv y).run c M Ψ := by
  rw [spawnExtraSpecs_run, spawnExtraSpecs_run]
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
                      (fun | .inl (r_hv, _) => Φ_child (some r_hv) | .inr _ => Φ_child none)).distLater_dist h
              | _ => dsimp only; exact .rfl
            | _ => dsimp only; exact .rfl
          · dsimp only; exact .rfl
        · simp only [hcond, ↓reduceIte]; exact .rfl
      | _ => dsimp only; exact .rfl
    | _ => dsimp only; exact .rfl
  | _ => dsimp only; exact .rfl

omit [LLBC.Iris.LLBCGS hlc GF] [SpawnGpreS GF] in
theorem scopeExtraSpecs_distLater_dist (fnEnv : LLBCSharp.FnEnv SpecE)
    {n : Nat} {x y : ThreadMagicSpecs GF SpecE} (h : OFE.DistLater n x y)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) :
    (scopeExtraSpecs (hlc := hlc) (GF := GF) fnEnv x).run c M Ψ ≡{n}≡
      (scopeExtraSpecs (hlc := hlc) (GF := GF) fnEnv y).run c M Ψ := by
  rw [scopeExtraSpecs_run, scopeExtraSpecs_run]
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

/-- Contractive `extra` for clients that only use the `"spawn"` domain. -/
instance instContractiveSpawnExtra (fnEnv : LLBCSharp.FnEnv SpecE) :
    OFE.Contractive (fun (self : ThreadMagicSpecs GF SpecE) (_ : LLBC.ThreadId) (dom : String) =>
      if dom = "spawn" then spawnExtraSpecs (hlc := hlc) (GF := GF) fnEnv self
      else MagicSpecs.empty) where
  distLater_dist {_ _ _} h _ dom c M Ψ := by
    by_cases hsp : dom = "spawn"
    · simp only [hsp, ↓reduceIte]
      exact spawnExtraSpecs_distLater_dist fnEnv h c M Ψ
    · simp only [hsp, ↓reduceIte]; exact .rfl

/-- Contractive `extra` for clients that only use the `"scope"` domain. -/
instance instContractiveScopeExtra (fnEnv : LLBCSharp.FnEnv SpecE) :
    OFE.Contractive (fun (self : ThreadMagicSpecs GF SpecE) (_ : LLBC.ThreadId) (dom : String) =>
      if dom = "scope" then scopeExtraSpecs (hlc := hlc) (GF := GF) fnEnv self
      else MagicSpecs.empty) where
  distLater_dist {_ _ _} h _ dom c M Ψ := by
    by_cases hsc : dom = "scope"
    · simp only [hsc, ↓reduceIte]
      exact scopeExtraSpecs_distLater_dist fnEnv h c M Ψ
    · simp only [hsc, ↓reduceIte]; exact .rfl

/-- Recursive `extra` domains (`"spawn"`, `"scope"`) for `MagicSpecs.ofDomainsFix`. -/
def spawnScopeExtra (fnEnv : LLBCSharp.FnEnv SpecE) :
    ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun self _ dom =>
    if dom = "spawn" then spawnExtraSpecs fnEnv self
    else if dom = "scope" then scopeExtraSpecs fnEnv self
    else MagicSpecs.empty

instance instContractiveSpawnScopeExtra (fnEnv : LLBCSharp.FnEnv SpecE) :
    OFE.Contractive (spawnScopeExtra (hlc := hlc) (GF := GF) fnEnv) where
  distLater_dist {_ _ _} h _ dom c M Ψ := by
    dsimp only [spawnScopeExtra]
    by_cases hsp : dom = "spawn"
    · simp only [hsp, ↓reduceIte]
      exact spawnExtraSpecs_distLater_dist fnEnv h c M Ψ
    · by_cases hsc : dom = "scope"
      · simp only [eq_false hsp, eq_true hsc, ↓reduceIte]
        exact scopeExtraSpecs_distLater_dist fnEnv h c M Ψ
      · simp only [eq_false hsp, eq_false hsc, ↓reduceIte]; exact .rfl

end ChannelInvariantsAndSpecs

/-! ### Domain-Parametric Soundness Predicates (`HasJoinMagicSpecs`, `HasSpawnMagicSpecs`, `HasScopeMagicSpecs`) -/

section MagicSpecsPredicates

/-- Domain-parametric predicate asserting that `MSpecs` interprets `"join"` via `joinMagicSpecs`. -/
def HasJoinMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [InvGS_gen hlc GF] [SpawnGpreS GF]
    (MSpecs : ThreadMagicSpecs GF SpecE) : Prop :=
  ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "join" →
    (MSpecs γt).run c M Ψ ⊢ (joinMagicSpecs (hlc := hlc) (GF := GF)).run c M Ψ

/-- Domain-parametric predicate asserting that `MSpecs` interprets `"spawn"` via `spawnExtraSpecs fnEnv MSpecs`. -/
def HasSpawnMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [InvGS_gen hlc GF] [SpawnGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (MSpecs : ThreadMagicSpecs GF SpecE) : Prop :=
  ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "spawn" →
    (MSpecs γt).run c M Ψ ⊢ (spawnExtraSpecs (hlc := hlc) (GF := GF) fnEnv MSpecs).run c M Ψ

/-- Domain-parametric predicate asserting that `MSpecs` interprets `"scope"` via `scopeExtraSpecs fnEnv MSpecs`. -/
def HasScopeMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (MSpecs : ThreadMagicSpecs GF SpecE) : Prop :=
  ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "scope" →
    (MSpecs γt).run c M Ψ ⊢ (scopeExtraSpecs (hlc := hlc) (GF := GF) fnEnv MSpecs).run c M Ψ

theorem hasJoinMagicSpecs_ofDomainsFix {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [InvGS_gen hlc GF] [SpawnGpreS GF]
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra]
    (h_base : ∀ γt, base γt "join" = joinMagicSpecs)
    (h_extra : ∀ self γt, extra self γt "join" = MagicSpecs.empty) :
    HasJoinMagicSpecs (MagicSpecs.ofDomainsFix base extra) := by
  intro γt c M Ψ hc
  have h := ofDomainsFix_base_only base extra γt c M Ψ (by
    rw [hc, h_extra, MagicSpecs.empty_run])
  rwa [hc, h_base γt] at h

theorem hasSpawnMagicSpecs_ofDomainsFix {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [InvGS_gen hlc GF] [SpawnGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE)
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra]
    (h_base : ∀ γt, base γt "spawn" = MagicSpecs.empty)
    (h_extra : ∀ self γt, extra self γt "spawn" = spawnExtraSpecs fnEnv self) :
    HasSpawnMagicSpecs fnEnv (MagicSpecs.ofDomainsFix base extra) := by
  intro γt c M Ψ hc
  have h := ofDomainsFix_extra_only base extra γt c M Ψ (by
    rw [hc, h_base γt, MagicSpecs.empty_run])
  rwa [hc, h_extra] at h

theorem hasScopeMagicSpecs_ofDomainsFix {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE)
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra]
    (h_base : ∀ γt, base γt "scope" = MagicSpecs.empty)
    (h_extra : ∀ self γt, extra self γt "scope" = scopeExtraSpecs fnEnv self) :
    HasScopeMagicSpecs fnEnv (MagicSpecs.ofDomainsFix base extra) := by
  intro γt c M Ψ hc
  have h := ofDomainsFix_extra_only base extra γt c M Ψ (by
    rw [hc, h_base γt, MagicSpecs.empty_run])
  rwa [hc, h_extra] at h

theorem hasJoinMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    [invGS : InvGS_gen hlc GF] [SpawnGpreS GF]
    {inst₁ inst₂ : LLBC.Iris.LLBCGS hlc GF} (h : inst₁ = inst₂)
    {MSpecs : ThreadMagicSpecs GF SpecE} :
    @HasJoinMagicSpecs hlc GF inst₁ invGS _ MSpecs →
    @HasJoinMagicSpecs hlc GF inst₂ invGS _ MSpecs := by
  subst h; exact id

theorem hasSpawnMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    [invGS : InvGS_gen hlc GF] [SpawnGpreS GF]
    {inst₁ inst₂ : LLBC.Iris.LLBCGS hlc GF} (h : inst₁ = inst₂)
    {fnEnv : LLBCSharp.FnEnv SpecE} {MSpecs : ThreadMagicSpecs GF SpecE} :
    @HasSpawnMagicSpecs hlc GF inst₁ invGS _ fnEnv MSpecs →
    @HasSpawnMagicSpecs hlc GF inst₂ invGS _ fnEnv MSpecs := by
  subst h; exact id

theorem hasScopeMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    [invGS : InvGS_gen hlc GF]
    {inst₁ inst₂ : LLBC.Iris.LLBCGS hlc GF} (h : inst₁ = inst₂)
    {fnEnv : LLBCSharp.FnEnv SpecE} {MSpecs : ThreadMagicSpecs GF SpecE} :
    @HasScopeMagicSpecs hlc GF inst₁ invGS fnEnv MSpecs →
    @HasScopeMagicSpecs hlc GF inst₂ invGS fnEnv MSpecs := by
  subst h; exact id

end MagicSpecsPredicates

end LeanDev.LLBC.SpawnLib
