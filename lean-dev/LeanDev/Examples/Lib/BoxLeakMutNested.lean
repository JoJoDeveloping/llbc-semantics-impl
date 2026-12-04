/-
Copyright (c) 2026 Aeneas-Unsafe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanDev.LinkedProgNested
import LeanDev.Examples.Lib.BoxLeakMut

/-!
# `box_leak_mut` Stage 1b `ExternFunNested` Instance & Soundness

Bridges `LeanDev.LLBC.BoxLeakMutLib.boxLeakMut_funSpecBodyNested` onto `LinkedProgNested`
(`boxLeakMutExternNested`, `boxLeakMutExternNested_wellFormed`, `boxLeakMutExternNested_sound`),
keeping `LeanDev/LinkedProgNested.lean` independent of `LeanDev/Examples/`.
-/

namespace LeanDev

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode

/-- Stage 1b `ExternFunNested` instance for `box_leak_mut<'b, 'a>`. -/
def boxLeakMutExternNested (Eff : LeanDev.ITree.Effect := LLBCSharp.SpecE) : ExternFunNested Eff :=
  ExternFunNested.ofFnLeanNested LLBC.BoxLeakMutLib.boxLeakMutSig
    LLBC.BoxLeakMutLib.boxLeakMutPLDecl LLBC.BoxLeakMutLib.boxLeakMutCore

theorem boxLeakMutExternNested_wellFormed {Eff : LeanDev.ITree.Effect} :
    (boxLeakMutExternNested Eff).WellFormed :=
  ⟨LLBC.BoxLeakMutLib.boxLeakMut_wellFormed.1,
    LLBC.BoxLeakMutLib.boxLeakMut_wellFormed.2,
    by
      rw [show (boxLeakMutExternNested Eff).toSymbolicStub =
          { LLBC.BoxLeakMutLib.boxLeakMutSig.toSymbolicStub with remSlotTys := [] } from rfl]
      decide⟩

/-- Direct discharge of `ExternFnBodySoundNested` for `boxLeakMutExternNested` via
    `BoxLeakMutLib.boxLeakMut_funSpecBodyNested`. -/
theorem boxLeakMutExternNested_sound {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff) (lp : LinkedProgNested Eff)
    (hfind_sem : lp.fnEnv "box_leak_mut" = some (boxLeakMutExternNested Eff).fSem) :
    ExternFnBodySoundNested st MSpecs lp (boxLeakMutExternNested Eff) := by
  intro γt E _ i hi_fn hi_fd
  dsimp only [boxLeakMutExternNested, ExternFunNested.ofFnLeanNested] at hfind_sem ⊢
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  iintro _ _ Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hlen_p, %hlen_l, %hcallerEnv⟩
    Hret_sz Hret_sl Hblocks
  iapply (LLBC.BoxLeakMutLib.boxLeakMut_funSpecBodyNested st γt E
    hfind_sem i hi_fn hi_fd calleeEnv paramBlocks localBlocks' retBlock
    hlen_p hlen_l hcallerEnv) $$ Hpre Hret_sz Hret_sl Hblocks

end LeanDev
