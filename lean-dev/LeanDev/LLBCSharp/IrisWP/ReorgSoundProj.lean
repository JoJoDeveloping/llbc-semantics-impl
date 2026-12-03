import LeanDev.LLBCSharp.IrisWP.OwnStateProj
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts
import LeanDev.LLBCSharp.IrisWP.ITreeSemRules
import LeanDev.LLBCSharp.StateWF.SemanticsLoanShr

/-!
# Reorganization Soundness Helpers for Symbolic Projectors (`ReorgSoundProj`)

Companion module to `ReorgSound.lean` containing:
1. `UnshareSymRel` frame-transport lemmas (`symRawShrBagOf`, `OwnIdEntry`, `OwnAbsEntry`, `OwnAbsList`,
   `ValMatchesLLBCShr`).
2. `OwnValLoanFrac.lookup_update_acc_sym_disjoint` and `OwnValLoanFrac.end_top_loanShr_at_hole_sym`
   (symbol-linear version of `end_top_loanShr_at_hole` for `endSharedLoan_env_sound`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

section SymHelpers

theorem valContainsSymB_of_val_lookup {v u : Val} {vh : ValHole} {σ : SymId}
    (hlook : v.lookup vh = some u) (hc : valContainsSymB σ u = Bool.true) :
    valContainsSymB σ v = Bool.true := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_› (by simp [valContainsSymB, hc])

theorem valSymBLinear_lookup {v u : Val} {vh : ValHole}
    (hlin : valSymBLinear v = Bool.true) (hlook : v.lookup vh = some u) :
    valSymBLinear u = Bool.true := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hlin
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      cases hlook
      have hsub := of_decide_eq_true (ih ‹_›)
      dsimp only [valAllSymBs] at hsub
      first
      | exact decide_eq_true hsub
      | exact decide_eq_true (List.nodup_append.mp hsub).1
      | exact decide_eq_true (List.nodup_append.mp hsub).2.1

theorem valSymBLinear_pair_disjoint {a b : Val} (hlin : valSymBLinear (.pair a b) = Bool.true) :
    ∀ σ ∈ valAllSymBs b, σ ∉ valAllSymBs a := by
  have hnd := (List.nodup_append.mp (of_decide_eq_true hlin)).2.2
  intro σ hmb hma
  exact hnd σ hma σ hmb rfl

theorem valSymBLinear_pair_disjoint_sym {a b : Val}
    (hlin : valSymBLinear (.pair a b) = Bool.true) :
    ∀ σ ∈ valAllSymBs a, σ ∉ valAllSymBs b := by
  have hnd := (List.nodup_append.mp (of_decide_eq_true hlin)).2.2
  intro σ hma hmb
  exact hnd σ hma σ hmb rfl

end SymHelpers

section UnshareSymTransport

/-- `UnshareSymRel` preserves `shrOrig` for every `σ` already in `S_sym`'s domain, hence preserves
    `symRawShrBagOf`. -/
theorem symRawShrBagOf_of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym') :
    ∀ (xs : List SymId),
      (∀ σ ∈ xs, (S_sym σ).isSome = Bool.true) →
      symRawShrBagOf (GF := GF) γt S_sym xs ⊢ symRawShrBagOf γt S_sym' xs
  | [], _ => .rfl
  | σ :: xs, hdom => by
    have _ : (S_sym σ).isSome = Bool.true := hdom σ List.mem_cons_self
    have hdom_xs : ∀ σ' ∈ xs, (S_sym σ').isSome = Bool.true :=
      fun σ' h => hdom σ' (List.mem_cons_of_mem _ h)
    dsimp only [symRawShrBagOf]
    have hhead : (match S_sym σ with | some r => symRawShrTokBag (GF := GF) γt r.shrOrig | none => iprop(False)) ⊢
        (match S_sym' σ with | some r => symRawShrTokBag γt r.shrOrig | none => iprop(False)) := by
      cases hown : valContainsOwnedSymB σ v with
      | true =>
        obtain ⟨_, _, shr, h1, h2, _⟩ := hrel.1 σ hown
        rw [h1, h2]; exact .rfl
      | false =>
        rw [hrel.2 σ hown]
    exact BI.sep_mono hhead (symRawShrBagOf_of_unshareSymRel hrel xs hdom_xs)

theorem valContainsOwnedSymB_false_of_disjoint_valAllSymBs {σ : SymId} {w v : Val}
    (hdisj : ∀ s ∈ valAllSymBs w, s ∉ valAllSymBs v)
    (hc : valContainsSymB σ w = Bool.true) :
    valContainsOwnedSymB σ v = Bool.false := by
  by_cases ho : valContainsOwnedSymB σ v = Bool.true
  · exact False.elim (hdisj σ (mem_valAllSymBs_iff.mpr hc)
      (mem_valAllSymBs_iff.mpr (valContainsOwnedSymB_imp ho)))
  · exact Bool.eq_false_iff.mpr ho

theorem OwnValLoanFrac.of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {f_bor f_loan : FracMap} {w v : Val} {w_llbc : LLBC.Val} {hw : DataVal}
    {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym')
    (hdisj : ∀ σ ∈ valAllSymBs w, σ ∉ valAllSymBs v) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan w w_llbc hw S_sym ⊢
      OwnValLoanFrac γt L S ρ f_bor f_loan w w_llbc hw S_sym' :=
  (OwnValLoanFrac.congr_symCtx_of_symB fun σ hc =>
    (hrel.2 σ (valContainsOwnedSymB_false_of_disjoint_valAllSymBs hdisj hc)).symm).mp

theorem OwnIdEntry.of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym S_sym' : SymCtx} {ρ : DataEnv} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {id : Ident} {w v : Val}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym')
    (hdisj : ∀ σ ∈ valAllSymBs w, σ ∉ valAllSymBs v) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracsEnv loanFracsEnv id w ⊢
      OwnIdEntry γt L S S_sym' ρ uMap bMap fracsEnv loanFracsEnv id w := by
  iintro Hid
  icases (OwnIdEntry_equiv id w).mp $$ Hid with ⟨%v_llbc, %hv, %hp, Hpt, Hvf⟩
  iapply (OwnIdEntry_equiv id w).mpr
  iexists v_llbc, hv
  isplitl []; · ipureintro; exact hp
  iframe Hpt
  iapply (OwnValLoanFrac.of_unshareSymRel hrel hdisj) $$ Hvf

theorem ValMatchesLLBCShr.of_unshareSymRel {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {hlc : HasLC} {GF : BundledGFunctors} [instGS : LLBC.Iris.LLBCGS hlc GF]
    {w v : Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym')
    (hdisj : ∀ σ ∈ valAllSymBs w, σ ∉ valAllSymBs v)
    (hvm : ValMatchesLLBCShr L S ρ w u_pl hv S_sym) :
    ValMatchesLLBCShr L S ρ w u_pl hv S_sym' :=
  ValMatchesLLBCShr.congr_symCtx
    (fun σ hc => (hrel.2 σ (valContainsOwnedSymB_false_of_disjoint_valAllSymBs hdisj hc)).symm) hvm

theorem projShrAtom_of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym')
    (σ : SymId) (τ : Ty) (R : List RegionVar) :
    projShrAtom (GF := GF) γt S_sym σ τ R ⊣⊢ projShrAtom γt S_sym' σ τ R := by
  dsimp only [projShrAtom]
  cases hs : S_sym σ with
  | none =>
    have hs' : S_sym' σ = none := by
      cases ho : valContainsOwnedSymB σ v with
      | true =>
        obtain ⟨_, _, _, h1, _, _⟩ := hrel.1 σ ho
        rw [hs] at h1; cases h1
      | false => rw [hrel.2 σ ho, hs]
    rw [hs']; exact .rfl
  | some sr =>
    obtain ⟨sr', hs', _, heqv⟩ := hrel.projResShr_equiv σ τ sr hs
    rw [hs']; exact heqv

theorem projMutAtom_of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym')
    (σ : SymId) (τ : Ty) (R : List RegionVar) (dv : DataVal) :
    projMutAtom (GF := GF) γt S_sym σ τ R dv ⊣⊢ projMutAtom γt S_sym' σ τ R dv := by
  dsimp only [projMutAtom]
  cases hs : S_sym σ with
  | none =>
    have hs' : S_sym' σ = none := by
      cases ho : valContainsOwnedSymB σ v with
      | true =>
        obtain ⟨_, _, _, h1, _, _⟩ := hrel.1 σ ho
        rw [hs] at h1; cases h1
      | false => rw [hrel.2 σ ho, hs]
    rw [hs']; exact .rfl
  | some sr =>
    obtain ⟨sr', hs', _, heqv⟩ := hrel.projResMut_equiv σ τ sr dv hs
    rw [hs']; exact heqv

theorem absProjShrInputs_of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym') :
    ∀ ps : List AbsProj,
      absProjShrInputs (GF := GF) γt S_sym ps ⊣⊢ absProjShrInputs γt S_sym' ps
  | [] => .rfl
  | p :: ps => by
    have ih := absProjShrInputs_of_unshareSymRel (GF := GF) (γt := γt) hrel ps
    cases p with
    | projLoans σ τ R =>
      dsimp only [absProjShrInputs]
      exact BI.sep_congr (projShrAtom_of_unshareSymRel hrel σ τ R) ih
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [absProjShrInputs]; exact ih

theorem absProjShrOutputs_of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym') :
    ∀ ps : List AbsProj,
      absProjShrOutputs (GF := GF) γt S_sym ps ⊣⊢ absProjShrOutputs γt S_sym' ps
  | [] => .rfl
  | p :: ps => by
    have ih := absProjShrOutputs_of_unshareSymRel (GF := GF) (γt := γt) hrel ps
    cases p with
    | projBorrows σ τ R =>
      dsimp only [absProjShrOutputs]
      exact BI.sep_congr (projShrAtom_of_unshareSymRel hrel σ τ R) ih
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [absProjShrOutputs]; exact ih

theorem absProjMutInputs_of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym') :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absProjMutInputs (GF := GF) γt S_sym ps hvs ⊣⊢ absProjMutInputs γt S_sym' ps hvs
  | [], [] => .rfl
  | [], _ :: _ => .rfl
  | p :: ps, hvs => by
    cases p with
    | projLoans σ τ R =>
      dsimp only [absProjMutInputs]
      cases giveBackDataTy? R τ with
      | none => exact absProjMutInputs_of_unshareSymRel hrel ps hvs
      | some _ =>
        cases hvs with
        | nil => exact .rfl
        | cons dv hvs' =>
          exact BI.sep_congr (projMutAtom_of_unshareSymRel hrel σ τ R dv)
            (absProjMutInputs_of_unshareSymRel hrel ps hvs')
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [absProjMutInputs]; exact absProjMutInputs_of_unshareSymRel hrel ps hvs

theorem absProjMutOutputs_of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym') :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absProjMutOutputs (GF := GF) γt S_sym ps hvs ⊣⊢ absProjMutOutputs γt S_sym' ps hvs
  | [], [] => .rfl
  | [], _ :: _ => .rfl
  | p :: ps, hvs => by
    cases p with
    | projBorrows σ τ R =>
      dsimp only [absProjMutOutputs]
      cases giveBackDataTy? R τ with
      | none => exact absProjMutOutputs_of_unshareSymRel hrel ps hvs
      | some _ =>
        cases hvs with
        | nil => exact .rfl
        | cons dv hvs' =>
          exact BI.sep_congr (projMutAtom_of_unshareSymRel hrel σ τ R dv)
            (absProjMutOutputs_of_unshareSymRel hrel ps hvs')
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [absProjMutOutputs]; exact absProjMutOutputs_of_unshareSymRel hrel ps hvs

theorem absMutBorrowOutputsWithKP_of_kp_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S_sym S_sym' : SymCtx} {projs : List AbsProj}
    (hkp : ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ projs → S_sym' σ = S_sym σ) :
    ∀ (bs : List (Loan × Ty)) (hvs : List DataVal),
      absMutBorrowOutputsWithKP (GF := GF) γt L S_sym projs bs hvs ⊣⊢
        absMutBorrowOutputsWithKP γt L S_sym' projs bs hvs
  | [], [] => .rfl
  | [], _ :: _ => .rfl
  | _ :: _, [] => .rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    dsimp only [absMutBorrowOutputsWithKP]
    have ih := absMutBorrowOutputsWithKP_of_kp_eq (GF := GF) (γt := γt) (L := L) hkp rest hvs
    cases hpk : absProjKeyPresFor? ℓ projs with
    | none => exact BI.sep_congr .rfl ih
    | some p =>
      rcases p with ⟨σ_old, τ_kp⟩
      simp only [hkp ℓ σ_old τ_kp (absProjKeyPresFor?_mem hpk)]
      exact BI.sep_congr .rfl ih

theorem InterpAbs.of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym S_sym' : SymCtx} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    {v : Val}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym')
    (hkp : ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ A.projs → S_sym' σ = S_sym σ) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym' A v_back q_req rawHeld projShrHeld projMutHeld f_out := by
  dsimp only [InterpAbs]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi'
    ihave Hpsi := (absProjShrInputs_of_unshareSymRel hrel A.projs).mpr $$ Hpsi'
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    · iapply (absProjShrOutputs_of_unshareSymRel hrel A.projs).mp $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut' Hpm Hshr Hraw Hpsh Hpsi'
    ihave Hpmut := (absProjMutInputs_of_unshareSymRel hrel A.projs (loanHVs.drop A.numLoansMut)).mpr $$ Hpmut'
    ihave Hpsi := (absProjShrInputs_of_unshareSymRel hrel A.projs).mpr $$ Hpsi'
    imod Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi with
      ⟨%retHVs, %ls_out, %hret, HΨ, Hkp, Hpout, Hbag_out, Hpso⟩
    imodintro; iexists retHVs, ls_out
    isplitl []; · ipureintro; exact hret
    isplitl [HΨ]; · iexact HΨ
    isplitl [Hkp]; · iapply (absMutBorrowOutputsWithKP_of_kp_eq (γt := γt) hkp _ _).mp $$ Hkp
    isplitl [Hpout]; · iapply (absProjMutOutputs_of_unshareSymRel hrel A.projs (retHVs.drop A.numBorrowsMut)).mp $$ Hpout
    isplitl [Hbag_out]; · iexact Hbag_out
    · iapply (absProjShrOutputs_of_unshareSymRel hrel A.projs).mp $$ Hpso

theorem OwnAbsEntry.of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff} {q_req f_out : FracMap} {A : RegionAbs} {v : Val}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym')
    (hkp : ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ A.projs → S_sym' σ = S_sym σ) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym' ρ q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro ⟨Htri, Hrest⟩
  isplitl [Htri]; · iexact Htri
  icases Hrest with ⟨%v_back, %rawHeld, %projShrHeld, %projMutHeld, %hpure, Hraw, Hpsh, Hpm, Hi⟩
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact hpure
  iframe Hraw Hpsh Hpm
  iapply (InterpAbs.of_unshareSymRel hrel hkp) $$ Hi

theorem OwnAbsList.of_unshareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {v : Val}
    (hrel : UnshareSymRel instGS.adtEnv v S_sym S_sym')
    (hkp : ∀ A ∈ abs, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ A.projs → S_sym' σ = S_sym σ) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsList γt M L S S_sym' ρ fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {_ A} hget => ?_
  exact OwnAbsEntry.of_unshareSymRel hrel (hkp A (List.mem_of_getElem? hget))

end UnshareSymTransport

section EndTopLoanShrSym

/-- Variant of `OwnValLoanFrac.lookup_update_acc_sym` that only requires `S_sym' = S_sym`
    on `.symB` symbols of `v` *outside* the focused sub-value `u` (using `valSymBLinear v = true`). -/
theorem OwnValLoanFrac.lookup_update_acc_sym_disjoint {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v u : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : ValHole} {S_sym : SymCtx}
    (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl)
    (hlin : valSymBLinear v = Bool.true) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ∃ u_llbc hu fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          dataValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
        OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym ∗
        (∀ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : DataEnv) (S_sym' : SymCtx)
           w w_llbc hw fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
            (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ)) ∧
            (∀ σ, valContainsSymB σ v = Bool.true → valContainsSymB σ u = Bool.false →
              S_sym' σ = S_sym σ)⌝ -∗
          OwnValLoanFrac γt L' S' ρ' fb_w fl_w w w_llbc hw S_sym' -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              dataValUpdate? hv vh hw = some hv'⌝ ∗
            OwnValLoanFrac γt L' S' ρ' (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx)
              v' v_llbc' hv' S_sym') := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
    iintro Hv
    iexists v_llbc, hv, f_bor, FracMap.empty, f_loan, FracMap.empty
    isplitl []
    · ipureintro; refine ⟨rfl, rfl, by simp, by simp, fun ℓ hs => by simp at hs⟩
    isplitl [Hv]; · iexact Hv
    · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, _⟩ Hw
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      iexists w_llbc, hw
      isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      rw [FracMap.add_empty, FracMap.add_empty]; iexact Hw
  | step vh δ ih =>
    have hns_vh : vh.insideSharedValue = Bool.false := by
      cases δ <;> first | exact hnotShr | cases hnotShr
    cases hmid : v.lookup vh with
    | none =>
      exfalso; cases δ <;> simp only [Val.lookup, hmid] at hlook <;> cases hlook
    | some p =>
      have hlin_p := valSymBLinear_lookup hlin hmid
      have hlook_step : p.lookup (.step .here δ) = some u := by
        cases δ <;> simpa only [Val.lookup, hmid] using hlook
      iintro Hv
      icases (ih hmid hns_vh) $$ Hv with
        ⟨%p_llbc, %hp, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose₀⟩
      cases δ with
      | loanShr => cases hnotShr
      | fst =>
        simp only [Val.lookup] at hlook_step; cases p <;> try contradiction
        rename_i u₀ v₁; cases hlook_step
        dsimp only [OwnValLoanFrac]
        icases Hp with ⟨%u₀_llbc, %v₁_llbc, %hu₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp_pair, Hu₀, Hv₁⟩
        rcases hp_pair with ⟨rfl, rfl, rfl, rfl⟩
        icases OwnValLoanFrac.frac_loan_isSome_iff $$ Hv₁ with %hfl₁_dom
        iexists u₀_llbc, hu₀, fb₀, (FracMap.add fb₁ fb_ctx₀), fl₀, (FracMap.add fl₁ fl_ctx₀)
        isplitl []
        · ipureintro
          refine ⟨by simp [toLLBCValHole, LLBC.Val.lookup, toLLBCValStep, hplook],
            by simp [dataValLookup?, hhlook],
            by rw [hfbp, FracMap.add_assoc],
            by rw [hflp, FracMap.add_assoc], ?_⟩
          intro ℓ hs
          rw [FracMap.isSome_add, Bool.or_eq_true] at hs
          have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ) hmid
          simp only [Val.countLoanShr] at hle_p
          rcases hs with hs₁ | hs₀
          · rw [hfl₁_dom ℓ] at hs₁; have := val_countLoanShr_pos_iff.mp hs₁; omega
          · have hlt := hcnt₀ ℓ hs₀; simp only [Val.countLoanShr] at hlt; omega
        isplitl [Hu₀]; · iexact Hu₀
        · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hS_sym⟩ Hw
          have hL₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
            (hL ℓ (val_lookup_containsLoan hmid (by simp [Val.containsLoan, hc]))).symm
          have hS₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
            (hS ℓ (val_lookup_containsLoan hmid (by simp [Val.containsLoan, hc]))).symm
          have hsym₁ : ∀ σ, v₁.containsSym σ = Bool.true → ρ.lookup? (.sym σ) = ρ'.lookup? (.sym σ) :=
            fun σ hc => (hsym σ (val_lookup_containsSym hmid (by simp [Val.containsSym, hc]))).symm
          have hS_sym₁ : ∀ σ, valContainsSymB σ v₁ = Bool.true → S_sym σ = S_sym' σ := fun σ hc => by
            have hc_v : valContainsSymB σ v = Bool.true :=
              valContainsSymB_of_val_lookup hmid (by simp [valContainsSymB, hc])
            have hnot_u : valContainsSymB σ u = Bool.false := by
              by_cases hc_u : valContainsSymB σ u = Bool.true
              · exact False.elim ((valSymBLinear_pair_disjoint_sym hlin_p σ (mem_valAllSymBs_iff.mpr hc_u))
                  (mem_valAllSymBs_iff.mpr hc))
              · exact Bool.eq_false_iff.mpr hc_u
            exact (hS_sym σ hc_v hnot_u).symm
          ihave Hv₁' : OwnValLoanFrac (GF := GF) γt L' S' ρ' fb₁ fl₁ v₁ v₁_llbc hv₁ S_sym' $$ [Hv₁]
          · iapply (OwnValLoanFrac.congr_symCtx_of_symB hS_sym₁).mp
            iapply (OwnValLoanFrac.congr_LS hL₁ hS₁ hsym₁) $$ Hv₁
          have hS_sym_p : ∀ σ, valContainsSymB σ v = Bool.true →
              valContainsSymB σ (.pair u v₁) = Bool.false → S_sym' σ = S_sym σ :=
            fun σ hcv hcp => hS_sym σ hcv (by
              by_cases hcu : valContainsSymB σ u = Bool.true
              · simp [valContainsSymB, hcu] at hcp
              · exact Bool.eq_false_iff.mpr hcu)
          have hupd_p : v.update vh (.pair w v₁) = some v' := by
            simpa only [Val.update, hmid] using hupd
          icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.pair w v₁) %(.pair w_llbc v₁_llbc) %(.pair hw hv₁)
              %(FracMap.add fb_w fb₁) %(FracMap.add fl_w fl₁) %v' [] [Hw Hv₁'] with
            ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
          · ipureintro; exact ⟨hupd_p, hL, hS, hsym, hS_sym_p⟩
          · dsimp only [OwnValLoanFrac]
            iexists w_llbc, v₁_llbc, hw, hv₁, fb_w, fb₁, fl_w, fl₁
            isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
            iframe Hw Hv₁'
          · iexists v_llbc', hv'
            isplitl []
            · ipureintro
              exact ⟨by simpa [toLLBCValHole, LLBC.Val.update, toLLBCValStep, hplook] using hv_upd',
                     by simpa [dataValUpdate?, hhlook] using hh_upd'⟩
            · rw [← FracMap.add_assoc, ← FracMap.add_assoc]; iexact Hv'
      | snd =>
        simp only [Val.lookup] at hlook_step; cases p <;> try contradiction
        rename_i v₀ u₁; cases hlook_step
        dsimp only [OwnValLoanFrac]
        icases Hp with ⟨%v₀_llbc, %u₁_llbc, %hv₀, %hu₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp_pair, Hv₀, Hu₁⟩
        rcases hp_pair with ⟨rfl, rfl, rfl, rfl⟩
        icases OwnValLoanFrac.frac_loan_isSome_iff $$ Hv₀ with %hfl₀_dom
        iexists u₁_llbc, hu₁, fb₁, (FracMap.add fb₀ fb_ctx₀), fl₁, (FracMap.add fl₀ fl_ctx₀)
        isplitl []
        · ipureintro
          refine ⟨by simp [toLLBCValHole, LLBC.Val.lookup, toLLBCValStep, hplook],
            by simp [dataValLookup?, hhlook],
            by rw [hfbp, FracMap.add_comm fb₀ fb₁, FracMap.add_assoc],
            by rw [hflp, FracMap.add_comm fl₀ fl₁, FracMap.add_assoc], ?_⟩
          intro ℓ hs
          rw [FracMap.isSome_add, Bool.or_eq_true] at hs
          have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ) hmid
          simp only [Val.countLoanShr] at hle_p
          rcases hs with hs₀ | hs₁
          · rw [hfl₀_dom ℓ] at hs₀; have := val_countLoanShr_pos_iff.mp hs₀; omega
          · have hlt := hcnt₀ ℓ hs₁; simp only [Val.countLoanShr] at hlt; omega
        isplitl [Hu₁]; · iexact Hu₁
        · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hS_sym⟩ Hw
          have hL₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
            (hL ℓ (val_lookup_containsLoan hmid (by simp [Val.containsLoan, hc]))).symm
          have hS₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
            (hS ℓ (val_lookup_containsLoan hmid (by simp [Val.containsLoan, hc]))).symm
          have hsym₀ : ∀ σ, v₀.containsSym σ = Bool.true → ρ.lookup? (.sym σ) = ρ'.lookup? (.sym σ) :=
            fun σ hc => (hsym σ (val_lookup_containsSym hmid (by simp [Val.containsSym, hc]))).symm
          have hS_sym₀ : ∀ σ, valContainsSymB σ v₀ = Bool.true → S_sym σ = S_sym' σ := fun σ hc => by
            have hc_v : valContainsSymB σ v = Bool.true :=
              valContainsSymB_of_val_lookup hmid (by simp [valContainsSymB, hc])
            have hnot_u : valContainsSymB σ u = Bool.false := by
              by_cases hc_u : valContainsSymB σ u = Bool.true
              · exact False.elim ((valSymBLinear_pair_disjoint hlin_p σ (mem_valAllSymBs_iff.mpr hc_u))
                  (mem_valAllSymBs_iff.mpr hc))
              · exact Bool.eq_false_iff.mpr hc_u
            exact (hS_sym σ hc_v hnot_u).symm
          ihave Hv₀' : OwnValLoanFrac (GF := GF) γt L' S' ρ' fb₀ fl₀ v₀ v₀_llbc hv₀ S_sym' $$ [Hv₀]
          · iapply (OwnValLoanFrac.congr_symCtx_of_symB hS_sym₀).mp
            iapply (OwnValLoanFrac.congr_LS hL₀ hS₀ hsym₀) $$ Hv₀
          have hS_sym_p : ∀ σ, valContainsSymB σ v = Bool.true →
              valContainsSymB σ (.pair v₀ u) = Bool.false → S_sym' σ = S_sym σ :=
            fun σ hcv hcp => hS_sym σ hcv (by
              by_cases hcu : valContainsSymB σ u = Bool.true
              · simp [valContainsSymB, hcu] at hcp
              · exact Bool.eq_false_iff.mpr hcu)
          have hupd_p : v.update vh (.pair v₀ w) = some v' := by
            simpa only [Val.update, hmid] using hupd
          icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.pair v₀ w) %(.pair v₀_llbc w_llbc) %(.pair hv₀ hw)
              %(FracMap.add fb₀ fb_w) %(FracMap.add fl₀ fl_w) %v' [] [Hv₀' Hw] with
            ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
          · ipureintro; exact ⟨hupd_p, hL, hS, hsym, hS_sym_p⟩
          · dsimp only [OwnValLoanFrac]
            iexists v₀_llbc, w_llbc, hv₀, hw, fb₀, fb_w, fl₀, fl_w
            isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
            iframe Hv₀' Hw
          · iexists v_llbc', hv'
            isplitl []
            · ipureintro
              exact ⟨by simpa [toLLBCValHole, LLBC.Val.update, toLLBCValStep, hplook] using hv_upd',
                     by simpa [dataValUpdate?, hhlook] using hh_upd'⟩
            · rw [FracMap.add_comm fb_w (FracMap.add fb₀ fb_ctx₀),
                  FracMap.add_comm fl_w (FracMap.add fl₀ fl_ctx₀)]
              rw [FracMap.add_assoc fb₀ fb_ctx₀ fb_w, FracMap.add_comm fb_ctx₀ fb_w, ← FracMap.add_assoc fb₀ fb_w fb_ctx₀]
              rw [FracMap.add_assoc fl₀ fl_ctx₀ fl_w, FracMap.add_comm fl_ctx₀ fl_w, ← FracMap.add_assoc fl₀ fl_w fl_ctx₀]
              iexact Hv'
      | left =>
        simp only [Val.lookup] at hlook_step; cases p <;> try contradiction
        rename_i u₀ τ₁; cases hlook_step
        dsimp only [OwnValLoanFrac]
        icases Hp with ⟨%u₀_llbc, %τ₁_llbc, %hu₀, %hp_l, Hu₀⟩
        rcases hp_l with ⟨rfl, hsz, rfl⟩
        iexists u₀_llbc, hu₀, fb_p, fb_ctx₀, fl_p, fl_ctx₀
        isplitl []
        · ipureintro
          exact ⟨by simp [toLLBCValHole, LLBC.Val.lookup, toLLBCValStep, hplook],
            by simp [dataValLookup?, hhlook], hfbp, hflp, fun ℓ hs => by
              have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ) hmid
              have hlt := hcnt₀ ℓ hs
              simp only [Val.countLoanShr] at hle_p hlt; omega⟩
        isplitl [Hu₀]; · iexact Hu₀
        · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hS_sym⟩ Hw
          have hS_sym_p : ∀ σ, valContainsSymB σ v = Bool.true →
              valContainsSymB σ (.left u τ₁) = Bool.false → S_sym' σ = S_sym σ :=
            fun σ hcv hcp => hS_sym σ hcv (by simpa [valContainsSymB] using hcp)
          have hupd_p : v.update vh (.left w τ₁) = some v' := by
            simpa only [Val.update, hmid] using hupd
          icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.left w τ₁) %(.left w_llbc τ₁_llbc) %hw.inl %fb_w %fl_w %v'
              [] [Hw] with
            ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
          · ipureintro; exact ⟨hupd_p, hL, hS, hsym, hS_sym_p⟩
          · dsimp only [OwnValLoanFrac]; iexists w_llbc, τ₁_llbc, hw
            isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
            · iexact Hw
          · iexists v_llbc', hv'
            isplitl []
            · ipureintro
              exact ⟨by simpa [toLLBCValHole, LLBC.Val.update, toLLBCValStep, hplook] using hv_upd',
                     by simpa [dataValUpdate?, hhlook] using hh_upd'⟩
            · iexact Hv'
      | right =>
        simp only [Val.lookup] at hlook_step; cases p <;> try contradiction
        rename_i u₀ τ₀; cases hlook_step
        dsimp only [OwnValLoanFrac]
        icases Hp with ⟨%u₀_llbc, %τ₀_llbc, %hu₀, %hp_r, Hu₀⟩
        rcases hp_r with ⟨rfl, hsz, rfl⟩
        iexists u₀_llbc, hu₀, fb_p, fb_ctx₀, fl_p, fl_ctx₀
        isplitl []
        · ipureintro
          exact ⟨by simp [toLLBCValHole, LLBC.Val.lookup, toLLBCValStep, hplook],
            by simp [dataValLookup?, hhlook], hfbp, hflp, fun ℓ hs => by
              have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ) hmid
              have hlt := hcnt₀ ℓ hs
              simp only [Val.countLoanShr] at hle_p hlt; omega⟩
        isplitl [Hu₀]; · iexact Hu₀
        · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hS_sym⟩ Hw
          have hS_sym_p : ∀ σ, valContainsSymB σ v = Bool.true →
              valContainsSymB σ (.right u τ₀) = Bool.false → S_sym' σ = S_sym σ :=
            fun σ hcv hcp => hS_sym σ hcv (by simpa [valContainsSymB] using hcp)
          have hupd_p : v.update vh (.right w τ₀) = some v' := by
            simpa only [Val.update, hmid] using hupd
          icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.right w τ₀) %(.right w_llbc τ₀_llbc) %hw.inr %fb_w %fl_w %v'
              [] [Hw] with
            ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
          · ipureintro; exact ⟨hupd_p, hL, hS, hsym, hS_sym_p⟩
          · dsimp only [OwnValLoanFrac]; iexists w_llbc, τ₀_llbc, hw
            isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
            · iexact Hw
          · iexists v_llbc', hv'
            isplitl []
            · ipureintro
              exact ⟨by simpa [toLLBCValHole, LLBC.Val.update, toLLBCValStep, hplook] using hv_upd',
                     by simpa [dataValUpdate?, hhlook] using hh_upd'⟩
            · iexact Hv'
      | borrowMut =>
        simp only [Val.lookup] at hlook_step; cases p <;> try contradiction
        rename_i ℓ_b u₀; cases hlook_step
        dsimp only [OwnValLoanFrac]
        icases Hp with ⟨%u₀_llbc, %hp_bm, Hu₀⟩
        subst hp_bm
        iexists u₀_llbc, hp, fb_p, fb_ctx₀, fl_p, fl_ctx₀
        isplitl []
        · ipureintro
          exact ⟨by simp [toLLBCValHole, LLBC.Val.lookup, toLLBCValStep, hplook],
            by simp [dataValLookup?, hhlook], hfbp, hflp, fun ℓ hs => by
              have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ) hmid
              have hlt := hcnt₀ ℓ hs
              simp only [Val.countLoanShr] at hle_p hlt; omega⟩
        isplitl [Hu₀]; · iexact Hu₀
        · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hS_sym⟩ Hw
          have hS_sym_p : ∀ σ, valContainsSymB σ v = Bool.true →
              valContainsSymB σ (.borrowMut ℓ_b u) = Bool.false → S_sym' σ = S_sym σ :=
            fun σ hcv hcp => hS_sym σ hcv (by simpa [valContainsSymB] using hcp)
          have hupd_p : v.update vh (.borrowMut ℓ_b w) = some v' := by
            simpa only [Val.update, hmid] using hupd
          have hL_b : L' ℓ_b = L ℓ_b :=
            hL ℓ_b (val_lookup_containsLoan hmid (by simp [Val.containsLoan]))
          icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.borrowMut ℓ_b w) %(.borrowMut (L' ℓ_b) w_llbc) %hw
              %fb_w %fl_w %v' [] [Hw] with
            ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
          · ipureintro; exact ⟨hupd_p, hL, hS, hsym, hS_sym_p⟩
          · dsimp only [OwnValLoanFrac]; iexists w_llbc
            isplitl []; · ipureintro; exact rfl
            · iexact Hw
          · iexists v_llbc', hv'
            isplitl []
            · ipureintro
              exact ⟨by simpa [toLLBCValHole, LLBC.Val.update, toLLBCValStep, hplook, hL_b] using hv_upd',
                     by simpa [dataValUpdate?, hhlook] using hh_upd'⟩
            · iexact Hv'

/-- Symbol-aware version of `OwnValLoanFrac.end_top_loanShr_at_hole` using
    `OwnValLoanFrac.unwrap_loanShr_sym` at the target hole and transporting sibling
    subtrees via `UnshareSymRel` under `valSymBLinear v = true`. -/
theorem OwnValLoanFrac.end_top_loanShr_at_hole_sym {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {γt : LLBC.ThreadId}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v w v' : Val}
    {v_llbc : LLBC.Val} {hv : DataVal} {vh : ValHole} {ℓ_in : Loan} {S_sym : SymCtx}
    (hlook : v.lookup vh = some (.loanShr ℓ_in w))
    (hupd : v.update vh w = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (huniq : v.countLoanShr ℓ_in ≤ 1)
    (hlin : valSymBLinear v = Bool.true) :
    ⊢@{IProp GF}
      optShrTok γt L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym ={E}=∗
      ∃ u_in_shr w_own v_llbc' a S_sym',
        ⌜v_llbc.lookup (toLLBCValHole vh) = some (.loanShr (L ℓ_in) u_in_shr) ∧
          v_llbc.update (toLLBCValHole vh) w_own = some v_llbc' ∧
          ShareKeysMatch instGS.adtEnv w_own u_in_shr ∧
          UnshareSymRel instGS.adtEnv w S_sym S_sym'⌝ ∗
        (L ℓ_in ↦addr a) ∗
        (L ℓ_in ↦mut[γt] w_own) ∗
        OwnValLoanFrac γt L S ρ f_bor (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v' v_llbc' hv S_sym' := by
  iintro Htok Hv
  icases (OwnValLoanFrac.lookup_update_acc_sym_disjoint hlook hnotShr hlin) $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
     ⟨%hll_look, %hh_look, %hfb_eq, %hfl_eq, %hcnt⟩, Hsub, Hclose⟩
  have hctx_none : fl_ctx ℓ_in = none := by
    cases hfx : fl_ctx ℓ_in with
    | none => rfl
    | some _ =>
      have hlt := hcnt ℓ_in (by simp [hfx])
      simp only [Val.countLoanShr, beq_self_eq_true, ↓reduceIte] at hlt
      omega
  have hfl_in : f_loan ℓ_in = fl_u ℓ_in := by
    rw [hfl_eq]; dsimp only [FracMap.add]; rw [hctx_none]; exact optQpAdd_none_right _
  have hnot_in : w.containsLoanShr ℓ_in = Bool.false := by
    by_cases hc : w.containsLoanShr ℓ_in = Bool.true
    · have hpos := Val.containsLoanShr_iff_countLoanShr_pos.mp hc
      have hle := val_lookup_countLoanShr_le (ℓ := ℓ_in) hlook
      simp only [Val.countLoanShr, beq_self_eq_true, ↓reduceIte] at hle
      omega
    · exact Bool.eq_false_iff.mpr hc
  have hlin_sub : valSymBLinear (.loanShr ℓ_in w) = Bool.true :=
    valSymBLinear_lookup hlin hlook
  have hlin_w : valSymBLinear w = Bool.true :=
    decide_eq_true (by simpa [valAllSymBs] using of_decide_eq_true hlin_sub)
  irevert Htok; rw [hfl_in]; iintro Htok
  ihave Hunwrap := (OwnValLoanFrac.unwrap_loanShr_sym hsub hlin_w hnot_in) $$ Htok Hsub
  imod Hunwrap with ⟨%a, %u_in_shr, %w_own, %S_sym', ⟨%hu_llbc_eq, %hsk, %hrel⟩, #Haddr, Hmut, Hw⟩
  subst hu_llbc_eq
  have hS_sym_close : ∀ σ, valContainsSymB σ v = Bool.true →
      valContainsSymB σ (.loanShr ℓ_in w) = Bool.false → S_sym' σ = S_sym σ :=
    fun σ _ hnot => hrel.2 σ (Bool.eq_false_iff.mpr fun ho => by
      have hc := valContainsOwnedSymB_imp ho
      simp [valContainsSymB, hc] at hnot)
  let fl_u' : FracMap := fun ℓ' => if ℓ' == ℓ_in then none else fl_u ℓ'
  icases Hclose $$ %L %S %ρ %S_sym' %w %w_own %hu %fb_u %fl_u' %v' [] Hw with
    ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
  · ipureintro; exact ⟨hupd, (fun _ _ => rfl), (fun _ _ => rfl), (fun _ _ => rfl), hS_sym_close⟩
  · have hv'_eq : hv' = hv :=
      (Option.some.inj ((dataValUpdate?_self hv vh hh_look).symm.trans hh_upd')).symm
    subst hv'
    have hfl_add : FracMap.add fl_u' fl_ctx = fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ' := by
      funext ℓ'
      by_cases heq : ℓ' = ℓ_in
      · subst heq; dsimp only [FracMap.add, fl_u']; simp [hctx_none]
      · have hne : (ℓ' == ℓ_in) = Bool.false := beq_false_of_ne heq
        rw [hfl_eq]; dsimp only [FracMap.add, fl_u']; simp [hne]
    imodintro
    iexists u_in_shr, w_own, v_llbc', a, S_sym'
    isplitl []; · ipureintro; exact ⟨hll_look, hv_upd', hsk, hrel⟩
    iframe Haddr Hmut
    irevert Hv'; rw [← hfb_eq, hfl_add]; iintro Hv'; iexact Hv'

end EndTopLoanShrSym

section StateProjWFDef

/-- Syntactic presence of `.ref` reachable along value constructors (`pair`/`sum`) from the root
    of `τ` (matching the recursion of `symShrLeaves`). -/
def tyHasTopRef : Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => tyHasTopRef τ₀ || tyHasTopRef τ₁
  | .ref _ _ => Bool.true
  | _ => Bool.false

theorem symShrLeaves_nil_of_tyHasTopRef_false {τ : Ty} {v : LLBC.Val} {hv : DataVal}
    (h : tyHasTopRef τ = Bool.false) :
    symShrLeaves τ v hv = [] := by
  induction τ generalizing v hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [tyHasTopRef, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [symShrLeaves, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [tyHasTopRef, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [symShrLeaves, ih₀ h.1, ih₁ h.2]
  | ref _ _ => simp [tyHasTopRef] at h
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | refMut _ _ =>
    all_goals first
      | (cases v <;> cases hv <;> simp [symShrLeaves])
      | simp [symShrLeaves]

/-- Whether `v` contains `.symB σ τ` anywhere. -/
def valContainsSymBWithTy (v : Val) (σ : SymId) (τ : Ty) : Bool :=
  match v with
  | .symB σ' τ' => (σ' == σ) && (τ' == τ)
  | .pair v₀ v₁ => valContainsSymBWithTy v₀ σ τ || valContainsSymBWithTy v₁ σ τ
  | .left v₀ _ | .right v₀ _ | .borrowMut _ v₀ | .loanShr _ v₀ => valContainsSymBWithTy v₀ σ τ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ =>
      Bool.false

theorem valContainsSymB_of_valContainsSymBWithTy {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsSymBWithTy v σ τ = Bool.true) : valContainsSymB σ v = Bool.true := by
  induction v <;> simp_all [valContainsSymBWithTy, valContainsSymB]
  exact h.imp ‹_› ‹_›

theorem mem_valAllSymBs_of_valContainsSymBWithTy {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsSymBWithTy v σ τ = Bool.true) : σ ∈ valAllSymBs v :=
  mem_valAllSymBs_iff.mpr (valContainsSymB_of_valContainsSymBWithTy h)

theorem valContainsSymBWithTy_unique_of_nodup {v : Val} {σ : SymId} {τ₁ τ₂ : Ty}
    (hnd : (valAllSymBs v).Nodup)
    (h₁ : valContainsSymBWithTy v σ τ₁ = Bool.true)
    (h₂ : valContainsSymBWithTy v σ τ₂ = Bool.true) : τ₁ = τ₂ := by
  induction v with
  | symB σ' τ' =>
    simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
    exact h₁.2.symm.trans h₂.2
  | pair a b iha ihb =>
    simp only [valAllSymBs, List.nodup_append] at hnd
    simp only [valContainsSymBWithTy, Bool.or_eq_true] at h₁ h₂
    rcases h₁ with ha₁ | hb₁ <;> rcases h₂ with ha₂ | hb₂
    · exact iha hnd.1 ha₁ ha₂
    · exfalso
      exact hnd.2.2 σ (mem_valAllSymBs_of_valContainsSymBWithTy ha₁)
        σ (mem_valAllSymBs_of_valContainsSymBWithTy hb₂) rfl
    · exfalso
      exact hnd.2.2 σ (mem_valAllSymBs_of_valContainsSymBWithTy ha₂)
        σ (mem_valAllSymBs_of_valContainsSymBWithTy hb₁) rfl
    · exact ihb hnd.2.1 hb₁ hb₂
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    exact ih hnd h₁ h₂
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    cases h₁

theorem valContainsSymBWithTy_of_lookup {v u : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hlook : v.lookup vh = some u) (hc : valContainsSymBWithTy u σ τ = Bool.true) :
    valContainsSymBWithTy v σ τ = Bool.true := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_› (by simp [valContainsSymBWithTy, hc])

theorem valContainsSymBWithTy_of_update {v w v' : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hupd : v.update vh w = some v') (hc : valContainsSymBWithTy v' σ τ = Bool.true) :
    valContainsSymBWithTy v σ τ = Bool.true ∨ valContainsSymBWithTy w σ τ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      · obtain ⟨v₀', hupd₀, rfl⟩ := hupd
        simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact (ih₀ hupd₀ h0).imp_left Or.inl
        · exact Or.inl (Or.inr h1)
      · obtain ⟨v₁', hupd₁, rfl⟩ := hupd
        simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact Or.inl (Or.inl h0)
        · exact (ih₁ hupd₁ h1).imp_left Or.inr
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      exact ih hupd₀ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd

/-- Whether `.symB σ τ` appears in some environment binding or abstraction value of `Ω`. -/
def stateContainsSymBWithTy (Ω : State) (σ : SymId) (τ : Ty) : Prop :=
  (∃ id v, Ω id = some v ∧ valContainsSymBWithTy v σ τ = Bool.true) ∨
  (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, valContainsSymBWithTy v σ τ = Bool.true)

theorem mem_stateValSymBs_of_stateContainsSymBWithTy {Ω : State} {σ : SymId} {τ : Ty}
    (h : stateContainsSymBWithTy Ω σ τ) : σ ∈ stateValSymBs Ω := by
  rcases h with ⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩
  · exact mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hg, valContainsSymB_of_valContainsSymBWithTy hc⟩)
  · exact mem_stateValSymBs_iff.mpr (.inr ⟨A, hA, v, hv, valContainsSymB_of_valContainsSymBWithTy hc⟩)

theorem stateContainsSymBWithTy_of_lookup {Ω : State} {h : Hole} {u : Val} {σ : SymId} {τ : Ty}
    (hlook : Ω.lookup h = some u) (hc : valContainsSymBWithTy u σ τ = Bool.true) :
    stateContainsSymBWithTy Ω σ τ := by
  induction h generalizing u with
  | id id => exact Or.inl ⟨id, u, hlook, hc⟩
  | abs absId idx =>
    dsimp only [State.lookup] at hlook
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hlook; cases hlook
    | some A =>
      rw [hf] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hlook, hc⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_› (by simp [valContainsSymBWithTy, hc])

/-- Syntactic absence of nested `.ref` below a `.ref` (closed under `pair`/`sum`/`refMut`/`unsafeCell`
    expansion). -/
def tyNoRefInRef : Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => tyNoRefInRef τ₀ && tyNoRefInRef τ₁
  | .ref _ τ₀ => !tyHasTopRef τ₀ && tyNoRefInRef τ₀
  | .refMut _ τ₀ | .unsafeCell τ₀ => tyNoRefInRef τ₀
  | _ => Bool.true

/-- Recursive region-membership agreement at every `.ref` position between `projLoans` type `τ'`
    and the state symbolic type `τ` with respect to projector mask `R`. -/
def tyRefRegionsMatch (R : List RegionVar) : Ty → Ty → Prop
  | .pair τ₀' τ₁', .pair τ₀ τ₁ => tyRefRegionsMatch R τ₀' τ₀ ∧ tyRefRegionsMatch R τ₁' τ₁
  | .sum τ₀' τ₁', .sum τ₀ τ₁ => tyRefRegionsMatch R τ₀' τ₀ ∧ tyRefRegionsMatch R τ₁' τ₁
  | .ref ρ' τ₀', .ref r τ₀ => (r ∈ R ↔ ρ' ∈ R) ∧ tyRefRegionsMatch R τ₀' τ₀
  | .refMut _ τ₀', .refMut _ τ₀ => tyRefRegionsMatch R τ₀' τ₀
  | .unsafeCell τ₀', .unsafeCell τ₀ => tyRefRegionsMatch R τ₀' τ₀
  | _, _ => True

theorem tyHasTopRef_eq (τ : Ty) : tyHasTopRef τ = τ.hasTopRef := by
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ => simp [tyHasTopRef, Ty.hasTopRef, ih₀, ih₁]
  | sum τ₀ τ₁ ih₀ ih₁ => simp [tyHasTopRef, Ty.hasTopRef, ih₀, ih₁]
  | ref _ _ | bool | int | unit | refMut _ _ | rawPtr _ | unsafeCell _ | adt _ => rfl

theorem tyNoRefInRef_eq (τ : Ty) : tyNoRefInRef τ = τ.noRefInRef := by
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ => simp [tyNoRefInRef, Ty.noRefInRef, ih₀, ih₁]
  | sum τ₀ τ₁ ih₀ ih₁ => simp [tyNoRefInRef, Ty.noRefInRef, ih₀, ih₁]
  | ref _ τ₀ ih => simp [tyNoRefInRef, Ty.noRefInRef, tyHasTopRef_eq, ih]
  | refMut _ _ ih | unsafeCell _ ih => simp [tyNoRefInRef, Ty.noRefInRef, ih]
  | bool | int | unit | rawPtr _ | adt _ => rfl

theorem tyRefRegionsMatch_of_eqRefRegions {R : List RegionVar} {τ' τ_sv τ_in : Ty}
    (heqShape : EqUpToRegions τ_sv τ_in)
    (heq : Ty.eqRefRegions τ_sv τ_in = Bool.true)
    (h : tyRefRegionsMatch R τ' τ_sv) : tyRefRegionsMatch R τ' τ_in := by
  induction heqShape generalizing τ' with
  | bool | int | unit | rawPtr _ | adt _ =>
    cases τ' <;> simp_all [tyRefRegionsMatch]
  | pair _ _ ih₀ ih₁ =>
    cases τ' with
    | pair a₀ a₁ =>
      simp only [Ty.eqRefRegions, Bool.and_eq_true] at heq
      simp only [tyRefRegionsMatch] at h ⊢
      exact ⟨ih₀ heq.1 h.1, ih₁ heq.2 h.2⟩
    | _ => simp [tyRefRegionsMatch]
  | sum _ _ ih₀ ih₁ =>
    cases τ' with
    | sum a₀ a₁ =>
      simp only [Ty.eqRefRegions, Bool.and_eq_true] at heq
      simp only [tyRefRegionsMatch] at h ⊢
      exact ⟨ih₀ heq.1 h.1, ih₁ heq.2 h.2⟩
    | _ => simp [tyRefRegionsMatch]
  | ref r₀ r₁ _ ih =>
    cases τ' with
    | ref ρ' a =>
      simp only [Ty.eqRefRegions, Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, heq'⟩
      simp only [tyRefRegionsMatch] at h ⊢
      exact ⟨h.1, ih heq' h.2⟩
    | _ => simp [tyRefRegionsMatch]
  | refMut _ _ _ ih =>
    cases τ' with
    | refMut _ a =>
      simp only [Ty.eqRefRegions] at heq
      simp only [tyRefRegionsMatch] at h ⊢
      exact ih heq h
    | _ => simp [tyRefRegionsMatch]
  | unsafeCell _ ih =>
    cases τ' with
    | unsafeCell a =>
      simp only [Ty.eqRefRegions] at heq
      simp only [tyRefRegionsMatch] at h ⊢
      exact ih heq h
    | _ => simp [tyRefRegionsMatch]

/-- Whether `v` contains `.sym σ τ` or `.symB σ τ` anywhere. -/
def valContainsAnySymWithTy (v : Val) (σ : SymId) (τ : Ty) : Bool :=
  match v with
  | .sym σ' τ' | .symB σ' τ' => (σ' == σ) && (τ' == τ)
  | .pair v₀ v₁ => valContainsAnySymWithTy v₀ σ τ || valContainsAnySymWithTy v₁ σ τ
  | .left v₀ _ | .right v₀ _ | .borrowMut _ v₀ | .loanShr _ v₀ => valContainsAnySymWithTy v₀ σ τ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ =>
      Bool.false

theorem valContainsAnySymWithTy_of_valContainsSymBWithTy {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsSymBWithTy v σ τ = Bool.true) : valContainsAnySymWithTy v σ τ = Bool.true := by
  induction v <;> simp_all [valContainsSymBWithTy, valContainsAnySymWithTy]
  exact h.imp ‹_› ‹_›

theorem valContainsSym_of_valContainsAnySymWithTy {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsAnySymWithTy v σ τ = Bool.true) : v.containsSym σ = Bool.true := by
  induction v <;> simp_all [valContainsAnySymWithTy, Val.containsSym]
  exact h.imp ‹_› ‹_›

theorem valCountSym_pos_of_valContainsAnySymWithTy {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsAnySymWithTy v σ τ = Bool.true) : 0 < v.countSym σ :=
  Val.containsSym_iff_countSym_pos.mp (valContainsSym_of_valContainsAnySymWithTy h)

theorem valContainsAnySymWithTy_of_lookup {v u : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hlook : v.lookup vh = some u) (hc : valContainsAnySymWithTy u σ τ = Bool.true) :
    valContainsAnySymWithTy v σ τ = Bool.true := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_› (by simp [valContainsAnySymWithTy, hc])

theorem valContainsAnySymWithTy_of_update {v w v' : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hupd : v.update vh w = some v') (hc : valContainsAnySymWithTy v' σ τ = Bool.true) :
    valContainsAnySymWithTy v σ τ = Bool.true ∨ valContainsAnySymWithTy w σ τ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      · obtain ⟨v₀', hupd₀, rfl⟩ := hupd
        simp only [valContainsAnySymWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact (ih₀ hupd₀ h0).imp_left Or.inl
        · exact Or.inl (Or.inr h1)
      · obtain ⟨v₁', hupd₁, rfl⟩ := hupd
        simp only [valContainsAnySymWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact Or.inl (Or.inl h0)
        · exact (ih₁ hupd₁ h1).imp_left Or.inr
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      exact ih hupd₀ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd

/-- Whether `.sym σ τ` or `.symB σ τ` appears in some environment binding or abstraction value of `Ω`. -/
def stateContainsAnySymWithTy (Ω : State) (σ : SymId) (τ : Ty) : Prop :=
  (∃ id v, Ω id = some v ∧ valContainsAnySymWithTy v σ τ = Bool.true) ∨
  (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, valContainsAnySymWithTy v σ τ = Bool.true)

theorem stateContainsAnySymWithTy_of_stateContainsSymBWithTy {Ω : State} {σ : SymId} {τ : Ty}
    (h : stateContainsSymBWithTy Ω σ τ) : stateContainsAnySymWithTy Ω σ τ := by
  rcases h with ⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩
  · exact .inl ⟨id, v, hg, valContainsAnySymWithTy_of_valContainsSymBWithTy hc⟩
  · exact .inr ⟨A, hA, v, hv, valContainsAnySymWithTy_of_valContainsSymBWithTy hc⟩

theorem stateContainsSym_of_stateContainsAnySymWithTy {Ω : State} {σ : SymId} {τ : Ty}
    (h : stateContainsAnySymWithTy Ω σ τ) : Ω.containsSym σ := by
  rcases h with ⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩
  · exact .inl ⟨id, v, hg, valContainsSym_of_valContainsAnySymWithTy hc⟩
  · exact .inr ⟨A, hA, by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨v, hv, valContainsSym_of_valContainsAnySymWithTy hc⟩⟩

theorem stateContainsAnySymWithTy_of_lookup {Ω : State} {h : Hole} {u : Val} {σ : SymId} {τ : Ty}
    (hlook : Ω.lookup h = some u) (hc : valContainsAnySymWithTy u σ τ = Bool.true) :
    stateContainsAnySymWithTy Ω σ τ := by
  induction h generalizing u with
  | id id => exact Or.inl ⟨id, u, hlook, hc⟩
  | abs absId idx =>
    dsimp only [State.lookup] at hlook
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hlook; cases hlook
    | some A =>
      rw [hf] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hlook, hc⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_› (by simp [valContainsAnySymWithTy, hc])

/-- Either `.symB σ τ` appears in a value of `Ω` OR `keyPres _ σ τ` holds `σ` frozen in some
    abstraction of `Ω`. -/
def StateSymBType (Ω : State) (σ : SymId) (τ : Ty) : Prop :=
  stateContainsSymBWithTy Ω σ τ ∨ (∃ B ∈ Ω.abs, ∃ ℓ, AbsProj.keyPres ℓ σ τ ∈ B.projs)

/-- Well-formedness of symbolic projectors in `Ω` needed by Stage 1a reorganization soundness. -/
structure StateProjWF (Ω : State) : Prop where
  inSlotNodup : ∀ A ∈ Ω.abs, A.inSlotData.Nodup
  outSlotNodup : ∀ A ∈ Ω.abs, A.outSlotData.Nodup
  noKeyPresInValSymBs : ∀ A ∈ Ω.abs, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ A.projs → σ ∉ stateValSymBs Ω
  noKeyPresInValSyms : ∀ A ∈ Ω.abs, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ A.projs →
    ¬ ∃ τ', stateContainsAnySymWithTy Ω σ τ'
  keyPresUnique : ∀ A₁ ∈ Ω.abs, ∀ ℓ₁ σ τ₁, AbsProj.keyPres ℓ₁ σ τ₁ ∈ A₁.projs →
    ∀ A₂ ∈ Ω.abs, ∀ ℓ₂ τ₂, AbsProj.keyPres ℓ₂ σ τ₂ ∈ A₂.projs → τ₁ = τ₂
  keyPresUniqueAbs : ∀ A₁ ∈ Ω.abs, ∀ ℓ₁ σ τ₁, AbsProj.keyPres ℓ₁ σ τ₁ ∈ A₁.projs →
    ∀ A₂ ∈ Ω.abs, ∀ ℓ₂ τ₂, AbsProj.keyPres ℓ₂ σ τ₂ ∈ A₂.projs → A₁.absId = A₂.absId
  keyPresUniqueLoan : ∀ A ∈ Ω.abs, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ A.projs →
    ∀ ℓ' τ', AbsProj.keyPres ℓ' σ τ' ∈ A.projs → ℓ' = ℓ
  keyPresHasMoreProjLoans : ∀ A ∈ Ω.abs, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ A.projs →
    (Ω.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == σ)).sum <
      (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == σ)).sum
  noProjBorrowsInValSymBs : ∀ A ∈ Ω.abs, ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ A.projs → σ ∉ stateValSymBs Ω
  projLoansEqUpToRegions : ∀ A ∈ Ω.abs, ∀ σ τ, StateSymBType Ω σ τ →
    ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → EqUpToRegions τ' τ
  projLoansRefRegionMatch : ∀ A ∈ Ω.abs, ∀ σ τ, StateSymBType Ω σ τ →
    ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → tyRefRegionsMatch R τ' τ
  noRefInRef : ∀ σ τ, StateSymBType Ω σ τ → tyNoRefInRef τ = Bool.true
  projLoanRegionsNodup : ∀ σ : SymId,
    (Ω.abs.flatMap fun A =>
      (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Nodup

private theorem valContainsAnySymWithTy_unique_of_count_le_one {v : Val} {σ : SymId} {τ₁ τ₂ : Ty}
    (hle : v.countSym σ ≤ 1)
    (h₁ : valContainsAnySymWithTy v σ τ₁ = Bool.true)
    (h₂ : valContainsAnySymWithTy v σ τ₂ = Bool.true) : τ₁ = τ₂ := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
    exact h₁.2.symm.trans h₂.2
  | pair a b iha ihb =>
    simp only [Val.countSym] at hle
    simp only [valContainsAnySymWithTy, Bool.or_eq_true] at h₁ h₂
    rcases h₁ with ha₁ | hb₁ <;> rcases h₂ with ha₂ | hb₂
    · exact iha (by omega) ha₁ ha₂
    · have := valCountSym_pos_of_valContainsAnySymWithTy ha₁
      have := valCountSym_pos_of_valContainsAnySymWithTy hb₂
      omega
    · have := valCountSym_pos_of_valContainsAnySymWithTy ha₂
      have := valCountSym_pos_of_valContainsAnySymWithTy hb₁
      omega
    · exact ihb (by omega) hb₁ hb₂
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    exact ih (by simpa [Val.countSym] using hle) h₁ h₂
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases h₁

private theorem listSumCnt_pos_of_mem {f : Val → Nat} {x : Val} {xs : List Val}
    (hmem : x ∈ xs) (hpos : 0 < f x) : 0 < listSumCnt f xs := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [listSumCnt_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · omega
    · have := ih hmem'; omega

private theorem absSumCnt_pos_of_mem {f : Val → Nat} {A : RegionAbs} {As : List RegionAbs} {v : Val}
    (hA : A ∈ As) (hv : v ∈ A.vals) (hpos : 0 < f v) : 0 < absSumCnt f As := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [absSumCnt_cons]
    rcases List.mem_cons.mp hA with rfl | hA'
    · have := listSumCnt_pos_of_mem hv hpos; omega
    · have := ih hA'; omega

private theorem listSumCnt_countSym_elem {vals : List Val} {σ : SymId} {τ₁ τ₂ : Ty}
    (hle : listSumCnt (Val.countSym σ) vals ≤ 1)
    {v₁ v₂ : Val} (hv₁ : v₁ ∈ vals) (hv₂ : v₂ ∈ vals)
    (hc₁ : valContainsAnySymWithTy v₁ σ τ₁ = Bool.true)
    (hc₂ : valContainsAnySymWithTy v₂ σ τ₂ = Bool.true) : τ₁ = τ₂ := by
  induction vals with
  | nil => cases hv₁
  | cons x xs ih =>
    simp only [listSumCnt_cons] at hle
    rcases List.mem_cons.mp hv₁ with rfl | h₁ <;> rcases List.mem_cons.mp hv₂ with rfl | h₂
    · exact valContainsAnySymWithTy_unique_of_count_le_one (by omega) hc₁ hc₂
    · have p₁ := valCountSym_pos_of_valContainsAnySymWithTy hc₁
      have p₂ := listSumCnt_pos_of_mem h₂ (valCountSym_pos_of_valContainsAnySymWithTy hc₂)
      omega
    · have p₂ := valCountSym_pos_of_valContainsAnySymWithTy hc₂
      have p₁ := listSumCnt_pos_of_mem h₁ (valCountSym_pos_of_valContainsAnySymWithTy hc₁)
      omega
    · exact ih (by omega) h₁ h₂

private theorem absSumCnt_countSym_elem {As : List RegionAbs} {σ : SymId} {τ₁ τ₂ : Ty}
    (hle : absSumCnt (Val.countSym σ) As ≤ 1)
    {A₁ A₂ : RegionAbs} (hA₁ : A₁ ∈ As) (hA₂ : A₂ ∈ As)
    {v₁ v₂ : Val} (hv₁ : v₁ ∈ A₁.vals) (hv₂ : v₂ ∈ A₂.vals)
    (hc₁ : valContainsAnySymWithTy v₁ σ τ₁ = Bool.true)
    (hc₂ : valContainsAnySymWithTy v₂ σ τ₂ = Bool.true) : τ₁ = τ₂ := by
  induction As with
  | nil => cases hA₁
  | cons B Bs ih =>
    simp only [absSumCnt_cons] at hle
    rcases List.mem_cons.mp hA₁ with rfl | h₁ <;> rcases List.mem_cons.mp hA₂ with rfl | h₂
    · exact listSumCnt_countSym_elem (by omega) hv₁ hv₂ hc₁ hc₂
    · have p₁ := listSumCnt_pos_of_mem hv₁ (valCountSym_pos_of_valContainsAnySymWithTy hc₁)
      have p₂ := absSumCnt_pos_of_mem h₂ hv₂ (valCountSym_pos_of_valContainsAnySymWithTy hc₂)
      omega
    · have p₂ := listSumCnt_pos_of_mem hv₂ (valCountSym_pos_of_valContainsAnySymWithTy hc₂)
      have p₁ := absSumCnt_pos_of_mem h₁ hv₁ (valCountSym_pos_of_valContainsAnySymWithTy hc₁)
      omega
    · exact ih (by omega) h₁ h₂

theorem stateContainsAnySymWithTy_unique_of_uniqueSym {Ω : State} (hu : Ω.UniqueSym)
    {σ : SymId} {τ₁ τ₂ : Ty}
    (h₁ : stateContainsAnySymWithTy Ω σ τ₁) (h₂ : stateContainsAnySymWithTy Ω σ τ₂) :
    τ₁ = τ₂ := by
  rcases (atMostOneSym_iff).mp (hu σ) with ⟨hcnt, hpair, habs, hcross⟩
  rcases h₁ with ⟨id₁, v₁, hg₁, hc₁⟩ | ⟨A₁, hA₁, v₁, hv₁, hc₁⟩
  · rcases h₂ with ⟨id₂, v₂, hg₂, hc₂⟩ | ⟨A₂, hA₂, v₂, hv₂, hc₂⟩
    · by_cases hid : id₁ = id₂
      · subst hid; rw [hg₁] at hg₂; cases hg₂
        exact valContainsAnySymWithTy_unique_of_count_le_one (hcnt id₁ v₁ hg₁) hc₁ hc₂
      · exfalso
        exact absurd (hpair id₁ id₂ v₁ v₂ hid hg₁ hg₂
          (valCountSym_pos_of_valContainsAnySymWithTy hc₁)) (by
          have := valCountSym_pos_of_valContainsAnySymWithTy hc₂; omega)
    · exact False.elim (hcross ⟨⟨id₁, v₁, hg₁, valCountSym_pos_of_valContainsAnySymWithTy hc₁⟩,
        absSumCnt_pos_of_mem hA₂ hv₂ (valCountSym_pos_of_valContainsAnySymWithTy hc₂)⟩)
  · rcases h₂ with ⟨id₂, v₂, hg₂, hc₂⟩ | ⟨A₂, hA₂, v₂, hv₂, hc₂⟩
    · exact False.elim (hcross ⟨⟨id₂, v₂, hg₂, valCountSym_pos_of_valContainsAnySymWithTy hc₂⟩,
        absSumCnt_pos_of_mem hA₁ hv₁ (valCountSym_pos_of_valContainsAnySymWithTy hc₁)⟩)
    · exact absSumCnt_countSym_elem habs hA₁ hA₂ hv₁ hv₂ hc₁ hc₂

private theorem valAllSymBs_flatMap_nodup_elem {vals : List Val} {σ : SymId} {τ₁ τ₂ : Ty}
    (hnd : (vals.flatMap valAllSymBs).Nodup)
    {v₁ v₂ : Val} (hv₁ : v₁ ∈ vals) (hv₂ : v₂ ∈ vals)
    (hc₁ : valContainsSymBWithTy v₁ σ τ₁ = Bool.true)
    (hc₂ : valContainsSymBWithTy v₂ σ τ₂ = Bool.true) : τ₁ = τ₂ := by
  induction vals with
  | nil => cases hv₁
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hv₁ with rfl | h₁ <;> rcases List.mem_cons.mp hv₂ with rfl | h₂
    · exact valContainsSymBWithTy_unique_of_nodup hnd.1 hc₁ hc₂
    · exfalso
      exact hnd.2.2 σ (mem_valAllSymBs_of_valContainsSymBWithTy hc₁)
        σ (List.mem_flatMap.mpr ⟨v₂, h₂, mem_valAllSymBs_of_valContainsSymBWithTy hc₂⟩) rfl
    · exfalso
      exact hnd.2.2 σ (mem_valAllSymBs_of_valContainsSymBWithTy hc₂)
        σ (List.mem_flatMap.mpr ⟨v₁, h₁, mem_valAllSymBs_of_valContainsSymBWithTy hc₁⟩) rfl
    · exact ih hnd.2.1 h₁ h₂

private theorem abs_flatMap_valAllSymBs_nodup_elem {As : List RegionAbs} {σ : SymId} {τ₁ τ₂ : Ty}
    (hnd : (As.flatMap (fun A => A.vals.flatMap valAllSymBs)).Nodup)
    {A₁ A₂ : RegionAbs} (hA₁ : A₁ ∈ As) (hA₂ : A₂ ∈ As)
    {v₁ v₂ : Val} (hv₁ : v₁ ∈ A₁.vals) (hv₂ : v₂ ∈ A₂.vals)
    (hc₁ : valContainsSymBWithTy v₁ σ τ₁ = Bool.true)
    (hc₂ : valContainsSymBWithTy v₂ σ τ₂ = Bool.true) : τ₁ = τ₂ := by
  induction As with
  | nil => cases hA₁
  | cons B Bs ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hA₁ with rfl | h₁ <;> rcases List.mem_cons.mp hA₂ with rfl | h₂
    · exact valAllSymBs_flatMap_nodup_elem hnd.1 hv₁ hv₂ hc₁ hc₂
    · exfalso
      exact hnd.2.2 σ (List.mem_flatMap.mpr ⟨v₁, hv₁, mem_valAllSymBs_of_valContainsSymBWithTy hc₁⟩)
        σ (List.mem_flatMap.mpr ⟨A₂, h₂, List.mem_flatMap.mpr ⟨v₂, hv₂, mem_valAllSymBs_of_valContainsSymBWithTy hc₂⟩⟩) rfl
    · exfalso
      exact hnd.2.2 σ (List.mem_flatMap.mpr ⟨v₂, hv₂, mem_valAllSymBs_of_valContainsSymBWithTy hc₂⟩)
        σ (List.mem_flatMap.mpr ⟨A₁, h₁, List.mem_flatMap.mpr ⟨v₁, hv₁, mem_valAllSymBs_of_valContainsSymBWithTy hc₁⟩⟩) rfl
    · exact ih hnd.2.1 h₁ h₂

theorem stateContainsSymBWithTy_unique_of_nodup {Ω : State} {σ : SymId} {τ₁ τ₂ : Ty}
    (hnd : (stateValSymBs Ω).Nodup)
    (h₁ : stateContainsSymBWithTy Ω σ τ₁) (h₂ : stateContainsSymBWithTy Ω σ τ₂) :
    τ₁ = τ₂ := by
  have hnd_top : (stateEnvSymBs Ω.env).Nodup ∧
      (Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs)).Nodup ∧
      ∀ a ∈ stateEnvSymBs Ω.env, ∀ b ∈ Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs), a ≠ b := by
    simpa only [stateValSymBs, List.nodup_append] using hnd
  rcases h₁ with ⟨id₁, v₁, hg₁, hc₁⟩ | ⟨A₁, hA₁, v₁, hv₁, hc₁⟩
  · rcases h₂ with ⟨id₂, v₂, hg₂, hc₂⟩ | ⟨A₂, hA₂, v₂, hv₂, hc₂⟩
    · have hperm := stateEnvSymBs_delete (env := Ω.env) hg₁
      have hnd' := hperm.nodup_iff.mp hnd_top.1
      rw [List.nodup_append] at hnd'
      by_cases hid : id₁ = id₂
      · subst hid; rw [hg₁] at hg₂; cases hg₂
        exact valContainsSymBWithTy_unique_of_nodup hnd'.1 hc₁ hc₂
      · exfalso
        have hm₁ := mem_valAllSymBs_of_valContainsSymBWithTy hc₁
        have hm₂ : σ ∈ stateEnvSymBs (Iris.Std.PartialMap.delete (M := StateF) Ω.env id₁) := by
          apply mem_stateEnvSymBs_iff.mpr
          refine ⟨id₂, v₂, ?_, valContainsSymB_of_valContainsSymBWithTy hc₂⟩
          rw [Iris.Std.get?_delete_ne hid]
          exact hg₂
        exact hnd'.2.2 σ hm₁ σ hm₂ rfl
    · exfalso
      have hm₁ : σ ∈ stateEnvSymBs Ω.env :=
        mem_stateEnvSymBs_iff.mpr ⟨id₁, v₁, hg₁, valContainsSymB_of_valContainsSymBWithTy hc₁⟩
      have hm₂ : σ ∈ Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) :=
        List.mem_flatMap.mpr ⟨A₂, hA₂, List.mem_flatMap.mpr ⟨v₂, hv₂, mem_valAllSymBs_of_valContainsSymBWithTy hc₂⟩⟩
      exact hnd_top.2.2 σ hm₁ σ hm₂ rfl
  · rcases h₂ with ⟨id₂, v₂, hg₂, hc₂⟩ | ⟨A₂, hA₂, v₂, hv₂, hc₂⟩
    · exfalso
      have hm₂ : σ ∈ stateEnvSymBs Ω.env :=
        mem_stateEnvSymBs_iff.mpr ⟨id₂, v₂, hg₂, valContainsSymB_of_valContainsSymBWithTy hc₂⟩
      have hm₁ : σ ∈ Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) :=
        List.mem_flatMap.mpr ⟨A₁, hA₁, List.mem_flatMap.mpr ⟨v₁, hv₁, mem_valAllSymBs_of_valContainsSymBWithTy hc₁⟩⟩
      exact hnd_top.2.2 σ hm₂ σ hm₁ rfl
    · exact abs_flatMap_valAllSymBs_nodup_elem hnd_top.2.1 hA₁ hA₂ hv₁ hv₂ hc₁ hc₂

theorem StateSymBType.unique {Ω : State} (hproj : StateProjWF Ω) (hu : Ω.UniqueSym)
    {σ : SymId} {τ₁ τ₂ : Ty}
    (h₁ : StateSymBType Ω σ τ₁) (h₂ : StateSymBType Ω σ τ₂) : τ₁ = τ₂ := by
  rcases h₁ with hv₁ | ⟨B₁, hB₁, ℓ₁, hkp₁⟩
  · rcases h₂ with hv₂ | ⟨B₂, hB₂, ℓ₂, hkp₂⟩
    · exact stateContainsAnySymWithTy_unique_of_uniqueSym hu
        (stateContainsAnySymWithTy_of_stateContainsSymBWithTy hv₁)
        (stateContainsAnySymWithTy_of_stateContainsSymBWithTy hv₂)
    · exact False.elim (hproj.noKeyPresInValSymBs B₂ hB₂ ℓ₂ σ τ₂ hkp₂
        (mem_stateValSymBs_of_stateContainsSymBWithTy hv₁))
  · rcases h₂ with hv₂ | ⟨B₂, hB₂, ℓ₂, hkp₂⟩
    · exact False.elim (hproj.noKeyPresInValSymBs B₁ hB₁ ℓ₁ σ τ₁ hkp₁
        (mem_stateValSymBs_of_stateContainsSymBWithTy hv₂))
    · exact hproj.keyPresUnique B₁ hB₁ ℓ₁ σ τ₁ hkp₁ B₂ hB₂ ℓ₂ τ₂ hkp₂

theorem StateSymBType.eq_of_stateContainsSymBWithTy {Ω : State}
    (hproj : StateProjWF Ω) (hnd : (stateValSymBs Ω).Nodup)
    {σ : SymId} {τ₁ τ₂ : Ty}
    (h₁ : StateSymBType Ω σ τ₁) (h₂ : stateContainsSymBWithTy Ω σ τ₂) : τ₁ = τ₂ := by
  rcases h₁ with hv₁ | ⟨B, hB, ℓ, hkp⟩
  · exact stateContainsSymBWithTy_unique_of_nodup hnd hv₁ h₂
  · exact False.elim (hproj.noKeyPresInValSymBs B hB ℓ σ τ₁ hkp
      (mem_stateValSymBs_of_stateContainsSymBWithTy h₂))

end StateProjWFDef

section ExpandSymRefOwner

/-- When `τ.hasBorrows = false`, `SymTyMatchesShr τ u_pl hv` upgrades directly to `ShrPlainValTy τ u_pl hv`. -/
theorem SymTyMatchesShr.shrPlainValTy_of_hasBorrows_false {τ : Ty} {u_pl : LLBC.Val} {hv : DataVal}
    (hnb : τ.hasBorrows = Bool.false) (hm : SymTyMatchesShr τ u_pl hv) :
    ShrPlainValTy τ u_pl hv := by
  induction hm with
  | bool => exact .bool _
  | int => exact .int _
  | unit => exact .unit
  | rawPtr => exact .rawPtr _ _ _
  | @unsafeCell τ' τ_llbc cid γ_sh _ hnb_τ =>
    have hnb' : τ'.hasBorrows = Bool.false := by simpa [Ty.hasBorrows] using hnb
    rw [hnb_τ hnb']
    exact .unsafeCell τ' cid γ_sh
  | @adt s s_llbc mv shrAux heq hmv hnb_s =>
    have hnb' : s.hasBorrows = Bool.false := by simpa [Ty.hasBorrows] using hnb
    have hs := hnb_s hnb'
    subst hs
    exact .adt hmv
  | ref => simp [Ty.hasBorrows] at hnb
  | refMut => simp [Ty.hasBorrows] at hnb
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih₀ hnb.1) (ih₁ hnb.2)
  | left _ hsz ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .left (ih hnb.1) hsz
  | right _ hsz ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .right (ih hnb.2) hsz

theorem symRawShrTok_of_optShrTok {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {ℓ : Loan} {ℓ_pl : LLBC.Loan}
    {q : PosFrac} {u_pl : LLBC.Val} {hv_s : DataVal}
    (hL : L' ℓ = ℓ_pl) (hS : S' ℓ = some (u_pl, hv_s)) :
    optShrTok (GF := GF) γt L' S' ℓ (some q.toShrFrac) ⊢ symRawShrTok γt ℓ_pl q u_pl := by
  dsimp only [optShrTok, symRawShrTok]
  iintro ⟨%a_pl, %u_s, %hv', %hS', Htok, Haddr⟩
  rw [hS] at hS'; cases hS'; rw [hL]
  iexists a_pl; iframe Htok Haddr

theorem absProjShrInputs_expandSymRef_owner {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {S_sym S_sym' : SymCtx} {pre suf : List AbsProj}
    {σ σ₀ : SymId} {r ρ_p : RegionVar} {τ₀ τ₀' : Ty} {R_own : List RegionVar}
    {ℓ_pl : LLBC.Loan} {q : PosFrac} {u_pl : LLBC.Val}
    (hS_sym_σ : S_sym σ = some (.owned (.borrowShr ℓ_pl) [(ℓ_pl, q, u_pl)]))
    (hmem_ρp : R_own.contains ρ_p = Bool.true)
    (hno_other_own : ∀ p ∈ pre ++ suf, p.isProjLoans = Bool.true → p.symId = σ →
      ∃ ρ₁ τ₁ R₁, p = AbsProj.projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false)
    (hS_other : ∀ p ∈ pre ++ [AbsProj.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf,
      p.symId ≠ σ → S_sym' p.symId = S_sym p.symId) :
    absProjShrInputs (GF := GF) γt S_sym'
        ((pre ++ [AbsProj.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf).flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)) ∗
      symRawShrTok γt ℓ_pl q u_pl ⊢
      absProjShrInputs γt S_sym (pre ++ [AbsProj.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf) := by
  have hsub : ∀ ps : List AbsProj,
      (∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId = σ →
        ∃ ρ₁ τ₁ R₁, p = AbsProj.projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false) →
      (∀ p ∈ ps, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId) →
      absProjShrInputs (GF := GF) γt S_sym' (ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)) ⊢
        absProjShrInputs γt S_sym ps := by
    intro ps hno hSo
    induction ps with
    | nil => exact .rfl
    | cons p ps ih =>
      have ih' := ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))
        (fun q hq => hSo q (List.mem_cons_of_mem _ hq))
      rw [List.flatMap_cons]
      iintro H
      icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H with ⟨Hhd, Htl⟩
      cases p with
      | projBorrows σ' τ' R' | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ σ' τ' =>
        dsimp only [absProjShrInputs]
        iapply ih' $$ Htl
      | projLoans σ' τ' R' =>
        dsimp only [absProjShrInputs]
        by_cases heq : σ' = σ
        · rcases heq with rfl
          obtain ⟨ρ₁, τ₁, R₁, hpeq, hR₁⟩ := hno (.projLoans σ' τ' R') List.mem_cons_self rfl rfl
          cases hpeq
          isplitl []
          · dsimp only [projShrAtom]; rw [hS_sym_σ]; dsimp only [SymReal.lv, SymReal.shrOrig, ProjResShr]
            simp only [hR₁, Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
          · iapply ih' $$ Htl
        · have hstep : AbsProj.expandSymRef σ σ₀ r τ₀ (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne heq]
          irevert Hhd; rw [hstep]; dsimp only [absProjShrInputs]; iintro Hhd
          icases Hhd with ⟨Hatom, _⟩
          isplitl [Hatom]
          · dsimp only [projShrAtom]
            have hS := hSo (.projLoans σ' τ' R') List.mem_cons_self heq
            dsimp only [AbsProj.symId] at hS
            rw [← hS]; iexact Hatom
          · iapply ih' $$ Htl
  rw [List.flatMap_append, List.flatMap_append]
  iintro ⟨Hfull, Htok⟩
  icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ Hfull with ⟨H01, H2⟩
  icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H01 with ⟨H0, H1⟩
  iapply (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
  isplitl [H0 Htok]
  · iapply (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
    isplitl [H0]
    · iapply (hsub pre (fun p hp => hno_other_own p (List.mem_append_left _ hp))
        (fun p hp => hS_other p (by simp [hp]))) $$ H0
    · dsimp only [absProjShrInputs]
      isplitl [Htok]
      · dsimp only [projShrAtom]; rw [hS_sym_σ]; dsimp only [SymReal.lv, SymReal.shrOrig, ProjResShr]
        simp only [hmem_ρp, ↓reduceIte]
        isplitl []; · ipureintro; trivial
        · iexact Htok
      · ipureintro; trivial
  · iapply (hsub suf (fun p hp => hno_other_own p (List.mem_append_right _ hp))
      (fun p hp => hS_other p (by simp [hp]))) $$ H2

theorem NestedShrTriple_append_loanShr_mkSym {vals : List Val} {ℓ : Loan} {σ₀ : SymId} {τ₀ : Ty}
    {ℓ_s ℓ' : Loan} {p : LLBC.ValHole} :
    NestedShrTriple (vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)]) ℓ_s p ℓ' ↔
      NestedShrTriple vals ℓ_s p ℓ' := by
  simp only [NestedShrTriple, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨z, hz | rfl, hT⟩
    · exact ⟨z, hz, hT⟩
    · exfalso
      cases hnb : τ₀.hasBorrows with
      | false => simp only [Val.mkSym, hnb, Bool.false_eq_true, ↓reduceIte, valShrTriples, valShrNodes, and_false, or_self] at hT
      | true => simp only [Val.mkSym, hnb, ↓reduceIte, valShrTriples, valShrNodes, and_false, or_self] at hT
  · rintro ⟨z, hz, hT⟩; exact ⟨z, Or.inl hz, hT⟩

theorem TriplesAddrAgree.expandSymRef_owner {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {A : RegionAbs}
    {ℓ : Loan} {σ₀ : SymId} {τ₀ : Ty}
    (hL_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ')
    (hS_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ') :
    TriplesAddrAgree (GF := GF) L S (NestedShrTriple A.vals) ⊢
      TriplesAddrAgree L' S' (NestedShrTriple (A.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)])) := by
  dsimp only [TriplesAddrAgree]
  iintro #H
  imodintro
  iintro %ℓ_s %ℓ' %p %a_r %a %u_pl %hv_s ⟨%hT, %hS⟩ #Hr #Hsh
  have hT_old : NestedShrTriple A.vals ℓ_s p ℓ' :=
    (NestedShrTriple_append_loanShr_mkSym).mp hT
  obtain ⟨hc_s, hc_l⟩ := NestedShrTriple.regionAbs_containsLoan hT_old
  have hS_eq : S ℓ_s = some (u_pl, hv_s) := by rw [← hS_old ℓ_s hc_s, hS]
  have hL_s : L ℓ_s = L' ℓ_s := (hL_old ℓ_s hc_s).symm
  have hL_l : L' ℓ' = L ℓ' := hL_old ℓ' hc_l
  rw [hL_l]
  irevert Hr; rw [← hL_s]; iintro Hr
  iapply H $$ %ℓ_s %ℓ' %p %a_r %a %u_pl %hv_s %⟨hT_old, hS_eq⟩ Hr Hsh

theorem RegionAbs.inSlotData_append_loanShr_mkSym (A : RegionAbs) (ℓ : Loan) (σ₀ : SymId) (τ₀ : Ty) :
    ({ A with vals := A.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] }).inSlotData = A.inSlotData := by
  have hmut : Val.activeLoansMutData (Val.loanShr ℓ (Val.mkSym σ₀ τ₀)) = [] := by
    cases h : τ₀.hasBorrows <;> simp [Val.mkSym, h, Val.activeLoansMutData]
  simp [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData, hmut]

theorem OwnAbsEntry.expandSymRef_owner {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx}
    {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    {pre suf : List AbsProj}
    {σ σ₀ : SymId} {r ρ_p : RegionVar} {τ₀ τ₀' : Ty} {R_own : List RegionVar}
    {ℓ : Loan} {ℓ_pl : LLBC.Loan} {q : PosFrac} {u_pl : LLBC.Val} {hv_s : DataVal}
    {backA : BackClosure Eff}
    (hL_new : L' ℓ = ℓ_pl)
    (hS_new : S' ℓ = some (u_pl, hv_s))
    (hL_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ')
    (hS_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ')
    (hS_sym_σ : S_sym σ = some (.owned (.borrowShr ℓ_pl) [(ℓ_pl, q, u_pl)]))
    (hprojs : A.projs = pre ++ [.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf)
    (hmem_ρp : R_own.contains ρ_p = Bool.true)
    (hno_other_own : ∀ p ∈ pre ++ suf, p.isProjLoans = Bool.true → p.symId = σ →
      ∃ ρ₁ τ₁ R₁, p = .projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false ∧ EqUpToRegions τ₁ τ₀)
    (heq_τ₀' : EqUpToRegions τ₀' τ₀)
    (hno_pb : ∀ τ' R, AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hno_kp : ∀ ℓ' τ', AbsProj.keyPres ℓ' σ τ' ∈ A.projs → False)
    (hS_other : ∀ p ∈ A.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hgb_τ₀ : ∀ τ' R, EqUpToRegions τ' τ₀ → giveBackDataTy? R τ' = none)
    (hnd_in' : ({ A.expandSymRef σ σ₀ r τ₀ with vals := A.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] }).inSlotData.Nodup)
    (hfresh_q : q_req ℓ = none)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId = some (wrapBackExpandRef σ σ₀ r τ₀ A backA)) :
    let A' := { A.expandSymRef σ σ₀ r τ₀ with vals := A.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] }
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.toShrFrac else q_req ℓ'
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L' S' S_sym' ρ' q_req' f_out A' := by
  intro A' q_req'
  let A_exp := A.expandSymRef σ σ₀ r τ₀
  have hproj_ref : ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → EqUpToRegions τ' (.ref r τ₀) := by
    intro τ' R hm
    rw [hprojs] at hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (hp | hmid) | hs
    · obtain ⟨ρ₁, τ₁, R₁, hpeq, _, heq₁⟩ := hno_other_own (.projLoans σ τ' R) (List.mem_append_left _ hp) rfl rfl
      cases hpeq; exact .ref ρ₁ r heq₁
    · cases hmid; exact .ref ρ_p r heq_τ₀'
    · obtain ⟨ρ₁, τ₁, R₁, hpeq, _, heq₁⟩ := hno_other_own (.projLoans σ τ' R) (List.mem_append_right _ hs) rfl rfl
      cases hpeq; exact .ref ρ₁ r heq₁
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq_dom⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  have hq'_dom : ∀ ℓ', (q_req' ℓ').isSome = Bool.true → A'.containsLoanShr ℓ' = Bool.true := by
    intro ℓ' hs
    by_cases he : ℓ' = ℓ
    · subst he
      simp only [RegionAbs.containsLoanShr, A', List.any_eq_true, List.mem_append, List.mem_singleton]
      exact ⟨.loanShr ℓ' (Val.mkSym σ₀ τ₀), Or.inr rfl, by simp [Val.containsLoanShr]⟩
    · have hs₀ : (q_req ℓ').isSome = Bool.true := by
        simp only [q_req', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hs; exact hs
      have hA_ls := hq_dom ℓ' hs₀
      simp only [RegionAbs.containsLoanShr, A', List.any_eq_true, List.mem_append] at hA_ls ⊢
      obtain ⟨z, hz, hzc⟩ := hA_ls
      exact ⟨z, Or.inl hz, hzc⟩
  isplitl []
  · iapply (TriplesAddrAgree.expandSymRef_owner (GF := GF) hL_old hS_old) $$ Hag
  iexists (wrapBackExpandRef σ σ₀ r τ₀ A backA), rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨hback_new, hq'_dom⟩
  iframe Hraw Hpsh Hpmh
  -- Now transport `InterpAbs` from `(L, S, S_sym, A, q_req)` to `(L', S', S_sym', A', q_req')`
  -- using the structural facts of `A_exp` plus `A'.inSlotData = A_exp.inSlotData`.
  let f := AbsProj.expandSymRef σ σ₀ r τ₀
  have hf_loans : ∀ s t r', AbsProj.projLoans s t r' ∈ A.projs →
      ∀ p ∈ f (.projLoans s t r'), p.isProjBorrows = Bool.false ∧ p.isKeyPres = Bool.false := by
    intro s t r' _ p hp; dsimp only [f, AbsProj.expandSymRef] at hp
    cases t with
    | ref ρ' τ₁' =>
      dsimp only at hp; split at hp
      · split at hp
        · simp only [List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl⟩
        · simp at hp
      · simp only [List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl⟩
    | _ => simp only [List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl⟩
  have hf_pb : ∀ s t r', AbsProj.projBorrows s t r' ∈ A.projs →
      f (.projBorrows s t r') = [.projBorrows s t r'] ∧ S_sym' s = S_sym s := fun s t r' hm =>
    ⟨rfl, hS_other _ hm (fun heq => hno_pb t r' (heq ▸ hm))⟩
  have hf_kp : ∀ ℓ' s t, AbsProj.keyPres ℓ' s t ∈ A.projs →
      f (.keyPres ℓ' s t) = [.keyPres ℓ' s t] := fun _ _ _ _ => rfl
  have hprojs_A' : A'.projs = A_exp.projs := rfl
  have hmut_tys_A' : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := by
    have hmut_v : activeLoanMutTys (.loanShr ℓ (Val.mkSym σ₀ τ₀)) = [] := by
      cases h : τ₀.hasBorrows <;> simp [Val.mkSym, h, activeLoanMutTys]
    simp [regionAbsLoanMutTys, A', List.flatMap_append, hmut_v]
  have hbor_tys_A' : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := by
    have hbor_v : activeBorrowMutTys (.loanShr ℓ (Val.mkSym σ₀ τ₀)) = [] := by
      cases h : τ₀.hasBorrows <;> simp [Val.mkSym, h, activeBorrowMutTys]
    simp [regionAbsBorrowMutTys, A', List.flatMap_append, hbor_v]
  have hbshr_A' : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ' := fun ℓ' => by
    have hbv : Val.containsBorrowShrRes ℓ' (.loanShr ℓ (Val.mkSym σ₀ τ₀)) = Bool.false := by
      cases h : τ₀.hasBorrows <;> simp [Val.mkSym, h, Val.containsBorrowShrRes]
    simp [RegionAbs.containsBorrowShrRes, A', List.any_append, hbv]
  have hnl_eq : A'.numLoansMut = A.numLoansMut := by
    have := congrArg List.length hmut_tys_A'
    simpa [regionAbsLoanMutTys_length] using this
  have hnb_eq : A'.numBorrowsMut = A.numBorrowsMut := by
    have := congrArg List.length hbor_tys_A'
    simpa [regionAbsBorrowMutTys_length] using this
  have hin_slot_A' : A'.inSlotData = A_exp.inSlotData :=
    RegionAbs.inSlotData_append_loanShr_mkSym A_exp ℓ σ₀ τ₀
  have hnd_exp : A_exp.inSlotData.Nodup := hin_slot_A' ▸ hnd_in'
  -- Reuse `InterpAbs.expandSymRef`? Look: we only need the 3 slot/output equalities!
  have hin_eq : A_exp.inSlotData = A.inSlotData := by
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, A_exp, RegionAbs.expandSymRef]
    congr 1
    suffices h : ∀ ps : List AbsProj,
        (∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → EqUpToRegions τ' (.ref r τ₀)) →
        (ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)).filterMap AbsProj.projLoansSlotData? =
          ps.filterMap AbsProj.projLoansSlotData? from
      h A.projs hproj_ref
    intro ps hpr
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have ih' := ih (fun t r' hm => hpr t r' (List.mem_cons_of_mem _ hm))
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        rw [List.flatMap_cons]; simp only [AbsProj.expandSymRef, List.singleton_append,
          List.filterMap_cons, AbsProj.projLoansSlotData?]; exact ih'
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq; dsimp only [AbsProj.expandSymRef]
          cases hpr τ' R' List.mem_cons_self with | @ref ρ' _ τ₀' _ heq₀ =>
          simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_append, List.filterMap_cons,
            AbsProj.projLoansSlotData?, giveBackDataTy?, Option.map_none]
          split <;> simp only [List.filterMap_nil, List.filterMap_cons,
            AbsProj.projLoansSlotData?, hgb_τ₀ τ₀' _ heq₀, Option.map_none, List.nil_append] <;>
            exact ih'
        · have hstep : AbsProj.expandSymRef σ σ₀ r τ₀ (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]
          cases hgb : giveBackDataTy? R' τ' <;>
            simp [AbsProj.projLoansSlotData?, hgb, ih']
  have hnin : A'.numInSlots = A.numInSlots := by
    simp only [RegionAbs.numInSlots, RegionAbs.inSlotData_length, hin_slot_A', hin_eq]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, hnb_eq, ← regionAbsBorrowMutTys_length]
    change (regionAbsBorrowMutTys A).length + (A_exp.projs.filterMap AbsProj.projBorrowsSlotData?).length = _
    dsimp only [A_exp, RegionAbs.expandSymRef]
    rw [filterMap_projBorrows_flatMap_eq_of_projLoans_only
      (fun s t r' hm q hq => (hf_loans s t r' hm q hq).1) (fun s t r' hm => (hf_pb s t r' hm).1) hf_kp]
  have hpso_same : absProjShrOutputs (GF := GF) γt S_sym A.projs =
      absProjShrOutputs γt S_sym' A'.projs :=
    absProjShrOutputs_flatMap_eq_of_projLoans_only (GF := GF) (γt := γt)
      (fun s t r' hm q hq => (hf_loans s t r' hm q hq).1) hf_pb hf_kp
  have hpout_same : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A.projs hvs =
      absProjMutOutputs γt S_sym' A'.projs hvs := fun hvs =>
    absProjMutOutputs_flatMap_eq_of_projLoans_only
      (fun s t r' hm q hq => (hf_loans s t r' hm q hq).1) hf_pb hf_kp
  have hpe_kp : ∀ p ∈ regionAbsBorrowMutTys A,
      absProjKeyPresFor? p.1 A'.projs = absProjKeyPresFor? p.1 A.projs := fun p _ =>
    absProjKeyPresFor?_flatMap_eq_of_projLoans_only p.1
      (fun s t r' hm q hq => (hf_loans s t r' hm q hq).2) (fun s t r' hm => (hf_pb s t r' hm).1) hf_kp
  have hpmut_eq : ∀ hvs, absProjMutInputs (GF := GF) γt S_sym' A'.projs hvs =
      absProjMutInputs γt S_sym A.projs hvs := fun hvs => by
    dsimp only [A', A_exp, RegionAbs.expandSymRef]
    suffices h : ∀ (ps : List AbsProj),
        (∀ q ∈ ps, q.symId ≠ σ → S_sym' q.symId = S_sym q.symId) →
        (∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → EqUpToRegions τ' (.ref r τ₀)) →
        ∀ hvs : List DataVal,
          absProjMutInputs (GF := GF) γt S_sym' (ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)) hvs =
            absProjMutInputs γt S_sym ps hvs from
      h A.projs hS_other hproj_ref hvs
    intro ps hSo hpr hvs
    induction ps generalizing hvs with
    | nil => cases hvs <;> rfl
    | cons p ps ih =>
      have ih' := ih (fun q hq => hSo q (List.mem_cons_of_mem _ hq))
        (fun t r' hm => hpr t r' (List.mem_cons_of_mem _ hm))
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        rw [List.flatMap_cons]; dsimp only [AbsProj.expandSymRef]
        rw [List.singleton_append]; dsimp only [absProjMutInputs]; exact ih' hvs
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq; dsimp only [AbsProj.expandSymRef]
          cases hpr τ' R' List.mem_cons_self with | @ref ρ' _ τ₀' _ heq₀ =>
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [absProjMutInputs, giveBackDataTy?]
          split
          · simp only [List.singleton_append, absProjMutInputs, hgb_τ₀ τ₀' _ heq₀]; exact ih' hvs
          · exact ih' hvs
        · have hstep : AbsProj.expandSymRef σ σ₀ r τ₀ (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]
          dsimp only [absProjMutInputs]
          cases hgb : giveBackDataTy? R' τ' with
          | none => simp only; exact ih' hvs
          | some _ =>
            cases hvs with
            | nil => rfl
            | cons _ hvs' =>
              dsimp only [projMutAtom]
              have hS := hSo (.projLoans σ' τ' R') List.mem_cons_self heq
              dsimp only [AbsProj.symId] at hS
              rw [hS, ih' hvs']
  -- Helper: extract `symRawShrTok` from `q_req' ℓ` and convert remaining `shrTokBag` to `q_req` on `(L, S)`
  have hshr_split : ∀ (ls_in : List Loan), ls_in.Nodup →
      (∀ ℓ', (q_req' ℓ').isSome = Bool.true → ℓ' ∈ ls_in) →
      shrTokBag (GF := GF) γt L' S' q_req' ls_in ⊢
        symRawShrTok γt ℓ_pl q u_pl ∗ shrTokBag γt L S q_req ls_in := by
    intro ls_in hnd_in hcov_in
    iintro Hbag
    icases shrTokBag_extract_opt γt L' S' (f := q_req') ℓ hnd_in hcov_in $$ Hbag with
      ⟨Htok_new, Hbag_rest⟩
    have hq'_ℓ : q_req' ℓ = some q.toShrFrac := by simp [q_req']
    have hno_ℓ : (fun ℓ' => if ℓ' == ℓ then none else q_req' ℓ') = q_req := by
      funext ℓ'; by_cases he : ℓ' = ℓ
      · subst he; simp [hfresh_q]
      · simp [q_req', he]
    rw [hq'_ℓ, hno_ℓ]
    isplitl [Htok_new]
    · iapply (symRawShrTok_of_optShrTok (GF := GF) hL_new hS_new) $$ Htok_new
    · have hbag_L : shrTokBag (GF := GF) γt L' S' q_req ls_in ⊢ shrTokBag γt L S' q_req ls_in :=
        shrTokBag_congr_loanMap fun ℓ' _ hs =>
          hL_old ℓ' (RegionAbs.containsLoan_of_containsLoanShr (hq_dom ℓ' hs))
      have hbag_S : shrTokBag (GF := GF) γt L S' q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
        shrTokBag_congr_shrCtx fun ℓ' _ hs =>
          hS_old ℓ' (RegionAbs.containsLoan_of_containsLoanShr (hq_dom ℓ' hs))
      iapply (hbag_L.trans hbag_S) $$ Hbag_rest
  dsimp only [InterpAbs]
  rw [hnin, hnout]
  icases Hinterp with ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; intro ℓ'; rw [hbshr_A']; exact hfout ℓ'
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr' Hraw Hpsh Hpsi'
    have hcov_old : ∀ ℓ', (q_req ℓ').isSome = Bool.true → ℓ' ∈ ls_in := fun ℓ' hs =>
      hcov_in ℓ' (by
        by_cases he : ℓ' = ℓ
        · subst he; rw [hfresh_q] at hs; cases hs
        · simp only [q_req', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact hs)
    icases (hshr_split ls_in hnd_in hcov_in) $$ Hshr' with ⟨Htok, Hshr⟩
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi' Htok]
    · rw [hprojs]
      iapply (absProjShrInputs_expandSymRef_owner (GF := GF) hS_sym_σ hmem_ρp
        (fun p hp_mem hpl hs => by
          obtain ⟨ρ₁, τ₁, R₁, hp_eq, hR₁, _⟩ := hno_other_own p hp_mem hpl hs
          exact ⟨ρ₁, τ₁, R₁, hp_eq, hR₁⟩)
        (fun p hp_mem => hS_other p (hprojs ▸ hp_mem)))
      irevert Hpsi'
      dsimp only [A', A_exp, RegionAbs.expandSymRef]
      rw [← hprojs]
      iintro Hpsi'
      iframe Hpsi' Htok
    imod Hrel $$ %hp %ls_in %⟨hnd_in, hcov_old⟩ Hshr Hraw Hpsh Hpsi with
      ⟨%ls_out, ⟨%hnd_out, %hcov_out⟩, Hshr_out, Hpso⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact ⟨hnd_out, hcov_out⟩
    isplitl [Hshr_out]
    · have hbag_L : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
        shrTokBag_congr_loanMap fun ℓ' _ hs =>
          (hL_old ℓ' (regionAbs_containsLoan_of_containsBorrowShrRes ((hfout ℓ') ▸ hs))).symm
      have hbag_S : shrTokBag (GF := GF) γt L' S f_out ls_out ⊢ shrTokBag γt L' S' f_out ls_out :=
        shrTokBag_congr_shrCtx fun ℓ' _ hs =>
          (hS_old ℓ' (regionAbs_containsLoan_of_containsBorrowShrRes ((hfout ℓ') ▸ hs))).symm
      iapply (hbag_L.trans hbag_S) $$ Hshr_out
    · rw [← hpso_same]; iexact Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %remVals %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in, %hcov_in⟩ Hwp Hmut' Hpmut' Hpm Hshr' Hraw Hpsh Hpsi'
    have hcov_old : ∀ ℓ', (q_req ℓ').isSome = Bool.true → ℓ' ∈ ls_in := fun ℓ' hs =>
      hcov_in ℓ' (by
        by_cases he : ℓ' = ℓ
        · subst he; rw [hfresh_q] at hs; cases hs
        · simp only [q_req', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact hs)
    have hwrap_eq : wrapBackExpandRef σ σ₀ r τ₀ A backA remVals = backA remVals := by
      dsimp only [wrapBackExpandRef]
      rw [← hin_eq]
      have hmap_id : A_exp.inSlotData.map (lookupSlotDataVal (A_exp.inSlotData.zip remVals)) = remVals := by
        simpa [List.append_nil] using map_lookupSlotDataVal_pfx_zip_append [] A_exp.inSlotData remVals []
          (fun _ _ _ hq => by cases hq) hnd_exp
          (by rw [hin_eq]; simpa [RegionAbs.numInSlots] using hlen_rem)
      have hdrop_nil : remVals.drop A_exp.inSlotData.length = [] :=
        List.drop_of_length_le (by rw [hin_eq]; simpa [RegionAbs.numInSlots] using Nat.le_of_eq hlen_rem)
      rw [hmap_id, hdrop_nil, List.append_nil]
    irevert Hwp; rw [hwrap_eq]; iintro Hwp
    icases (hshr_split ls_in hnd_in hcov_in) $$ Hshr' with ⟨Htok, Hshr⟩
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi' Htok]
    · rw [hprojs]
      iapply (absProjShrInputs_expandSymRef_owner (GF := GF) hS_sym_σ hmem_ρp
        (fun p hp_mem hpl hs => by
          obtain ⟨ρ₁, τ₁, R₁, hp_eq, hR₁, _⟩ := hno_other_own p hp_mem hpl hs
          exact ⟨ρ₁, τ₁, R₁, hp_eq, hR₁⟩)
        (fun p hp_mem => hS_other p (hprojs ▸ hp_mem)))
      irevert Hpsi'
      dsimp only [A', A_exp, RegionAbs.expandSymRef]
      rw [← hprojs]
      iintro Hpsi'
      iframe Hpsi' Htok
    ihave Hmut : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A) (remVals.take A.numLoansMut) $$ [Hmut']
    · irevert Hmut'; rw [hmut_tys_A', hnl_eq]; iintro Hmut'
      iapply (absMutLoanInputs_congr_loanMap fun p hp =>
        (hL_old p.1 (mem_regionAbsLoanMutTys_containsLoan hp)).symm) $$ Hmut'
    irevert Hpmut'; rw [hnl_eq, hpmut_eq]; iintro Hpmut
    imod Hfun $$ %remVals %Φ_panic %Ψ %ls_in %⟨hlen_rem, hnd_in, hcov_old⟩
      Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi with
      ⟨%retHVs, %ls_out, ⟨%hout, %hnd_out, %hcov_out⟩, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro; iexists retHVs, ls_out; isplitl []; · ipureintro; exact ⟨hout, hnd_out, hcov_out⟩
    iframe HΨ
    isplitl [Hkp]
    · rw [hbor_tys_A', hnb_eq, ← absMutBorrowOutputsWithKP_congr_projs hpe_kp]
      ihave Hkp₁ : absMutBorrowOutputsWithKP (GF := GF) γt L' S_sym A.projs (regionAbsBorrowMutTys A)
          (retHVs.take A.numBorrowsMut) $$ [Hkp]
      · iapply (absMutBorrowOutputsWithKP_congr_loanMap fun p hp =>
          hL_old p.1 (mem_regionAbsBorrowMutTys_containsLoan hp)) $$ Hkp
      iapply (absMutBorrowOutputsWithKP_congr_symCtx (projs := A.projs)
        (fun ℓ' s t hm => by
          have hS := hS_other (.keyPres ℓ' s t) hm (fun heq => by
            dsimp only [AbsProj.symId] at heq; exact hno_kp ℓ' t (heq ▸ hm))
          dsimp only [AbsProj.symId] at hS; exact hS)) $$ Hkp₁
    isplitl [Hpout]; · rw [hnb_eq, ← hpout_same]; iexact Hpout
    isplitl [Hshr_out]
    · have hbag_L : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
        shrTokBag_congr_loanMap fun ℓ' _ hs =>
          (hL_old ℓ' (regionAbs_containsLoan_of_containsBorrowShrRes ((hfout ℓ') ▸ hs))).symm
      have hbag_S : shrTokBag (GF := GF) γt L' S f_out ls_out ⊢ shrTokBag γt L' S' f_out ls_out :=
        shrTokBag_congr_shrCtx fun ℓ' _ hs =>
          (hS_old ℓ' (regionAbs_containsLoan_of_containsBorrowShrRes ((hfout ℓ') ▸ hs))).symm
      iapply (hbag_L.trans hbag_S) $$ Hshr_out
    · rw [← hpso_same]; iexact Hpso

end ExpandSymRefOwner

section StateProjWFPreservation

private theorem regionAbs_eq_of_findAbs? {Ω : State} (hall : Ω.AllUniqueAbs)
    {absId : AbsId} {A B : RegionAbs} (hfind : Ω.findAbs? absId = some A)
    (hB : B ∈ Ω.abs) (hBeq : (B.absId == absId) = Bool.true) : B = A := by
  have hnd : (Ω.abs.map RegionAbs.absId).Nodup := hall
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hA_id : A.absId = absId :=
    eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfind)
  generalize Ω.abs = As at hnd hB hA_mem
  induction As with
  | nil => cases hB
  | cons C Cs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hB with rfl | hB' <;> rcases List.mem_cons.mp hA_mem with rfl | hA'
    · rfl
    · exfalso; exact hnd.1 (by rw [eq_of_beq hBeq, ← hA_id]; exact List.mem_map_of_mem hA')
    · exfalso; exact hnd.1 (by rw [hA_id, ← eq_of_beq hBeq]; exact List.mem_map_of_mem hB')
    · exact ih hnd.2 hB' hA'

theorem State.abs_of_update_insideAbs_false {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (hna : h.insideAbs = Bool.false) :
    Ω'.abs = Ω.abs := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd (by simpa [Hole.insideAbs] using hna)

theorem stateContainsSymBWithTy_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    {σ : SymId} {τ : Ty} (hall : Ω.AllUniqueAbs) (hupd : Ω.update h w = some Ω')
    (hc : stateContainsSymBWithTy Ω' σ τ) :
    stateContainsSymBWithTy Ω σ τ ∨ valContainsSymBWithTy w σ τ = Bool.true := by
  rcases State.update_eq_root_cases hupd with
    ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
    · by_cases hid : id' = id
      · subst hid; rw [State.set_self] at hg; cases hg; exact Or.inr hcu
      · rw [State.set_ne _ _ hid] at hg; exact Or.inl (Or.inl ⟨id', u', hg, hcu⟩)
    · exact Or.inl (Or.inr ⟨A', hA', u', hu', hcu⟩)
  · cases hr : h.root with
    | id id =>
      simp only [Hole.ofRoot, hr, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
      subst hrupd
      rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
      · by_cases hid : id' = id
        · subst hid; rw [State.set_self] at hg; cases hg
          exact (valContainsSymBWithTy_of_update hv_upd hcu).imp_left fun h₀ =>
            Or.inl ⟨id', v_r, hlook_r, h₀⟩
        · rw [State.set_ne _ _ hid] at hg; exact Or.inl (Or.inl ⟨id', u', hg, hcu⟩)
      · exact Or.inl (Or.inr ⟨A', hA', u', hu', hcu⟩)
    | abs absId idx =>
      simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hlook_r; cases hlook_r
      | some A =>
        rw [hfind] at hlook_r hrupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
          · exact Or.inl (Or.inl ⟨id', u', hg, hcu⟩)
          · simp only [State.updateAbsVals, List.mem_map] at hA'
            obtain ⟨B, hB, rfl⟩ := hA'
            by_cases hBeq : B.absId == absId
            · have hBA : B = A := regionAbs_eq_of_findAbs? hall hfind hB hBeq
              subst hBA; simp only [hBeq, ↓reduceIte] at hu'
              rcases List.mem_or_eq_of_mem_set hu' with hu_orig | rfl
              · exact Or.inl (Or.inr ⟨B, hB, u', hu_orig, hcu⟩)
              · exact (valContainsSymBWithTy_of_update hv_upd hcu).imp_left fun h₀ =>
                  Or.inr ⟨B, hB, v_r, List.mem_of_getElem? hlook_r, h₀⟩
            · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hu'
              exact Or.inl (Or.inr ⟨B, hB, u', hu', hcu⟩)
        · simp [hlt] at hrupd

theorem stateContainsAnySymWithTy_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    {σ : SymId} {τ : Ty} (hall : Ω.AllUniqueAbs) (hupd : Ω.update h w = some Ω')
    (hc : stateContainsAnySymWithTy Ω' σ τ) :
    stateContainsAnySymWithTy Ω σ τ ∨ valContainsAnySymWithTy w σ τ = Bool.true := by
  rcases State.update_eq_root_cases hupd with
    ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
    · by_cases hid : id' = id
      · subst hid; rw [State.set_self] at hg; cases hg; exact Or.inr hcu
      · rw [State.set_ne _ _ hid] at hg; exact Or.inl (Or.inl ⟨id', u', hg, hcu⟩)
    · exact Or.inl (Or.inr ⟨A', hA', u', hu', hcu⟩)
  · cases hr : h.root with
    | id id =>
      simp only [Hole.ofRoot, hr, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
      subst hrupd
      rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
      · by_cases hid : id' = id
        · subst hid; rw [State.set_self] at hg; cases hg
          exact (valContainsAnySymWithTy_of_update hv_upd hcu).imp_left fun h₀ =>
            Or.inl ⟨id', v_r, hlook_r, h₀⟩
        · rw [State.set_ne _ _ hid] at hg; exact Or.inl (Or.inl ⟨id', u', hg, hcu⟩)
      · exact Or.inl (Or.inr ⟨A', hA', u', hu', hcu⟩)
    | abs absId idx =>
      simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hlook_r; cases hlook_r
      | some A =>
        rw [hfind] at hlook_r hrupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
          · exact Or.inl (Or.inl ⟨id', u', hg, hcu⟩)
          · simp only [State.updateAbsVals, List.mem_map] at hA'
            obtain ⟨B, hB, rfl⟩ := hA'
            by_cases hBeq : B.absId == absId
            · have hBA : B = A := regionAbs_eq_of_findAbs? hall hfind hB hBeq
              subst hBA; simp only [hBeq, ↓reduceIte] at hu'
              rcases List.mem_or_eq_of_mem_set hu' with hu_orig | rfl
              · exact Or.inl (Or.inr ⟨B, hB, u', hu_orig, hcu⟩)
              · exact (valContainsAnySymWithTy_of_update hv_upd hcu).imp_left fun h₀ =>
                  Or.inr ⟨B, hB, v_r, List.mem_of_getElem? hlook_r, h₀⟩
            · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hu'
              exact Or.inl (Or.inr ⟨B, hB, u', hu', hcu⟩)
        · simp [hlt] at hrupd

private theorem valContainsSymB_of_update {v w v' : Val} {vh : ValHole} {σ : SymId}
    (hupd : v.update vh w = some v') (hc : valContainsSymB σ v' = Bool.true) :
    valContainsSymB σ v = Bool.true ∨ valContainsSymB σ w = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      · obtain ⟨v₀', hupd₀, rfl⟩ := hupd
        simp only [valContainsSymB, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact (ih₀ hupd₀ h0).imp_left Or.inl
        · exact Or.inl (Or.inr h1)
      · obtain ⟨v₁', hupd₁, rfl⟩ := hupd
        simp only [valContainsSymB, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact Or.inl (Or.inl h0)
        · exact (ih₁ hupd₁ h1).imp_left Or.inr
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      exact ih hupd₀ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd

theorem mem_stateValSymBs_of_update {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hall : Ω.AllUniqueAbs) (hupd : Ω.update h w = some Ω')
    (hm : σ ∈ stateValSymBs Ω') :
    σ ∈ stateValSymBs Ω ∨ σ ∈ valAllSymBs w := by
  rw [mem_stateValSymBs_iff] at hm
  rcases State.update_eq_root_cases hupd with
    ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · rcases hm with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
    · by_cases hid : id' = id
      · subst hid; rw [State.set_self] at hg; cases hg
        exact Or.inr (mem_valAllSymBs_iff.mpr hcu)
      · rw [State.set_ne _ _ hid] at hg
        exact Or.inl (mem_stateValSymBs_iff.mpr (.inl ⟨id', u', hg, hcu⟩))
    · exact Or.inl (mem_stateValSymBs_iff.mpr (.inr ⟨A', hA', u', hu', hcu⟩))
  · cases hr : h.root with
    | id id =>
      simp only [Hole.ofRoot, hr, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
      subst hrupd
      rcases hm with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
      · by_cases hid : id' = id
        · subst hid; rw [State.set_self] at hg; cases hg
          rcases valContainsSymB_of_update hv_upd hcu with h₀ | hw
          · exact Or.inl (mem_stateValSymBs_iff.mpr (.inl ⟨id', v_r, hlook_r, h₀⟩))
          · exact Or.inr (mem_valAllSymBs_iff.mpr hw)
        · rw [State.set_ne _ _ hid] at hg
          exact Or.inl (mem_stateValSymBs_iff.mpr (.inl ⟨id', u', hg, hcu⟩))
      · exact Or.inl (mem_stateValSymBs_iff.mpr (.inr ⟨A', hA', u', hu', hcu⟩))
    | abs absId idx =>
      simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hlook_r; cases hlook_r
      | some A =>
        rw [hfind] at hlook_r hrupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          rcases hm with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
          · exact Or.inl (mem_stateValSymBs_iff.mpr (.inl ⟨id', u', hg, hcu⟩))
          · simp only [State.updateAbsVals, List.mem_map] at hA'
            obtain ⟨B, hB, rfl⟩ := hA'
            by_cases hBeq : B.absId == absId
            · have hBA : B = A := regionAbs_eq_of_findAbs? hall hfind hB hBeq
              subst hBA; simp only [hBeq, ↓reduceIte] at hu'
              rcases List.mem_or_eq_of_mem_set hu' with hu_orig | rfl
              · exact Or.inl (mem_stateValSymBs_iff.mpr (.inr ⟨B, hB, u', hu_orig, hcu⟩))
              · rcases valContainsSymB_of_update hv_upd hcu with h₀ | hw
                · exact Or.inl (mem_stateValSymBs_iff.mpr (.inr ⟨B, hB, v_r, List.mem_of_getElem? hlook_r, h₀⟩))
                · exact Or.inr (mem_valAllSymBs_iff.mpr hw)
            · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hu'
              exact Or.inl (mem_stateValSymBs_iff.mpr (.inr ⟨B, hB, u', hu', hcu⟩))
        · simp [hlt] at hrupd

theorem Val.activeLoansMutData_sublist_of_update {v u w v' : Val} {vh : ValHole}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hsub : w.activeLoansMutData.Sublist u.activeLoansMutData) :
    v'.activeLoansMutData.Sublist v.activeLoansMutData := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hsub
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      · obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
        simp only [Val.activeLoansMutData]
        exact List.Sublist.append (ih₀ hvl hvu₀) (List.Sublist.refl _)
      · obtain ⟨v₁', hvu₁, rfl⟩ := Option.map_eq_some_iff.mp hvu
        simp only [Val.activeLoansMutData]
        exact List.Sublist.append (List.Sublist.refl _) (ih₁ hvl hvu₁)
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hsub
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      simpa [Val.activeLoansMutData] using (ih hvl hvu₀ : _)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hsub
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl

private theorem list_sublist_flatMap_set {α β : Type _} {f : α → List β}
    {xs : List α} {idx : Nat} {x y : α}
    (hx : xs[idx]? = some x) (hsub : (f y).Sublist (f x)) :
    ((xs.set idx y).flatMap f).Sublist (xs.flatMap f) := by
  induction xs generalizing idx with
  | nil => simp at hx
  | cons a xs' ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
      simp only [List.set_cons_zero, List.flatMap_cons]
      exact List.Sublist.append hsub (List.Sublist.refl _)
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx
      simp only [List.set_cons_succ, List.flatMap_cons]
      exact List.Sublist.append (List.Sublist.refl _) (ih hx)

theorem RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist
    {Ω Ω' : State} {h : Hole} {w u : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hsub : w.activeLoansMutData.Sublist u.activeLoansMutData)
    (hnd : ∀ A ∈ Ω.abs, A.inSlotData.Nodup) :
    ∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup := by
  intro A' hA'
  rcases State.update_eq_root_cases hupd with
    ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · exact hnd A' hA'
  · cases hr : h.root with
    | id id =>
      simp only [Hole.ofRoot, hr, State.update, Option.some.injEq] at hrupd; subst hrupd
      exact hnd A' hA'
    | abs absId idx =>
      simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hlook_r; cases hlook_r
      | some A =>
        rw [hfind] at hlook_r hrupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          simp only [State.updateAbsVals, List.mem_map] at hA'
          obtain ⟨B, hB, rfl⟩ := hA'
          by_cases hBeq : B.absId == absId
          · have hBA : B = A := regionAbs_eq_of_findAbs? hall hfind hB hBeq
            subst hBA; simp only [hBeq, ↓reduceIte]
            have hlook_root : Ω.lookup (Hole.ofRoot h.root) = some v_r := by
              simp only [Hole.ofRoot, hr, State.lookup, hfind, hlook_r]
            have hvl : v_r.lookup (holeToValHole h) = some u := by
              have hl := hlook
              rw [← ofRoot_append_holeToValHole h, State.lookup_append hlook_root (holeToValHole h)] at hl
              exact hl
            have hsub_vr : v_r'.activeLoansMutData.Sublist v_r.activeLoansMutData :=
              Val.activeLoansMutData_sublist_of_update hvl hv_upd hsub
            have hsub_slot : ({ B with vals := B.vals.set idx v_r' } : RegionAbs).inSlotData.Sublist B.inSlotData := by
              simp only [RegionAbs.inSlotData, RegionAbs.loansMutData]
              exact List.Sublist.append
                ((list_sublist_flatMap_set hlook_r hsub_vr).map _) (List.Sublist.refl _)
            exact hsub_slot.nodup (hnd B hB)
          · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact hnd B hB
        · simp [hlt] at hrupd

private theorem eraseTyData_ty_of_update {v u w v' : Val} {vh : ValHole}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hty : eraseTyData w.ty = eraseTyData u.ty) :
    eraseTyData v'.ty = eraseTyData v.ty := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      · obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
        simp only [Val.ty, eraseTyData, ih₀ hvl hvu₀]
      · obtain ⟨v₁', hvu₁, rfl⟩ := Option.map_eq_some_iff.mp hvu
        simp only [Val.ty, eraseTyData, ih₁ hvl hvu₁]
  | left v₀ _ ih | right v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      simp only [Val.ty, eraseTyData, ih hvl hvu₀]
  | borrowMut _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      simp only [Val.ty, eraseTyData, ih hvl hvu₀]
  | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      simp only [Val.ty, ih hvl hvu₀]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl

theorem Val.activeBorrowsMutData_sublist_of_update {v u w v' : Val} {vh : ValHole}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hty : eraseTyData w.ty = eraseTyData u.ty)
    (hsub : w.activeBorrowsMutData.Sublist u.activeBorrowsMutData) :
    v'.activeBorrowsMutData.Sublist v.activeBorrowsMutData := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hsub
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      · obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
        simp only [Val.activeBorrowsMutData]
        exact List.Sublist.append (ih₀ hvl hvu₀) (List.Sublist.refl _)
      · obtain ⟨v₁', hvu₁, rfl⟩ := Option.map_eq_some_iff.mp hvu
        simp only [Val.activeBorrowsMutData]
        exact List.Sublist.append (List.Sublist.refl _) (ih₁ hvl hvu₁)
  | left v₀ _ ih | right v₀ _ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hsub
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      simpa [Val.activeBorrowsMutData] using (ih hvl hvu₀ : _)
  | borrowMut ℓ₀ v₀ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hsub
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      simp only [Val.activeBorrowsMutData, eraseTyData_ty_of_update hvl hvu₀ hty]
      exact .refl _
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact hsub
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl

theorem RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist
    {Ω Ω' : State} {h : Hole} {w u : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hty : eraseTyData w.ty = eraseTyData u.ty)
    (hsub : w.activeBorrowsMutData.Sublist u.activeBorrowsMutData)
    (hnd : ∀ A ∈ Ω.abs, A.outSlotData.Nodup) :
    ∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup := by
  intro A' hA'
  rcases State.update_eq_root_cases hupd with
    ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · exact hnd A' hA'
  · cases hr : h.root with
    | id id =>
      simp only [Hole.ofRoot, hr, State.update, Option.some.injEq] at hrupd; subst hrupd
      exact hnd A' hA'
    | abs absId idx =>
      simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hlook_r; cases hlook_r
      | some A =>
        rw [hfind] at hlook_r hrupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          simp only [State.updateAbsVals, List.mem_map] at hA'
          obtain ⟨B, hB, rfl⟩ := hA'
          by_cases hBeq : B.absId == absId
          · have hBA : B = A := regionAbs_eq_of_findAbs? hall hfind hB hBeq
            subst hBA; simp only [hBeq, ↓reduceIte]
            have hlook_root : Ω.lookup (Hole.ofRoot h.root) = some v_r := by
              simp only [Hole.ofRoot, hr, State.lookup, hfind, hlook_r]
            have hvl : v_r.lookup (holeToValHole h) = some u := by
              have hl := hlook
              rw [← ofRoot_append_holeToValHole h, State.lookup_append hlook_root (holeToValHole h)] at hl
              exact hl
            have hsub_vr : v_r'.activeBorrowsMutData.Sublist v_r.activeBorrowsMutData :=
              Val.activeBorrowsMutData_sublist_of_update hvl hv_upd hty hsub
            have hsub_slot : ({ B with vals := B.vals.set idx v_r' } : RegionAbs).outSlotData.Sublist B.outSlotData := by
              simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData]
              exact List.Sublist.append
                ((list_sublist_flatMap_set hlook_r hsub_vr).map _) (List.Sublist.refl _)
            exact hsub_slot.nodup (hnd B hB)
          · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact hnd B hB
        · simp [hlt] at hrupd

private theorem Val.activeBorrowsMutData_of_update_single {v u w v' : Val} {vh : ValHole}
    {p : Loan × DataTy}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hty : eraseTyData w.ty = eraseTyData u.ty)
    (hu_bm : u.activeBorrowsMutData = []) (hw_bm : w.activeBorrowsMutData = [p]) :
    v'.activeBorrowsMutData = v.activeBorrowsMutData ∨
      ∃ l₁ l₂, v.activeBorrowsMutData = l₁ ++ l₂ ∧ v'.activeBorrowsMutData = l₁ ++ [p] ++ l₂ := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu
      exact .inr ⟨[], [], by simp [hu_bm], by simp [hw_bm]⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      · obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
        rcases ih₀ hvl hvu₀ with heq | ⟨l₁, l₂, h₀, h₀'⟩
        · exact .inl (by simp [Val.activeBorrowsMutData, heq])
        · exact .inr ⟨l₁, l₂ ++ v₁.activeBorrowsMutData,
            by simp [Val.activeBorrowsMutData, h₀],
            by simp [Val.activeBorrowsMutData, h₀', List.append_assoc]⟩
      · obtain ⟨v₁', hvu₁, rfl⟩ := Option.map_eq_some_iff.mp hvu
        rcases ih₁ hvl hvu₁ with heq | ⟨l₁, l₂, h₁, h₁'⟩
        · exact .inl (by simp [Val.activeBorrowsMutData, heq])
        · exact .inr ⟨v₀.activeBorrowsMutData ++ l₁, l₂,
            by simp [Val.activeBorrowsMutData, h₁, List.append_assoc],
            by simp [Val.activeBorrowsMutData, h₁', List.append_assoc]⟩
  | left v₀ _ ih | right v₀ _ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu
      exact .inr ⟨[], [], by simp [hu_bm], by simp [hw_bm]⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      simpa [Val.activeBorrowsMutData] using ih hvl hvu₀
  | borrowMut ℓ₀ v₀ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu
      exact .inr ⟨[], [], by simp [hu_bm], by simp [hw_bm]⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      exact .inl (by simp [Val.activeBorrowsMutData, eraseTyData_ty_of_update hvl hvu₀ hty])
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu
      exact .inr ⟨[], [], by simp [hu_bm], by simp [hw_bm]⟩
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl

private theorem list_flatMap_set_eq {α β : Type _} {f : α → List β}
    {xs : List α} {idx : Nat} {x y : α}
    (hx : xs[idx]? = some x) (hf : f y = f x) :
    (xs.set idx y).flatMap f = xs.flatMap f := by
  induction xs generalizing idx with
  | nil => simp at hx
  | cons a xs' ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
      simp [hf]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx
      simp [ih hx]

private theorem list_flatMap_set_insert {α β : Type _} {f : α → List β}
    {xs : List α} {idx : Nat} {x y : α} {p : β} {l₁ l₂ : List β}
    (hx : xs[idx]? = some x) (hfx : f x = l₁ ++ l₂) (hfy : f y = l₁ ++ [p] ++ l₂) :
    ∃ L₁ L₂, xs.flatMap f = L₁ ++ L₂ ∧ (xs.set idx y).flatMap f = L₁ ++ [p] ++ L₂ := by
  induction xs generalizing idx with
  | nil => simp at hx
  | cons a xs' ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
      exact ⟨l₁, l₂ ++ xs'.flatMap f,
        by simp [hfx, List.append_assoc], by simp [hfy, List.append_assoc]⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx
      obtain ⟨L₁, L₂, h₁, h₂⟩ := ih hx
      exact ⟨f a ++ L₁, L₂,
        by simp [h₁, List.append_assoc], by simp [h₂, List.append_assoc]⟩

private theorem val_containsLoan_of_mem_activeBorrowsMutData {v : Val} {ℓ : Loan} {d : DataTy}
    (hm : (ℓ, d) ∈ v.activeBorrowsMutData) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => simp [Val.activeBorrowsMutData] at hm
  | pair a b iha ihb =>
    simp only [Val.activeBorrowsMutData, List.mem_append] at hm
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact hm.imp iha ihb
  | left a _ ih | right a _ ih => exact ih hm
  | loanShr _ a ih =>
    simp only [Val.containsLoan, Bool.or_eq_true]; exact .inr (ih hm)
  | borrowMut _ _ =>
    simp only [Val.activeBorrowsMutData, List.mem_singleton, Prod.mk.injEq] at hm
    simp [Val.containsLoan, hm.1]

theorem RegionAbs.outSlotData_nodup_of_updateAbsVals_single
    {Ω Ω' : State} {h : Hole} {w u : Val} {ℓ : Loan} {d : DataTy}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hfreshLoan : Ω.FreshLoan ℓ)
    (hty : eraseTyData w.ty = eraseTyData u.ty)
    (hu_bm : u.activeBorrowsMutData = []) (hw_bm : w.activeBorrowsMutData = [(ℓ, d)])
    (hnd : ∀ A ∈ Ω.abs, A.outSlotData.Nodup) :
    ∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup := by
  intro A' hA'
  rcases State.update_eq_root_cases hupd with
    ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · exact hnd A' hA'
  · cases hr : h.root with
    | id id =>
      simp only [Hole.ofRoot, hr, State.update, Option.some.injEq] at hrupd; subst hrupd
      exact hnd A' hA'
    | abs absId idx =>
      simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hlook_r; cases hlook_r
      | some A =>
        rw [hfind] at hlook_r hrupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          simp only [State.updateAbsVals, List.mem_map] at hA'
          obtain ⟨B, hB, rfl⟩ := hA'
          by_cases hBeq : B.absId == absId
          · have hBA : B = A := regionAbs_eq_of_findAbs? hall hfind hB hBeq
            subst hBA; simp only [hBeq, ↓reduceIte]
            have hlook_root : Ω.lookup (Hole.ofRoot h.root) = some v_r := by
              simp only [Hole.ofRoot, hr, State.lookup, hfind, hlook_r]
            have hvl : v_r.lookup (holeToValHole h) = some u := by
              have hl := hlook
              rw [← ofRoot_append_holeToValHole h, State.lookup_append hlook_root (holeToValHole h)] at hl
              exact hl
            dsimp only at hlook_r
            rcases Val.activeBorrowsMutData_of_update_single hvl hv_upd hty hu_bm hw_bm with heq | ⟨l₁, l₂, hbm, hbm'⟩
            · have heq_out : ({ B with vals := B.vals.set idx v_r' } : RegionAbs).outSlotData = B.outSlotData := by
                have hfm : (B.vals.set idx v_r').flatMap Val.activeBorrowsMutData = B.vals.flatMap Val.activeBorrowsMutData :=
                  list_flatMap_set_eq hlook_r heq
                simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, hfm]; rfl
              rw [heq_out]; exact hnd B hB
            · obtain ⟨L₁, L₂, hfm, hfm'⟩ := list_flatMap_set_insert hlook_r hbm hbm'
              let f : Loan × DataTy → SlotKey × DataTy := fun x => (.loan x.1, x.2)
              have houtB : B.outSlotData = L₁.map f ++ (L₂.map f ++ B.projBorrowsData) := by
                simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, hfm, List.map_append, List.append_assoc]; rfl
              have houtB' : ({ B with vals := B.vals.set idx v_r' } : RegionAbs).outSlotData =
                  L₁.map f ++ (.loan ℓ, d) :: (L₂.map f ++ B.projBorrowsData) := by
                simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, hfm', List.map_append,
                  List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
              have hnot_mem : (.loan ℓ, d) ∉ B.outSlotData := fun hm => by
                apply hfreshLoan
                refine .inr ⟨B, hB, ?_⟩
                simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
                  List.mem_append, List.mem_map, List.mem_filterMap] at hm
                rcases hm with ⟨⟨ℓ', d'⟩, hbmB, hkeq⟩ | ⟨p, _, hsd⟩
                · have hℓ' : ℓ' = ℓ := SlotKey.loan.inj (Prod.mk.inj hkeq).1
                  subst hℓ'
                  rw [List.mem_flatMap] at hbmB; obtain ⟨v, hv, hvm⟩ := hbmB
                  simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true]
                  exact .inl (List.any_eq_true.mpr ⟨v, hv, val_containsLoan_of_mem_activeBorrowsMutData hvm⟩)
                · cases p with
                  | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
                    simp [AbsProj.projBorrowsSlotData?] at hsd
                  | projBorrows _ _ _ =>
                    simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hsd
                    obtain ⟨_, _, hkeq⟩ := hsd; cases hkeq
              have hndB := hnd B hB
              rw [houtB] at hndB hnot_mem
              obtain ⟨hnd1, hnd2, hdisj⟩ := List.nodup_append.mp hndB
              rw [houtB']
              refine List.nodup_append.mpr ⟨hnd1, List.nodup_cons.mpr ⟨fun hm2 => hnot_mem (List.mem_append_right _ hm2), hnd2⟩, ?_⟩
              intro a ha b hb heq
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact hnot_mem (List.mem_append_left _ (heq ▸ ha))
              · exact hdisj a ha b hb' heq
          · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact hnd B hB
        · simp [hlt] at hrupd

private theorem valContainsSymBWithTy_preserved_of_update {v u w v' : Val} {vh : ValHole}
    {σ : SymId} {τ : Ty} (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hu : valContainsSymBWithTy u σ τ = Bool.false)
    (hc : valContainsSymBWithTy v σ τ = Bool.true) :
    valContainsSymBWithTy v' σ τ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hu; cases hu
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      · obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
        simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact Or.inl (ih₀ hvl hvu₀ h0)
        · exact Or.inr h1
      · obtain ⟨v₁', hvu₁, rfl⟩ := Option.map_eq_some_iff.mp hvu
        simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (ih₁ hvl hvu₁ h1)
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hu; cases hu
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      simpa [valContainsSymBWithTy] using ih hvl hvu₀ (by simpa [valContainsSymBWithTy] using hc)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hu; cases hu
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl

private theorem valContainsAnySymWithTy_preserved_of_update {v u w v' : Val} {vh : ValHole}
    {σ : SymId} {τ : Ty} (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hu : valContainsAnySymWithTy u σ τ = Bool.false)
    (hc : valContainsAnySymWithTy v σ τ = Bool.true) :
    valContainsAnySymWithTy v' σ τ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hu; cases hu
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      · obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
        simp only [valContainsAnySymWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact Or.inl (ih₀ hvl hvu₀ h0)
        · exact Or.inr h1
      · obtain ⟨v₁', hvu₁, rfl⟩ := Option.map_eq_some_iff.mp hvu
        simp only [valContainsAnySymWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (ih₁ hvl hvu₁ h1)
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hu; cases hu
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      simpa [valContainsAnySymWithTy] using ih hvl hvu₀ (by simpa [valContainsAnySymWithTy] using hc)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hu; cases hu
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl

private theorem valContainsSymBWithTy_eq_of_update {v u w v' : Val} {vh : ValHole}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (heq : ∀ σ τ, valContainsSymBWithTy w σ τ = valContainsSymBWithTy u σ τ) :
    ∀ σ τ, valContainsSymBWithTy v' σ τ = valContainsSymBWithTy v σ τ := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      · obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu; intro σ τ
        simp only [valContainsSymBWithTy, ih₀ hvl hvu₀ σ τ]
      · obtain ⟨v₁', hvu₁, rfl⟩ := Option.map_eq_some_iff.mp hvu; intro σ τ
        simp only [valContainsSymBWithTy, ih₁ hvl hvu₁ σ τ]
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      intro σ τ; simp only [valContainsSymBWithTy, ih hvl hvu₀ σ τ]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl

private theorem valContainsAnySymWithTy_eq_of_update {v u w v' : Val} {vh : ValHole}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (heq : ∀ σ τ, valContainsAnySymWithTy w σ τ = valContainsAnySymWithTy u σ τ) :
    ∀ σ τ, valContainsAnySymWithTy v' σ τ = valContainsAnySymWithTy v σ τ := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      · obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu; intro σ τ
        simp only [valContainsAnySymWithTy, ih₀ hvl hvu₀ σ τ]
      · obtain ⟨v₁', hvu₁, rfl⟩ := Option.map_eq_some_iff.mp hvu; intro σ τ
        simp only [valContainsAnySymWithTy, ih₁ hvl hvu₁ σ τ]
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      intro σ τ; simp only [valContainsAnySymWithTy, ih hvl hvu₀ σ τ]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl

private theorem valContainsSymB_eq_of_update {v u w v' : Val} {vh : ValHole}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (heq : ∀ σ, valContainsSymB σ w = valContainsSymB σ u) :
    ∀ σ, valContainsSymB σ v' = valContainsSymB σ v := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      · obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu; intro σ; simp only [valContainsSymB, ih₀ hvl hvu₀ σ]
      · obtain ⟨v₁', hvu₁, rfl⟩ := Option.map_eq_some_iff.mp hvu; intro σ; simp only [valContainsSymB, ih₁ hvl hvu₁ σ]
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only at hvl hvu <;> try (cases hvl; done)
      obtain ⟨v₀', hvu₀, rfl⟩ := Option.map_eq_some_iff.mp hvu
      intro σ; simp only [valContainsSymB, ih hvl hvu₀ σ]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl

private theorem stateContainsSymBWithTy_preserved_of_update {Ω Ω' : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    {σ : SymId} {τ : Ty} (hu : valContainsSymBWithTy u σ τ = Bool.false)
    (hc : stateContainsSymBWithTy Ω σ τ) :
    stateContainsSymBWithTy Ω' σ τ := by
  rcases State.update_eq_root_cases hupd with
    ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
    · by_cases hid : id' = id
      · subst hid; change Ω.get? id' = some u at hlook; rw [hlook] at hg; cases hg; rw [hu] at hcu; cases hcu
      · exact .inl ⟨id', u', by rw [State.set_ne _ _ hid]; exact hg, hcu⟩
    · exact .inr ⟨A', hA', u', hu', hcu⟩
  · cases hr : h.root with
    | id id =>
      simp only [Hole.ofRoot, hr, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
      subst hrupd
      have hvl : v_r.lookup (holeToValHole h) = some u := by
        have hl := hlook
        rw [← ofRoot_append_holeToValHole h,
          State.lookup_append (by simpa [Hole.ofRoot, hr, State.lookup] using hlook_r)] at hl
        exact hl
      rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
      · by_cases hid : id' = id
        · subst hid; rw [hlook_r] at hg; cases hg
          exact .inl ⟨id', v_r', State.set_self ..,
            valContainsSymBWithTy_preserved_of_update hvl hv_upd hu hcu⟩
        · exact .inl ⟨id', u', by rw [State.set_ne _ _ hid]; exact hg, hcu⟩
      · exact .inr ⟨A', hA', u', hu', hcu⟩
    | abs absId idx =>
      simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hlook_r; cases hlook_r
      | some A =>
        rw [hfind] at hlook_r hrupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          have hlook_root : Ω.lookup (Hole.ofRoot h.root) = some v_r := by
            simp [Hole.ofRoot, hr, State.lookup, hfind, hlook_r]
          have hvl : v_r.lookup (holeToValHole h) = some u := by
            have hl := hlook
            rw [← ofRoot_append_holeToValHole h, State.lookup_append hlook_root] at hl
            exact hl
          rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
          · exact .inl ⟨id', u', hg, hcu⟩
          · refine .inr ⟨if A'.absId == absId then { A' with vals := A.vals.set idx v_r' } else A',
              List.mem_map.mpr ⟨A', hA', rfl⟩, ?_⟩
            by_cases hBeq : A'.absId == absId
            · have hBA : A' = A := regionAbs_eq_of_findAbs? hall hfind hA' hBeq
              subst hBA; simp only [hBeq, ↓reduceIte]; dsimp only at hlook_r
              obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hu'
              by_cases hki : k = idx
              · subst hki; rw [hlook_r] at hk_eq; cases hk_eq
                exact ⟨v_r', List.mem_of_getElem? (List.getElem?_set_self hlt),
                  valContainsSymBWithTy_preserved_of_update hvl hv_upd hu hcu⟩
              · exact ⟨u', List.mem_of_getElem? (i := k) (by rw [List.getElem?_set_ne (Ne.symm hki)]; exact hk_eq), hcu⟩
            · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact ⟨u', hu', hcu⟩
        · simp [hlt] at hrupd

private theorem stateContainsSymBWithTy_preserved_of_update_eq {Ω Ω' : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (heq : ∀ σ τ, valContainsSymBWithTy w σ τ = valContainsSymBWithTy u σ τ)
    {σ : SymId} {τ : Ty} :
    stateContainsSymBWithTy Ω' σ τ ↔ stateContainsSymBWithTy Ω σ τ := by
  constructor
  · intro hc
    rcases stateContainsSymBWithTy_of_update hall hupd hc with h₀ | hw
    · exact h₀
    · rw [heq] at hw; exact stateContainsSymBWithTy_of_lookup hlook hw
  · intro hc
    rcases State.update_eq_root_cases hupd with
      ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
    · rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
      · by_cases hid : id' = id
        · subst hid; change Ω.get? id' = some u at hlook; rw [hlook] at hg; cases hg; rw [← heq] at hcu
          exact .inl ⟨id', w, State.set_self .., hcu⟩
        · exact .inl ⟨id', u', by rw [State.set_ne _ _ hid]; exact hg, hcu⟩
      · exact .inr ⟨A', hA', u', hu', hcu⟩
    · cases hr : h.root with
      | id id =>
        simp only [Hole.ofRoot, hr, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
        subst hrupd
        have hvl : v_r.lookup (holeToValHole h) = some u := by
          have hl := hlook
          rw [← ofRoot_append_holeToValHole h,
            State.lookup_append (by simpa [Hole.ofRoot, hr, State.lookup] using hlook_r)] at hl
          exact hl
        rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
        · by_cases hid : id' = id
          · subst hid; rw [hlook_r] at hg; cases hg
            exact .inl ⟨id', v_r', State.set_self ..,
              by rw [valContainsSymBWithTy_eq_of_update hvl hv_upd heq σ τ]; exact hcu⟩
          · exact .inl ⟨id', u', by rw [State.set_ne _ _ hid]; exact hg, hcu⟩
        · exact .inr ⟨A', hA', u', hu', hcu⟩
      | abs absId idx =>
        simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
        simp only [Hole.ofRoot, hr, State.update] at hrupd
        cases hfind : Ω.findAbs? absId with
        | none => rw [hfind] at hlook_r; cases hlook_r
        | some A =>
          rw [hfind] at hlook_r hrupd
          by_cases hlt : idx < A.vals.length
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
            have hlook_root : Ω.lookup (Hole.ofRoot h.root) = some v_r := by
              simp [Hole.ofRoot, hr, State.lookup, hfind, hlook_r]
            have hvl : v_r.lookup (holeToValHole h) = some u := by
              have hl := hlook
              rw [← ofRoot_append_holeToValHole h, State.lookup_append hlook_root] at hl
              exact hl
            rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
            · exact .inl ⟨id', u', hg, hcu⟩
            · refine .inr ⟨if A'.absId == absId then { A' with vals := A.vals.set idx v_r' } else A',
                List.mem_map.mpr ⟨A', hA', rfl⟩, ?_⟩
              by_cases hBeq : A'.absId == absId
              · have hBA : A' = A := regionAbs_eq_of_findAbs? hall hfind hA' hBeq
                subst hBA; simp only [hBeq, ↓reduceIte]; dsimp only at hlook_r
                obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hu'
                by_cases hki : k = idx
                · subst hki; rw [hlook_r] at hk_eq; cases hk_eq
                  exact ⟨v_r', List.mem_of_getElem? (List.getElem?_set_self hlt),
                    by rw [valContainsSymBWithTy_eq_of_update hvl hv_upd heq σ τ]; exact hcu⟩
                · exact ⟨u', List.mem_of_getElem? (i := k) (by rw [List.getElem?_set_ne (Ne.symm hki)]; exact hk_eq), hcu⟩
              · simp [hBeq]; exact ⟨u', hu', hcu⟩
          · simp [hlt] at hrupd

private theorem state_abs_map_projs_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map, Function.comp_def]
    exact List.map_congr_left fun B _ => by split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem state_abs_map_id_projs_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map, Function.comp_def]
    exact List.map_congr_left fun B _ => by split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem mem_stateValSymBs_of_lookup {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u) (hc : valContainsSymB σ u = Bool.true) :
    σ ∈ stateValSymBs Ω := by
  induction h generalizing u with
  | id id => exact mem_stateValSymBs_iff.mpr (.inl ⟨id, u, hlook, hc⟩)
  | abs absId idx =>
    dsimp only [State.lookup] at hlook
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hlook; cases hlook
    | some A =>
      rw [hf] at hlook
      exact mem_stateValSymBs_iff.mpr (.inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hlook, hc⟩)
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_› (by simp [valContainsSymB, hc])

theorem StateProjWF.of_projs_preserved {Ω Ω' : State} (hproj : StateProjWF Ω)
    (hprojs_map : Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)))
    (hin_nd : ∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup)
    (hout_nd : ∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup)
    (hsb_sub : ∀ σ, σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω)
    (hany_sub : ∀ σ τ, stateContainsAnySymWithTy Ω' σ τ →
      stateContainsAnySymWithTy Ω σ τ ∨ (∀ A ∈ Ω.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs))
    (hsymB_iff : ∀ σ τ, stateContainsSymBWithTy Ω' σ τ ↔ stateContainsSymBWithTy Ω σ τ) :
    StateProjWF Ω' := by
  have hprojs_only : Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
    have h := congrArg (List.map Prod.snd) hprojs_map
    simpa [List.map_map, Function.comp_def] using h
  have mem_projs_orig : ∀ {A' : RegionAbs}, A' ∈ Ω'.abs → ∃ A ∈ Ω.abs, A'.absId = A.absId ∧ A'.projs = A.projs := by
    intro A' hA'
    have hmem : (A'.absId, A'.projs) ∈ Ω.abs.map (fun A => (A.absId, A.projs)) := by
      rw [← hprojs_map]; exact List.mem_map_of_mem hA'
    obtain ⟨A, hA, hpeq⟩ := List.mem_map.mp hmem
    have hpair := Prod.mk.inj hpeq
    exact ⟨A, hA, hpair.1.symm, hpair.2.symm⟩
  have hsb_type_iff : ∀ σ τ, StateSymBType Ω' σ τ ↔ StateSymBType Ω σ τ := by
    intro σ τ; constructor
    · rintro (hv | ⟨B', hB', ℓ, hkp⟩)
      · exact .inl ((hsymB_iff σ τ).mp hv)
      · obtain ⟨B, hB, _, hpeq⟩ := mem_projs_orig hB'
        exact .inr ⟨B, hB, ℓ, hpeq ▸ hkp⟩
    · rintro (hv | ⟨B, hB, ℓ, hkp⟩)
      · exact .inl ((hsymB_iff σ τ).mpr hv)
      · have hmem : (B.absId, B.projs) ∈ Ω'.abs.map (fun A => (A.absId, A.projs)) := by
          rw [hprojs_map]; exact List.mem_map_of_mem hB
        obtain ⟨B', hB', hpeq⟩ := List.mem_map.mp hmem
        have hpair := Prod.mk.inj hpeq
        exact .inr ⟨B', hB', ℓ, hpair.2 ▸ hkp⟩
  refine ⟨hin_nd, hout_nd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A' hA' ℓ σ τ hkp hm
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.noKeyPresInValSymBs A hA ℓ σ τ (hpeq ▸ hkp) (hsb_sub σ hm)
  · intro A' hA' ℓ σ τ hkp ⟨τ', hca⟩
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    rcases hany_sub σ τ' hca with h₀ | hno
    · exact hproj.noKeyPresInValSyms A hA ℓ σ τ (hpeq ▸ hkp) ⟨τ', h₀⟩
    · exact hno A hA ℓ τ (hpeq ▸ hkp)
  · intro A₁' hA₁' ℓ₁ σ τ₁ hkp₁ A₂' hA₂' ℓ₂ τ₂ hkp₂
    obtain ⟨A₁, hA₁, _, hpeq₁⟩ := mem_projs_orig hA₁'
    obtain ⟨A₂, hA₂, _, hpeq₂⟩ := mem_projs_orig hA₂'
    exact hproj.keyPresUnique A₁ hA₁ ℓ₁ σ τ₁ (hpeq₁ ▸ hkp₁) A₂ hA₂ ℓ₂ τ₂ (hpeq₂ ▸ hkp₂)
  · intro A₁' hA₁' ℓ₁ σ τ₁ hkp₁ A₂' hA₂' ℓ₂ τ₂ hkp₂
    obtain ⟨A₁, hA₁, hid₁, hpeq₁⟩ := mem_projs_orig hA₁'
    obtain ⟨A₂, hA₂, hid₂, hpeq₂⟩ := mem_projs_orig hA₂'
    rw [hid₁, hid₂]
    exact hproj.keyPresUniqueAbs A₁ hA₁ ℓ₁ σ τ₁ (hpeq₁ ▸ hkp₁) A₂ hA₂ ℓ₂ τ₂ (hpeq₂ ▸ hkp₂)
  · intro A' hA' ℓ σ τ hkp ℓ' τ' hkp'
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.keyPresUniqueLoan A hA ℓ σ τ (hpeq ▸ hkp) ℓ' τ' (hpeq ▸ hkp')
  · intro A' hA' ℓ σ τ hkp
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    have hpb_eq : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == σ)).sum =
        (Ω.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == σ)).sum := by
      have h1 : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == σ)) =
          (Ω'.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjBorrows && (p.symId == σ) := by
        simp [List.map_map, Function.comp_def]
      have h2 : (Ω.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == σ)) =
          (Ω.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjBorrows && (p.symId == σ) := by
        simp [List.map_map, Function.comp_def]
      rw [h1, h2, hprojs_only]
    have hpl_eq : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == σ)).sum =
        (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == σ)).sum := by
      have h1 : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == σ)) =
          (Ω'.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjLoans && (p.symId == σ) := by
        simp [List.map_map, Function.comp_def]
      have h2 : (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == σ)) =
          (Ω.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjLoans && (p.symId == σ) := by
        simp [List.map_map, Function.comp_def]
      rw [h1, h2, hprojs_only]
    rw [hpb_eq, hpl_eq]
    exact hproj.keyPresHasMoreProjLoans A hA ℓ σ τ (hpeq ▸ hkp)
  · intro A' hA' σ τ R hpb hm
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.noProjBorrowsInValSymBs A hA σ τ R (hpeq ▸ hpb) (hsb_sub σ hm)
  · intro A' hA' σ τ hst τ' R hpl
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.projLoansEqUpToRegions A hA σ τ ((hsb_type_iff σ τ).mp hst) τ' R (hpeq ▸ hpl)
  · intro A' hA' σ τ hst τ' R hpl
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.projLoansRefRegionMatch A hA σ τ ((hsb_type_iff σ τ).mp hst) τ' R (hpeq ▸ hpl)
  · intro σ τ hst
    exact hproj.noRefInRef σ τ ((hsb_type_iff σ τ).mp hst)
  · intro σ
    have heq : (Ω'.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
        (Ω.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
      have : ∀ (As : List RegionAbs),
          (As.flatMap fun A =>
            (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
          ((As.map RegionAbs.projs).flatMap fun ps =>
            (ps.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
        intro As; induction As with
        | nil => rfl
        | cons x xs ih => simp [List.flatMap_cons, ih]
      rw [this Ω'.abs, this Ω.abs, hprojs_only]
    rw [heq]; exact hproj.projLoanRegionsNodup σ

theorem StateProjWF.preserves_endSharedReservedBorrow {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some v) (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInAbs : h.insideAbs = Bool.false) (hupd : Ω.update h (.bot v.ty) = some Ω') :
    StateProjWF Ω' := by
  have hu_sb : ∀ σ τ, valContainsSymBWithTy v σ τ = Bool.false := fun _ _ => by
    rcases hv with ⟨τ_b, rfl | rfl⟩ <;> rfl
  have habs : Ω'.abs = Ω.abs := State.abs_of_update_insideAbs_false hupd hnotInAbs
  refine hproj.of_projs_preserved (by rw [habs]) (fun A' hA' => hproj.inSlotNodup A' (habs ▸ hA'))
    (fun A' hA' => hproj.outSlotNodup A' (habs ▸ hA'))
    (fun σ hm => by
      rcases mem_stateValSymBs_of_update hall hupd hm with h₀ | hbot
      · exact h₀
      · simp [valAllSymBs] at hbot)
    (fun σ τ hc => by
      rcases stateContainsAnySymWithTy_of_update hall hupd hc with h₀ | hbot
      · exact .inl h₀
      · simp [valContainsAnySymWithTy] at hbot)
    (fun σ τ => stateContainsSymBWithTy_preserved_of_update_eq hall hlook hupd
      (fun _ _ => by rw [hu_sb]; rfl))

theorem StateProjWF.preserves_endSharedLoan {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hupd : Ω.update h v = some Ω') :
    StateProjWF Ω' := by
  refine hproj.of_projs_preserved (state_abs_map_id_projs_update hupd)
    (RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd
      (by simp [Val.activeLoansMutData, List.Sublist.refl]) hproj.inSlotNodup)
    (RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd rfl
      (by simp [Val.activeBorrowsMutData, List.Sublist.refl]) hproj.outSlotNodup)
    (fun σ hm => by
      rcases mem_stateValSymBs_of_update hall hupd hm with h₀ | hv
      · exact h₀
      · exact mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB, mem_valAllSymBs_iff.mp hv]))
    (fun σ τ hc => by
      rcases stateContainsAnySymWithTy_of_update hall hupd hc with h₀ | hv
      · exact .inl h₀
      · exact .inl (stateContainsAnySymWithTy_of_lookup hlook (by simp [valContainsAnySymWithTy, hv])))
    (fun σ τ => stateContainsSymBWithTy_preserved_of_update_eq hall hlook hupd (fun _ _ => rfl))

theorem StateProjWF.preserves_activateReserved {Ω Ω₃ Ω' : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω') :
    StateProjWF Ω' := by
  have hdisj : h_borrow.Disjoint h_loan := by
    have hatom : (Val.borrowRes ℓ τ_b).IsAtomic := Val.isAtomic_borrowRes ℓ
    rcases Hole.trichotomy_of_lookup_isAtomic hbor hatom hloan with ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · change Ω.lookup h_loan = some (.borrowRes ℓ τ_b) at hbor; rw [hloan] at hbor; cases hbor
      · have hln := hbor
        rw [State.lookup_append hloan, Val.lookup_prepend] at hln
        cases δ <;> try (simp [Val.lookup] at hln)
        have hc := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hln)
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hloan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v) := by
    rw [State.lookup_of_update_disjoint hdisj hupd₁]; exact hloan
  have hall₃ : Ω₃.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hall
  have habs₃ : Ω₃.abs = Ω.abs := State.abs_of_update_insideAbs_false hupd₁ hborNotAbs
  have habs' : Ω'.abs = Ω.abs := (State.abs_of_update_insideAbs_false hupd₂ hloanNotAbs).trans habs₃
  refine hproj.of_projs_preserved (by rw [habs'])
    (fun A' hA' => hproj.inSlotNodup A' (habs' ▸ hA'))
    (fun A' hA' => hproj.outSlotNodup A' (habs' ▸ hA'))
    (fun σ hm => by
      rcases mem_stateValSymBs_of_update hall₃ hupd₂ hm with hm₃ | hlm
      · rcases mem_stateValSymBs_of_update hall hupd₁ hm₃ with h₀ | hbm
        · exact h₀
        · simp only [valAllSymBs] at hbm
          exact mem_stateValSymBs_of_lookup hloan (by simp [valContainsSymB, mem_valAllSymBs_iff.mp hbm])
      · simp [valAllSymBs] at hlm)
    (fun σ τ' hc => by
      rcases stateContainsAnySymWithTy_of_update hall₃ hupd₂ hc with hc₃ | hlm
      · rcases stateContainsAnySymWithTy_of_update hall hupd₁ hc₃ with h₀ | hbm
        · exact .inl h₀
        · exact .inl (stateContainsAnySymWithTy_of_lookup hloan (by simpa [valContainsAnySymWithTy] using hbm))
      · simp [valContainsAnySymWithTy] at hlm)
    (fun σ τ' => by
      constructor
      · intro hc
        rcases stateContainsSymBWithTy_of_update hall₃ hupd₂ hc with hc₃ | hlm
        · rcases stateContainsSymBWithTy_of_update hall hupd₁ hc₃ with h₀ | hbm
          · exact h₀
          · exact stateContainsSymBWithTy_of_lookup hloan (by simpa [valContainsSymBWithTy] using hbm)
        · simp [valContainsSymBWithTy] at hlm
      · intro hc
        by_cases hinv : valContainsSymBWithTy v σ τ' = Bool.true
        · have hdisj' : h_loan.Disjoint h_borrow := hdisj.symm
          exact stateContainsSymBWithTy_of_lookup
            (by rw [State.lookup_of_update_disjoint hdisj' hupd₂]; exact State.lookup_of_update hupd₁)
            (by simp [valContainsSymBWithTy, hinv])
        · have hv_false : valContainsSymBWithTy v σ τ' = Bool.false := by
            cases h : valContainsSymBWithTy v σ τ' with | false => rfl | true => exact absurd h hinv
          have hc₃ : stateContainsSymBWithTy Ω₃ σ τ' :=
            stateContainsSymBWithTy_preserved_of_update hall hbor hupd₁ rfl hc
          exact stateContainsSymBWithTy_preserved_of_update hall₃ hloan₃ hupd₂
            (by simp [valContainsSymBWithTy, hv_false]) hc₃)

theorem StateProjWF.preserves_endMutBorrow {Ω Ω₁ Ω' : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) :
    StateProjWF Ω' := by
  have hdisj : h_loan.Disjoint h_borrow := disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
  have hloan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁]; exact hloan
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hall
  have habs₁ : Ω₁.abs = Ω.abs := State.abs_of_update_insideAbs_false hupd₁ hnotInAbs
  have hprojs' : Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) :=
    (state_abs_map_id_projs_update hupd₂).trans (by rw [habs₁])
  have hin_nd' : ∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup := by
    by_cases hia : h_loan.insideAbs = Bool.true
    · obtain ⟨hv_pl, _⟩ := Val.hasPlainTy_iff.mp (hplain_abs hia)
      have hv_lm : v.activeLoansMutData = [] := by
        have hgo : ∀ u : Val, u.isPlainVal = Bool.true → u.activeLoansMutData = [] := by
          intro u hu; induction u with
          | lit _ | rawPtr _ _ _ | bot _ | sym _ _ => rfl
          | pair a b iha ihb =>
            simp only [Val.isPlainVal, Bool.and_eq_true] at hu
            simp [Val.activeLoansMutData, iha hu.1, ihb hu.2]
          | left a _ ih | right a _ ih =>
            simp only [Val.isPlainVal] at hu; simpa [Val.activeLoansMutData] using ih hu
          | loanMut _ _ | loanShr _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
          | symB _ _ | ignored _ => simp [Val.isPlainVal] at hu
        exact hgo v hv_pl
      exact RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall₁ hloan₁ hupd₂
        (by rw [hv_lm]; exact List.nil_sublist _) (fun A hA => hproj.inSlotNodup A (habs₁ ▸ hA))
    · have hna : h_loan.insideAbs = Bool.false := by
        cases h : h_loan.insideAbs with | false => rfl | true => exact absurd h hia
      have habs' : Ω'.abs = Ω.abs := (State.abs_of_update_insideAbs_false hupd₂ hna).trans habs₁
      intro A' hA'; exact hproj.inSlotNodup A' (habs' ▸ hA')
  have hout_nd' : ∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup := by
    by_cases hia : h_loan.insideAbs = Bool.true
    · obtain ⟨hv_pl, hv_ty⟩ := Val.hasPlainTy_iff.mp (hplain_abs hia)
      have hv_bm : v.activeBorrowsMutData = [] := by
        have hgo : ∀ u : Val, u.isPlainVal = Bool.true → u.activeBorrowsMutData = [] := by
          intro u hu; induction u with
          | lit _ | rawPtr _ _ _ | bot _ | sym _ _ => rfl
          | pair a b iha ihb =>
            simp only [Val.isPlainVal, Bool.and_eq_true] at hu
            simp [Val.activeBorrowsMutData, iha hu.1, ihb hu.2]
          | left a _ ih | right a _ ih =>
            simp only [Val.isPlainVal] at hu; simpa [Val.activeBorrowsMutData] using ih hu
          | loanMut _ _ | loanShr _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
          | symB _ _ | ignored _ => simp [Val.isPlainVal] at hu
        exact hgo v hv_pl
      exact RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall₁ hloan₁ hupd₂
        (by rw [hv_ty]; rfl) (by rw [hv_bm]; exact List.nil_sublist _)
        (fun A hA => hproj.outSlotNodup A (habs₁ ▸ hA))
    · have hna : h_loan.insideAbs = Bool.false := by
        cases h : h_loan.insideAbs with | false => rfl | true => exact absurd h hia
      have habs' : Ω'.abs = Ω.abs := (State.abs_of_update_insideAbs_false hupd₂ hna).trans habs₁
      intro A' hA'; exact hproj.outSlotNodup A' (habs' ▸ hA')
  refine hproj.of_projs_preserved hprojs' hin_nd' hout_nd'
    (fun σ hm => by
      rcases mem_stateValSymBs_of_update hall₁ hupd₂ hm with hm₁ | hv
      · rcases mem_stateValSymBs_of_update hall hupd₁ hm₁ with h₀ | hbot
        · exact h₀
        · simp [valAllSymBs] at hbot
      · exact mem_stateValSymBs_of_lookup hbor (by simp [valContainsSymB, mem_valAllSymBs_iff.mp hv]))
    (fun σ τ' hc => by
      rcases stateContainsAnySymWithTy_of_update hall₁ hupd₂ hc with hc₁ | hv
      · rcases stateContainsAnySymWithTy_of_update hall hupd₁ hc₁ with h₀ | hbot
        · exact .inl h₀
        · simp [valContainsAnySymWithTy] at hbot
      · exact .inl (stateContainsAnySymWithTy_of_lookup hbor (by simpa [valContainsAnySymWithTy] using hv)))
    (fun σ τ' => by
      constructor
      · intro hc
        rcases stateContainsSymBWithTy_of_update hall₁ hupd₂ hc with hc₁ | hv
        · rcases stateContainsSymBWithTy_of_update hall hupd₁ hc₁ with h₀ | hbot
          · exact h₀
          · exfalso; simp [valContainsSymBWithTy] at hbot
        · exact stateContainsSymBWithTy_of_lookup hbor (by simpa [valContainsSymBWithTy] using hv)
      · intro hc
        by_cases hinv : valContainsSymBWithTy v σ τ' = Bool.true
        · exact stateContainsSymBWithTy_of_lookup (State.lookup_of_update hupd₂) hinv
        · have hv_false : valContainsSymBWithTy v σ τ' = Bool.false := by
            cases h : valContainsSymBWithTy v σ τ' with | false => rfl | true => exact absurd h hinv
          have hc₁ : stateContainsSymBWithTy Ω₁ σ τ' :=
            stateContainsSymBWithTy_preserved_of_update hall hbor hupd₁
              (by simp [valContainsSymBWithTy, hv_false]) hc
          exact stateContainsSymBWithTy_preserved_of_update hall₁ hloan₁ hupd₂ rfl hc₁)

theorem StateProjWF.preserves_expandPair {Ω Ω' : State}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω') :
    StateProjWF Ω' := by
  refine hproj.of_projs_preserved (state_abs_map_id_projs_update hupd)
    (RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd
      (by simp [Val.activeLoansMutData, List.Sublist.refl]) hproj.inSlotNodup)
    (RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd rfl
      (by simp [Val.activeBorrowsMutData, List.Sublist.refl]) hproj.outSlotNodup)
    (fun σ' hm => by
      rcases mem_stateValSymBs_of_update hall hupd hm with h₀ | hpair
      · exact h₀
      · simp [valAllSymBs] at hpair)
    (fun σ' τ' hc => by
      rcases stateContainsAnySymWithTy_of_update hall hupd hc with h₀ | hpair
      · exact .inl h₀
      · simp only [valContainsAnySymWithTy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (fun A hA ℓ τ'' hkp => hfresh₀ (.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨.keyPres ℓ σ₀ τ'', hkp, by simp [AbsProj.containsSym]⟩⟩))
        · exact .inr (fun A hA ℓ τ'' hkp => hfresh₁ (.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨.keyPres ℓ σ₁ τ'', hkp, by simp [AbsProj.containsSym]⟩⟩)))
    (fun σ' τ' => stateContainsSymBWithTy_preserved_of_update_eq hall hlook hupd
      (fun _ _ => by simp [valContainsSymBWithTy]))

private theorem combineAdtBackTys_nil (s : LLBC.AdtSpec) :
    combineAdtBackTys [] s = none := by
  refine @LLBC.AdtSpec.rec
    (motive_1 := fun τs => giveBackDataTyList? [] τs = none)
    (motive_2 := fun s => combineAdtBackTys [] s = none)
    (motive_3 := fun τ => giveBackDataTyLLBC? [] τ = none)
    rfl ?_ ?_ rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  · intro hd tl ihd itl
    simp [giveBackDataTyList?, ihd, itl, combinePairBackTy]
  · intro name typeArgs _ _ _ rs bms it
    simp only [combineAdtBackTys, it]
    have hf : ∀ acc, acc = none → ∀ ps : List (LLBC.RegionVar × Option LLBC.ModelTy),
        ps.foldl (fun acc x => match x.snd with
          | some m => if ([] : List _).contains x.fst = true then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
          | none => acc) acc = none := by
      intro acc hacc ps; subst hacc
      induction ps with
      | nil => rfl
      | cons p ps' ih =>
        rcases p with ⟨ρ, bm⟩
        cases bm with | none => exact ih | some m => simpa [List.foldl_cons] using ih
    exact congrArg (combinePairBackTy · none) (hf none rfl (rs.zip bms))
  · intro _ _ ih₀ ih₁; simp [giveBackDataTyLLBC?, ih₀, ih₁, combinePairBackTy]
  · intro _ _ ih₀ ih₁; simp [giveBackDataTyLLBC?, ih₀, ih₁]
  · intro _ _ _; rfl
  · intro _ _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ ih; exact ih

theorem giveBackDataTy?_nil (τ : Ty) : giveBackDataTy? [] τ = none := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ =>
    simp [giveBackDataTy?]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp [giveBackDataTy?, ih₀, ih₁, combinePairBackTy]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp [giveBackDataTy?, ih₀, ih₁]
  | adt s =>
    simpa [giveBackDataTy?] using combineAdtBackTys_nil s

private theorem stateContainsAnySymWithTy_fresh_false {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (τ : Ty) : ¬ stateContainsAnySymWithTy Ω σ τ :=
  fun h => hfresh (stateContainsSym_of_stateContainsAnySymWithTy h)

private theorem state_not_containsAnySym_after_replace {Ω Ω₁ : State} {h : Hole} {u w : Val}
    (_hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    {σ : SymId} (hu_sym : u.containsSym σ = Bool.true)
    (hw_sym : ∀ τ, valContainsAnySymWithTy w σ τ = Bool.false) :
    ∀ τ, ¬ stateContainsAnySymWithTy Ω₁ σ τ := by
  have hw_cnt : w.countSym σ = 0 := by
    cases hc : w.countSym σ with
    | zero => rfl
    | succ k =>
      exfalso
      have hw_c : w.containsSym σ = Bool.true := Val.containsSym_iff_countSym_pos.mpr (by omega)
      have ⟨τ, hτ⟩ : ∃ τ, valContainsAnySymWithTy w σ τ = Bool.true := by
        clear _hall hu hlook hupd huniq hu_sym hw_sym hc k
        induction w with
        | sym σ' τ' | symB σ' τ' =>
          simp only [Val.containsSym, beq_iff_eq] at hw_c
          exact ⟨τ', by simp [valContainsAnySymWithTy, hw_c]⟩
        | pair a b iha ihb =>
          simp only [Val.containsSym, Bool.or_eq_true] at hw_c
          rcases hw_c with ha | hb
          · obtain ⟨τ, hτ⟩ := iha ha; exact ⟨τ, by simp [valContainsAnySymWithTy, hτ]⟩
          · obtain ⟨τ, hτ⟩ := ihb hb; exact ⟨τ, by simp [valContainsAnySymWithTy, hτ]⟩
        | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
          simp only [Val.containsSym] at hw_c
          obtain ⟨τ, hτ⟩ := ih hw_c; exact ⟨τ, by simp [valContainsAnySymWithTy, hτ]⟩
        | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
          cases hw_c
      rw [hw_sym τ] at hτ; cases hτ
  have hu_pos : 1 ≤ u.countSym σ := Val.containsSym_iff_countSym_pos.mp hu_sym
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance (valStepAdditive_countSym σ) hlook hupd huniq
  have ⟨hcnt, hpair, habs, hcross⟩ := (atMostOneSym_iff).mp (hu σ)
  have hz₁ : IsZeroOf (Val.countSym σ) Ω₁ := by
    cases hin : h.insideAbs with
    | false =>
      obtain ⟨id₀, v₀, v₀', hv₀, hΩ₁, hle, heq⟩ := hfalse hin
      have hv₀_le := hcnt id₀ v₀ hv₀
      have hv₀'_z : v₀'.countSym σ = 0 := by omega
      have hv₀_pos : 1 ≤ v₀.countSym σ := by omega
      rw [hΩ₁]
      refine ⟨fun id' z hg' => ?_, ?_⟩
      · by_cases hid : id' = id₀
        · subst hid; rw [State.set_self] at hg'; cases hg'; exact hv₀'_z
        · rw [State.set_ne _ _ hid] at hg'; exact hpair id₀ id' v₀ z (Ne.symm hid) hv₀ hg' hv₀_pos
      · simp only [State.set_abs]
        cases ha : absSumCnt (Val.countSym σ) Ω.abs with
        | zero => rfl
        | succ m => exfalso; exact hcross ⟨⟨id₀, v₀, hv₀, hv₀_pos⟩, by omega⟩
    | true =>
      obtain ⟨henv, hle, heq⟩ := htrue hin
      have habs'_z : absSumCnt (Val.countSym σ) Ω₁.abs = 0 := by omega
      have habs_pos : 1 ≤ absSumCnt (Val.countSym σ) Ω.abs := by omega
      refine ⟨fun id' z hg' => ?_, habs'_z⟩
      have hg : Ω id' = some z := by simpa [State.get?, henv] using hg'
      cases hz_c : z.countSym σ with
      | zero => rfl
      | succ k => exfalso; exact hcross ⟨⟨id', z, hg, by omega⟩, habs_pos⟩
  intro τ hc₁
  rcases hc₁ with ⟨id', z, hg', hcz⟩ | ⟨A', hA', z, hz, hcz⟩
  · have hpos := valCountSym_pos_of_valContainsAnySymWithTy hcz
    rw [hz₁.1 id' z hg'] at hpos; omega
  · have hpos := valCountSym_pos_of_valContainsAnySymWithTy hcz
    have hpos_abs := absSumCnt_pos_of_mem hA' hz hpos
    rw [hz₁.2] at hpos_abs; omega

private theorem not_stateSymBType_of_replace_symB {Ω Ω₁ : State} {h : Hole} {τ₀ : Ty} {w : Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym) (hproj : StateProjWF Ω)
    {σ : SymId} (hlook : Ω.lookup h = some (.symB σ τ₀)) (hupd : Ω.update h w = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (hw_sym : ∀ τ, valContainsAnySymWithTy w σ τ = Bool.false) :
    (∀ τ, ¬ stateContainsAnySymWithTy Ω₁ σ τ) ∧
    (∀ A ∈ Ω.abs, ∀ ℓ τ, AbsProj.keyPres ℓ σ τ ∉ A.projs) := by
  have hno_any := state_not_containsAnySym_after_replace hall hu hlook hupd huniq
    (by simp [Val.containsSym]) hw_sym
  have hno_kp : ∀ A ∈ Ω.abs, ∀ ℓ τ, AbsProj.keyPres ℓ σ τ ∉ A.projs := fun A hA ℓ τ hkp =>
    hproj.noKeyPresInValSyms A hA ℓ σ τ hkp
      ⟨τ₀, stateContainsAnySymWithTy_of_lookup hlook (by simp [valContainsAnySymWithTy])⟩
  exact ⟨hno_any, hno_kp⟩

private theorem list_filterMap_expandSymPair_nodup {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hne : σ₀ ≠ σ₁) (hne₀ : σ₀ ≠ σ) (hne₁ : σ₁ ≠ σ)
    {ps : List AbsProj}
    (hnd_slot : (ps.filterMap AbsProj.projLoansSlotData?).Nodup)
    (hnd_reg : ((ps.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Nodup)
    (hf₀ : ∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId ≠ σ₀)
    (hf₁ : ∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId ≠ σ₁) :
    ((ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).filterMap AbsProj.projLoansSlotData?).Nodup := by
  have hmem_char : ∀ {qs : List AbsProj} {k : SlotKey} {dty : DataTy},
      (∀ p ∈ qs, p.isProjLoans = Bool.true → p.symId ≠ σ₀) →
      (∀ p ∈ qs, p.isProjLoans = Bool.true → p.symId ≠ σ₁) →
      (k, dty) ∈ (qs.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).filterMap AbsProj.projLoansSlotData? →
      ((k, dty) ∈ qs.filterMap AbsProj.projLoansSlotData? ∧ ∀ R, k ≠ .symProj σ₀ R ∧ k ≠ .symProj σ₁ R) ∨
      (∃ R τ₀' τ₁', (k = .symProj σ₀ R ∨ k = .symProj σ₁ R) ∧
        AbsProj.projLoans σ (.pair τ₀' τ₁') R ∈ qs ∧ R ≠ []) := by
    intro qs k dty hq₀ hq₁ hm
    rw [List.mem_filterMap] at hm
    obtain ⟨p', hp', hsd⟩ := hm
    rw [List.mem_flatMap] at hp'
    obtain ⟨p, hp, hp'_mem⟩ := hp'
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      simp only [AbsProj.expandSymPair, List.mem_singleton] at hp'_mem; subst hp'_mem
      simp [AbsProj.projLoansSlotData?] at hsd
    | projLoans σ' τ' R =>
      by_cases hσ : σ' = σ
      · subst hσ
        cases τ' with
        | pair τ₀' τ₁' =>
          simp only [AbsProj.expandSymPair, beq_self_eq_true, ↓reduceIte, List.mem_append] at hp'_mem
          rcases hp'_mem with h₀ | h₁
          · split at h₀ <;> simp at h₀
            subst h₀
            simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
            obtain ⟨d, hgb, heq⟩ := hsd; cases heq
            have hR : R ≠ [] := fun hr => by subst hr; rw [giveBackDataTy?_nil] at hgb; cases hgb
            exact .inr ⟨R, τ₀', τ₁', .inl rfl, hp, hR⟩
          · split at h₁ <;> simp at h₁
            subst h₁
            simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
            obtain ⟨d, hgb, heq⟩ := hsd; cases heq
            have hR : R ≠ [] := fun hr => by subst hr; rw [giveBackDataTy?_nil] at hgb; cases hgb
            exact .inr ⟨R, τ₀', τ₁', .inr rfl, hp, hR⟩
        | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ | sum _ _ | adt _ =>
          simp only [AbsProj.expandSymPair, List.mem_singleton] at hp'_mem
          subst hp'_mem
          simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
          obtain ⟨d, hgb, heq⟩ := hsd; cases heq
          refine .inl ⟨List.mem_filterMap.mpr ⟨_, hp, by simp [AbsProj.projLoansSlotData?, hgb]⟩,
            fun R' => ⟨fun he => ?_, fun he => ?_⟩⟩
          · cases he; exact hq₀ _ hp rfl rfl
          · cases he; exact hq₁ _ hp rfl rfl
      · have hfalse : (σ' == σ) = Bool.false := beq_false_of_ne hσ
        cases τ' <;> simp only [AbsProj.expandSymPair, hfalse, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton] at hp'_mem <;> subst hp'_mem <;>
        · simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
          obtain ⟨d, hgb, heq⟩ := hsd; cases heq
          refine .inl ⟨List.mem_filterMap.mpr ⟨_, hp, by simp [AbsProj.projLoansSlotData?, hgb]⟩,
            fun R' => ⟨fun he => ?_, fun he => ?_⟩⟩
          · cases he; exact hq₀ _ hp rfl rfl
          · cases he; exact hq₁ _ hp rfl rfl
  induction ps with
  | nil => simp
  | cons p ps' ih =>
    simp only [List.flatMap_cons, List.filterMap_append, List.nodup_append]
    have hf₀' : ∀ q ∈ ps', q.isProjLoans = Bool.true → q.symId ≠ σ₀ :=
      fun q hq => hf₀ q (.tail _ hq)
    have hf₁' : ∀ q ∈ ps', q.isProjLoans = Bool.true → q.symId ≠ σ₁ :=
      fun q hq => hf₁ q (.tail _ hq)
    have hnd_slot' : (ps'.filterMap AbsProj.projLoansSlotData?).Nodup := by
      simp only [List.filterMap_cons] at hnd_slot
      cases h : p.projLoansSlotData? <;> rw [h] at hnd_slot
      · exact hnd_slot
      · exact (List.nodup_cons.mp hnd_slot).2
    have hnd_reg' : ((ps'.filter fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions).Nodup := by
      simp only [List.filter_cons] at hnd_reg
      split at hnd_reg
      · simp only [List.flatMap_cons, List.nodup_append] at hnd_reg; exact hnd_reg.2.1
      · exact hnd_reg
    refine ⟨?_, ih hnd_slot' hnd_reg' hf₀' hf₁', ?_⟩
    · cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        simp [AbsProj.expandSymPair, AbsProj.projLoansSlotData?, List.filterMap_cons, List.filterMap_nil]
      | projLoans σ' τ' R =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | pair τ₀' τ₁' =>
            simp only [AbsProj.expandSymPair, beq_self_eq_true, ↓reduceIte,
              List.filterMap_append, List.nodup_append]
            refine ⟨?_, ?_, ?_⟩
            · cases Ty.containsAnyRegion R τ₀' with
              | false => simp
              | true =>
                simp only [↓reduceIte, List.filterMap_cons, List.filterMap_nil]
                cases (AbsProj.projLoans σ₀ τ₀' R).projLoansSlotData? <;> simp
            · cases Ty.containsAnyRegion R τ₁' with
              | false => simp
              | true =>
                simp only [↓reduceIte, List.filterMap_cons, List.filterMap_nil]
                cases (AbsProj.projLoans σ₁ τ₁' R).projLoansSlotData? <;> simp
            · intro a ha b hb heq; subst heq
              cases hc₀ : Ty.containsAnyRegion R τ₀' with
              | false => simp [hc₀] at ha
              | true =>
                cases hc₁ : Ty.containsAnyRegion R τ₁' with
                | false => simp [hc₁] at hb
                | true =>
                  simp only [hc₀, hc₁, ↓reduceIte, List.mem_filterMap, List.mem_singleton] at ha hb
                  obtain ⟨_, rfl, ha'⟩ := ha
                  obtain ⟨_, rfl, hb'⟩ := hb
                  simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at ha' hb'
                  obtain ⟨_, _, rfl⟩ := ha'; obtain ⟨_, _, hcon⟩ := hb'
                  cases hcon; exact absurd rfl hne
          | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ | sum _ _ | adt _ =>
            simp only [AbsProj.expandSymPair, List.filterMap_cons, List.filterMap_nil]
            split <;> simp
        · cases τ' <;> simp only [AbsProj.expandSymPair, beq_false_of_ne hσ, Bool.false_eq_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil] <;> split <;> simp
    · intro x hx y hy heq; subst heq
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        simp [AbsProj.expandSymPair, AbsProj.projLoansSlotData?, List.filterMap_cons, List.filterMap_nil] at hx
      | projLoans σ' τ' R =>
        by_cases hσ : σ' = σ
        · subst σ'
          cases τ' with
          | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ | sum _ _ | adt _ =>
            simp only [AbsProj.expandSymPair, List.filterMap_cons, List.filterMap_nil] at hx
            split at hx
            · simp at hx
            · simp only [List.mem_singleton] at hx; subst hx
              rename_i sx hsd
              rcases hmem_char hf₀' hf₁' hy with ⟨hy_orig, _⟩ | ⟨R', _, _, hy_cases, _, _⟩
              · simp only [List.filterMap_cons, hsd, List.nodup_cons] at hnd_slot
                exact hnd_slot.1 hy_orig
              · simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
                obtain ⟨d, _, heq_x⟩ := hsd
                rcases hy_cases with hyc | hyc <;> rw [← heq_x] at hyc <;> cases hyc
                · exact hf₀ _ (.head _) rfl rfl
                · exact hf₁ _ (.head _) rfl rfl
          | pair τ₀' τ₁' =>
            simp only [AbsProj.expandSymPair, beq_self_eq_true, ↓reduceIte,
              List.filterMap_append, List.mem_append] at hx
            have hx_cases : x.1 = .symProj σ₀ R ∨ x.1 = .symProj σ₁ R := by
              rcases hx with hx₀ | hx₁
              · cases hc₀ : Ty.containsAnyRegion R τ₀' with
                | false => simp [hc₀] at hx₀
                | true =>
                  simp only [hc₀, ↓reduceIte, List.mem_filterMap, List.mem_singleton] at hx₀
                  obtain ⟨_, rfl, hsd₀⟩ := hx₀
                  simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd₀
                  obtain ⟨_, _, hkx⟩ := hsd₀; rw [← hkx]; exact .inl rfl
              · cases hc₁ : Ty.containsAnyRegion R τ₁' with
                | false => simp [hc₁] at hx₁
                | true =>
                  simp only [hc₁, ↓reduceIte, List.mem_filterMap, List.mem_singleton] at hx₁
                  obtain ⟨_, rfl, hsd₁⟩ := hx₁
                  simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd₁
                  obtain ⟨_, _, hkx⟩ := hsd₁; rw [← hkx]; exact .inr rfl
            rcases hmem_char hf₀' hf₁' hy with ⟨_, hno⟩ | ⟨R', τ₀'', τ₁'', hy_cases, hmem', hR'⟩
            · rcases hx_cases with h | h
              · exact (hno R).1 h
              · exact (hno R).2 h
            · have hReq : R = R' := by
                rcases hx_cases with h | h <;> rcases hy_cases with hyc | hyc <;> rw [h] at hyc
                · cases hyc; rfl
                · cases hyc; exact absurd rfl hne
                · cases hyc; exact absurd rfl hne.symm
                · cases hyc; rfl
              subst hReq
              have hreg_head : R ++ ((ps'.filter fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions) =
                  ((AbsProj.projLoans σ (.pair τ₀' τ₁') R :: ps').filter fun q =>
                    q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions := by
                simp [AbsProj.isProjLoans, AbsProj.symId, AbsProj.regions]
              rw [← hreg_head, List.nodup_append] at hnd_reg
              obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil R hR'
              exact hnd_reg.2.2 r hr r (List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr
                ⟨hmem', by simp [AbsProj.isProjLoans, AbsProj.symId]⟩, hr⟩) rfl
        · have hfalse : (σ' == σ) = Bool.false := beq_false_of_ne hσ
          have hmem_x : x ∈ (AbsProj.projLoans σ' τ' R).projLoansSlotData?.toList := by
            cases τ' <;> simp only [AbsProj.expandSymPair, hfalse, Bool.false_eq_true, ↓reduceIte,
              List.filterMap_cons, List.filterMap_nil] at hx <;> split at hx <;> simp_all
          simp only [Option.mem_toList] at hmem_x
          rcases hmem_char hf₀' hf₁' hy with ⟨hy_orig, _⟩ | ⟨R', _, _, hy_cases, _, _⟩
          · simp only [List.filterMap_cons, hmem_x, List.nodup_cons] at hnd_slot
            exact hnd_slot.1 hy_orig
          · simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hmem_x
            obtain ⟨d, _, heq_x⟩ := hmem_x
            rcases hy_cases with hyc | hyc <;> rw [← heq_x] at hyc <;> cases hyc
            · exact hf₀ _ (.head _) rfl rfl
            · exact hf₁ _ (.head _) rfl rfl

private theorem filter_regions_sublist_expandSymPair {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hne : σ₀ ≠ σ₁) (hne₀ : σ₀ ≠ σ) (hne₁ : σ₁ ≠ σ) (ps : List AbsProj)
    (hpairs : ∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → ∃ τ₀' τ₁', τ' = .pair τ₀' τ₁')
    (hf₀ : ∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId ≠ σ₀)
    (hf₁ : ∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId ≠ σ₁) :
    (∀ s, (((ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
      (if s == σ then []
       else if s == σ₀ then
         ((ps.filter fun p => p.isProjLoans && (p.symId == σ) && match p with | .projLoans _ (.pair _ _) _ => true | _ => false).flatMap AbsProj.regions)
       else if s == σ₁ then
         ((ps.filter fun p => p.isProjLoans && (p.symId == σ) && match p with | .projLoans _ (.pair _ _) _ => true | _ => false).flatMap AbsProj.regions)
       else ((ps.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions))) := by
  intro s
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hpairs' : ∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → ∃ τ₀' τ₁', τ' = .pair τ₀' τ₁' :=
      fun τ' R hmem => hpairs τ' R (.tail _ hmem)
    have hf₀' : ∀ q ∈ ps, q.isProjLoans = Bool.true → q.symId ≠ σ₀ := fun q hq => hf₀ q (.tail _ hq)
    have hf₁' : ∀ q ∈ ps, q.isProjLoans = Bool.true → q.symId ≠ σ₁ := fun q hq => hf₁ q (.tail _ hq)
    have ih' := ih hpairs' hf₀' hf₁'
    simp only [List.flatMap_cons, List.filter_append, List.flatMap_append]
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      simp only [AbsProj.expandSymPair, List.filter_cons, List.filter_nil, AbsProj.isProjLoans,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]
      by_cases hs : s = σ
      · simp only [hs, beq_self_eq_true, ↓reduceIte] at ih' ⊢; exact ih'
      · by_cases hs₀ : s = σ₀
        · simp only [hs₀, beq_self_eq_true, ↓reduceIte] at ih' ⊢; exact ih'
        · by_cases hs₁ : s = σ₁
          · simp only [hs₁, beq_self_eq_true, ↓reduceIte] at ih' ⊢; exact ih'
          · simp only [beq_false_of_ne hs, beq_false_of_ne hs₀, beq_false_of_ne hs₁, Bool.false_eq_true, ↓reduceIte] at ih' ⊢; exact ih'
    | projLoans σ' τ' R =>
      by_cases hσ : σ' = σ
      · subst σ'
        cases τ' with
        | pair τ₀' τ₁' =>
          have hexp : AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁ (.projLoans σ (.pair τ₀' τ₁') R) =
              (if Ty.containsAnyRegion R τ₀' = true then [AbsProj.projLoans σ₀ τ₀' R] else []) ++
              (if Ty.containsAnyRegion R τ₁' = true then [AbsProj.projLoans σ₁ τ₁' R] else []) := by
            simp [AbsProj.expandSymPair]
          rw [hexp, List.filter_append, List.flatMap_append]
          by_cases hs : s = σ
          · simp only [hs, beq_self_eq_true, ↓reduceIte] at ih' ⊢
            have h0 : ((if Ty.containsAnyRegion R τ₀' = true then [AbsProj.projLoans σ₀ τ₀' R] else []).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions = [] := by
              cases Ty.containsAnyRegion R τ₀' <;> simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne₀]
            have h1 : ((if Ty.containsAnyRegion R τ₁' = true then [AbsProj.projLoans σ₁ τ₁' R] else []).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions = [] := by
              cases Ty.containsAnyRegion R τ₁' <;> simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne₁]
            rw [h0, h1, List.nil_append, List.nil_append]; exact ih'
          · by_cases hs₀ : s = σ₀
            · simp only [hs₀, beq_false_of_ne hne₀, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at ih' ⊢
              rw [List.filter_cons]
              simp only [AbsProj.isProjLoans, AbsProj.symId, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.flatMap_cons]
              refine List.Sublist.append ?_ ih'
              cases Ty.containsAnyRegion R τ₀' <;> cases Ty.containsAnyRegion R τ₁' <;>
                simp [AbsProj.regions, beq_false_of_ne hne.symm]
            · by_cases hs₁ : s = σ₁
              · simp only [hs₁, beq_false_of_ne hne₁, beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at ih' ⊢
                rw [List.filter_cons]
                simp only [AbsProj.isProjLoans, AbsProj.symId, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.flatMap_cons]
                refine List.Sublist.append ?_ ih'
                cases Ty.containsAnyRegion R τ₀' <;> cases Ty.containsAnyRegion R τ₁' <;>
                  simp [AbsProj.regions, beq_false_of_ne hne]
              · simp only [beq_false_of_ne hs, beq_false_of_ne hs₀, beq_false_of_ne hs₁, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
                have h0 : ((if Ty.containsAnyRegion R τ₀' = true then [AbsProj.projLoans σ₀ τ₀' R] else []).filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions = [] := by
                  cases Ty.containsAnyRegion R τ₀' <;> simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne (Ne.symm hs₀)]
                have h1 : ((if Ty.containsAnyRegion R τ₁' = true then [AbsProj.projLoans σ₁ τ₁' R] else []).filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions = [] := by
                  cases Ty.containsAnyRegion R τ₁' <;> simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne (Ne.symm hs₁)]
                rw [h0, h1, List.nil_append, List.nil_append, List.filter_cons]
                simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne (Ne.symm hs), Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                exact ih'
        | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ | sum _ _ | adt _ =>
          exfalso; obtain ⟨_, _, hcon⟩ := hpairs _ _ (.head _); cases hcon
      · have hfalse : (σ' == σ) = Bool.false := beq_false_of_ne hσ
        have hne₀' : σ' ≠ σ₀ := hf₀ _ (.head _) rfl
        have hne₁' : σ' ≠ σ₁ := hf₁ _ (.head _) rfl
        have hexp : AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁ (.projLoans σ' τ' R) = [.projLoans σ' τ' R] := by
          cases τ' <;> simp [AbsProj.expandSymPair, hfalse]
        rw [hexp, List.filter_cons, List.filter_nil]
        by_cases hs : s = σ
        · simp only [hs, beq_self_eq_true, ↓reduceIte] at ih' ⊢
          simp only [AbsProj.isProjLoans, AbsProj.symId, hfalse, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]; exact ih'
        · by_cases hs₀ : s = σ₀
          · simp only [hs₀, beq_false_of_ne hne₀, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at ih' ⊢
            rw [List.filter_cons]
            simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne₀', hfalse, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]; exact ih'
          · by_cases hs₁ : s = σ₁
            · simp only [hs₁, beq_false_of_ne hne₁, beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at ih' ⊢
              rw [List.filter_cons]
              simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne₁', hfalse, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]; exact ih'
            · simp only [beq_false_of_ne hs, beq_false_of_ne hs₀, beq_false_of_ne hs₁, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
              rw [List.filter_cons]
              by_cases hcond : ((AbsProj.projLoans σ' τ' R).isProjLoans && ((AbsProj.projLoans σ' τ' R).symId == s)) = true
              · simp only [hcond, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                exact List.Sublist.append (List.Sublist.refl _) ih'
              · have hcond_f : ((AbsProj.projLoans σ' τ' R).isProjLoans && ((AbsProj.projLoans σ' τ' R).symId == s)) = false := by
                  cases h : (AbsProj.projLoans σ' τ' R).isProjLoans && ((AbsProj.projLoans σ' τ' R).symId == s) with
                  | false => rfl
                  | true => exact absurd h hcond
                simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]; exact ih'

theorem StateProjWF.preserves_expandSymPair {Ω Ω₁ : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some (.symB σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) :
    StateProjWF (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) := by
  let w := Val.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)
  let Ω' := Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁
  have hne₀ : σ₀ ≠ σ := fun he => by
    subst he
    exact hfresh₀ (stateContainsSym_of_stateContainsAnySymWithTy (τ := .pair τ₀ τ₁)
      (stateContainsAnySymWithTy_of_lookup hlook (by simp [valContainsAnySymWithTy])))
  have hne₁ : σ₁ ≠ σ := fun he => by
    subst he
    exact hfresh₁ (stateContainsSym_of_stateContainsAnySymWithTy (τ := .pair τ₀ τ₁)
      (stateContainsAnySymWithTy_of_lookup hlook (by simp [valContainsAnySymWithTy])))
  have hw_σ : ∀ τ, valContainsAnySymWithTy w σ τ = Bool.false := fun τ => by
    have ha₀ : valContainsAnySymWithTy (Val.mkSym σ₀ τ₀) σ τ = Bool.false := by
      cases h : τ₀.hasBorrows <;> simp [Val.mkSym, h, valContainsAnySymWithTy, beq_false_of_ne hne₀]
    have ha₁ : valContainsAnySymWithTy (Val.mkSym σ₁ τ₁) σ τ = Bool.false := by
      cases h : τ₁.hasBorrows <;> simp [Val.mkSym, h, valContainsAnySymWithTy, beq_false_of_ne hne₁]
    simp [w, valContainsAnySymWithTy, ha₀, ha₁]
  obtain ⟨hno_any_σ, hno_kp_σ⟩ := not_stateSymBType_of_replace_symB hall hu hproj hlook hupd huniq hw_σ
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hall
  have hno_σ₀ : ∀ A ∈ Ω₁.abs, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ₀ := by
    intro A hA p hp hpl heq
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    apply hfresh₀
    refine .inr ⟨A₀, hA₀, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    refine .inr ⟨p, hpeq ▸ hp, ?_⟩
    cases p <;> simp_all [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym]
  have hno_σ₁ : ∀ A ∈ Ω₁.abs, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ₁ := by
    intro A hA p hp hpl heq
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    apply hfresh₁
    refine .inr ⟨A₀, hA₀, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    refine .inr ⟨p, hpeq ▸ hp, ?_⟩
    cases p <;> simp_all [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym]
  have hin_nd₁ : ∀ A ∈ Ω₁.abs, A.inSlotData.Nodup :=
    RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd (by
      have hm₀ : (Val.mkSym σ₀ τ₀).activeLoansMutData = [] := by
        cases h : τ₀.hasBorrows <;> simp [Val.mkSym, h, Val.activeLoansMutData]
      have hm₁ : (Val.mkSym σ₁ τ₁).activeLoansMutData = [] := by
        cases h : τ₁.hasBorrows <;> simp [Val.mkSym, h, Val.activeLoansMutData]
      simp [Val.activeLoansMutData, hm₀, hm₁]) hproj.inSlotNodup
  have hin_nd' : ∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup := by
    intro A' hA'
    simp only [Ω', State.expandSymPairProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hA_nd := hin_nd₁ A hA
    simp only [RegionAbs.inSlotData, RegionAbs.expandSymPair, RegionAbs.projLoansData, List.nodup_append] at hA_nd ⊢
    refine ⟨hA_nd.1, ?_, ?_⟩
    · apply list_filterMap_expandSymPair_nodup hne hne₀ hne₁ hA_nd.2.1
      · have hreg := hproj.projLoanRegionsNodup σ
        have hprojs₁ := state_abs_map_projs_update hupd
        obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
        rw [← hpeq]
        clear hin_nd₁ hA_nd hno_σ₀ hno_σ₁ hall₁ hno_any_σ hno_kp_σ
        generalize hAbs : Ω.abs = As at hreg hA₀
        clear hAbs
        induction As with
        | nil => cases hA₀
        | cons C Cs ih =>
          simp only [List.flatMap_cons, List.nodup_append] at hreg
          rcases List.mem_cons.mp hA₀ with rfl | hA₀'
          · exact hreg.1
          · exact ih hreg.2.1 hA₀'
      · exact hno_σ₀ A hA
      · exact hno_σ₁ A hA
    · intro a ha b hb heq
      rw [List.mem_map] at ha
      obtain ⟨lm, hlm, rfl⟩ := ha
      rw [List.mem_filterMap] at hb
      obtain ⟨p', hp', hsd⟩ := hb
      cases p' with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.projLoansSlotData?] at hsd
      | projLoans _ _ _ =>
        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
        obtain ⟨d, _, hkeq⟩ := hsd; rw [← hkeq] at heq; cases heq
  have hout_nd₁ : ∀ A ∈ Ω₁.abs, A.outSlotData.Nodup :=
    RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd (by
      have hm₀ : (Val.mkSym σ₀ τ₀).ty = τ₀ := by
        cases h : τ₀.hasBorrows <;> simp [Val.mkSym, h, Val.ty]
      have hm₁ : (Val.mkSym σ₁ τ₁).ty = τ₁ := by
        cases h : τ₁.hasBorrows <;> simp [Val.mkSym, h, Val.ty]
      simp [Val.ty, hm₀, hm₁]) (by
      have hm₀ : (Val.mkSym σ₀ τ₀).activeBorrowsMutData = [] := by
        cases h : τ₀.hasBorrows <;> simp [Val.mkSym, h, Val.activeBorrowsMutData]
      have hm₁ : (Val.mkSym σ₁ τ₁).activeBorrowsMutData = [] := by
        cases h : τ₁.hasBorrows <;> simp [Val.mkSym, h, Val.activeBorrowsMutData]
      simp [Val.activeBorrowsMutData, hm₀, hm₁]) hproj.outSlotNodup
  have hout_nd' : ∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup := by
    intro A' hA'
    simp only [Ω', State.expandSymPairProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hA_nd := hout_nd₁ A hA
    have hpbd : (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).projBorrowsData = A.projBorrowsData := by
      simp only [RegionAbs.projBorrowsData, RegionAbs.expandSymPair]
      clear hA_nd hout_nd₁ hA
      induction A.projs with
      | nil => rfl
      | cons p ps ih =>
        cases p with
        | projBorrows s t R =>
          rw [List.flatMap_cons]; dsimp only [AbsProj.expandSymPair]
          rw [List.singleton_append, List.filterMap_cons, List.filterMap_cons]
          cases AbsProj.projBorrowsSlotData? (.projBorrows s t R) with
          | none => exact ih
          | some _ => exact congrArg _ ih
        | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp only [List.flatMap_cons, AbsProj.expandSymPair, List.singleton_append,
            List.filterMap_cons, AbsProj.projBorrowsSlotData?]
          exact ih
        | projLoans σ' τ' R =>
          rw [List.flatMap_cons, List.filterMap_append, List.filterMap_cons]
          simp only [AbsProj.projBorrowsSlotData?]
          have hnil : (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁ (.projLoans σ' τ' R)).filterMap
              AbsProj.projBorrowsSlotData? = [] := by
            have hgo : ∀ l : List AbsProj, (∀ q ∈ l, ∃ s t R', q = .projLoans s t R') →
                l.filterMap AbsProj.projBorrowsSlotData? = [] := fun l hl => by
              induction l with
              | nil => rfl
              | cons q qs ihq =>
                obtain ⟨_, _, _, rfl⟩ := hl q (.head _)
                simp only [List.filterMap_cons, AbsProj.projBorrowsSlotData?]
                exact ihq (fun z hz => hl z (.tail _ hz))
            apply hgo
            intro q hq
            by_cases hs : σ' = σ
            · subst hs; cases τ' <;> dsimp only [AbsProj.expandSymPair] at hq <;>
                try (simp only [List.mem_singleton] at hq; exact ⟨_, _, _, hq⟩)
              simp only [beq_self_eq_true, ↓reduceIte] at hq
              rcases List.mem_append.mp hq with h0 | h1
              · split at h0
                · simp only [List.mem_singleton] at h0; exact ⟨_, _, _, h0⟩
                · cases h0
              · split at h1
                · simp only [List.mem_singleton] at h1; exact ⟨_, _, _, h1⟩
                · cases h1
            · cases τ' <;> dsimp only [AbsProj.expandSymPair] at hq <;>
                (simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte,
                  List.mem_singleton] at hq; exact ⟨_, _, _, hq⟩)
          rw [hnil, List.nil_append]; exact ih
    have hout_eq : (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).outSlotData = A.outSlotData := by
      dsimp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData]
      rw [show (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).vals = A.vals from rfl, hpbd]
    rw [hout_eq]; exact hA_nd
  have hno_kp' : ∀ A' ∈ Ω'.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ A'.projs →
      s ∉ stateValSymBs Ω' ∧ (¬ ∃ t', stateContainsAnySymWithTy Ω' s t') := by
    intro A' hA' ℓ s t hkp
    simp only [Ω', State.expandSymPairProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.expandSymPair, List.mem_flatMap] at hkp
    obtain ⟨p, hp, hkp_mem⟩ := hkp
    have hp_eq : p = .keyPres ℓ s t := by
      cases p with
      | keyPres _ _ _ => simp only [AbsProj.expandSymPair, List.mem_singleton] at hkp_mem; exact hkp_mem.symm
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.expandSymPair] at hkp_mem
      | projLoans σ' τ' R =>
        by_cases hs : σ' = σ
        · subst hs; cases τ' <;> simp [AbsProj.expandSymPair] at hkp_mem
        · cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hs] at hkp_mem
    subst hp_eq
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    have hkp₀ : AbsProj.keyPres ℓ s t ∈ A₀.projs := hpeq ▸ hp
    have hs_ne₀ : s ≠ σ₀ := fun he => hfresh₀ (.inr ⟨A₀, hA₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
    have hs_ne₁ : s ≠ σ₁ := fun he => hfresh₁ (.inr ⟨A₀, hA₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
    constructor
    · intro hm
      have hm₁ : s ∈ stateValSymBs Ω₁ := by
        simpa [Ω', stateValSymBs, State.expandSymPairProjs, RegionAbs.expandSymPair,
          List.flatMap_map, Function.comp_def] using hm
      rcases mem_stateValSymBs_of_update hall hupd hm₁ with h₀ | hw
      · exact hproj.noKeyPresInValSymBs A₀ hA₀ ℓ s t hkp₀ h₀
      · simp only [valAllSymBs, List.mem_append] at hw
        rcases hw with hm₀ | hm₁'
        · cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs] at hm₀
          exact hs_ne₀ hm₀
        · cases hb : τ₁.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs] at hm₁'
          exact hs_ne₁ hm₁'
    · rintro ⟨t', hc⟩
      have hc₁ : stateContainsAnySymWithTy Ω₁ s t' := by
        rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B', hB', v, hv, hcv⟩
        · exact .inl ⟨id, v, hg, hcv⟩
        · simp only [Ω', State.expandSymPairProjs, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          exact .inr ⟨B, hB, v, hv, hcv⟩
      rcases stateContainsAnySymWithTy_of_update hall hupd hc₁ with h₀ | hw
      · exact hproj.noKeyPresInValSyms A₀ hA₀ ℓ s t hkp₀ ⟨t', h₀⟩
      · simp only [valContainsAnySymWithTy, Bool.or_eq_true] at hw
        rcases hw with hw₀ | hw₁
        · cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, valContainsAnySymWithTy] at hw₀
          · exact hs_ne₀ hw₀.1.symm
          · exact hs_ne₀ hw₀.1.symm
        · cases hb : τ₁.hasBorrows <;> simp [Val.mkSym, hb, valContainsAnySymWithTy] at hw₁
          · exact hs_ne₁ hw₁.1.symm
          · exact hs_ne₁ hw₁.1.symm
  have hst_char : ∀ s t, StateSymBType Ω' s t →
      (s = σ₀ ∧ t = τ₀ ∧ τ₀.hasBorrows = Bool.true) ∨
      (s = σ₁ ∧ t = τ₁ ∧ τ₁.hasBorrows = Bool.true) ∨
      (s ≠ σ ∧ s ≠ σ₀ ∧ s ≠ σ₁ ∧ StateSymBType Ω s t) := by
    intro s t hst
    rcases hst with hsb | ⟨B', hB', ℓ, hkp⟩
    · have hsb₁ : stateContainsSymBWithTy Ω₁ s t := by
        rcases hsb with ⟨id, v, hg, hcv⟩ | ⟨B', hB', v, hv, hcv⟩
        · exact .inl ⟨id, v, hg, hcv⟩
        · simp only [Ω', State.expandSymPairProjs, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          exact .inr ⟨B, hB, v, hv, hcv⟩
      rcases stateContainsSymBWithTy_of_update hall hupd hsb₁ with h₀ | hw
      · have hs_ne_σ : s ≠ σ := fun he => by
          subst he
          exact hno_any_σ t (stateContainsAnySymWithTy_of_stateContainsSymBWithTy hsb₁)
        have hs_ne₀ : s ≠ σ₀ := fun he => by
          subst he
          exact hfresh₀ (stateContainsSym_of_stateContainsAnySymWithTy (τ := t)
            (stateContainsAnySymWithTy_of_stateContainsSymBWithTy h₀))
        have hs_ne₁ : s ≠ σ₁ := fun he => by
          subst he
          exact hfresh₁ (stateContainsSym_of_stateContainsAnySymWithTy (τ := t)
            (stateContainsAnySymWithTy_of_stateContainsSymBWithTy h₀))
        exact .inr (.inr ⟨hs_ne_σ, hs_ne₀, hs_ne₁, .inl h₀⟩)
      · simp only [valContainsSymBWithTy, Bool.or_eq_true] at hw
        rcases hw with hw₀ | hw₁
        · cases hb : τ₀.hasBorrows with
          | false => simp [Val.mkSym, hb, valContainsSymBWithTy] at hw₀
          | true => simp [Val.mkSym, hb, valContainsSymBWithTy] at hw₀; exact .inl ⟨hw₀.1.symm, hw₀.2.symm, rfl⟩
        · cases hb : τ₁.hasBorrows with
          | false => simp [Val.mkSym, hb, valContainsSymBWithTy] at hw₁
          | true => simp [Val.mkSym, hb, valContainsSymBWithTy] at hw₁; exact .inr (.inl ⟨hw₁.1.symm, hw₁.2.symm, rfl⟩)
    · have hprojs₁ := state_abs_map_projs_update hupd
      simp only [Ω', State.expandSymPairProjs, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      simp only [RegionAbs.expandSymPair, List.mem_flatMap] at hkp
      obtain ⟨p, hp, hkp_mem⟩ := hkp
      have hp_eq : p = .keyPres ℓ s t := by
        cases p with
        | keyPres _ _ _ => simp only [AbsProj.expandSymPair, List.mem_singleton] at hkp_mem; exact hkp_mem.symm
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.expandSymPair] at hkp_mem
        | projLoans σ' τ' R =>
          by_cases hs : σ' = σ
          · subst hs; cases τ' <;> simp [AbsProj.expandSymPair] at hkp_mem
          · cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hs] at hkp_mem
      subst hp_eq
      obtain ⟨B₀, hB₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB)
      have hkp₀ : AbsProj.keyPres ℓ s t ∈ B₀.projs := hpeq ▸ hp
      have hs_ne_σ : s ≠ σ := fun he => hno_kp_σ B₀ hB₀ ℓ t (he ▸ hkp₀)
      have hs_ne₀ : s ≠ σ₀ := fun he => hfresh₀ (.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
      have hs_ne₁ : s ≠ σ₁ := fun he => hfresh₁ (.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
      exact .inr (.inr ⟨hs_ne_σ, hs_ne₀, hs_ne₁, .inr ⟨B₀, hB₀, ℓ, hkp₀⟩⟩)
  refine ⟨hin_nd', hout_nd', fun A' hA' ℓ s t hkp => (hno_kp' A' hA' ℓ s t hkp).1,
    fun A' hA' ℓ s t hkp => (hno_kp' A' hA' ℓ s t hkp).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A₁' hA₁' ℓ₁ s t₁ hkp₁ A₂' hA₂' ℓ₂ t₂ hkp₂
    simp only [State.expandSymPairProjs, List.mem_map] at hA₁' hA₂'
    obtain ⟨A₁, hA₁, rfl⟩ := hA₁'; obtain ⟨A₂, hA₂, rfl⟩ := hA₂'
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨B₁, hB₁, hpeq₁⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA₁)
    obtain ⟨B₂, hB₂, hpeq₂⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA₂)
    have get_kp : ∀ {A : RegionAbs} {ℓ s t}, AbsProj.keyPres ℓ s t ∈ (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).projs →
        AbsProj.keyPres ℓ s t ∈ A.projs := fun {A} {ℓ} {s} {t} hm => by
      simp only [RegionAbs.expandSymPair, List.mem_flatMap] at hm
      obtain ⟨p, hp, hpm⟩ := hm
      cases p with
      | keyPres _ _ _ => simp only [AbsProj.expandSymPair, List.mem_singleton] at hpm; exact hpm ▸ hp
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.expandSymPair] at hpm
      | projLoans σ' τ' R =>
        by_cases hs : σ' = σ
        · subst hs; cases τ' <;> simp [AbsProj.expandSymPair] at hpm
        · cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hs] at hpm
    exact hproj.keyPresUnique B₁ hB₁ ℓ₁ s t₁ (hpeq₁ ▸ get_kp hkp₁) B₂ hB₂ ℓ₂ t₂ (hpeq₂ ▸ get_kp hkp₂)
  · intro A₁' hA₁' ℓ₁ s t₁ hkp₁ A₂' hA₂' ℓ₂ t₂ hkp₂
    simp only [State.expandSymPairProjs, List.mem_map] at hA₁' hA₂'
    obtain ⟨A₁, hA₁, rfl⟩ := hA₁'; obtain ⟨A₂, hA₂, rfl⟩ := hA₂'
    have hprojs₁ := state_abs_map_id_projs_update hupd
    obtain ⟨B₁, hB₁, hpeq₁⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA₁)
    obtain ⟨B₂, hB₂, hpeq₂⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA₂)
    have hp₁ := Prod.mk.inj hpeq₁; have hp₂ := Prod.mk.inj hpeq₂
    have get_kp : ∀ {A : RegionAbs} {ℓ s t}, AbsProj.keyPres ℓ s t ∈ (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).projs →
        AbsProj.keyPres ℓ s t ∈ A.projs := fun {A} {ℓ} {s} {t} hm => by
      simp only [RegionAbs.expandSymPair, List.mem_flatMap] at hm
      obtain ⟨p, hp, hpm⟩ := hm
      cases p with
      | keyPres _ _ _ => simp only [AbsProj.expandSymPair, List.mem_singleton] at hpm; exact hpm ▸ hp
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.expandSymPair] at hpm
      | projLoans σ' τ' R =>
        by_cases hs : σ' = σ
        · subst hs; cases τ' <;> simp [AbsProj.expandSymPair] at hpm
        · cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hs] at hpm
    change A₁.absId = A₂.absId
    rw [← hp₁.1, ← hp₂.1]
    exact hproj.keyPresUniqueAbs B₁ hB₁ ℓ₁ s t₁ (hp₁.2 ▸ get_kp hkp₁) B₂ hB₂ ℓ₂ t₂ (hp₂.2 ▸ get_kp hkp₂)
  · intro A' hA' ℓ s t hkp ℓ' t' hkp'
    simp only [State.expandSymPairProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨B, hB, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    have get_kp : ∀ {ℓ₁ s₁ t₁}, AbsProj.keyPres ℓ₁ s₁ t₁ ∈ (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).projs →
        AbsProj.keyPres ℓ₁ s₁ t₁ ∈ A.projs := fun {ℓ₁} {s₁} {t₁} hm => by
      simp only [RegionAbs.expandSymPair, List.mem_flatMap] at hm
      obtain ⟨p, hp, hpm⟩ := hm
      cases p with
      | keyPres _ _ _ => simp only [AbsProj.expandSymPair, List.mem_singleton] at hpm; exact hpm ▸ hp
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.expandSymPair] at hpm
      | projLoans σ' τ' R =>
        by_cases hs : σ' = σ
        · subst hs; cases τ' <;> simp [AbsProj.expandSymPair] at hpm
        · cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hs] at hpm
    exact hproj.keyPresUniqueLoan B hB ℓ s t (hpeq ▸ get_kp hkp) ℓ' t' (hpeq ▸ get_kp hkp')
  · intro A' hA' ℓ s t hkp
    simp only [State.expandSymPairProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨B₀, hB₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    have get_kp : AbsProj.keyPres ℓ s t ∈ (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).projs →
        AbsProj.keyPres ℓ s t ∈ A.projs := fun hm => by
      simp only [RegionAbs.expandSymPair, List.mem_flatMap] at hm
      obtain ⟨p, hp, hpm⟩ := hm
      cases p with
      | keyPres _ _ _ => simp only [AbsProj.expandSymPair, List.mem_singleton] at hpm; exact hpm ▸ hp
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.expandSymPair] at hpm
      | projLoans σ' τ' R =>
        by_cases hs : σ' = σ
        · subst hs; cases τ' <;> simp [AbsProj.expandSymPair] at hpm
        · cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hs] at hpm
    have hkp₀ : AbsProj.keyPres ℓ s t ∈ B₀.projs := hpeq ▸ get_kp hkp
    have hs_σ : s ≠ σ := fun he => hno_kp_σ B₀ hB₀ ℓ t (he ▸ hkp₀)
    have hs_σ₀ : s ≠ σ₀ := fun he => hfresh₀ (.inr ⟨B₀, hB₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
    have hs_σ₁ : s ≠ σ₁ := fun he => hfresh₁ (.inr ⟨B₀, hB₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
    have hpb_eq : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum =
        (Ω.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum := by
      have hsub : ∀ ps : List AbsProj,
          ((ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).countP fun p => p.isProjBorrows && (p.symId == s)) =
          ps.countP fun p => p.isProjBorrows && (p.symId == s) := fun ps => by
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          rw [List.flatMap_cons, List.countP_append, List.countP_cons, ih, Nat.add_comm (ps.countP _)]
          simp only [Nat.add_right_cancel_iff]
          cases p with
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymPair]
          | projLoans σ' τ' R =>
            by_cases hs' : σ' = σ
            · subst σ'; cases τ' <;> simp [AbsProj.expandSymPair, AbsProj.isProjBorrows]
            · cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hs', AbsProj.isProjBorrows]
      have h1 : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
          (Ω₁.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjBorrows && (p.symId == s) := by
        simp only [Ω', State.expandSymPairProjs, List.map_map, Function.comp_def]
        exact List.map_congr_left fun B _ => hsub B.projs
      have h2 : (Ω.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
          (Ω.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjBorrows && (p.symId == s) := by
        simp [List.map_map, Function.comp_def]
      rw [h1, hprojs₁, ← h2]
    have hpl_eq : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum =
        (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum := by
      have hsub : ∀ ps : List AbsProj,
          ((ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).countP fun p => p.isProjLoans && (p.symId == s)) =
          ps.countP fun p => p.isProjLoans && (p.symId == s) := fun ps => by
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          rw [List.flatMap_cons, List.countP_append, List.countP_cons, ih, Nat.add_comm (ps.countP _)]
          simp only [Nat.add_right_cancel_iff]
          cases p with
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymPair, AbsProj.isProjLoans]
          | projLoans σ' τ' R =>
            by_cases hs' : σ' = σ
            · subst σ'; cases τ' with
              | pair τ₀' τ₁' =>
                have h0 : (if Ty.containsAnyRegion R τ₀' = true then [AbsProj.projLoans σ₀ τ₀' R] else []).countP
                    (fun p => p.isProjLoans && (p.symId == s)) = 0 := by
                  cases Ty.containsAnyRegion R τ₀' <;> simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hs_σ₀.symm]
                have h1 : (if Ty.containsAnyRegion R τ₁' = true then [AbsProj.projLoans σ₁ τ₁' R] else []).countP
                    (fun p => p.isProjLoans && (p.symId == s)) = 0 := by
                  cases Ty.containsAnyRegion R τ₁' <;> simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hs_σ₁.symm]
                dsimp only [AbsProj.expandSymPair]
                simp only [beq_self_eq_true, ↓reduceIte, List.countP_append, h0, h1, Nat.zero_add]
                simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hs_σ.symm]
              | _ => simp [AbsProj.expandSymPair, AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hs_σ.symm]
            · cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hs', AbsProj.isProjLoans, AbsProj.symId]
      have h1 : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)) =
          (Ω₁.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjLoans && (p.symId == s) := by
        simp only [Ω', State.expandSymPairProjs, List.map_map, Function.comp_def]
        exact List.map_congr_left fun B _ => hsub B.projs
      have h2 : (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)) =
          (Ω.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjLoans && (p.symId == s) := by
        simp [List.map_map, Function.comp_def]
      rw [h1, hprojs₁, ← h2]
    rw [hpb_eq, hpl_eq]
    exact hproj.keyPresHasMoreProjLoans B₀ hB₀ ℓ s t hkp₀
  · intro A' hA' s t R hpb hm
    simp only [State.expandSymPairProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.expandSymPair, List.mem_flatMap] at hpb
    obtain ⟨p, hp, hpb_mem⟩ := hpb
    have hp_eq : p = .projBorrows s t R := by
      cases p with
      | projBorrows _ _ _ => simp only [AbsProj.expandSymPair, List.mem_singleton] at hpb_mem; exact hpb_mem.symm
      | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.expandSymPair] at hpb_mem
      | projLoans σ' τ' R' =>
        by_cases hs : σ' = σ
        · subst hs; cases τ' <;> simp [AbsProj.expandSymPair] at hpb_mem
        · cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hs] at hpb_mem
    subst hp_eq
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    have hpb₀ : AbsProj.projBorrows s t R ∈ A₀.projs := hpeq ▸ hp
    have hs_ne₀ : s ≠ σ₀ := fun he => hfresh₀ (.inr ⟨A₀, hA₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hpb₀, by simp [AbsProj.containsSym, he]⟩⟩)
    have hs_ne₁ : s ≠ σ₁ := fun he => hfresh₁ (.inr ⟨A₀, hA₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hpb₀, by simp [AbsProj.containsSym, he]⟩⟩)
    have hm₁ : s ∈ stateValSymBs Ω₁ := by
      rcases List.mem_append.mp hm with h | hm_abs
      · exact List.mem_append.mpr (.inl h)
      · rw [List.mem_flatMap] at hm_abs
        obtain ⟨B', hB', hmB⟩ := hm_abs
        simp only [State.expandSymPairProjs, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨B, hB, hmB⟩))
    rcases mem_stateValSymBs_of_update hall hupd hm₁ with h₀ | hw
    · exact hproj.noProjBorrowsInValSymBs A₀ hA₀ s t R hpb₀ h₀
    · simp only [valAllSymBs, List.mem_append] at hw
      rcases hw with hm₀ | hm₁'
      · cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs] at hm₀
        exact hs_ne₀ hm₀
      · cases hb : τ₁.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs] at hm₁'
        exact hs_ne₁ hm₁'
  · intro A' hA' s t hst t' R hpl
    simp only [State.expandSymPairProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    simp only [RegionAbs.expandSymPair, List.mem_flatMap] at hpl
    obtain ⟨p, hp, hpl_mem⟩ := hpl
    have hp₀ : p ∈ A₀.projs := hpeq ▸ hp
    rcases hst_char s t hst with ⟨hs_eq, ht_eq, _⟩ | ⟨hs_eq, ht_eq, _⟩ | ⟨hsσ, hs₀, hs₁, hst₀⟩
    · rw [ht_eq]
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymPair] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | pair τ₀' τ₁' =>
            simp only [AbsProj.expandSymPair, beq_self_eq_true, ↓reduceIte, List.mem_append] at hpl_mem
            rcases hpl_mem with h₀ | h₁
            · split at h₀ <;> simp at h₀
              rcases h₀ with ⟨_, rfl, rfl⟩
              have heq_pair := hproj.projLoansEqUpToRegions A₀ hA₀ σ (.pair τ₀ τ₁) (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))) (.pair t' τ₁') R hp₀
              cases heq_pair; assumption
            · split at h₁ <;> simp at h₁
              exact absurd (hs_eq.symm.trans h₁.1) hne
          | _ => simp [AbsProj.expandSymPair] at hpl_mem; exact absurd (hs_eq.symm.trans hpl_mem.1) hne₀
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rw [hs_eq] at hp_eq
          exact absurd hp_eq.1.symm (hno_σ₀ A hA (.projLoans σ' τ' R') hp rfl)
    · rw [ht_eq]
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymPair] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | pair τ₀' τ₁' =>
            simp only [AbsProj.expandSymPair, beq_self_eq_true, ↓reduceIte, List.mem_append] at hpl_mem
            rcases hpl_mem with h₀ | h₁
            · split at h₀ <;> simp at h₀
              exact absurd (h₀.1.symm.trans hs_eq) hne
            · split at h₁ <;> simp at h₁
              rcases h₁ with ⟨_, rfl, rfl⟩
              have heq_pair := hproj.projLoansEqUpToRegions A₀ hA₀ σ (.pair τ₀ τ₁) (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))) (.pair τ₀' t') R hp₀
              cases heq_pair; assumption
          | _ => simp [AbsProj.expandSymPair] at hpl_mem; exact absurd (hs_eq.symm.trans hpl_mem.1) hne₁
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rw [hs_eq] at hp_eq
          exact absurd hp_eq.1.symm (hno_σ₁ A hA (.projLoans σ' τ' R') hp rfl)
    · cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymPair] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | pair τ₀' τ₁' =>
            simp only [AbsProj.expandSymPair, beq_self_eq_true, ↓reduceIte, List.mem_append] at hpl_mem
            rcases hpl_mem with h₀ | h₁
            · split at h₀ <;> simp at h₀; exact absurd h₀.1 hs₀
            · split at h₁ <;> simp at h₁; exact absurd h₁.1 hs₁
          | _ => simp [AbsProj.expandSymPair] at hpl_mem; exact absurd hpl_mem.1 hsσ
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rcases hp_eq with ⟨rfl, rfl, rfl⟩
          exact hproj.projLoansEqUpToRegions A₀ hA₀ s t hst₀ t' R hp₀
  · intro A' hA' s t hst t' R hpl
    simp only [State.expandSymPairProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    simp only [RegionAbs.expandSymPair, List.mem_flatMap] at hpl
    obtain ⟨p, hp, hpl_mem⟩ := hpl
    have hp₀ : p ∈ A₀.projs := hpeq ▸ hp
    rcases hst_char s t hst with ⟨hs_eq, ht_eq, _⟩ | ⟨hs_eq, ht_eq, _⟩ | ⟨hsσ, hs₀, hs₁, hst₀⟩
    · rw [ht_eq]
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymPair] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | pair τ₀' τ₁' =>
            simp only [AbsProj.expandSymPair, beq_self_eq_true, ↓reduceIte, List.mem_append] at hpl_mem
            rcases hpl_mem with h₀ | h₁
            · split at h₀ <;> simp at h₀
              rcases h₀ with ⟨_, rfl, rfl⟩
              have hm_pair := hproj.projLoansRefRegionMatch A₀ hA₀ σ (.pair τ₀ τ₁) (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))) (.pair t' τ₁') R hp₀
              exact hm_pair.1
            · split at h₁ <;> simp at h₁
              exact absurd (hs_eq.symm.trans h₁.1) hne
          | _ => simp [AbsProj.expandSymPair] at hpl_mem; exact absurd (hs_eq.symm.trans hpl_mem.1) hne₀
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rw [hs_eq] at hp_eq
          exact absurd hp_eq.1.symm (hno_σ₀ A hA (.projLoans σ' τ' R') hp rfl)
    · rw [ht_eq]
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymPair] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | pair τ₀' τ₁' =>
            simp only [AbsProj.expandSymPair, beq_self_eq_true, ↓reduceIte, List.mem_append] at hpl_mem
            rcases hpl_mem with h₀ | h₁
            · split at h₀ <;> simp at h₀
              exact absurd (h₀.1.symm.trans hs_eq) hne
            · split at h₁ <;> simp at h₁
              rcases h₁ with ⟨_, rfl, rfl⟩
              have hm_pair := hproj.projLoansRefRegionMatch A₀ hA₀ σ (.pair τ₀ τ₁) (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))) (.pair τ₀' t') R hp₀
              exact hm_pair.2
          | _ => simp [AbsProj.expandSymPair] at hpl_mem; exact absurd (hs_eq.symm.trans hpl_mem.1) hne₁
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rw [hs_eq] at hp_eq
          exact absurd hp_eq.1.symm (hno_σ₁ A hA (.projLoans σ' τ' R') hp rfl)
    · cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymPair] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | pair τ₀' τ₁' =>
            simp only [AbsProj.expandSymPair, beq_self_eq_true, ↓reduceIte, List.mem_append] at hpl_mem
            rcases hpl_mem with h₀ | h₁
            · split at h₀ <;> simp at h₀; exact absurd h₀.1 hs₀
            · split at h₁ <;> simp at h₁; exact absurd h₁.1 hs₁
          | _ => simp [AbsProj.expandSymPair] at hpl_mem; exact absurd hpl_mem.1 hsσ
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rcases hp_eq with ⟨rfl, rfl, rfl⟩
          exact hproj.projLoansRefRegionMatch A₀ hA₀ s t hst₀ t' R hp₀
  · intro s t hst
    rcases hst_char s t hst with ⟨_, ht_eq, _⟩ | ⟨_, ht_eq, _⟩ | ⟨_, _, _, hst₀⟩
    · rw [ht_eq]
      have hnr := hproj.noRefInRef σ (.pair τ₀ τ₁) (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
      simp only [tyNoRefInRef, Bool.and_eq_true] at hnr; exact hnr.1
    · rw [ht_eq]
      have hnr := hproj.noRefInRef σ (.pair τ₀ τ₁) (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
      simp only [tyNoRefInRef, Bool.and_eq_true] at hnr; exact hnr.2
    · exact hproj.noRefInRef s t hst₀
  · intro s
    have hprojs₁ := state_abs_map_projs_update hupd
    have hpairs : ∀ A ∈ Ω₁.abs, ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → ∃ τ₀' τ₁', τ' = .pair τ₀' τ₁' := by
      intro A hA τ' R hp
      obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
      have heq := hproj.projLoansEqUpToRegions A₀ hA₀ σ (.pair τ₀ τ₁)
        (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
        τ' R (hpeq ▸ hp)
      cases heq; exact ⟨_, _, rfl⟩
    have hsub_all : ∀ {As : List RegionAbs},
        (∀ A ∈ As, ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → ∃ τ₀' τ₁', τ' = .pair τ₀' τ₁') →
        (∀ A ∈ As, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ₀) →
        (∀ A ∈ As, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ₁) →
        ((As.map (RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).flatMap fun A =>
          (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
          (if s == σ then []
           else if s == σ₀ || s == σ₁ then
             (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions)
           else
             (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions)) := by
      intro As hps ha₀ ha₁
      have hflt : ∀ (qs : List AbsProj) (P₁ P₂ : AbsProj → Bool), (∀ p, P₁ p = true → P₂ p = true) →
          ((qs.filter P₁).flatMap AbsProj.regions).Sublist ((qs.filter P₂).flatMap AbsProj.regions) := fun qs P₁ P₂ hP => by
        induction qs with
        | nil => simp
        | cons q qs ihq =>
          rw [List.filter_cons, List.filter_cons]
          cases h1' : P₁ q with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases h2' : P₂ q <;> simp only [↓reduceIte, Bool.false_eq_true, List.flatMap_cons]
            · exact ihq
            · exact ihq.trans (List.sublist_append_right _ _)
          | true =>
            have h2' := hP q h1'
            simp only [h2', ↓reduceIte, List.flatMap_cons]
            exact List.Sublist.append (List.Sublist.refl _) ihq
      induction As with
      | nil => simp
      | cons A As' ih =>
        have h1 := filter_regions_sublist_expandSymPair (τ₀ := τ₀) (τ₁ := τ₁) hne hne₀ hne₁ A.projs
          (hps A (.head _)) (ha₀ A (.head _)) (ha₁ A (.head _)) s
        have ih' := ih (fun B hB => hps B (.tail _ hB)) (fun B hB => ha₀ B (.tail _ hB)) (fun B hB => ha₁ B (.tail _ hB))
        simp only [List.map_cons, List.flatMap_cons]
        by_cases hs : s = σ
        · simp only [hs, beq_self_eq_true, ↓reduceIte] at h1 ih' ⊢
          exact (List.Sublist.append h1 ih').trans (by simp)
        · by_cases hs₀ : s = σ₀
          · simp only [hs₀, beq_self_eq_true, Bool.true_or, beq_false_of_ne hne₀, Bool.false_eq_true, ↓reduceIte] at h1 ih' ⊢
            exact List.Sublist.append (h1.trans (hflt _ _ (fun p => p.isProjLoans && (p.symId == σ)) fun p hp => by simp only [Bool.and_eq_true] at hp ⊢; exact hp.1)) ih'
          · by_cases hs₁ : s = σ₁
            · simp only [hs₁, beq_self_eq_true, Bool.or_true, beq_false_of_ne hne₁, beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte] at h1 ih' ⊢
              exact List.Sublist.append (h1.trans (hflt _ _ (fun p => p.isProjLoans && (p.symId == σ)) fun p hp => by simp only [Bool.and_eq_true] at hp ⊢; exact hp.1)) ih'
            · simp only [beq_false_of_ne hs, beq_false_of_ne hs₀, beq_false_of_ne hs₁, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at h1 ih' ⊢
              exact List.Sublist.append h1 ih'
    have hsub := hsub_all hpairs hno_σ₀ hno_σ₁
    have heq_orig : ∀ t, (Ω₁.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) =
        (Ω.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) := fun t => by
      have : ∀ (As : List RegionAbs),
          (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) =
          ((As.map RegionAbs.projs).flatMap fun ps =>
            (ps.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) := fun As => by
        induction As with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, ih]
      rw [this Ω₁.abs, this Ω.abs, hprojs₁]
    change ((Ω₁.abs.map (RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).flatMap _).Nodup
    refine hsub.nodup ?_
    by_cases hs : s = σ
    · subst hs; simp
    · by_cases hs₀₁ : (s == σ₀ || s == σ₁) = Bool.true
      · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte, hs₀₁]
        rw [heq_orig]; exact hproj.projLoanRegionsNodup σ
      · have hs₀₁' : (s == σ₀ || s == σ₁) = Bool.false := by
          cases h : s == σ₀ || s == σ₁ with | false => rfl | true => exact absurd h hs₀₁
        simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte, hs₀₁']
        rw [heq_orig]; exact hproj.projLoanRegionsNodup s

private theorem list_flatMap_projLoanRegions_update_sublist
    {As : List RegionAbs} {oid : AbsId} {A_owner : RegionAbs}
    {newVals : RegionAbs → List Val} {newProjs : List AbsProj} {P : AbsProj → Bool}
    (hall : (As.map RegionAbs.absId).Nodup)
    (hfind : As.find? (fun A => A.absId == oid) = some A_owner)
    (hsub : newProjs.Sublist A_owner.projs) :
    ((As.map fun B => if B.absId == oid then { B with vals := newVals B, projs := newProjs } else B).flatMap
        fun B => (B.projs.filter P).flatMap AbsProj.regions).Sublist
      (As.flatMap fun B => (B.projs.filter P).flatMap AbsProj.regions) := by
  induction As with
  | nil => simp at hfind
  | cons B Bs ih =>
    simp only [List.map_cons, List.flatMap_cons]
    by_cases hBeq : (B.absId == oid) = Bool.true
    · have hB_eq : B = A_owner := by
        rw [List.find?_cons, hBeq] at hfind
        exact Option.some.inj hfind
      subst B
      simp only [hBeq, ↓reduceIte]
      have hsub_r : ((newProjs.filter P).flatMap AbsProj.regions).Sublist
          ((A_owner.projs.filter P).flatMap AbsProj.regions) := by
        have hf := List.Sublist.filter P hsub
        generalize newProjs.filter P = l₁ at hf
        generalize A_owner.projs.filter P = l₂ at hf
        induction hf with
        | slnil => exact .slnil
        | cons _ _ ih => simp only [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
        | cons_cons _ _ ih => simp only [List.flatMap_cons]; exact List.Sublist.append (.refl _) ih
      have hrest : (Bs.map fun C => if C.absId == oid then { C with vals := newVals C, projs := newProjs } else C).flatMap
          (fun C => (C.projs.filter P).flatMap AbsProj.regions) =
          Bs.flatMap (fun C => (C.projs.filter P).flatMap AbsProj.regions) := by
        congr 1
        refine (List.map_congr_left fun C hC => ?_).trans (List.map_id Bs)
        have hne : C.absId ≠ oid := fun he => by
          rw [List.map_cons, List.nodup_cons] at hall
          exact hall.1 (by rw [eq_of_beq hBeq, ← he]; exact List.mem_map_of_mem hC)
        simp [beq_false_of_ne hne]
      rw [hrest]
      exact List.Sublist.append hsub_r (.refl _)
    · have hBf : (B.absId == oid) = Bool.false := Bool.eq_false_iff.mpr hBeq
      simp only [hBf, Bool.false_eq_true, ↓reduceIte]
      rw [List.map_cons, List.nodup_cons] at hall
      rw [List.find?_cons, hBf] at hfind
      exact List.Sublist.append (.refl _) (ih hall.2 hfind)

private theorem list_sum_countP_update_sub
    {As : List RegionAbs} {oid : AbsId} {A_anc : RegionAbs} {newProjs : List AbsProj}
    (P : AbsProj → Bool)
    (hall : (As.map RegionAbs.absId).Nodup)
    (hfind : As.find? (fun A => A.absId == oid) = some A_anc) :
    ((As.map fun B => if B.absId == oid then { B with projs := newProjs } else B).map
        (fun B => B.projs.countP P)).sum + A_anc.projs.countP P =
      (As.map (fun B => B.projs.countP P)).sum + newProjs.countP P := by
  induction As with
  | nil => simp at hfind
  | cons B Bs ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hBeq : (B.absId == oid) = Bool.true
    · have hB_eq : B = A_anc := by
        rw [List.find?_cons, hBeq] at hfind
        exact Option.some.inj hfind
      subst B
      simp only [hBeq, ↓reduceIte]
      have hrest : (Bs.map fun C => if C.absId == oid then { C with projs := newProjs } else C).map
          (fun C => C.projs.countP P) = Bs.map (fun C => C.projs.countP P) := by
        rw [List.map_map]
        refine List.map_congr_left fun C hC => ?_
        have hne : C.absId ≠ oid := fun he => by
          rw [List.map_cons, List.nodup_cons] at hall
          exact hall.1 (by rw [eq_of_beq hBeq, ← he]; exact List.mem_map_of_mem hC)
        simp [hne]
      rw [hrest]; omega
    · have hBf : (B.absId == oid) = Bool.false := Bool.eq_false_iff.mpr hBeq
      simp only [hBf, Bool.false_eq_true, ↓reduceIte]
      rw [List.map_cons, List.nodup_cons] at hall
      rw [List.find?_cons, hBf] at hfind
      have := ih hall.2 hfind
      omega

private theorem val_containsLoanMut_of_mem_activeLoansMutData {v : Val} {ℓ : Loan} {dty : DataTy}
    (hm : (ℓ, dty) ∈ v.activeLoansMutData) : v.containsLoanMut ℓ = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.activeLoansMutData] at hm
  | loanMut ℓ' _ =>
    simp only [Val.activeLoansMutData, List.mem_singleton] at hm
    obtain ⟨rfl, _⟩ := Prod.mk.inj hm
    simp [Val.containsLoanMut]
  | pair a b iha ihb =>
    simp only [Val.activeLoansMutData, List.mem_append] at hm
    simp only [Val.containsLoanMut, Bool.or_eq_true]
    exact hm.imp iha ihb
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    exact ih hm

theorem StateProjWF.preserves_expandSymRefMut {Ω Ω₁ : State} {h : Hole} {ℓ : Loan}
    {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {ownerId : AbsId} {A_owner : RegionAbs}
    {pre suf : List AbsProj} {R_reg : List RegionVar}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (_hnoBor : τ₀.hasBorrows = Bool.false)
    (hfreshLoan : Ω.FreshLoan ℓ)
    (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf) :
    StateProjWF (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) := by
  let w := Val.borrowMut ℓ (.sym σ₀ τ₀)
  let Ω' := Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)
  have hne₀ : σ₀ ≠ σ := fun he => by
    subst he
    exact hfresh₀ (stateContainsSym_of_stateContainsAnySymWithTy (τ := .refMut r τ₀)
      (stateContainsAnySymWithTy_of_lookup hlook (by simp [valContainsAnySymWithTy])))
  have hw_σ : ∀ τ, valContainsAnySymWithTy w σ τ = Bool.false := fun τ => by
    simp [w, valContainsAnySymWithTy, beq_false_of_ne hne₀]
  obtain ⟨hno_any_σ, hno_kp_σ⟩ := not_stateSymBType_of_replace_symB hall hu hproj hlook hupd huniq hw_σ
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hall
  have hprojs₁ := state_abs_map_projs_update hupd
  have hidprojs₁ := state_abs_map_id_projs_update hupd
  have hmem_owner : A_owner ∈ Ω₁.abs := List.mem_of_find?_eq_some howner
  have hin_nd₁ : ∀ A ∈ Ω₁.abs, A.inSlotData.Nodup :=
    RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd
      (by simp [Val.activeLoansMutData]) hproj.inSlotNodup
  have hout_nd₁ : ∀ A ∈ Ω₁.abs, A.outSlotData.Nodup :=
    RegionAbs.outSlotData_nodup_of_updateAbsVals_single (u := .symB σ (.refMut r τ₀)) (d := eraseTyData τ₀)
      hall hlook hupd hfreshLoan
      (by simp [Val.ty]) rfl rfl hproj.outSlotNodup
  have hno_loan₁ : ¬ Ω₁.containsLoanMut ℓ := fun hm => by
    have ht := (State.containsLoanMut_iff_anyValTree _ _).mp hm
    rcases State.AnyValTree.of_update hupd ht with h₀ | hpos
    · exact hfreshLoan (State.containsLoan_of_containsLoanMut ((State.containsLoanMut_iff_anyValTree _ _).mpr h₀))
    · simp [Val.treeSum, fLoanMut] at hpos
  have hin_nd' : ∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup := by
    intro A' hA'
    simp only [Ω', State.updateAbs, List.mem_map] at hA'
    obtain ⟨B, hB, rfl⟩ := hA'
    by_cases hBeq : (B.absId == ownerId) = Bool.true
    · simp only [hBeq, ↓reduceIte]
      have hBA : B = A_owner := regionAbs_eq_of_findAbs? hall₁ howner hB hBeq
      subst B
      have hndA := hin_nd₁ A_owner hmem_owner
      have hnot_mem : ∀ dty, (ℓ, dty) ∉ A_owner.loansMutData := fun dty hm => by
        apply hno_loan₁
        refine .inr ⟨A_owner, hmem_owner, ?_⟩
        simp only [RegionAbs.loansMutData, List.mem_flatMap] at hm
        obtain ⟨v, hv, hvm⟩ := hm
        simp only [RegionAbs.containsLoanMut, List.any_eq_true]
        exact ⟨v, hv, val_containsLoanMut_of_mem_activeLoansMutData hvm⟩
      have hsub_projs : (pre ++ suf).Sublist A_owner.projs := by
        rw [hprojs, List.append_assoc, List.singleton_append]
        exact List.Sublist.append (.refl _) (List.sublist_cons_self _ _)
      have hsub_slots : ((pre ++ suf).filterMap AbsProj.projLoansSlotData?).Sublist
          (A_owner.projs.filterMap AbsProj.projLoansSlotData?) :=
        List.Sublist.filterMap _ hsub_projs
      have hnd_projs : ((pre ++ suf).filterMap AbsProj.projLoansSlotData?).Nodup := by
        have h1 := hndA
        simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, List.nodup_append] at h1
        exact hsub_slots.nodup h1.2.1
      have hnd_loans : ((A_owner.vals.flatMap Val.activeLoansMutData).map (fun x => (SlotKey.loan x.fst, x.snd)) ++
          ([Val.loanMut ℓ τ₀].flatMap Val.activeLoansMutData).map (fun x => (SlotKey.loan x.fst, x.snd))).Nodup := by
        have h1 := hndA
        simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, List.nodup_append] at h1
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.activeLoansMutData,
          List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨h1.1, List.nodup_cons.mpr ⟨by simp, .nil⟩, fun a ha b hb hxy => ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb hxy
        rw [List.mem_map] at ha
        obtain ⟨⟨ℓ', dty'⟩, hm_lm, hkeq⟩ := ha
        have hℓ' : ℓ' = ℓ := SlotKey.loan.inj (Prod.mk.inj hkeq).1
        subst hℓ'
        exact hnot_mem dty' hm_lm
      rw [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData, List.nodup_append] at hndA
      simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
        List.flatMap_append, List.map_append]
      refine List.nodup_append.mpr ⟨hnd_loans, hnd_projs, fun a ha b hb heq => ?_⟩
      rw [List.mem_append, List.mem_map, List.mem_map] at ha
      rcases ha with ⟨lm, hlm, rfl⟩ | ⟨lm, hlm, rfl⟩
      · exact hndA.2.2 _ (List.mem_map_of_mem hlm) b (hsub_slots.mem hb) heq
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.activeLoansMutData,
          List.mem_singleton] at hlm
        subst hlm
        rw [List.mem_filterMap] at hb; obtain ⟨p', _, hsd⟩ := hb
        cases p' with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.projLoansSlotData?] at hsd
        | projLoans _ _ _ =>
          simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
          obtain ⟨_, _, hkeq⟩ := hsd; rw [← hkeq] at heq; cases heq
    · have hBf : (B.absId == ownerId) = Bool.false := Bool.eq_false_iff.mpr hBeq
      simp only [hBf, Bool.false_eq_true, ↓reduceIte]
      exact hin_nd₁ B hB
  have hout_nd' : ∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup := by
    intro A' hA'
    simp only [Ω', State.updateAbs, List.mem_map] at hA'
    obtain ⟨B, hB, rfl⟩ := hA'
    by_cases hBeq : (B.absId == ownerId) = Bool.true
    · simp only [hBeq, ↓reduceIte]
      have hBA : B = A_owner := regionAbs_eq_of_findAbs? hall₁ howner hB hBeq
      subst B
      have hndA := hout_nd₁ A_owner hmem_owner
      have hsub_projs : (pre ++ suf).Sublist A_owner.projs := by
        rw [hprojs, List.append_assoc, List.singleton_append]
        exact List.Sublist.append (.refl _) (List.sublist_cons_self _ _)
      have hsub_out : ({ A_owner with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } : RegionAbs).outSlotData.Sublist
          A_owner.outSlotData := by
        simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Val.activeBorrowsMutData,
          List.append_nil]
        exact List.Sublist.append (.refl _) (List.Sublist.filterMap _ hsub_projs)
      exact hsub_out.nodup hndA
    · have hBf : (B.absId == ownerId) = Bool.false := Bool.eq_false_iff.mpr hBeq
      simp only [hBf, Bool.false_eq_true, ↓reduceIte]
      exact hout_nd₁ B hB
  have hmem_orig : ∀ {A' : RegionAbs}, A' ∈ Ω'.abs →
      ∃ A₀ ∈ Ω.abs, A'.absId = A₀.absId ∧
        (∀ p ∈ A'.projs, p ∈ A₀.projs) ∧
        (A'.projs = A₀.projs ∨ (A₀.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf ∧ A'.projs = pre ++ suf)) := by
    intro A' hA'
    simp only [Ω', State.updateAbs, List.mem_map] at hA'
    obtain ⟨B, hB, rfl⟩ := hA'
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hidprojs₁ ▸ List.mem_map_of_mem hB)
    have hpair := Prod.mk.inj hpeq
    by_cases hBeq : (B.absId == ownerId) = Bool.true
    · have hBA : B = A_owner := regionAbs_eq_of_findAbs? hall₁ howner hB hBeq
      subst B
      refine ⟨A₀, hA₀, by simpa [hBeq] using hpair.1.symm, ?_, .inr ⟨hpair.2 ▸ hprojs, by simp [hBeq]⟩⟩
      intro p hp
      simp only [hBeq, ↓reduceIte] at hp
      rw [hpair.2, hprojs]
      rcases List.mem_append.mp hp with hp₀ | hp₁
      · simp [hp₀]
      · simp [hp₁]
    · have hBf : (B.absId == ownerId) = Bool.false := Bool.eq_false_iff.mpr hBeq
      refine ⟨A₀, hA₀, by simpa [hBf] using hpair.1.symm, ?_, .inl (by simp [hBf, hpair.2])⟩
      intro p hp
      simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hp
      exact hpair.2 ▸ hp
  have hvalSymBs_sub : ∀ s, s ∈ stateValSymBs Ω' → s ∈ stateValSymBs Ω := by
    intro s hm
    have hm₁ : s ∈ stateValSymBs Ω₁ := by
      rcases List.mem_append.mp hm with h_env | h_abs
      · exact List.mem_append.mpr (.inl h_env)
      · rw [List.mem_flatMap] at h_abs
        obtain ⟨A', hA', hA'm⟩ := h_abs
        simp only [Ω', State.updateAbs, List.mem_map] at hA'
        obtain ⟨B, hB, rfl⟩ := hA'
        by_cases hBeq : (B.absId == ownerId) = Bool.true
        · have hBA : B = A_owner := regionAbs_eq_of_findAbs? hall₁ howner hB hBeq
          subst B
          simp only [hBeq, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            valAllSymBs, List.append_nil] at hA'm
          exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨A_owner, hB, hA'm⟩))
        · have hBf : (B.absId == ownerId) = Bool.false := Bool.eq_false_iff.mpr hBeq
          simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hA'm
          exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨B, hB, hA'm⟩))
    rcases mem_stateValSymBs_of_update hall hupd hm₁ with h₀ | hw
    · exact h₀
    · simp [valAllSymBs] at hw
  have hany_char : ∀ s t, stateContainsAnySymWithTy Ω' s t →
      stateContainsAnySymWithTy Ω s t ∨ (s = σ₀ ∧ t = τ₀) := by
    intro s t hc
    have hc₁ : stateContainsAnySymWithTy Ω₁ s t := by
      rcases hc with ⟨id, v, hg, hcv⟩ | ⟨A', hA', v, hv, hcv⟩
      · exact .inl ⟨id, v, hg, hcv⟩
      · simp only [Ω', State.updateAbs, List.mem_map] at hA'
        obtain ⟨B, hB, rfl⟩ := hA'
        by_cases hBeq : (B.absId == ownerId) = Bool.true
        · have hBA : B = A_owner := regionAbs_eq_of_findAbs? hall₁ howner hB hBeq
          subst B
          simp only [hBeq, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
          rcases hv with hvB | rfl
          · exact .inr ⟨A_owner, hB, v, hvB, hcv⟩
          · simp [valContainsAnySymWithTy] at hcv
        · have hBf : (B.absId == ownerId) = Bool.false := Bool.eq_false_iff.mpr hBeq
          simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inr ⟨B, hB, v, hv, hcv⟩
    rcases stateContainsAnySymWithTy_of_update hall hupd hc₁ with h₀ | hw
    · exact .inl h₀
    · simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
      exact .inr ⟨hw.1.symm, hw.2.symm⟩
  have hst_char : ∀ s t, StateSymBType Ω' s t → s ≠ σ ∧ s ≠ σ₀ ∧ StateSymBType Ω s t := by
    intro s t hst
    rcases hst with hsb | ⟨B', hB', ℓ', hkp⟩
    · have hsb₁ : stateContainsSymBWithTy Ω₁ s t := by
        rcases hsb with ⟨id, v, hg, hcv⟩ | ⟨B', hB', v, hv, hcv⟩
        · exact .inl ⟨id, v, hg, hcv⟩
        · simp only [Ω', State.updateAbs, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          by_cases hBeq : (B.absId == ownerId) = Bool.true
          · have hBA : B = A_owner := regionAbs_eq_of_findAbs? hall₁ howner hB hBeq
            subst B
            simp only [hBeq, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
            rcases hv with hvB | rfl
            · exact .inr ⟨A_owner, hB, v, hvB, hcv⟩
            · simp [valContainsSymBWithTy] at hcv
          · have hBf : (B.absId == ownerId) = Bool.false := Bool.eq_false_iff.mpr hBeq
            simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hv
            exact .inr ⟨B, hB, v, hv, hcv⟩
      rcases stateContainsSymBWithTy_of_update hall hupd hsb₁ with h₀ | hw
      · have hs_σ : s ≠ σ := fun he => by
          subst he; exact hno_any_σ t (stateContainsAnySymWithTy_of_stateContainsSymBWithTy hsb₁)
        have hs_σ₀ : s ≠ σ₀ := fun he => by
          subst he; exact hfresh₀ (stateContainsSym_of_stateContainsAnySymWithTy (τ := t)
            (stateContainsAnySymWithTy_of_stateContainsSymBWithTy h₀))
        exact ⟨hs_σ, hs_σ₀, .inl h₀⟩
      · simp [valContainsSymBWithTy] at hw
    · obtain ⟨B₀, hB₀, _, hmem_sub, _⟩ := hmem_orig hB'
      have hkp₀ := hmem_sub _ hkp
      have hs_σ : s ≠ σ := fun he => hno_kp_σ B₀ hB₀ ℓ' t (he ▸ hkp₀)
      have hs_σ₀ : s ≠ σ₀ := fun he => hfresh₀ (.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
      exact ⟨hs_σ, hs_σ₀, .inr ⟨B₀, hB₀, ℓ', hkp₀⟩⟩
  refine ⟨hin_nd', hout_nd', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A' hA' ℓ' s t hkp hm
    obtain ⟨A₀, hA₀, _, hmem_sub, _⟩ := hmem_orig hA'
    exact hproj.noKeyPresInValSymBs A₀ hA₀ ℓ' s t (hmem_sub _ hkp) (hvalSymBs_sub s hm)
  · intro A' hA' ℓ' s t hkp ⟨t', hc⟩
    obtain ⟨A₀, hA₀, _, hmem_sub, _⟩ := hmem_orig hA'
    have hkp₀ := hmem_sub _ hkp
    rcases hany_char s t' hc with h₀ | ⟨rfl, _⟩
    · exact hproj.noKeyPresInValSyms A₀ hA₀ ℓ' s t hkp₀ ⟨t', h₀⟩
    · exact hfresh₀ (.inr ⟨A₀, hA₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym]⟩⟩)
  · intro A₁' hA₁' ℓ₁ s t₁ hkp₁ A₂' hA₂' ℓ₂ t₂ hkp₂
    obtain ⟨A₁₀, hA₁₀, _, hsub₁, _⟩ := hmem_orig hA₁'
    obtain ⟨A₂₀, hA₂₀, _, hsub₂, _⟩ := hmem_orig hA₂'
    exact hproj.keyPresUnique A₁₀ hA₁₀ ℓ₁ s t₁ (hsub₁ _ hkp₁) A₂₀ hA₂₀ ℓ₂ t₂ (hsub₂ _ hkp₂)
  · intro A₁' hA₁' ℓ₁ s t₁ hkp₁ A₂' hA₂' ℓ₂ t₂ hkp₂
    obtain ⟨A₁₀, hA₁₀, hid₁, hsub₁, _⟩ := hmem_orig hA₁'
    obtain ⟨A₂₀, hA₂₀, hid₂, hsub₂, _⟩ := hmem_orig hA₂'
    rw [hid₁, hid₂]
    exact hproj.keyPresUniqueAbs A₁₀ hA₁₀ ℓ₁ s t₁ (hsub₁ _ hkp₁) A₂₀ hA₂₀ ℓ₂ t₂ (hsub₂ _ hkp₂)
  · intro A' hA' ℓ' s t hkp ℓ'' t' hkp'
    obtain ⟨A₀, hA₀, _, hsub, _⟩ := hmem_orig hA'
    exact hproj.keyPresUniqueLoan A₀ hA₀ ℓ' s t (hsub _ hkp) ℓ'' t' (hsub _ hkp')
  · intro A' hA' ℓ' s t hkp
    obtain ⟨A₀, hA₀, _, hmem_sub, _⟩ := hmem_orig hA'
    have hkp₀ := hmem_sub _ hkp
    have hs_σ : s ≠ σ := fun he => hno_kp_σ A₀ hA₀ ℓ' t (he ▸ hkp₀)
    have hpb_eq : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum =
        (Ω.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum := by
      have h1 : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
          (Ω₁.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)) := by
        simp only [Ω', State.updateAbs, List.map_map, Function.comp_def]
        refine List.map_congr_left fun B hB => ?_
        by_cases hBeq : (B.absId == ownerId) = Bool.true
        · have hBA : B = A_owner := regionAbs_eq_of_findAbs? hall₁ howner hB hBeq
          subst B; simp only [hBeq, ↓reduceIte]
          rw [hprojs]; simp [List.countP_append, AbsProj.isProjBorrows]
        · have hBf : (B.absId == ownerId) = Bool.false := Bool.eq_false_iff.mpr hBeq
          simp [hBf]
      have h2 : (Ω₁.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
          (Ω.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)) := by
        have ha : ∀ (As : List RegionAbs),
            (As.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
            (As.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjBorrows && (p.symId == s) := fun As => by
          simp [List.map_map, Function.comp_def]
        rw [ha Ω₁.abs, ha Ω.abs, hprojs₁]
      rw [h1, h2]
    have hpl_eq : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum =
        (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum := by
      have h1 : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)) =
          (Ω₁.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)) := by
        simp only [Ω', State.updateAbs, List.map_map, Function.comp_def]
        refine List.map_congr_left fun B hB => ?_
        by_cases hBeq : (B.absId == ownerId) = Bool.true
        · have hBA : B = A_owner := regionAbs_eq_of_findAbs? hall₁ howner hB hBeq
          subst B; simp only [hBeq, ↓reduceIte]
          rw [hprojs]; simp [List.countP_append, AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hs_σ.symm]
        · have hBf : (B.absId == ownerId) = Bool.false := Bool.eq_false_iff.mpr hBeq
          simp [hBf]
      have h2 : (Ω₁.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)) =
          (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)) := by
        have ha : ∀ (As : List RegionAbs),
            (As.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)) =
            (As.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjLoans && (p.symId == s) := fun As => by
          simp [List.map_map, Function.comp_def]
        rw [ha Ω₁.abs, ha Ω.abs, hprojs₁]
      rw [h1, h2]
    rw [hpb_eq, hpl_eq]
    exact hproj.keyPresHasMoreProjLoans A₀ hA₀ ℓ' s t hkp₀
  · intro A' hA' s t R hpb hm
    obtain ⟨A₀, hA₀, _, hmem_sub, _⟩ := hmem_orig hA'
    exact hproj.noProjBorrowsInValSymBs A₀ hA₀ s t R (hmem_sub _ hpb) (hvalSymBs_sub s hm)
  · intro A' hA' s t hst t' R hpl
    obtain ⟨A₀, hA₀, _, hmem_sub, _⟩ := hmem_orig hA'
    obtain ⟨_, _, hst₀⟩ := hst_char s t hst
    exact hproj.projLoansEqUpToRegions A₀ hA₀ s t hst₀ t' R (hmem_sub _ hpl)
  · intro A' hA' s t hst t' R hpl
    obtain ⟨A₀, hA₀, _, hmem_sub, _⟩ := hmem_orig hA'
    obtain ⟨_, _, hst₀⟩ := hst_char s t hst
    exact hproj.projLoansRefRegionMatch A₀ hA₀ s t hst₀ t' R (hmem_sub _ hpl)
  · intro s t hst
    obtain ⟨_, _, hst₀⟩ := hst_char s t hst
    exact hproj.noRefInRef s t hst₀
  · intro s
    have hsub_all : ((Ω'.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions)).Sublist
        (Ω.abs.flatMap fun A =>
          (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
      have hsub₁ : ((Ω'.abs.flatMap fun A =>
          (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions)).Sublist
          (Ω₁.abs.flatMap fun A =>
            (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
        have hsub_p : (pre ++ suf).Sublist A_owner.projs := by
          rw [hprojs, List.append_assoc, List.singleton_append]
          exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
        exact list_flatMap_projLoanRegions_update_sublist hall₁ howner hsub_p
      have heq₁ : (Ω₁.abs.flatMap fun A =>
          (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) =
          (Ω.abs.flatMap fun A =>
          (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
        have : ∀ (As : List RegionAbs),
            (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) =
            ((As.map RegionAbs.projs).flatMap fun ps =>
              (ps.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := fun As => by
          induction As with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, ih]
        rw [this Ω₁.abs, this Ω.abs, hprojs₁]
      rw [← heq₁]; exact hsub₁
    exact hsub_all.nodup (hproj.projLoanRegionsNodup s)

private theorem llbc_hasMutBorrowsIn_false_of_subset {R₁ R₂ : List RegionVar}
    (hsub : ∀ ρ, R₁.contains ρ = Bool.true → R₂.contains ρ = Bool.true) :
    (∀ τs : LLBC.TyList, τs.hasMutBorrowsIn R₂ = Bool.false → τs.hasMutBorrowsIn R₁ = Bool.false) ∧
    (∀ s : LLBC.AdtSpec, s.hasMutBorrowsIn R₂ = Bool.false → s.hasMutBorrowsIn R₁ = Bool.false) ∧
    (∀ τ : LLBC.Ty, τ.hasMutBorrowsIn R₂ = Bool.false → τ.hasMutBorrowsIn R₁ = Bool.false) := by
  have hmk : ∀ (m1 : LLBC.TyList → Prop) (m2 : LLBC.AdtSpec → Prop) (m3 : LLBC.Ty → Prop),
      (∀ hd tl, m3 hd → m1 tl → m1 (.cons hd tl)) →
      (∀ name args szm1 m f rs bms, m1 args → m2 (.mk name args szm1 m f rs bms)) →
      (∀ τ₀ τ₁, m3 τ₀ → m3 τ₁ → m3 (.pair τ₀ τ₁)) →
      (∀ τ₀ τ₁, m3 τ₀ → m3 τ₁ → m3 (.sum τ₀ τ₁)) →
      (∀ ρ τ, m3 τ → m3 (.ref ρ τ)) →
      (∀ ρ τ, m3 τ → m3 (.refMut ρ τ)) →
      (∀ τ, m3 τ → m3 (.rawPtr τ)) →
      (∀ τ, m3 τ → m3 (.unsafeCell τ)) →
      (∀ s, m2 s → m3 (.adt s)) →
      m1 .nil → m3 .bool → m3 .int → m3 .unit →
      (∀ τs, m1 τs) ∧ (∀ s, m2 s) ∧ (∀ τ, m3 τ) := by
    intro m1 m2 m3 hc hadt hp hs hr hrm hrp huc hadts hnil hb hi hu
    refine ⟨?_, ?_, ?_⟩
    · intro τs; exact @LLBC.TyList.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts τs
    · intro s; exact @LLBC.AdtSpec.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts s
    · intro τ; exact @LLBC.Ty.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts τ
  refine hmk
    (fun τs => τs.hasMutBorrowsIn R₂ = Bool.false → τs.hasMutBorrowsIn R₁ = Bool.false)
    (fun s => s.hasMutBorrowsIn R₂ = Bool.false → s.hasMutBorrowsIn R₁ = Bool.false)
    (fun τ => τ.hasMutBorrowsIn R₂ = Bool.false → τ.hasMutBorrowsIn R₁ = Bool.false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · intro _ _ ihd itl h
    simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ihd h.1, itl h.2⟩
  · intro _ args _ _ _ rs bms iha h
    simp only [LLBC.AdtSpec.hasMutBorrowsIn, Bool.or_eq_false_iff] at h ⊢
    refine ⟨?_, iha h.2⟩
    rw [Bool.eq_false_iff]; intro hany; rw [List.any_eq_true] at hany
    obtain ⟨⟨ρ, bm⟩, hmem, hbm⟩ := hany
    simp only [Bool.and_eq_true] at hbm
    have h2 : (rs.zip bms).any (fun (ρ, bm) => R₂.contains ρ && bm.isSome) = Bool.true :=
      List.any_eq_true.mpr ⟨(ρ, bm), hmem, by simp [List.contains_iff_mem.mp (hsub ρ hbm.1), hbm.2]⟩
    rw [h.1] at h2; cases h2
  · intro _ _ ih₀ ih₁ h; simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at h ⊢; exact ⟨ih₀ h.1, ih₁ h.2⟩
  · intro _ _ ih₀ ih₁ h; simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at h ⊢; exact ⟨ih₀ h.1, ih₁ h.2⟩
  · intro _ _ ih h; exact ih h
  · intro ρ _ ih h
    simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at h ⊢
    refine ⟨Bool.eq_false_iff.mpr fun h1 => ?_, ih h.2⟩
    have h2 := h.1; rw [hsub ρ h1] at h2; cases h2
  · intro _ _ _; rfl
  · intro _ ih h; exact ih h
  · intro _ ih h; exact ih h

private theorem ty_hasMutBorrowsIn_false_of_subset {R₁ R₂ : List RegionVar}
    (hsub : ∀ ρ, R₁.contains ρ = Bool.true → R₂.contains ρ = Bool.true)
    {τ : Ty} (h : τ.hasMutBorrowsIn R₂ = Bool.false) : τ.hasMutBorrowsIn R₁ = Bool.false := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair a b iha ihb | sum a b iha ihb =>
    simp only [Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | ref _ a iha | unsafeCell a iha => exact iha h
  | refMut ρ a iha =>
    simp only [Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at h ⊢
    refine ⟨Bool.eq_false_iff.mpr fun h1 => ?_, iha h.2⟩
    have h2 := h.1; rw [hsub ρ h1] at h2; cases h2
  | adt s => exact (llbc_hasMutBorrowsIn_false_of_subset hsub).2.1 s h

private theorem llbc_giveBackDataTy_none_of_noBorrows (R : List RegionVar) :
    (∀ τs : LLBC.TyList, τs.hasBorrows = Bool.false → giveBackDataTyList? R τs = none) ∧
    (∀ s : LLBC.AdtSpec, s.hasBorrows = Bool.false → combineAdtBackTys R s = none) ∧
    (∀ τ : LLBC.Ty, τ.hasBorrows = Bool.false → giveBackDataTyLLBC? R τ = none) := by
  have hmk : ∀ (m1 : LLBC.TyList → Prop) (m2 : LLBC.AdtSpec → Prop) (m3 : LLBC.Ty → Prop),
      (∀ hd tl, m3 hd → m1 tl → m1 (.cons hd tl)) →
      (∀ name args szm1 m f rs bms, m1 args → m2 (.mk name args szm1 m f rs bms)) →
      (∀ τ₀ τ₁, m3 τ₀ → m3 τ₁ → m3 (.pair τ₀ τ₁)) →
      (∀ τ₀ τ₁, m3 τ₀ → m3 τ₁ → m3 (.sum τ₀ τ₁)) →
      (∀ ρ τ, m3 τ → m3 (.ref ρ τ)) →
      (∀ ρ τ, m3 τ → m3 (.refMut ρ τ)) →
      (∀ τ, m3 τ → m3 (.rawPtr τ)) →
      (∀ τ, m3 τ → m3 (.unsafeCell τ)) →
      (∀ s, m2 s → m3 (.adt s)) →
      m1 .nil → m3 .bool → m3 .int → m3 .unit →
      (∀ τs, m1 τs) ∧ (∀ s, m2 s) ∧ (∀ τ, m3 τ) := by
    intro m1 m2 m3 hc hadt hp hs hr hrm hrp huc hadts hnil hb hi hu
    refine ⟨?_, ?_, ?_⟩
    · intro τs; exact @LLBC.TyList.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts τs
    · intro s; exact @LLBC.AdtSpec.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts s
    · intro τ; exact @LLBC.Ty.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts τ
  refine hmk
    (fun τs => τs.hasBorrows = Bool.false → giveBackDataTyList? R τs = none)
    (fun s => s.hasBorrows = Bool.false → combineAdtBackTys R s = none)
    (fun τ => τ.hasBorrows = Bool.false → giveBackDataTyLLBC? R τ = none)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · intro _ _ ihd itl h
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [giveBackDataTyList?, ihd h.1, itl h.2, combinePairBackTy]
  · intro name args _ _ _ rs bms it h
    simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    cases rs with
    | nil => simp [combineAdtBackTys, it h.2, combinePairBackTy]
    | cons _ _ => simp at h
  · intro _ _ ih₀ ih₁ h
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [giveBackDataTyLLBC?, ih₀ h.1, ih₁ h.2, combinePairBackTy]
  · intro _ _ ih₀ ih₁ h
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [giveBackDataTyLLBC?, ih₀ h.1, ih₁ h.2]
  · intro _ _ _ h; simp [LLBC.Ty.hasBorrows] at h
  · intro _ _ _ h; simp [LLBC.Ty.hasBorrows] at h
  · intro _ _ _; rfl
  · intro _ _ _; rfl
  · intro _ ih h; exact ih h

private theorem llbc_giveBackDataTy_none_of_flatMut_noMut (R : List RegionVar) :
    (∀ τs : LLBC.TyList, τs.flatMut = Bool.true → τs.hasMutBorrowsIn τs.allRegions = Bool.false →
      giveBackDataTyList? R τs = none) ∧
    (∀ s : LLBC.AdtSpec, s.flatMut = Bool.true → s.hasMutBorrowsIn s.allRegions = Bool.false →
      combineAdtBackTys R s = none) ∧
    (∀ τ : LLBC.Ty, τ.flatMut = Bool.true → τ.hasMutBorrowsIn τ.allRegions = Bool.false →
      giveBackDataTyLLBC? R τ = none) := by
  have hmk : ∀ (m1 : LLBC.TyList → Prop) (m2 : LLBC.AdtSpec → Prop) (m3 : LLBC.Ty → Prop),
      (∀ hd tl, m3 hd → m1 tl → m1 (.cons hd tl)) →
      (∀ name args szm1 m f rs bms, m1 args → m2 (.mk name args szm1 m f rs bms)) →
      (∀ τ₀ τ₁, m3 τ₀ → m3 τ₁ → m3 (.pair τ₀ τ₁)) →
      (∀ τ₀ τ₁, m3 τ₀ → m3 τ₁ → m3 (.sum τ₀ τ₁)) →
      (∀ ρ τ, m3 τ → m3 (.ref ρ τ)) →
      (∀ ρ τ, m3 τ → m3 (.refMut ρ τ)) →
      (∀ τ, m3 τ → m3 (.rawPtr τ)) →
      (∀ τ, m3 τ → m3 (.unsafeCell τ)) →
      (∀ s, m2 s → m3 (.adt s)) →
      m1 .nil → m3 .bool → m3 .int → m3 .unit →
      (∀ τs, m1 τs) ∧ (∀ s, m2 s) ∧ (∀ τ, m3 τ) := by
    intro m1 m2 m3 hc hadt hp hs hr hrm hrp huc hadts hnil hb hi hu
    refine ⟨?_, ?_, ?_⟩
    · intro τs; exact @LLBC.TyList.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts τs
    · intro s; exact @LLBC.AdtSpec.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts s
    · intro τ; exact @LLBC.Ty.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts τ
  refine hmk
    (fun τs => τs.flatMut = Bool.true → τs.hasMutBorrowsIn τs.allRegions = Bool.false → giveBackDataTyList? R τs = none)
    (fun s => s.flatMut = Bool.true → s.hasMutBorrowsIn s.allRegions = Bool.false → combineAdtBackTys R s = none)
    (fun τ => τ.flatMut = Bool.true → τ.hasMutBorrowsIn τ.allRegions = Bool.false → giveBackDataTyLLBC? R τ = none)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro hd tl ihd itl hf hm
    simp only [LLBC.TyList.flatMut, Bool.and_eq_true] at hf
    simp only [LLBC.TyList.allRegions] at hm
    have hm_hd : hd.hasMutBorrowsIn hd.allRegions = Bool.false :=
      (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
        List.contains_iff_mem.mpr (List.mem_append.mpr (.inl (List.contains_iff_mem.mp hr))))).2.2 hd
        (by simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm; exact hm.1)
    have hm_tl : tl.hasMutBorrowsIn tl.allRegions = Bool.false :=
      (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
        List.contains_iff_mem.mpr (List.mem_append.mpr (.inr (List.contains_iff_mem.mp hr))))).1 tl
        (by simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm; exact hm.2)
    simp [giveBackDataTyList?, ihd hf.1 hm_hd, itl hf.2 hm_tl, combinePairBackTy]
  · intro name args szm1 m f rs bms iha hf hm
    simp only [LLBC.AdtSpec.flatMut, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hf
    simp only [LLBC.AdtSpec.allRegions, LLBC.AdtSpec.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm
    have hargs_none : giveBackDataTyList? R args = none := by
      rcases hf with hnb | ⟨⟨_, _⟩, hf_args⟩
      · exact (llbc_giveBackDataTy_none_of_noBorrows R).1 args hnb
      · exact iha hf_args ((llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
          List.contains_iff_mem.mpr (List.mem_append.mpr (.inr (List.contains_iff_mem.mp hr))))).1 args hm.2)
    have hbm_none : ∀ p ∈ rs.zip bms, p.2 = none := by
      intro ⟨ρ, bm⟩ hmem
      have hρ : ρ ∈ rs := (List.of_mem_zip hmem).1
      cases bm with
      | none => rfl
      | some _ =>
        exfalso
        have htrue : (rs.zip bms).any (fun (ρ, bm) => (rs ++ args.allRegions).contains ρ && bm.isSome) = Bool.true :=
          List.any_eq_true.mpr ⟨(ρ, some _), hmem, by simp [List.mem_append.mpr (.inl hρ)]⟩
        rw [hm.1] at htrue; cases htrue
    dsimp only [combineAdtBackTys]
    have hf_fold : ∀ acc, acc = none → ∀ ps : List (LLBC.RegionVar × Option LLBC.ModelTy),
        (∀ p ∈ ps, p.2 = none) →
        ps.foldl (fun acc x => match x.snd with
          | some m => if R.contains x.fst then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
          | none => acc) acc = none := by
      intro acc hacc ps hps; subst hacc
      induction ps with
      | nil => rfl
      | cons p ps' ih =>
        have hp2 := hps p (.head _)
        rw [List.foldl_cons, hp2]
        exact ih (fun q hq => hps q (.tail _ hq))
    have h_fold_eq := hf_fold none rfl (rs.zip bms) hbm_none
    rw [hargs_none]
    exact congrArg (combinePairBackTy · none) h_fold_eq
  · intro τ₀ τ₁ ih₀ ih₁ hf hm
    simp only [LLBC.Ty.flatMut, Bool.and_eq_true] at hf
    simp only [LLBC.Ty.allRegions] at hm
    have hm₀ : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false :=
      (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
        List.contains_iff_mem.mpr (List.mem_append.mpr (.inl (List.contains_iff_mem.mp hr))))).2.2 τ₀
        (by simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm; exact hm.1)
    have hm₁ : τ₁.hasMutBorrowsIn τ₁.allRegions = Bool.false :=
      (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
        List.contains_iff_mem.mpr (List.mem_append.mpr (.inr (List.contains_iff_mem.mp hr))))).2.2 τ₁
        (by simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm; exact hm.2)
    simp [giveBackDataTyLLBC?, ih₀ hf.1 hm₀, ih₁ hf.2 hm₁, combinePairBackTy]
  · intro τ₀ τ₁ ih₀ ih₁ hf hm
    simp only [LLBC.Ty.flatMut, Bool.and_eq_true] at hf
    simp only [LLBC.Ty.allRegions] at hm
    have hm₀ : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false :=
      (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
        List.contains_iff_mem.mpr (List.mem_append.mpr (.inl (List.contains_iff_mem.mp hr))))).2.2 τ₀
        (by simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm; exact hm.1)
    have hm₁ : τ₁.hasMutBorrowsIn τ₁.allRegions = Bool.false :=
      (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
        List.contains_iff_mem.mpr (List.mem_append.mpr (.inr (List.contains_iff_mem.mp hr))))).2.2 τ₁
        (by simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm; exact hm.2)
    simp [giveBackDataTyLLBC?, ih₀ hf.1 hm₀, ih₁ hf.2 hm₁]
  · intro _ _ _ _ _; rfl
  · intro ρ τ _ _ hm
    exfalso; simp [LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions] at hm
  · intro _ _ _ _; rfl
  · intro τ _ _ _
    rfl
  · intro s ih hf hm; exact ih hf hm

private theorem llbc_hasMutBorrowsIn_any_of_allRegions :
    (∀ τs : LLBC.TyList, τs.hasMutBorrowsIn τs.allRegions = Bool.false → ∀ R, τs.hasMutBorrowsIn R = Bool.false) ∧
    (∀ s : LLBC.AdtSpec, s.hasMutBorrowsIn s.allRegions = Bool.false → ∀ R, s.hasMutBorrowsIn R = Bool.false) ∧
    (∀ τ : LLBC.Ty, τ.hasMutBorrowsIn τ.allRegions = Bool.false → ∀ R, τ.hasMutBorrowsIn R = Bool.false) := by
  have hmk : ∀ (m1 : LLBC.TyList → Prop) (m2 : LLBC.AdtSpec → Prop) (m3 : LLBC.Ty → Prop),
      (∀ hd tl, m3 hd → m1 tl → m1 (.cons hd tl)) →
      (∀ name args szm1 m f rs bms, m1 args → m2 (.mk name args szm1 m f rs bms)) →
      (∀ τ₀ τ₁, m3 τ₀ → m3 τ₁ → m3 (.pair τ₀ τ₁)) →
      (∀ τ₀ τ₁, m3 τ₀ → m3 τ₁ → m3 (.sum τ₀ τ₁)) →
      (∀ ρ τ, m3 τ → m3 (.ref ρ τ)) →
      (∀ ρ τ, m3 τ → m3 (.refMut ρ τ)) →
      (∀ τ, m3 τ → m3 (.rawPtr τ)) →
      (∀ τ, m3 τ → m3 (.unsafeCell τ)) →
      (∀ s, m2 s → m3 (.adt s)) →
      m1 .nil → m3 .bool → m3 .int → m3 .unit →
      (∀ τs, m1 τs) ∧ (∀ s, m2 s) ∧ (∀ τ, m3 τ) := by
    intro m1 m2 m3 hc hadt hp hs hr hrm hrp huc hadts hnil hb hi hu
    refine ⟨?_, ?_, ?_⟩
    · intro τs; exact @LLBC.TyList.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts τs
    · intro s; exact @LLBC.AdtSpec.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts s
    · intro τ; exact @LLBC.Ty.rec m1 m2 m3 hnil hc hadt hb hi hu hp hs hr hrm hrp huc hadts τ
  refine hmk
    (fun τs => τs.hasMutBorrowsIn τs.allRegions = Bool.false → ∀ R, τs.hasMutBorrowsIn R = Bool.false)
    (fun s => s.hasMutBorrowsIn s.allRegions = Bool.false → ∀ R, s.hasMutBorrowsIn R = Bool.false)
    (fun τ => τ.hasMutBorrowsIn τ.allRegions = Bool.false → ∀ R, τ.hasMutBorrowsIn R = Bool.false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro hd tl ihd itl hm R
    simp only [LLBC.TyList.allRegions, LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm ⊢
    have hm_hd := (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
      List.contains_iff_mem.mpr (List.mem_append.mpr (.inl (List.contains_iff_mem.mp hr))))).2.2 hd hm.1
    have hm_tl := (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
      List.contains_iff_mem.mpr (List.mem_append.mpr (.inr (List.contains_iff_mem.mp hr))))).1 tl hm.2
    exact ⟨ihd hm_hd R, itl hm_tl R⟩
  · intro name args szm1 m f rs bms iha hm R
    simp only [LLBC.AdtSpec.allRegions, LLBC.AdtSpec.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm ⊢
    have hm_args := (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
      List.contains_iff_mem.mpr (List.mem_append.mpr (.inr (List.contains_iff_mem.mp hr))))).1 args hm.2
    refine ⟨?_, iha hm_args R⟩
    rw [Bool.eq_false_iff]; intro hany; rw [List.any_eq_true] at hany
    obtain ⟨⟨ρ, bm⟩, hmem, hbm⟩ := hany
    simp only [Bool.and_eq_true] at hbm
    have hρ : ρ ∈ rs := (List.of_mem_zip hmem).1
    have h2 : (rs.zip bms).any (fun (ρ, bm) => (rs ++ args.allRegions).contains ρ && bm.isSome) = Bool.true :=
      List.any_eq_true.mpr ⟨(ρ, bm), hmem, by simp [List.mem_append.mpr (.inl hρ), hbm.2]⟩
    rw [hm.1] at h2; cases h2
  · intro τ₀ τ₁ ih₀ ih₁ hm R
    simp only [LLBC.Ty.allRegions, LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm ⊢
    have hm₀ := (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
      List.contains_iff_mem.mpr (List.mem_append.mpr (.inl (List.contains_iff_mem.mp hr))))).2.2 τ₀ hm.1
    have hm₁ := (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
      List.contains_iff_mem.mpr (List.mem_append.mpr (.inr (List.contains_iff_mem.mp hr))))).2.2 τ₁ hm.2
    exact ⟨ih₀ hm₀ R, ih₁ hm₁ R⟩
  · intro τ₀ τ₁ ih₀ ih₁ hm R
    simp only [LLBC.Ty.allRegions, LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm ⊢
    have hm₀ := (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
      List.contains_iff_mem.mpr (List.mem_append.mpr (.inl (List.contains_iff_mem.mp hr))))).2.2 τ₀ hm.1
    have hm₁ := (llbc_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
      List.contains_iff_mem.mpr (List.mem_append.mpr (.inr (List.contains_iff_mem.mp hr))))).2.2 τ₁ hm.2
    exact ⟨ih₀ hm₀ R, ih₁ hm₁ R⟩
  · intro ρ τ ih hm R
    exact ih ((llbc_hasMutBorrowsIn_false_of_subset (fun ρ' hr =>
      List.contains_iff_mem.mpr (List.mem_cons_of_mem ρ (List.contains_iff_mem.mp hr)))).2.2 τ hm) R
  · intro ρ τ _ hm _; exfalso; simp [LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions] at hm
  · intro _ _ _ _; rfl
  · intro _ ih hm R; exact ih hm R
  · intro _ ih hm R; exact ih hm R

private theorem ty_hasMutBorrowsIn_any_of_allRegions {τ : Ty}
    (hm : τ.hasMutBorrowsIn τ.allRegions = Bool.false) (R : List RegionVar) :
    τ.hasMutBorrowsIn R = Bool.false := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair a b iha ihb | sum a b iha ihb =>
    simp only [Ty.allRegions, Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm ⊢
    exact ⟨iha (ty_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
        List.contains_iff_mem.mpr (List.mem_append.mpr (.inl (List.contains_iff_mem.mp hr)))) hm.1),
      ihb (ty_hasMutBorrowsIn_false_of_subset (fun ρ hr =>
        List.contains_iff_mem.mpr (List.mem_append.mpr (.inr (List.contains_iff_mem.mp hr)))) hm.2)⟩
  | ref ρ a iha =>
    exact iha (ty_hasMutBorrowsIn_false_of_subset (fun ρ' hr =>
      List.contains_iff_mem.mpr (List.mem_cons_of_mem ρ (List.contains_iff_mem.mp hr))) hm)
  | unsafeCell a iha => exact iha hm
  | refMut ρ _ _ => exfalso; simp [Ty.hasMutBorrowsIn, Ty.allRegions] at hm
  | adt s => exact llbc_hasMutBorrowsIn_any_of_allRegions.2.1 s hm R

private theorem llbc_eqUpToRegions_preserves_flatMut_noMut :
    (∀ {τs' τs : LLBC.TyList}, LLBC.TyList.EqUpToRegions τs' τs →
      τs'.flatMut = τs.flatMut ∧ τs'.hasBorrows = τs.hasBorrows ∧
      ((∀ R, τs.hasMutBorrowsIn R = Bool.false) → ∀ R, τs'.hasMutBorrowsIn R = Bool.false)) ∧
    (∀ {s' s : LLBC.AdtSpec}, LLBC.AdtSpec.EqUpToRegions s' s →
      s'.flatMut = s.flatMut ∧ s'.hasBorrows = s.hasBorrows ∧
      ((∀ R, s.hasMutBorrowsIn R = Bool.false) → ∀ R, s'.hasMutBorrowsIn R = Bool.false)) ∧
    (∀ {τ' τ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ' τ →
      τ'.flatMut = τ.flatMut ∧ τ'.hasBorrows = τ.hasBorrows ∧
      ((∀ R, τ.hasMutBorrowsIn R = Bool.false) → ∀ R, τ'.hasMutBorrowsIn R = Bool.false)) := by
  have hmk : ∀ (m1 : ∀ τs' τs : LLBC.TyList, LLBC.TyList.EqUpToRegions τs' τs → Prop)
      (m2 : ∀ s' s : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s' s → Prop)
      (m3 : ∀ τ' τ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ' τ → Prop),
      m1 .nil .nil .nil →
      (∀ {hd hd' tl tl'} hh ht, m3 hd hd' hh → m1 tl tl' ht → m1 (.cons hd tl) (.cons hd' tl') (.cons hh ht)) →
      (∀ {n args args' szm1 m f rs rs' bms} hl ha, m1 args args' ha →
        m2 (.mk n args szm1 m f rs bms) (.mk n args' szm1 m f rs' bms) (.mk hl ha)) →
      m3 .bool .bool .bool → m3 .int .int .int → m3 .unit .unit .unit →
      (∀ {a a' b b'} ha hb, m3 a a' ha → m3 b b' hb → m3 (.pair a b) (.pair a' b') (.pair ha hb)) →
      (∀ {a a' b b'} ha hb, m3 a a' ha → m3 b b' hb → m3 (.sum a b) (.sum a' b') (.sum ha hb)) →
      (∀ ρ ρ' {τ τ'} h, m3 τ τ' h → m3 (.ref ρ τ) (.ref ρ' τ') (.ref ρ ρ' h)) →
      (∀ ρ ρ' {τ τ'} h, m3 τ τ' h → m3 (.refMut ρ τ) (.refMut ρ' τ') (.refMut ρ ρ' h)) →
      (∀ {τ τ'} h, m3 τ τ' h → m3 (.rawPtr τ) (.rawPtr τ') (.rawPtr h)) →
      (∀ {τ τ'} h, m3 τ τ' h → m3 (.unsafeCell τ) (.unsafeCell τ') (.unsafeCell h)) →
      (∀ {s s'} h, m2 s s' h → m3 (.adt s) (.adt s') (.adt h)) →
      (∀ τs' τs h, m1 τs' τs h) ∧ (∀ s' s h, m2 s' s h) ∧ (∀ τ' τ h, m3 τ' τ h) := by
    intro m1 m2 m3 hnil hcons hadt hb hi hu hp hs hr hrm hrp huc hadts
    refine ⟨?_, ?_, ?_⟩
    · intro τs' τs h; exact @LLBC.TyList.EqUpToRegions.rec m1 m2 m3 hnil hcons hadt hb hi hu hp hs hr hrm hrp huc hadts τs' τs h
    · intro s' s h; exact @LLBC.AdtSpec.EqUpToRegions.rec m1 m2 m3 hnil hcons hadt hb hi hu hp hs hr hrm hrp huc hadts s' s h
    · intro τ' τ h; exact @LLBC.Ty.EqUpToRegions.rec m1 m2 m3 hnil hcons hadt hb hi hu hp hs hr hrm hrp huc hadts τ' τ h
  refine hmk
    (fun τs' τs _ => τs'.flatMut = τs.flatMut ∧ τs'.hasBorrows = τs.hasBorrows ∧
      ((∀ R, τs.hasMutBorrowsIn R = Bool.false) → ∀ R, τs'.hasMutBorrowsIn R = Bool.false))
    (fun s' s _ => s'.flatMut = s.flatMut ∧ s'.hasBorrows = s.hasBorrows ∧
      ((∀ R, s.hasMutBorrowsIn R = Bool.false) → ∀ R, s'.hasMutBorrowsIn R = Bool.false))
    (fun τ' τ _ => τ'.flatMut = τ.flatMut ∧ τ'.hasBorrows = τ.hasBorrows ∧
      ((∀ R, τ.hasMutBorrowsIn R = Bool.false) → ∀ R, τ'.hasMutBorrowsIn R = Bool.false))
    ⟨rfl, rfl, fun h => h⟩ ?_ ?_ ⟨rfl, rfl, fun h => h⟩ ⟨rfl, rfl, fun h => h⟩ ⟨rfl, rfl, fun h => h⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hd' hd tl' tl _ _ ihd itl
    refine ⟨by simp [LLBC.TyList.flatMut, ihd.1, itl.1], by simp [LLBC.TyList.hasBorrows, ihd.2.1, itl.2.1], fun hm R => ?_⟩
    have hm_hd := ihd.2.2 (fun R' => by have := hm R'; simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.1) R
    have hm_tl := itl.2.2 (fun R' => by have := hm R'; simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.2) R
    simp [LLBC.TyList.hasMutBorrowsIn, hm_hd, hm_tl]
  · intro n args' args szm1 m f rs' rs bms hlen _ iha
    have hemp : rs'.isEmpty = rs.isEmpty := by
      cases rs' <;> cases rs <;> simp at hlen ⊢
    refine ⟨by simp [LLBC.AdtSpec.flatMut, iha.1, iha.2.1, hemp],
      by simp [LLBC.AdtSpec.hasBorrows, iha.2.1, hemp], fun hm R => ?_⟩
    have hm_args := iha.2.2 (fun R' => by have := hm R'; simp only [LLBC.AdtSpec.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.2) R
    simp only [LLBC.AdtSpec.hasMutBorrowsIn, Bool.or_eq_false_iff]
    refine ⟨?_, hm_args⟩
    rw [Bool.eq_false_iff]; intro hany; rw [List.any_eq_true] at hany
    obtain ⟨⟨ρ', bm⟩, hmem, hbm⟩ := hany
    simp only [Bool.and_eq_true] at hbm
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.getElem_zip, Prod.mk.injEq] at hk_eq
    have hk_lt_rs : k < rs.length := by rw [← hlen]; simp only [List.length_zip] at hk_lt; omega
    have hk_lt_bms : k < bms.length := by simp only [List.length_zip] at hk_lt; omega
    have hmem_orig : (rs[k], bms[k]) ∈ rs.zip bms :=
      List.mem_iff_getElem.mpr ⟨k, by simp [List.length_zip]; omega, by simp⟩
    have hbm_orig : (rs.zip bms).any (fun (ρ, bm) => [rs[k]].contains ρ && bm.isSome) = Bool.true :=
      List.any_eq_true.mpr ⟨(rs[k], bms[k]), hmem_orig, by simp [hk_eq.2, hbm.2]⟩
    have hfalse := hm [rs[k]]
    simp only [LLBC.AdtSpec.hasMutBorrowsIn, Bool.or_eq_false_iff] at hfalse
    rw [hfalse.1] at hbm_orig; cases hbm_orig
  · intro a' a b' b _ _ iha ihb
    refine ⟨by simp [LLBC.Ty.flatMut, iha.1, ihb.1], by simp [LLBC.Ty.hasBorrows, iha.2.1, ihb.2.1], fun hm R => ?_⟩
    simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
    exact ⟨iha.2.2 (fun R' => by have := hm R'; simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.1) R,
      ihb.2.2 (fun R' => by have := hm R'; simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.2) R⟩
  · intro a' a b' b _ _ iha ihb
    refine ⟨by simp [LLBC.Ty.flatMut, iha.1, ihb.1], by simp [LLBC.Ty.hasBorrows, iha.2.1, ihb.2.1], fun hm R => ?_⟩
    simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
    exact ⟨iha.2.2 (fun R' => by have := hm R'; simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.1) R,
      ihb.2.2 (fun R' => by have := hm R'; simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.2) R⟩
  · intro ρ' ρ τ' τ _ ih
    exact ⟨ih.1, rfl, fun hm R => ih.2.2 hm R⟩
  · intro ρ' ρ τ' τ _ ih
    refine ⟨by simp [LLBC.Ty.flatMut, ih.2.1], rfl, fun hm R => ?_⟩
    exfalso; have := hm [ρ]; simp [LLBC.Ty.hasMutBorrowsIn] at this
  · intro τ' τ _ ih
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · intro τ' τ _ ih
    exact ⟨by simp [LLBC.Ty.flatMut, ih.2.1], ih.2.1, fun hm R => ih.2.2 hm R⟩
  · intro s' s _ ih; exact ih

private theorem eqUpToRegions_preserves_hasBorrows {τ' τ : Ty}
    (heq : EqUpToRegions τ' τ) : τ'.hasBorrows = τ.hasBorrows := by
  induction heq with
  | bool | int | unit | rawPtr _ | ref _ _ _ | refMut _ _ _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ => simp only [Ty.hasBorrows, ih₀, ih₁]
  | unsafeCell _ ih => exact ih
  | adt hs => exact (llbc_eqUpToRegions_preserves_flatMut_noMut.2.1 hs).2.1

private theorem giveBackDataTy?_none_of_noBorrows (R' : List RegionVar) {τ' : Ty}
    (hnb : τ'.hasBorrows = Bool.false) : giveBackDataTy? R' τ' = none := by
  induction τ' with
  | bool | int | unit | rawPtr _ => rfl
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at hnb
  | pair a b iha ihb =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [giveBackDataTy?, iha hnb.1, ihb hnb.2, combinePairBackTy]
  | sum a b iha ihb =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [giveBackDataTy?, iha hnb.1, ihb hnb.2]
  | unsafeCell _ => rfl
  | adt s' => exact (llbc_giveBackDataTy_none_of_noBorrows R').2.1 s' hnb

private theorem tyRefRegionsMatch_of_noBorrows {R : List RegionVar} {τ' τ : Ty}
    (heq : EqUpToRegions τ' τ) (hnb : τ.hasBorrows = Bool.false) :
    tyRefRegionsMatch R τ' τ := by
  induction heq with
  | bool | int | unit | rawPtr _ | adt _ => simp [tyRefRegionsMatch]
  | ref _ _ _ | refMut _ _ _ => simp [Ty.hasBorrows] at hnb
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact ⟨ih₀ hnb.1, ih₁ hnb.2⟩
  | unsafeCell _ ih => exact ih hnb

private theorem giveBackDataTy?_none_of_eqUpToRegions_flatMut_noMut {τ₀ τ₀' : Ty} {R' : List RegionVar}
    (heq : EqUpToRegions τ₀' τ₀)
    (hflat : τ₀.flatMut = Bool.true)
    (hnoMut : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false) :
    giveBackDataTy? R' τ₀' = none := by
  have hm_any : ∀ R, τ₀.hasMutBorrowsIn R = Bool.false := ty_hasMutBorrowsIn_any_of_allRegions hnoMut
  clear hnoMut
  induction heq with
  | bool | int | unit | rawPtr _ => rfl
  | ref _ _ _ => rfl
  | refMut _ ρ' _ => exfalso; have := hm_any [ρ']; simp [Ty.hasMutBorrowsIn] at this
  | pair h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    have hm₀ : ∀ R, _ := fun R => (by have := hm_any R; simp only [Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.1)
    have hm₁ : ∀ R, _ := fun R => (by have := hm_any R; simp only [Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.2)
    simp [giveBackDataTy?, ih₀ hflat.1 hm₀, ih₁ hflat.2 hm₁, combinePairBackTy]
  | sum h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    have hm₀ : ∀ R, _ := fun R => (by have := hm_any R; simp only [Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.1)
    have hm₁ : ∀ R, _ := fun R => (by have := hm_any R; simp only [Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.2)
    simp [giveBackDataTy?, ih₀ hflat.1 hm₀, ih₁ hflat.2 hm₁]
  | unsafeCell h =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    exact giveBackDataTy?_none_of_noBorrows R' ((eqUpToRegions_preserves_hasBorrows h).trans hflat)
  | adt hs =>
    have hpres := llbc_eqUpToRegions_preserves_flatMut_noMut.2.1 hs
    have hflat' : _ := hpres.1.trans hflat
    have hm' := hpres.2.2 hm_any
    exact (llbc_giveBackDataTy_none_of_flatMut_noMut R').2.1 _ hflat' (hm' _)

private theorem tyRefRegionsMatch_of_eqUpToRegions_flatMut_noMut_noTopRef {R : List RegionVar} {τ₀' τ₀ : Ty}
    (heq : EqUpToRegions τ₀' τ₀)
    (hflat : τ₀.flatMut = Bool.true)
    (hnoMut : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false)
    (htop : tyHasTopRef τ₀ = Bool.false) :
    tyRefRegionsMatch R τ₀' τ₀ := by
  have hm_any : ∀ R', τ₀.hasMutBorrowsIn R' = Bool.false := ty_hasMutBorrowsIn_any_of_allRegions hnoMut
  clear hnoMut
  induction heq with
  | bool | int | unit | rawPtr _ | adt _ => simp [tyRefRegionsMatch]
  | ref _ _ _ => simp [tyHasTopRef] at htop
  | refMut _ ρ' _ => exfalso; have := hm_any [ρ']; simp [Ty.hasMutBorrowsIn] at this
  | pair h₀ h₁ ih₀ ih₁ | sum h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [tyHasTopRef, Bool.or_eq_false_iff] at htop
    have hm₀ : ∀ R', _ := fun R' => (by have := hm_any R'; simp only [Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.1)
    have hm₁ : ∀ R', _ := fun R' => (by have := hm_any R'; simp only [Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at this; exact this.2)
    exact ⟨ih₀ hflat.1 htop.1 hm₀, ih₁ hflat.2 htop.2 hm₁⟩
  | unsafeCell h =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    simp only [tyRefRegionsMatch]
    exact tyRefRegionsMatch_of_noBorrows h hflat

private theorem filter_regions_sublist_expandSymRef {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hne₀ : σ₀ ≠ σ) (ps : List AbsProj)
    (hrefs : ∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → ∃ ρ' τ₀', τ' = .ref ρ' τ₀')
    (hf₀ : ∀ q ∈ ps, q.isProjLoans = Bool.true → q.symId ≠ σ₀) :
    ∀ s : SymId,
      (((ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)).filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
        (if s == σ then []
         else if s == σ₀ then
           ((ps.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions)
         else
           ((ps.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions)) := by
  intro s
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hrefs' : ∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → ∃ ρ' τ₀', τ' = .ref ρ' τ₀' :=
      fun τ' R hmem => hrefs τ' R (.tail _ hmem)
    have hf₀' : ∀ q ∈ ps, q.isProjLoans = Bool.true → q.symId ≠ σ₀ := fun q hq => hf₀ q (.tail _ hq)
    have ih' := ih hrefs' hf₀'
    simp only [List.flatMap_cons, List.filter_append, List.flatMap_append]
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      simp only [AbsProj.expandSymRef, List.filter_cons, List.filter_nil, AbsProj.isProjLoans,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]
      by_cases hs : s = σ
      · simp only [hs, beq_self_eq_true, ↓reduceIte] at ih' ⊢; exact ih'
      · by_cases hs₀ : s = σ₀
        · simp only [hs₀, beq_self_eq_true, ↓reduceIte] at ih' ⊢; exact ih'
        · simp only [beq_false_of_ne hs, beq_false_of_ne hs₀, Bool.false_eq_true, ↓reduceIte] at ih' ⊢; exact ih'
    | projLoans σ' τ' R =>
      by_cases hσ : σ' = σ
      · subst σ'
        obtain ⟨ρ', τ₀', rfl⟩ := hrefs _ _ (.head _)
        have hexp : AbsProj.expandSymRef σ σ₀ r τ₀ (.projLoans σ (.ref ρ' τ₀') R) =
            (if Ty.containsAnyRegion (R.filter (· != ρ')) τ₀' = true then
              [AbsProj.projLoans σ₀ τ₀' (R.filter (· != ρ'))] else []) := by
          simp [AbsProj.expandSymRef]
        rw [hexp]
        by_cases hs : s = σ
        · simp only [hs, beq_self_eq_true, ↓reduceIte] at ih' ⊢
          have h0 : ((if Ty.containsAnyRegion (R.filter (· != ρ')) τ₀' = true then
              [AbsProj.projLoans σ₀ τ₀' (R.filter (· != ρ'))] else []).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions = [] := by
            cases Ty.containsAnyRegion (R.filter (· != ρ')) τ₀' <;> simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne₀]
          rw [h0, List.nil_append]; exact ih'
        · by_cases hs₀ : s = σ₀
          · simp only [hs₀, beq_false_of_ne hne₀, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at ih' ⊢
            rw [List.filter_cons]
            simp only [AbsProj.isProjLoans, AbsProj.symId, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.flatMap_cons]
            refine List.Sublist.append ?_ ih'
            cases Ty.containsAnyRegion (R.filter (· != ρ')) τ₀' <;>
              simp [AbsProj.regions, List.filter_sublist]
          · simp only [beq_false_of_ne hs, beq_false_of_ne hs₀, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
            have h0 : ((if Ty.containsAnyRegion (R.filter (· != ρ')) τ₀' = true then
                [AbsProj.projLoans σ₀ τ₀' (R.filter (· != ρ'))] else []).filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions = [] := by
              cases Ty.containsAnyRegion (R.filter (· != ρ')) τ₀' <;> simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne (Ne.symm hs₀)]
            rw [h0, List.nil_append, List.filter_cons]
            simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne (Ne.symm hs), Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact ih'
      · have hfalse : (σ' == σ) = Bool.false := beq_false_of_ne hσ
        have hne₀' : σ' ≠ σ₀ := hf₀ _ (.head _) rfl
        have hexp : AbsProj.expandSymRef σ σ₀ r τ₀ (.projLoans σ' τ' R) = [.projLoans σ' τ' R] := by
          cases τ' <;> simp [AbsProj.expandSymRef, hfalse]
        rw [hexp, List.filter_cons, List.filter_nil]
        by_cases hs : s = σ
        · simp only [hs, beq_self_eq_true, ↓reduceIte] at ih' ⊢
          simp only [AbsProj.isProjLoans, AbsProj.symId, hfalse, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]; exact ih'
        · by_cases hs₀ : s = σ₀
          · simp only [hs₀, beq_false_of_ne hne₀, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at ih' ⊢
            rw [List.filter_cons]
            simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne₀', hfalse, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]; exact ih'
          · simp only [beq_false_of_ne hs, beq_false_of_ne hs₀, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
            rw [List.filter_cons]
            by_cases hcond : ((AbsProj.projLoans σ' τ' R).isProjLoans && ((AbsProj.projLoans σ' τ' R).symId == s)) = true
            · simp only [hcond, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
              exact List.Sublist.append (List.Sublist.refl _) ih'
            · have hcond_f : ((AbsProj.projLoans σ' τ' R).isProjLoans && ((AbsProj.projLoans σ' τ' R).symId == s)) = false := by
                cases h : (AbsProj.projLoans σ' τ' R).isProjLoans && ((AbsProj.projLoans σ' τ' R).symId == s) with
                | false => rfl | true => exact absurd h hcond
              simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]; exact ih'

theorem StateProjWF.preserves_expandSymRef {Ω Ω₁ : State} {h : Hole} {ℓ : Loan}
    {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {ownerId : AbsId} {A_owner : RegionAbs}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hflat : τ₀.flatMut = Bool.true)
    (hnoMut : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false)
    (_hfreshLoan : Ω.FreshLoan ℓ)
    (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (_howner : Ω₁.findAbs? ownerId = some A_owner) :
    StateProjWF (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) := by
  let w := Val.borrowShr ℓ τ₀
  let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
  have hne₀ : σ₀ ≠ σ := fun he => by
    subst he
    exact hfresh₀ (stateContainsSym_of_stateContainsAnySymWithTy (τ := .ref r τ₀)
      (stateContainsAnySymWithTy_of_lookup hlook (by simp [valContainsAnySymWithTy])))
  have hw_σ : ∀ τ, valContainsAnySymWithTy w σ τ = Bool.false := fun _ => rfl
  obtain ⟨hno_any_σ, hno_kp_σ⟩ := not_stateSymBType_of_replace_symB hall hu hproj hlook hupd huniq hw_σ
  have hnr_ref := hproj.noRefInRef σ (.ref r τ₀)
    (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
  simp only [tyNoRefInRef, Bool.and_eq_true, Bool.not_eq_true'] at hnr_ref
  have htop : tyHasTopRef τ₀ = Bool.false := hnr_ref.1
  have hnr₀ : tyNoRefInRef τ₀ = Bool.true := hnr_ref.2
  have hgb_τ₀ : ∀ τ' R', EqUpToRegions τ' τ₀ → giveBackDataTy? R' τ' = none :=
    fun _ _ heq => giveBackDataTy?_none_of_eqUpToRegions_flatMut_noMut heq hflat hnoMut
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hall
  have hprojs₁ := state_abs_map_projs_update hupd
  have hidprojs₁ := state_abs_map_id_projs_update hupd
  have hno_σ₀ : ∀ A ∈ Ω₁.abs, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ₀ := by
    intro A hA p hp hpl heq
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    apply hfresh₀
    refine .inr ⟨A₀, hA₀, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    refine .inr ⟨p, hpeq ▸ hp, ?_⟩
    cases p <;> simp_all [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym]
  have hrefs : ∀ A ∈ Ω₁.abs, ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → ∃ ρ' τ₀', τ' = .ref ρ' τ₀' := by
    intro A hA τ' R hp
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    have heq := hproj.projLoansEqUpToRegions A₀ hA₀ σ (.ref r τ₀)
      (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
      τ' R (hpeq ▸ hp)
    cases heq; exact ⟨_, _, rfl⟩
  have hin_nd₁ : ∀ A ∈ Ω₁.abs, A.inSlotData.Nodup :=
    RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd
      (by simp [Val.activeLoansMutData]) hproj.inSlotNodup
  have hout_nd₁ : ∀ A ∈ Ω₁.abs, A.outSlotData.Nodup :=
    RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd
      rfl (by simp [Val.activeBorrowsMutData]) hproj.outSlotNodup
  have hin_nd' : ∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup := by
    intro A' hA'
    simp only [Ω', State.expandSymRefProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hA_nd := hin_nd₁ A hA
    have hprojs_in : (A.expandSymRef σ σ₀ r τ₀).inSlotData = A.inSlotData := by
      simp only [RegionAbs.inSlotData, RegionAbs.expandSymRef, RegionAbs.projLoansData]
      congr 1
      suffices h : ∀ ps : List AbsProj,
          (∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → ∃ ρ' τ₀', τ' = .ref ρ' τ₀') →
          (∀ q ∈ ps, q ∈ A.projs) →
          ((ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)).filterMap AbsProj.projLoansSlotData?) =
            ps.filterMap AbsProj.projLoansSlotData? from
        h A.projs (hrefs A hA) (fun _ hq => hq)
      intro ps hpr hsubA
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have ih' := ih (fun t r' hm => hpr t r' (.tail _ hm)) (fun q hq => hsubA q (.tail _ hq))
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
          rw [List.flatMap_cons]; simp only [AbsProj.expandSymRef, List.singleton_append,
            List.filterMap_cons, AbsProj.projLoansSlotData?]
          exact ih'
        | projLoans σ' τ' R' =>
          rw [List.flatMap_cons]
          by_cases heq : σ' = σ
          · subst σ'
            obtain ⟨ρ', τ₀', rfl⟩ := hpr _ _ (.head _)
            obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
            have heq_ref : EqUpToRegions (.ref ρ' τ₀') (.ref r τ₀) :=
              hproj.projLoansEqUpToRegions A₀ hA₀ σ (.ref r τ₀)
                (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
                (.ref ρ' τ₀') R' (hpeq ▸ hsubA _ (.head _))
            cases heq_ref with | ref _ _ heq₀ =>
            simp only [AbsProj.expandSymRef, beq_self_eq_true, ↓reduceIte]
            split
            · rw [List.singleton_append, List.filterMap_cons]
              simp only [AbsProj.projLoansSlotData?, hgb_τ₀ τ₀' _ heq₀, Option.map_none]
              exact ih'
            · simp only [List.nil_append]
              exact ih'
          · have hstep : AbsProj.expandSymRef σ σ₀ r τ₀ (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
              cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne heq]
            rw [hstep, List.singleton_append]
            cases hgb : giveBackDataTy? R' τ' with
            | none => simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hgb, Option.map_none]; exact ih'
            | some _ => simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hgb, Option.map_some, ih']
    by_cases hoid : A.absId = ownerId
    · simp only [beq_iff_eq.mpr hoid, ↓reduceIte, RegionAbs.inSlotData_append_loanShr_mkSym, hprojs_in]
      exact hA_nd
    · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte, hprojs_in]
      exact hA_nd
  have hout_nd' : ∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup := by
    intro A' hA'
    simp only [Ω', State.expandSymRefProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hA_nd := hout_nd₁ A hA
    have hpbd : (A.expandSymRef σ σ₀ r τ₀).projBorrowsData = A.projBorrowsData := by
      simp only [RegionAbs.projBorrowsData, RegionAbs.expandSymRef]
      clear hA_nd hout_nd₁ hA
      induction A.projs with
      | nil => rfl
      | cons p ps ih =>
        cases p with
        | projBorrows s t R =>
          rw [List.flatMap_cons]; dsimp only [AbsProj.expandSymRef]
          rw [List.singleton_append, List.filterMap_cons, List.filterMap_cons]
          cases AbsProj.projBorrowsSlotData? (.projBorrows s t R) with
          | none => exact ih
          | some _ => exact congrArg _ ih
        | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp only [List.flatMap_cons, AbsProj.expandSymRef, List.singleton_append,
            List.filterMap_cons, AbsProj.projBorrowsSlotData?]
          exact ih
        | projLoans σ' τ' R =>
          rw [List.flatMap_cons, List.filterMap_append, List.filterMap_cons]
          simp only [AbsProj.projBorrowsSlotData?]
          have hnil : (AbsProj.expandSymRef σ σ₀ r τ₀ (.projLoans σ' τ' R)).filterMap
              AbsProj.projBorrowsSlotData? = [] := by
            have hgo : ∀ l : List AbsProj, (∀ q ∈ l, ∃ s t R', q = .projLoans s t R') →
                l.filterMap AbsProj.projBorrowsSlotData? = [] := fun l hl => by
              induction l with
              | nil => rfl
              | cons q qs ihq =>
                obtain ⟨_, _, _, rfl⟩ := hl q (.head _)
                simp only [List.filterMap_cons, AbsProj.projBorrowsSlotData?]
                exact ihq (fun z hz => hl z (.tail _ hz))
            apply hgo
            intro q hq
            by_cases hs : σ' = σ
            · subst hs; cases τ' <;> dsimp only [AbsProj.expandSymRef] at hq <;>
                try (simp only [List.mem_singleton] at hq; exact ⟨_, _, _, hq⟩)
              simp only [beq_self_eq_true, ↓reduceIte] at hq
              split at hq <;> simp at hq; exact ⟨_, _, _, hq⟩
            · cases τ' <;> dsimp only [AbsProj.expandSymRef] at hq <;>
                (simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte,
                  List.mem_singleton] at hq; exact ⟨_, _, _, hq⟩)
          rw [hnil, List.nil_append]; exact ih
    have hmk_bm : (Val.loanShr ℓ (Val.mkSym σ₀ τ₀)).activeBorrowsMutData = [] := by
      cases h : τ₀.hasBorrows <;> simp [Val.mkSym, h, Val.activeBorrowsMutData]
    by_cases hoid : A.absId = ownerId
    · have hout_eq : ({ A.expandSymRef σ σ₀ r τ₀ with
          vals := (A.expandSymRef σ σ₀ r τ₀).vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } : RegionAbs).outSlotData =
          A.outSlotData := by
        dsimp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData]
        rw [show (A.expandSymRef σ σ₀ r τ₀).vals = A.vals from rfl,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hmk_bm,
          List.append_nil, List.append_nil]
        dsimp only [RegionAbs.projBorrowsData] at hpbd ⊢
        rw [show ({ A.expandSymRef σ σ₀ r τ₀ with
            vals := A.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } : RegionAbs).projs =
            (A.expandSymRef σ σ₀ r τ₀).projs from rfl, hpbd]
      simp only [beq_iff_eq.mpr hoid, ↓reduceIte, hout_eq]; exact hA_nd
    · have hout_eq : (A.expandSymRef σ σ₀ r τ₀).outSlotData = A.outSlotData := by
        dsimp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData]
        rw [show (A.expandSymRef σ σ₀ r τ₀).vals = A.vals from rfl]
        dsimp only [RegionAbs.projBorrowsData] at hpbd ⊢
        rw [hpbd]
      simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte, hout_eq]; exact hA_nd
  have hmem_orig : ∀ {A' : RegionAbs}, A' ∈ Ω'.abs →
      ∃ A ∈ Ω₁.abs, ∃ A₀ ∈ Ω.abs, A.absId = A₀.absId ∧ A.projs = A₀.projs ∧
        A'.absId = A.absId ∧ A'.projs = (A.expandSymRef σ σ₀ r τ₀).projs := by
    intro A' hA'
    simp only [Ω', State.expandSymRefProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hidprojs₁ ▸ List.mem_map_of_mem hA)
    have hp := Prod.mk.inj hpeq
    refine ⟨A, hA, A₀, hA₀, hp.1.symm, hp.2.symm, ?_, ?_⟩ <;> by_cases hoid : A.absId = ownerId <;>
      simp [beq_false_of_ne, hoid, RegionAbs.expandSymRef]
  have get_kp : ∀ {A : RegionAbs} {ℓ' s t}, AbsProj.keyPres ℓ' s t ∈ (A.expandSymRef σ σ₀ r τ₀).projs →
      AbsProj.keyPres ℓ' s t ∈ A.projs := fun {A} {ℓ'} {s} {t} hm => by
    simp only [RegionAbs.expandSymRef, List.mem_flatMap] at hm
    obtain ⟨p, hp, hpm⟩ := hm
    cases p with
    | keyPres _ _ _ => simp only [AbsProj.expandSymRef, List.mem_singleton] at hpm; exact hpm ▸ hp
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.expandSymRef] at hpm
    | projLoans σ' τ' R =>
      by_cases hs : σ' = σ
      · subst σ'
        cases τ' with
        | ref _ _ =>
          simp [AbsProj.expandSymRef] at hpm
          try (split at hpm <;> simp at hpm)
        | _ => simp [AbsProj.expandSymRef] at hpm
      · cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne hs] at hpm
  have get_pb : ∀ {A : RegionAbs} {s t R}, AbsProj.projBorrows s t R ∈ (A.expandSymRef σ σ₀ r τ₀).projs →
      AbsProj.projBorrows s t R ∈ A.projs := fun {A} {s} {t} {R} hm => by
    simp only [RegionAbs.expandSymRef, List.mem_flatMap] at hm
    obtain ⟨p, hp, hpm⟩ := hm
    cases p with
    | projBorrows _ _ _ => simp only [AbsProj.expandSymRef, List.mem_singleton] at hpm; exact hpm ▸ hp
    | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.expandSymRef] at hpm
    | projLoans σ' τ' R' =>
      by_cases hs : σ' = σ
      · subst σ'
        cases τ' with
        | ref _ _ =>
          simp [AbsProj.expandSymRef] at hpm
          try (split at hpm <;> simp at hpm)
        | _ => simp [AbsProj.expandSymRef] at hpm
      · cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne hs] at hpm
  have hvalSymBs_sub : ∀ s, s ∈ stateValSymBs Ω' → s ∈ stateValSymBs Ω ∨ s = σ₀ := by
    intro s hm
    rcases List.mem_append.mp hm with h_env | h_abs
    · rcases mem_stateValSymBs_of_update hall hupd (List.mem_append.mpr (.inl h_env)) with h₀ | hw
      · exact .inl h₀
      · simp [valAllSymBs] at hw
    · rw [List.mem_flatMap] at h_abs
      obtain ⟨A', hA', hA'm⟩ := h_abs
      simp only [Ω', State.expandSymRefProjs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      by_cases hoid : A.absId = ownerId
      · simp only [beq_iff_eq.mpr hoid, ↓reduceIte, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.mem_append] at hA'm
        rcases hA'm with hA₁ | hmk
        · rcases mem_stateValSymBs_of_update hall hupd (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨A, hA, hA₁⟩))) with h₀ | hw
          · exact .inl h₀
          · simp [valAllSymBs] at hw
        · cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs] at hmk
          exact .inr hmk
      · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte] at hA'm
        rcases mem_stateValSymBs_of_update hall hupd (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨A, hA, hA'm⟩))) with h₀ | hw
        · exact .inl h₀
        · simp [valAllSymBs] at hw
  have hany_sub : ∀ s t, stateContainsAnySymWithTy Ω' s t →
      stateContainsAnySymWithTy Ω s t ∨ (s = σ₀ ∧ t = τ₀) := by
    intro s t hc
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨A', hA', v, hv, hcv⟩
    · rcases stateContainsAnySymWithTy_of_update hall hupd (.inl ⟨id, v, hg, hcv⟩) with h₀ | hw
      · exact .inl h₀
      · simp [valContainsAnySymWithTy] at hw
    · simp only [Ω', State.expandSymRefProjs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      by_cases hoid : A.absId = ownerId
      · simp only [beq_iff_eq.mpr hoid, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
        rcases hv with hvA | rfl
        · rcases stateContainsAnySymWithTy_of_update hall hupd (.inr ⟨A, hA, v, hvA, hcv⟩) with h₀ | hw
          · exact .inl h₀
          · simp [valContainsAnySymWithTy] at hw
        · cases hb : τ₀.hasBorrows <;>
            simp [Val.mkSym, hb, valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
          · exact .inr ⟨hcv.1.symm, hcv.2.symm⟩
          · exact .inr ⟨hcv.1.symm, hcv.2.symm⟩
      · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte] at hv
        rcases stateContainsAnySymWithTy_of_update hall hupd (.inr ⟨A, hA, v, hv, hcv⟩) with h₀ | hw
        · exact .inl h₀
        · simp [valContainsAnySymWithTy] at hw
  have hst_char : ∀ s t, StateSymBType Ω' s t →
      (s = σ₀ ∧ t = τ₀) ∨ (s ≠ σ ∧ s ≠ σ₀ ∧ StateSymBType Ω s t) := by
    intro s t hst
    rcases hst with hsb | ⟨B', hB', ℓ', hkp⟩
    · have hsb_or : stateContainsSymBWithTy Ω₁ s t ∨ (s = σ₀ ∧ t = τ₀) := by
        rcases hsb with ⟨id, v, hg, hcv⟩ | ⟨B', hB', v, hv, hcv⟩
        · exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · simp only [Ω', State.expandSymRefProjs, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          by_cases hoid : B.absId = ownerId
          · simp only [beq_iff_eq.mpr hoid, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
            rcases hv with hvB | rfl
            · exact .inl (.inr ⟨B, hB, v, hvB, hcv⟩)
            · cases hb : τ₀.hasBorrows <;>
                simp [Val.mkSym, hb, valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
              exact .inr ⟨hcv.1.symm, hcv.2.symm⟩
          · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte] at hv
            exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
      rcases hsb_or with hsb₁ | h₀_eq
      · rcases stateContainsSymBWithTy_of_update hall hupd hsb₁ with h₀ | hw
        · have hs_σ : s ≠ σ := fun he => by
            subst he; exact hno_any_σ t (stateContainsAnySymWithTy_of_stateContainsSymBWithTy hsb₁)
          have hs_σ₀ : s ≠ σ₀ := fun he => by
            subst he; exact hfresh₀ (stateContainsSym_of_stateContainsAnySymWithTy (τ := t)
              (stateContainsAnySymWithTy_of_stateContainsSymBWithTy h₀))
          exact .inr ⟨hs_σ, hs_σ₀, .inl h₀⟩
        · simp [valContainsSymBWithTy] at hw
      · exact .inl h₀_eq
    · obtain ⟨B, _, B₀, hB₀, _, hBprojs, _, hB'projs⟩ := hmem_orig hB'
      have hkp₀ : AbsProj.keyPres ℓ' s t ∈ B₀.projs := hBprojs ▸ get_kp (hB'projs ▸ hkp)
      have hs_σ : s ≠ σ := fun he => hno_kp_σ B₀ hB₀ ℓ' t (he ▸ hkp₀)
      have hs_σ₀ : s ≠ σ₀ := fun he => hfresh₀ (.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
      exact .inr ⟨hs_σ, hs_σ₀, .inr ⟨B₀, hB₀, ℓ', hkp₀⟩⟩
  refine ⟨hin_nd', hout_nd', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A' hA' ℓ' s t hkp hm
    obtain ⟨A, _, A₀, hA₀, _, hAprojs, _, hA'projs⟩ := hmem_orig hA'
    have hkp₀ : AbsProj.keyPres ℓ' s t ∈ A₀.projs := hAprojs ▸ get_kp (hA'projs ▸ hkp)
    rcases hvalSymBs_sub s hm with h₀ | rfl
    · exact hproj.noKeyPresInValSymBs A₀ hA₀ ℓ' s t hkp₀ h₀
    · exact hfresh₀ (.inr ⟨A₀, hA₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym]⟩⟩)
  · intro A' hA' ℓ' s t hkp ⟨t', hc⟩
    obtain ⟨A, _, A₀, hA₀, _, hAprojs, _, hA'projs⟩ := hmem_orig hA'
    have hkp₀ : AbsProj.keyPres ℓ' s t ∈ A₀.projs := hAprojs ▸ get_kp (hA'projs ▸ hkp)
    rcases hany_sub s t' hc with h₀ | ⟨rfl, _⟩
    · exact hproj.noKeyPresInValSyms A₀ hA₀ ℓ' s t hkp₀ ⟨t', h₀⟩
    · exact hfresh₀ (.inr ⟨A₀, hA₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym]⟩⟩)
  · intro A₁' hA₁' ℓ₁ s t₁ hkp₁ A₂' hA₂' ℓ₂ t₂ hkp₂
    obtain ⟨_, _, A₁₀, hA₁₀, _, hAp₁, _, hA'p₁⟩ := hmem_orig hA₁'
    obtain ⟨_, _, A₂₀, hA₂₀, _, hAp₂, _, hA'p₂⟩ := hmem_orig hA₂'
    exact hproj.keyPresUnique A₁₀ hA₁₀ ℓ₁ s t₁ (hAp₁ ▸ get_kp (hA'p₁ ▸ hkp₁))
      A₂₀ hA₂₀ ℓ₂ t₂ (hAp₂ ▸ get_kp (hA'p₂ ▸ hkp₂))
  · intro A₁' hA₁' ℓ₁ s t₁ hkp₁ A₂' hA₂' ℓ₂ t₂ hkp₂
    obtain ⟨_, _, A₁₀, hA₁₀, hid₁, hAp₁, hid₁', hA'p₁⟩ := hmem_orig hA₁'
    obtain ⟨_, _, A₂₀, hA₂₀, hid₂, hAp₂, hid₂', hA'p₂⟩ := hmem_orig hA₂'
    rw [hid₁', hid₁, hid₂', hid₂]
    exact hproj.keyPresUniqueAbs A₁₀ hA₁₀ ℓ₁ s t₁ (hAp₁ ▸ get_kp (hA'p₁ ▸ hkp₁))
      A₂₀ hA₂₀ ℓ₂ t₂ (hAp₂ ▸ get_kp (hA'p₂ ▸ hkp₂))
  · intro A' hA' ℓ' s t hkp ℓ'' t' hkp'
    obtain ⟨_, _, A₀, hA₀, _, hAp, _, hA'p⟩ := hmem_orig hA'
    exact hproj.keyPresUniqueLoan A₀ hA₀ ℓ' s t (hAp ▸ get_kp (hA'p ▸ hkp))
      ℓ'' t' (hAp ▸ get_kp (hA'p ▸ hkp'))
  · intro A' hA' ℓ' s t hkp
    obtain ⟨_, _, A₀, hA₀, _, hAprojs, _, hA'projs⟩ := hmem_orig hA'
    have hkp₀ : AbsProj.keyPres ℓ' s t ∈ A₀.projs := hAprojs ▸ get_kp (hA'projs ▸ hkp)
    have hs_σ : s ≠ σ := fun he => hno_kp_σ A₀ hA₀ ℓ' t (he ▸ hkp₀)
    have hs_σ₀ : s ≠ σ₀ := fun he => hfresh₀ (.inr ⟨A₀, hA₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
    have hpb_sub : ∀ ps : List AbsProj,
        ((ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)).countP fun p => p.isProjBorrows && (p.symId == s)) =
        ps.countP fun p => p.isProjBorrows && (p.symId == s) := fun ps => by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rw [List.flatMap_cons, List.countP_append, List.countP_cons, ih, Nat.add_comm (ps.countP _)]
        simp only [Nat.add_right_cancel_iff]
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymRef]
        | projLoans σ' τ' R =>
          by_cases hs' : σ' = σ
          · subst σ'; cases τ' <;> simp [AbsProj.expandSymRef, AbsProj.isProjBorrows]
            try (split <;> simp [AbsProj.isProjBorrows])
          · cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne hs', AbsProj.isProjBorrows]
    have hpl_sub : ∀ ps : List AbsProj,
        ((ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)).countP fun p => p.isProjLoans && (p.symId == s)) =
        ps.countP fun p => p.isProjLoans && (p.symId == s) := fun ps => by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rw [List.flatMap_cons, List.countP_append, List.countP_cons, ih, Nat.add_comm (ps.countP _)]
        simp only [Nat.add_right_cancel_iff]
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymRef, AbsProj.isProjLoans]
        | projLoans σ' τ' R =>
          by_cases hs' : σ' = σ
          · subst σ'; cases τ' with
            | ref ρ' τ₀' =>
              simp only [AbsProj.expandSymRef, beq_self_eq_true, ↓reduceIte, AbsProj.isProjLoans,
                AbsProj.symId, Bool.true_and, beq_false_of_ne hs_σ.symm]
              split <;> simp [beq_false_of_ne hs_σ₀.symm]
            | _ => simp [AbsProj.expandSymRef, AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hs_σ.symm]
          · cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne hs', AbsProj.isProjLoans, AbsProj.symId]
    have hpb_eq : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum =
        (Ω.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum := by
      have h1 : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
          (Ω₁.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjBorrows && (p.symId == s) := by
        simp only [Ω', State.expandSymRefProjs, List.map_map, Function.comp_def]
        refine List.map_congr_left fun B _ => ?_
        by_cases hoid : B.absId = ownerId <;> simp [beq_false_of_ne, hoid, RegionAbs.expandSymRef, hpb_sub]
      have h2 : (Ω.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
          (Ω.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjBorrows && (p.symId == s) := by
        simp [List.map_map, Function.comp_def]
      rw [h1, hprojs₁, ← h2]
    have hpl_eq : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum =
        (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum := by
      have h1 : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)) =
          (Ω₁.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjLoans && (p.symId == s) := by
        simp only [Ω', State.expandSymRefProjs, List.map_map, Function.comp_def]
        refine List.map_congr_left fun B _ => ?_
        by_cases hoid : B.absId = ownerId <;> simp [beq_false_of_ne, hoid, RegionAbs.expandSymRef, hpl_sub]
      have h2 : (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)) =
          (Ω.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjLoans && (p.symId == s) := by
        simp [List.map_map, Function.comp_def]
      rw [h1, hprojs₁, ← h2]
    rw [hpb_eq, hpl_eq]
    exact hproj.keyPresHasMoreProjLoans A₀ hA₀ ℓ' s t hkp₀
  · intro A' hA' s t R hpb hm
    obtain ⟨_, _, A₀, hA₀, _, hAprojs, _, hA'projs⟩ := hmem_orig hA'
    have hpb₀ : AbsProj.projBorrows s t R ∈ A₀.projs := hAprojs ▸ get_pb (hA'projs ▸ hpb)
    rcases hvalSymBs_sub s hm with h₀ | rfl
    · exact hproj.noProjBorrowsInValSymBs A₀ hA₀ s t R hpb₀ h₀
    · exact hfresh₀ (.inr ⟨A₀, hA₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hpb₀, by simp [AbsProj.containsSym]⟩⟩)
  · intro A' hA' s t hst t' R hpl
    obtain ⟨A, hA, A₀, hA₀, _, hAprojs, _, hA'projs⟩ := hmem_orig hA'
    rw [hA'projs] at hpl
    simp only [RegionAbs.expandSymRef, List.mem_flatMap] at hpl
    obtain ⟨p, hp, hpl_mem⟩ := hpl
    have hp₀ : p ∈ A₀.projs := hAprojs ▸ hp
    rcases hst_char s t hst with ⟨rfl, rfl⟩ | ⟨hsσ, hsσ₀, hst₀⟩
    · cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymRef] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'
          obtain ⟨ρ', τ₀', rfl⟩ := hrefs A hA τ' R' hp
          simp only [AbsProj.expandSymRef, beq_self_eq_true, ↓reduceIte] at hpl_mem
          split at hpl_mem <;> simp at hpl_mem
          rcases hpl_mem with ⟨rfl, rfl⟩
          have heq_ref := hproj.projLoansEqUpToRegions A₀ hA₀ σ (.ref r t)
            (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
            (.ref ρ' t') R' hp₀
          cases heq_ref; assumption
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          exact absurd hp_eq.1.symm (hno_σ₀ A hA (.projLoans σ' τ' R') hp rfl)
    · cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymRef] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'
          obtain ⟨ρ', τ₀', rfl⟩ := hrefs A hA τ' R' hp
          simp only [AbsProj.expandSymRef, beq_self_eq_true, ↓reduceIte] at hpl_mem
          split at hpl_mem <;> simp at hpl_mem
          exact absurd hpl_mem.1 hsσ₀
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rcases hp_eq with ⟨rfl, rfl, rfl⟩
          exact hproj.projLoansEqUpToRegions A₀ hA₀ s t hst₀ t' R hp₀
  · intro A' hA' s t hst t' R hpl
    obtain ⟨A, hA, A₀, hA₀, _, hAprojs, _, hA'projs⟩ := hmem_orig hA'
    rw [hA'projs] at hpl
    simp only [RegionAbs.expandSymRef, List.mem_flatMap] at hpl
    obtain ⟨p, hp, hpl_mem⟩ := hpl
    have hp₀ : p ∈ A₀.projs := hAprojs ▸ hp
    rcases hst_char s t hst with ⟨rfl, rfl⟩ | ⟨hsσ, hsσ₀, hst₀⟩
    · cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymRef] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'
          obtain ⟨ρ', τ₀', rfl⟩ := hrefs A hA τ' R' hp
          simp only [AbsProj.expandSymRef, beq_self_eq_true, ↓reduceIte] at hpl_mem
          split at hpl_mem <;> simp at hpl_mem
          rcases hpl_mem with ⟨rfl, rfl⟩
          have heq_ref := hproj.projLoansEqUpToRegions A₀ hA₀ σ (.ref r t)
            (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
            (.ref ρ' t') R' hp₀
          cases heq_ref with | ref _ _ heq₀ =>
          exact tyRefRegionsMatch_of_eqUpToRegions_flatMut_noMut_noTopRef heq₀ hflat hnoMut htop
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          exact absurd hp_eq.1.symm (hno_σ₀ A hA (.projLoans σ' τ' R') hp rfl)
    · cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.expandSymRef] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'
          obtain ⟨ρ', τ₀', rfl⟩ := hrefs A hA τ' R' hp
          simp only [AbsProj.expandSymRef, beq_self_eq_true, ↓reduceIte] at hpl_mem
          split at hpl_mem <;> simp at hpl_mem
          exact absurd hpl_mem.1 hsσ₀
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rcases hp_eq with ⟨rfl, rfl, rfl⟩
          exact hproj.projLoansRefRegionMatch A₀ hA₀ s t hst₀ t' R hp₀
  · intro s t hst
    rcases hst_char s t hst with ⟨rfl, rfl⟩ | ⟨_, _, hst₀⟩
    · exact hnr₀
    · exact hproj.noRefInRef s t hst₀
  · intro s
    have hsub_all : ∀ {As : List RegionAbs},
        (∀ A ∈ As, ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → ∃ ρ' τ₀', τ' = .ref ρ' τ₀') →
        (∀ A ∈ As, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ₀) →
        ((As.map fun A => let A' := A.expandSymRef σ σ₀ r τ₀
            if A.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else A').flatMap fun A =>
          (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
          (if s == σ then []
           else if s == σ₀ then
             (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions)
           else
             (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions)) := by
      intro As hps ha₀
      have hflt : ∀ (qs : List AbsProj) (P₁ P₂ : AbsProj → Bool), (∀ p, P₁ p = true → P₂ p = true) →
          ((qs.filter P₁).flatMap AbsProj.regions).Sublist ((qs.filter P₂).flatMap AbsProj.regions) := fun qs P₁ P₂ hP => by
        induction qs with
        | nil => simp
        | cons q qs ihq =>
          rw [List.filter_cons, List.filter_cons]
          cases h1' : P₁ q with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases h2' : P₂ q <;> simp only [↓reduceIte, Bool.false_eq_true, List.flatMap_cons]
            · exact ihq
            · exact ihq.trans (List.sublist_append_right _ _)
          | true =>
            have h2' := hP q h1'
            simp only [h2', ↓reduceIte, List.flatMap_cons]
            exact List.Sublist.append (List.Sublist.refl _) ihq
      induction As with
      | nil => simp
      | cons A As' ih =>
        have h1 := filter_regions_sublist_expandSymRef (r := r) (τ₀ := τ₀) hne₀ A.projs (hps A (.head _)) (ha₀ A (.head _)) s
        have ih' := ih (fun B hB => hps B (.tail _ hB)) (fun B hB => ha₀ B (.tail _ hB))
        simp only [List.map_cons, List.flatMap_cons]
        have hpeq : (if A.absId == ownerId then
            { A.expandSymRef σ σ₀ r τ₀ with vals := (A.expandSymRef σ σ₀ r τ₀).vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] }
            else A.expandSymRef σ σ₀ r τ₀).projs = (A.expandSymRef σ σ₀ r τ₀).projs := by
          split <;> rfl
        rw [hpeq]
        by_cases hs : s = σ
        · simp only [hs, beq_self_eq_true, ↓reduceIte] at h1 ih' ⊢
          exact (List.Sublist.append h1 ih').trans (by simp)
        · by_cases hs₀ : s = σ₀
          · simp only [hs₀, beq_self_eq_true, beq_false_of_ne hne₀, Bool.false_eq_true, ↓reduceIte] at h1 ih' ⊢
            exact List.Sublist.append (h1.trans (hflt _ _ (fun p => p.isProjLoans && (p.symId == σ)) fun _ h => h)) ih'
          · simp only [beq_false_of_ne hs, beq_false_of_ne hs₀, Bool.false_eq_true, ↓reduceIte] at h1 ih' ⊢
            exact List.Sublist.append h1 ih'
    have hsub := hsub_all hrefs hno_σ₀
    have heq_orig : ∀ t, (Ω₁.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) =
        (Ω.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) := fun t => by
      have : ∀ (As : List RegionAbs),
          (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) =
          ((As.map RegionAbs.projs).flatMap fun ps =>
            (ps.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) := fun As => by
        induction As with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, ih]
      rw [this Ω₁.abs, this Ω.abs, hprojs₁]
    change (Ω'.abs.flatMap _).Nodup
    refine hsub.nodup ?_
    by_cases hs : s = σ
    · subst hs; simp
    · by_cases hs₀ : s = σ₀
      · subst hs₀
        simp only [beq_false_of_ne hne₀, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [heq_orig]; exact hproj.projLoanRegionsNodup σ
      · simp only [beq_false_of_ne hs, beq_false_of_ne hs₀, Bool.false_eq_true, ↓reduceIte]
        rw [heq_orig]; exact hproj.projLoanRegionsNodup s

private theorem state_containsSym_mono_set_of_none {Ω : State} {id : Ident} {w : Val} {s : SymId}
    (hnone : Ω id = none) :
    Ω.containsSym s → (Ω.set id w).containsSym s := by
  rintro (⟨id', v', hg, hcv⟩ | ⟨B, hB, hBs⟩)
  · have hne : id' ≠ id := fun he => by rw [he, hnone] at hg; cases hg
    exact .inl ⟨id', v', by rw [State.set_ne _ _ hne]; exact hg, hcv⟩
  · exact .inr ⟨B, by simpa using hB, hBs⟩

private theorem ReleaseAbsValsI.keyPres_fresh_nodup {projs : List AbsProj} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsI projs Ω vs Ω' pairs shrPairs kpPairs) :
    (kpPairs.map Prod.snd).Nodup ∧ ∀ p ∈ kpPairs, Ω.FreshSym p.2 := by
  induction hrel with
  | nil _ => exact ⟨.nil, fun _ hm => by cases hm⟩
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω₀ _ ℓ₀ τ₀ _ u₀ _ _ _ hfreshA _ ih =>
    refine ⟨ih.1, fun p hp hc => ih.2 p hp (state_containsSym_mono_set_of_none hfreshA hc)⟩
  | @mutBorrow Ω₀ _ ℓ₀ _ _ u₀ σ₀ τ₀ _ _ _ hfreshA hfreshS hrest _ _ _ _ _ ih =>
    refine ⟨ih.1, fun p hp hc => ?_⟩
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hBs⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; rw [hfreshA] at hg; cases hg
      · exact ih.2 p hp (.inl ⟨id, v, by rw [State.set_ne _ _ heq]; exact hg, hcv⟩)
    · exact ih.2 p hp (.inr ⟨B, by simpa using hB, hBs⟩)
  | @mutBorrowKeyPres Ω₀ _ ℓ₀ u₀ σ_old σ_new τ₀ _ _ _ kpPairs hmem hfreshA hfreshS hrest _ ih =>
    have hnot : σ_new ∉ kpPairs.map Prod.snd := by
      intro hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact ih.2 p hp (.inl ⟨.unnamed u₀, .borrowMut ℓ₀ (.symB p.2 τ₀), State.set_self .., by simp [Val.containsSym]⟩)
    refine ⟨List.nodup_cons.mpr ⟨hnot, ih.1⟩, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hfreshS
    · intro hc
      apply ih.2 p hp'
      rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hBs⟩
      · by_cases heq : id = .unnamed u₀
        · subst heq; rw [hfreshA] at hg; cases hg
        · exact .inl ⟨id, v, by rw [State.set_ne _ _ heq]; exact hg, hcv⟩
      · exact .inr ⟨B, by simpa using hB, hBs⟩

private theorem ReleaseAbsValsI.valSym_char {projs : List AbsProj} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsI projs Ω vs Ω' pairs shrPairs kpPairs) :
    (∀ s, s ∈ stateValSymBs Ω' →
      s ∈ stateValSymBs Ω ∨ (∃ σ_old ℓ t, (σ_old, s) ∈ kpPairs ∧ AbsProj.keyPres ℓ σ_old t ∈ projs)) ∧
    (∀ s t, stateContainsAnySymWithTy Ω' s t →
      stateContainsAnySymWithTy Ω s t ∨ Ω.FreshSym s) ∧
    (∀ s t, stateContainsSymBWithTy Ω' s t →
      stateContainsSymBWithTy Ω s t ∨ (∃ σ_old ℓ, (σ_old, s) ∈ kpPairs ∧ AbsProj.keyPres ℓ σ_old t ∈ projs)) := by
  induction hrel with
  | nil _ => exact ⟨fun _ h => .inl h, fun _ _ h => .inl h, fun _ _ h => .inl h⟩
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω₀ _ ℓ₀ τ₀ _ u₀ _ _ _ hfreshA hrest ih =>
    refine ⟨fun s hm => ?_, fun s t hc => ?_, fun s t hc => ?_⟩
    · rcases ih.1 s hm with h₀ | ⟨so, ℓ, t, hkp, hm_p⟩
      · rcases mem_stateValSymBs_iff.mp h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases heq : id = .unnamed u₀
          · subst heq; rw [State.set_self] at hg; cases hg; simp [valContainsSymB] at hcv
          · rw [State.set_ne _ _ heq] at hg
            exact .inl (mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hg, hcv⟩))
        · exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨B, by simpa using hB, v, hv, hcv⟩))
      · exact .inr ⟨so, ℓ, t, hkp, hm_p⟩
    · rcases ih.2.1 s t hc with h₀ | hf
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases heq : id = .unnamed u₀
          · subst heq; rw [State.set_self] at hg; cases hg; simp [valContainsAnySymWithTy] at hcv
          · rw [State.set_ne _ _ heq] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, by simpa using hB, v, hv, hcv⟩)
      · exact .inr (fun h => hf (state_containsSym_mono_set_of_none hfreshA h))
    · rcases ih.2.2 s t hc with h₀ | ⟨so, ℓ, hkp, hm_p⟩
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases heq : id = .unnamed u₀
          · subst heq; rw [State.set_self] at hg; cases hg; simp [valContainsSymBWithTy] at hcv
          · rw [State.set_ne _ _ heq] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, by simpa using hB, v, hv, hcv⟩)
      · exact .inr ⟨so, ℓ, hkp, hm_p⟩
  | @mutBorrow Ω₀ _ ℓ₀ _ _ u₀ σ₀ τ₀ _ _ _ hfreshA hfreshS hrest _ _ _ _ _ ih =>
    refine ⟨fun s hm => ?_, fun s t hc => ?_, fun s t hc => ?_⟩
    · rcases ih.1 s hm with h₀ | ⟨so, ℓ, t, hkp, hm_p⟩
      · rcases mem_stateValSymBs_iff.mp h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases heq : id = .unnamed u₀
          · subst heq; rw [State.set_self] at hg; cases hg; simp [valContainsSymB] at hcv
          · rw [State.set_ne _ _ heq] at hg
            exact .inl (mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hg, hcv⟩))
        · exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨B, by simpa using hB, v, hv, hcv⟩))
      · exact .inr ⟨so, ℓ, t, hkp, hm_p⟩
    · rcases ih.2.1 s t hc with h₀ | hf
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases heq : id = .unnamed u₀
          · subst heq; rw [State.set_self] at hg; cases hg
            simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
            rcases hcv with ⟨rfl, rfl⟩; exact .inr hfreshS
          · rw [State.set_ne _ _ heq] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, by simpa using hB, v, hv, hcv⟩)
      · exact .inr (fun hc' => hf (by
          rcases hc' with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hBs⟩
          · by_cases heq : id = .unnamed u₀
            · subst heq; rw [hfreshA] at hg; cases hg
            · exact .inl ⟨id, v, by rw [State.set_ne _ _ heq]; exact hg, hcv⟩
          · exact .inr ⟨B, by simpa using hB, hBs⟩))
    · rcases ih.2.2 s t hc with h₀ | ⟨so, ℓ, hkp, hm_p⟩
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases heq : id = .unnamed u₀
          · subst heq; rw [State.set_self] at hg; cases hg; simp [valContainsSymBWithTy] at hcv
          · rw [State.set_ne _ _ heq] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, by simpa using hB, v, hv, hcv⟩)
      · exact .inr ⟨so, ℓ, hkp, hm_p⟩
  | @mutBorrowKeyPres Ω₀ _ ℓ₀ u₀ σ_old σ_new τ₀ _ _ _ _ hmem hfreshA hfreshS hrest _ ih =>
    refine ⟨fun s hm => ?_, fun s t hc => ?_, fun s t hc => ?_⟩
    · rcases ih.1 s hm with h₀ | ⟨so, ℓ, t, hkp, hm_p⟩
      · rcases mem_stateValSymBs_iff.mp h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases heq : id = .unnamed u₀
          · subst heq; rw [State.set_self] at hg; cases hg
            simp only [valContainsSymB, beq_iff_eq] at hcv; subst hcv
            exact .inr ⟨σ_old, ℓ₀, τ₀, .head _, AbsProj.findKeyPres?_mem hmem⟩
          · rw [State.set_ne _ _ heq] at hg
            exact .inl (mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hg, hcv⟩))
        · exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨B, by simpa using hB, v, hv, hcv⟩))
      · exact .inr ⟨so, ℓ, t, .tail _ hkp, hm_p⟩
    · rcases ih.2.1 s t hc with h₀ | hf
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases heq : id = .unnamed u₀
          · subst heq; rw [State.set_self] at hg; cases hg
            simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
            rcases hcv with ⟨rfl, rfl⟩; exact .inr hfreshS
          · rw [State.set_ne _ _ heq] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, by simpa using hB, v, hv, hcv⟩)
      · exact .inr (fun hc' => hf (by
          rcases hc' with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hBs⟩
          · by_cases heq : id = .unnamed u₀
            · subst heq; rw [hfreshA] at hg; cases hg
            · exact .inl ⟨id, v, by rw [State.set_ne _ _ heq]; exact hg, hcv⟩
          · exact .inr ⟨B, by simpa using hB, hBs⟩))
    · rcases ih.2.2 s t hc with h₀ | ⟨so, ℓ, hkp, hm_p⟩
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases heq : id = .unnamed u₀
          · subst heq; rw [State.set_self] at hg; cases hg
            simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
            rcases hcv with ⟨rfl, rfl⟩; exact .inr ⟨σ_old, ℓ₀, .head _, AbsProj.findKeyPres?_mem hmem⟩
          · rw [State.set_ne _ _ heq] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, by simpa using hB, v, hv, hcv⟩)
      · exact .inr ⟨so, ℓ, .tail _ hkp, hm_p⟩

private structure ReleaseProjsStepWF (Ω_orig : State) (A_end : RegionAbs)
    (kpPairs : List (SymId × SymId)) (symTy : SymId → Ty → Prop)
    (Ω_step : State) (ps : List AbsProj) : Prop where
  allUnique : Ω_step.AllUniqueAbs
  inNodup : ∀ B ∈ Ω_step.abs, B.inSlotData.Nodup
  outNodup : ∀ B ∈ Ω_step.abs, B.outSlotData.Nodup
  absMeta : ∀ B ∈ Ω_step.abs, ∃ B₀ ∈ (Ω_orig.removeAbs A_end.absId).abs,
    B.absId = B₀.absId ∧ B.vals = B₀.vals ∧
    (∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs ↔ AbsProj.keyPres ℓ s t ∈ B₀.projs) ∧
    (∀ s t R, AbsProj.projBorrows s t R ∈ B.projs ↔ AbsProj.projBorrows s t R ∈ B₀.projs)
  kpHasMore : ∀ B ∈ Ω_step.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs →
    (Ω_step.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum +
      ps.countP (fun p => p.isProjBorrows && (p.symId == s)) <
    (Ω_step.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum
  kpState : ∀ p ∈ kpPairs,
    (∀ B ∈ Ω_step.abs, ∀ τ' R', AbsProj.projLoans p.2 τ' R' ∉ B.projs) ∨
    (∀ B ∈ Ω_step.abs, ∀ τ' R', AbsProj.projLoans p.1 τ' R' ∉ B.projs)
  loansMatch : ∀ B ∈ Ω_step.abs, ∀ s τ' R', AbsProj.projLoans s τ' R' ∈ B.projs →
    ∀ t, symTy s t → EqUpToRegions τ' t ∧ tyRefRegionsMatch R' τ' t
  regNodup : ∀ s : SymId,
    (Ω_step.abs.flatMap fun B =>
      (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Nodup

private theorem ReleaseProjsStepWF.step_removeProjLoans
    {Ω_orig Ω₀ : State} {A_end : RegionAbs} {kpPairs : List (SymId × SymId)}
    {symTy : SymId → Ty → Prop}
    {σ : SymId} {τ_c τ' : Ty} {R_c R' : List RegionVar} {ps_tail : List AbsProj}
    {ancId : AbsId} {A_anc : RegionAbs} {pre suf : List AbsProj}
    (hwf : ReleaseProjsStepWF Ω_orig A_end kpPairs symTy Ω₀ (.projBorrows σ τ_c R_c :: ps_tail))
    (hanc : Ω₀.findAbs? ancId = some A_anc)
    (hprojs : A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf) :
    ReleaseProjsStepWF Ω_orig A_end kpPairs symTy (Ω₀.updateAbsProjs ancId (pre ++ suf)) ps_tail := by
  let Ω₁ := Ω₀.updateAbsProjs ancId (pre ++ suf)
  have hmem_anc : A_anc ∈ Ω₀.abs := List.mem_of_find?_eq_some hanc
  have hsub_anc : (pre ++ suf).Sublist A_anc.projs := by
    rw [hprojs, List.append_assoc, List.singleton_append]
    exact List.Sublist.append (.refl _) (List.sublist_cons_self _ _)
  have hmem_sub : ∀ p ∈ pre ++ suf, p ∈ A_anc.projs := fun p hp => hsub_anc.mem hp
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs
    have : Ω₁.abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
      simp only [Ω₁, State.updateAbsProjs, List.map_map, Function.comp_def]
      exact List.map_congr_left fun B _ => by split <;> rfl
    rw [this]; exact hwf.allUnique
  have hin₁ : ∀ B ∈ Ω₁.abs, B.inSlotData.Nodup := by
    intro B hB
    simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    by_cases hBeq : (B₀.absId == ancId) = Bool.true
    · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
      subst B₀
      simp only [hBeq, ↓reduceIte]
      have hnd := hwf.inNodup A_anc hmem_anc
      simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, List.nodup_append] at hnd ⊢
      refine ⟨hnd.1, (List.Sublist.filterMap _ hsub_anc).nodup hnd.2.1, ?_⟩
      intro a ha b hb heq
      exact hnd.2.2 a ha b ((List.Sublist.filterMap _ hsub_anc).mem hb) heq
    · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
      simp only [hBf, Bool.false_eq_true, ↓reduceIte]
      exact hwf.inNodup B₀ hB₀
  have hout₁ : ∀ B ∈ Ω₁.abs, B.outSlotData.Nodup := by
    intro B hB
    simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    by_cases hBeq : (B₀.absId == ancId) = Bool.true
    · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
      subst B₀; simp only [hBeq, ↓reduceIte]
      have hnd := hwf.outNodup A_anc hmem_anc
      simp only [RegionAbs.outSlotData, RegionAbs.projBorrowsData] at hnd ⊢
      exact (List.Sublist.append (.refl _) (List.Sublist.filterMap _ hsub_anc)).nodup hnd
    · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
      simp only [hBf, Bool.false_eq_true, ↓reduceIte]
      exact hwf.outNodup B₀ hB₀
  have habsMeta₁ : ∀ B ∈ Ω₁.abs, ∃ B_orig ∈ (Ω_orig.removeAbs A_end.absId).abs,
      B.absId = B_orig.absId ∧ B.vals = B_orig.vals ∧
      (∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs ↔ AbsProj.keyPres ℓ s t ∈ B_orig.projs) ∧
      (∀ s t R, AbsProj.projBorrows s t R ∈ B.projs ↔ AbsProj.projBorrows s t R ∈ B_orig.projs) := by
    intro B hB
    simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    obtain ⟨B_orig, hBo, hid, hval, hkp_o, hpb_o⟩ := hwf.absMeta B₀ hB₀
    by_cases hBeq : (B₀.absId == ancId) = Bool.true
    · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
      subst B₀
      refine ⟨B_orig, hBo, by simpa [hBeq] using hid, by simpa [hBeq] using hval, ?_, ?_⟩
      · intro ℓ s t; rw [← hkp_o ℓ s t]; simp only [hBeq, ↓reduceIte]
        constructor
        · exact hmem_sub _
        · intro hp; rw [hprojs] at hp; simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with (h1 | hmid) | h2
          · exact List.mem_append_left _ h1
          · cases hmid
          · exact List.mem_append_right _ h2
      · intro s t R; rw [← hpb_o s t R]; simp only [hBeq, ↓reduceIte]
        constructor
        · exact hmem_sub _
        · intro hp; rw [hprojs] at hp; simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with (h1 | hmid) | h2
          · exact List.mem_append_left _ h1
          · cases hmid
          · exact List.mem_append_right _ h2
    · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
      simpa [hBf] using ⟨B_orig, hBo, hid, hval, hkp_o, hpb_o⟩
  have hkpMore₁ : ∀ B ∈ Ω₁.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs →
      (Ω₁.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum +
        ps_tail.countP (fun p => p.isProjBorrows && (p.symId == s)) <
      (Ω₁.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum := by
    intro B hB ℓ s t hkp_B
    have hB₀_ex : ∃ B₀ ∈ Ω₀.abs, AbsProj.keyPres ℓ s t ∈ B₀.projs := by
      simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      by_cases hBeq : (B₀.absId == ancId) = Bool.true
      · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
        subst B₀; simp only [hBeq, ↓reduceIte] at hkp_B
        exact ⟨A_anc, hB₀, hmem_sub _ hkp_B⟩
      · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
        simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hkp_B
        exact ⟨B₀, hB₀, hkp_B⟩
    obtain ⟨B₀, hB₀, hkp_B₀⟩ := hB₀_ex
    have hmore₀ := hwf.kpHasMore B₀ hB₀ ℓ s t hkp_B₀
    have hpb_hd : ((AbsProj.projBorrows σ τ_c R_c).isProjBorrows && ((AbsProj.projBorrows σ τ_c R_c).symId == s)) = (σ == s) := rfl
    rw [List.countP_cons, hpb_hd] at hmore₀
    have hpb_eq : (Ω₁.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum =
        (Ω₀.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum := by
      congr 1; simp only [Ω₁, State.updateAbsProjs, List.map_map, Function.comp_def]
      refine List.map_congr_left fun C hC => ?_
      by_cases hCeq : (C.absId == ancId) = Bool.true
      · have hCA : C = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hC hCeq
        subst C; simp only [hCeq, ↓reduceIte]
        rw [hprojs]; simp [List.countP_append, AbsProj.isProjBorrows]
      · have hCf : (C.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hCeq
        simp [hCf]
    have hpl_step : (Ω₀.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum =
        (Ω₁.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum +
          (if (σ == s) = true then 1 else 0) := by
      have hsum := list_sum_countP_update_sub (fun p => p.isProjLoans && (p.symId == s))
        hwf.allUnique hanc (newProjs := pre ++ suf)
      have hpl_mid : ((AbsProj.projLoans σ τ' R').isProjLoans && ((AbsProj.projLoans σ τ' R').symId == s)) = (σ == s) := rfl
      have hA_cnt : A_anc.projs.countP (fun p => p.isProjLoans && (p.symId == s)) =
          (pre ++ suf).countP (fun p => p.isProjLoans && (p.symId == s)) + (if (σ == s) = true then 1 else 0) := by
        rw [hprojs]
        simp only [List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add, hpl_mid]
        omega
      change (Ω₁.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum + _ = _ at hsum
      omega
    rw [hpb_eq]; omega
  have hkpState₁ : ∀ p ∈ kpPairs,
      (∀ B ∈ Ω₁.abs, ∀ τ' R', AbsProj.projLoans p.2 τ' R' ∉ B.projs) ∨
      (∀ B ∈ Ω₁.abs, ∀ τ' R', AbsProj.projLoans p.1 τ' R' ∉ B.projs) := by
    intro p hp
    have mono : ∀ s, (∀ B ∈ Ω₀.abs, ∀ τ' R', AbsProj.projLoans s τ' R' ∉ B.projs) →
        (∀ B ∈ Ω₁.abs, ∀ τ' R', AbsProj.projLoans s τ' R' ∉ B.projs) := fun s hs B hB τ' R' hpl => by
      simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      by_cases hBeq : (B₀.absId == ancId) = Bool.true
      · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
        subst B₀; simp only [hBeq, ↓reduceIte] at hpl
        exact hs A_anc hmem_anc τ' R' (hmem_sub _ hpl)
      · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
        simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hpl
        exact hs B₀ hB₀ τ' R' hpl
    exact (hwf.kpState p hp).imp (mono p.2) (mono p.1)
  have hloans₁ : ∀ B ∈ Ω₁.abs, ∀ s τ' R', AbsProj.projLoans s τ' R' ∈ B.projs →
      ∀ t, symTy s t → EqUpToRegions τ' t ∧ tyRefRegionsMatch R' τ' t := by
    intro B hB s τ' R' hpl t hst
    simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    by_cases hBeq : (B₀.absId == ancId) = Bool.true
    · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
      subst B₀; simp only [hBeq, ↓reduceIte] at hpl
      exact hwf.loansMatch A_anc hmem_anc s τ' R' (hmem_sub _ hpl) t hst
    · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
      simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hpl
      exact hwf.loansMatch B₀ hB₀ s τ' R' hpl t hst
  have hreg₁ : ∀ s : SymId,
      (Ω₁.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Nodup := by
    intro s
    have hsub_all : (Ω₁.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
        (Ω₀.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
      exact list_flatMap_projLoanRegions_update_sublist (newVals := RegionAbs.vals) hwf.allUnique hanc hsub_anc
    exact hsub_all.nodup (hwf.regNodup s)
  exact ⟨hall₁, hin₁, hout₁, habsMeta₁, hkpMore₁, hkpState₁, hloans₁, hreg₁⟩

private theorem StateProjWF.preserves_releaseAbsProjsI
    {Ω_orig : State} {A_end : RegionAbs} {kpPairs : List (SymId × SymId)}
    {symTy : SymId → Ty → Prop} {Ω_step Ω' : State} {ps : List AbsProj} {links : List ProjReleaseLink}
    (_hproj_orig : StateProjWF Ω_orig)
    (hkp_nodup : (kpPairs.map Prod.snd).Nodup)
    (hkp_no_chain : ∀ p₁ ∈ kpPairs, ∀ p₂ ∈ kpPairs, p₁.2 ≠ p₂.1)
    (hkp_symTy : ∀ σ_old σ_new t, (σ_old, σ_new) ∈ kpPairs → symTy σ_new t → symTy σ_old t)
    (hno_kp_orig : ∀ B₀ ∈ (Ω_orig.removeAbs A_end.absId).abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B₀.projs →
      (∀ p ∈ kpPairs, s ≠ p.1 ∧ s ≠ p.2))
    (hwf : ReleaseProjsStepWF Ω_orig A_end kpPairs symTy Ω_step ps)
    (hrel : ReleaseAbsProjsI Ω_step ps kpPairs Ω' links) :
    ReleaseProjsStepWF Ω_orig A_end kpPairs symTy Ω' [] := by
  induction hrel with
  | nil _ _ => exact hwf
  | @keyPres Ω₀ _ ℓ_kp σ_old σ_new τ_kp ps_tail kpPairs ancId A_anc _ hkp hanc huniq hhas huniqLender _ _ hrest ih =>
    refine ih hkp_nodup hkp_no_chain hkp_symTy hno_kp_orig ?_
    let renameF : AbsProj → AbsProj := fun
      | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
      | p => p
    let Ω₁ := Ω₀.updateAbsProjs ancId (A_anc.projs.map renameF)
    have hmem_anc : A_anc ∈ Ω₀.abs := List.mem_of_find?_eq_some hanc
    have hall₁ : Ω₁.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      have : Ω₁.abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
        simp only [Ω₁, State.updateAbsProjs, List.map_map, Function.comp_def]
        exact List.map_congr_left fun B _ => by split <;> rfl
      rw [this]; exact hwf.allUnique
    have hσ_new_noLoans : ∀ B ∈ Ω₀.abs, ∀ τ' R', AbsProj.projLoans σ_new τ' R' ∉ B.projs := by
      rcases hwf.kpState (σ_old, σ_new) hkp with hleft | hright
      · exact hleft
      · exfalso
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hhas
        obtain ⟨p, hp, hpl, hsym⟩ := hhas
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hpl
        | projLoans s τ' R' =>
          dsimp only [AbsProj.symId] at hsym; subst hsym
          exact hright A_anc hmem_anc τ' R' hp
    have hin₁ : ∀ B ∈ Ω₁.abs, B.inSlotData.Nodup := by
      intro B hB
      simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      by_cases hBeq : (B₀.absId == ancId) = Bool.true
      · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
        subst B₀
        simp only [hBeq, ↓reduceIte]
        have hnd := hwf.inNodup A_anc hmem_anc
        let f : SlotKey × DataTy → SlotKey × DataTy := fun (k, d) =>
          (match k with
           | .symProj s R => .symProj (if s == σ_old then σ_new else s) R
           | k' => k', d)
        have h_eq : ({ A_anc with projs := A_anc.projs.map renameF } : RegionAbs).inSlotData =
            A_anc.inSlotData.map f := by
          simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
            List.map_append, List.map_map, Function.comp_def]
          congr 1
          clear hnd hall₁ hσ_new_noLoans
          induction A_anc.projs with
          | nil => rfl
          | cons p ps ihp =>
            cases p with
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
              simp only [List.map_cons, renameF, List.filterMap_cons, AbsProj.projLoansSlotData?]
              exact ihp
            | projLoans s τ' R' =>
              simp only [List.map_cons, renameF]
              by_cases hs : s = σ_old
              · subst s
                simp only [beq_self_eq_true, ↓reduceIte]
                cases hgb : giveBackDataTy? R' τ' with
                | none =>
                  simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hgb, Option.map_none]
                  exact ihp
                | some d =>
                  simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hgb, Option.map_some,
                    List.map_cons, f, beq_self_eq_true, ↓reduceIte]
                  exact congrArg _ ihp
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte]
                cases hgb : giveBackDataTy? R' τ' with
                | none =>
                  simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hgb, Option.map_none]
                  exact ihp
                | some d =>
                  simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hgb, Option.map_some,
                    List.map_cons, f, beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte]
                  exact congrArg _ ihp
        rw [h_eq]
        have hmap_nd : ∀ {α β : Type} (g : α → β) (l : List α),
            l.Nodup → (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → (l.map g).Nodup := by
          intro α β g l hl hinj
          induction l with
          | nil => exact .nil
          | cons a t iht =>
            rw [List.nodup_cons] at hl
            rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => hl.1 ?_, iht hl.2 (fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy))⟩
            rw [List.mem_map] at hm
            obtain ⟨b, hb, hba⟩ := hm
            exact (hinj b (.tail _ hb) a (.head _) hba) ▸ hb
        refine hmap_nd f A_anc.inSlotData hnd fun ⟨x, dx⟩ hx ⟨y, dy⟩ hy hxy => ?_
        cases x with
        | loan lx =>
          cases y with
          | loan ly =>
            simp only [f, Prod.mk.injEq, SlotKey.loan.injEq] at hxy
            rw [hxy.1, hxy.2]
          | symProj _ _ | pending _ _ | childOut _ _ => simp [f] at hxy
        | pending lx rx =>
          cases y with
          | pending ly ry =>
            simp only [f, Prod.mk.injEq, SlotKey.pending.injEq] at hxy
            rw [hxy.1.1, hxy.1.2, hxy.2]
          | loan _ | symProj _ _ | childOut _ _ => simp [f] at hxy
        | childOut cx ix =>
          cases y with
          | childOut cy iy =>
            simp only [f, Prod.mk.injEq, SlotKey.childOut.injEq] at hxy
            rw [hxy.1.1, hxy.1.2, hxy.2]
          | loan _ | symProj _ _ | pending _ _ => simp [f] at hxy
        | symProj sx rx =>
          cases y with
          | loan _ | pending _ _ | childOut _ _ => simp [f] at hxy
          | symProj sy ry =>
            simp only [f, Prod.mk.injEq, SlotKey.symProj.injEq] at hxy
            rcases hxy with ⟨⟨hif, rfl⟩, rfl⟩
            have hmem_orig : ∀ s, (SlotKey.symProj s rx, dx) ∈ A_anc.inSlotData →
                ∃ τ', AbsProj.projLoans s τ' rx ∈ A_anc.projs := fun s hm => by
              simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
                List.mem_append, List.mem_map, List.mem_filterMap] at hm
              rcases hm with ⟨_, _, hcon⟩ | ⟨p, hp, hsd⟩
              · cases (Prod.mk.inj hcon).1
              · cases p with
                | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [AbsProj.projLoansSlotData?] at hsd
                | projLoans s' t' R' =>
                  simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
                  obtain ⟨d, _, hkeq⟩ := hsd
                  have hsk := SlotKey.symProj.inj (Prod.mk.inj hkeq).1
                  rw [hsk.1, hsk.2] at hp; exact ⟨t', hp⟩
            by_cases h1 : sx = σ_old <;> by_cases h2 : sy = σ_old
            · subst h1 h2; rfl
            · exfalso
              simp only [h1, beq_self_eq_true, ↓reduceIte, beq_false_of_ne h2, Bool.false_eq_true] at hif
              obtain ⟨τ', hpl⟩ := hmem_orig sy hy
              exact hσ_new_noLoans A_anc hmem_anc τ' rx (hif ▸ hpl)
            · exfalso
              simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true] at hif
              obtain ⟨τ', hpl⟩ := hmem_orig sx hx
              exact hσ_new_noLoans A_anc hmem_anc τ' rx (hif.symm ▸ hpl)
            · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hif
              subst hif; rfl
      · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
        simp only [hBf, Bool.false_eq_true, ↓reduceIte]
        exact hwf.inNodup B₀ hB₀
    have hout₁ : ∀ B ∈ Ω₁.abs, B.outSlotData.Nodup := by
      intro B hB
      simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      by_cases hBeq : (B₀.absId == ancId) = Bool.true
      · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
        subst B₀; simp only [hBeq, ↓reduceIte]
        have hpbd : (A_anc.projs.map renameF).filterMap AbsProj.projBorrowsSlotData? =
            A_anc.projs.filterMap AbsProj.projBorrowsSlotData? := by
          clear hall₁ hσ_new_noLoans hin₁
          induction A_anc.projs with
          | nil => rfl
          | cons p ps ihp =>
            cases p with
            | projBorrows s t R =>
              rw [List.map_cons]; dsimp only [renameF]; rw [List.filterMap_cons, List.filterMap_cons]
              cases AbsProj.projBorrowsSlotData? (.projBorrows s t R) with
              | none => exact ihp
              | some _ => exact congrArg _ ihp
            | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              simp only [List.map_cons, renameF, List.filterMap_cons, AbsProj.projBorrowsSlotData?]; exact ihp
            | projLoans s _ _ =>
              simp only [List.map_cons, renameF]
              by_cases hs : s = σ_old
              · simp only [hs, beq_self_eq_true, ↓reduceIte, List.filterMap_cons,
                  AbsProj.projBorrowsSlotData?]; exact ihp
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte,
                  List.filterMap_cons, AbsProj.projBorrowsSlotData?]; exact ihp
        simpa [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData, hpbd] using
          hwf.outNodup A_anc hmem_anc
      · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
        simp only [hBf, Bool.false_eq_true, ↓reduceIte]
        exact hwf.outNodup B₀ hB₀
    have habsMeta₁ : ∀ B ∈ Ω₁.abs, ∃ B_orig ∈ (Ω_orig.removeAbs A_end.absId).abs,
        B.absId = B_orig.absId ∧ B.vals = B_orig.vals ∧
        (∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs ↔ AbsProj.keyPres ℓ s t ∈ B_orig.projs) ∧
        (∀ s t R, AbsProj.projBorrows s t R ∈ B.projs ↔ AbsProj.projBorrows s t R ∈ B_orig.projs) := by
      intro B hB
      simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      obtain ⟨B_orig, hBo, hid, hval, hkp_o, hpb_o⟩ := hwf.absMeta B₀ hB₀
      by_cases hBeq : (B₀.absId == ancId) = Bool.true
      · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
        subst B₀
        refine ⟨B_orig, hBo, by simpa [hBeq] using hid, by simpa [hBeq] using hval, ?_, ?_⟩
        · intro ℓ s t; rw [← hkp_o ℓ s t]; simp only [hBeq, ↓reduceIte, List.mem_map]
          constructor
          · rintro ⟨p, hp, hpm⟩
            cases p with
            | keyPres _ _ _ => simp only [renameF] at hpm; exact hpm ▸ hp
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [renameF] at hpm
            | projLoans _ _ _ => dsimp only [renameF] at hpm; split at hpm <;> cases hpm
          · intro hp; exact ⟨.keyPres ℓ s t, hp, rfl⟩
        · intro s t R; rw [← hpb_o s t R]; simp only [hBeq, ↓reduceIte, List.mem_map]
          constructor
          · rintro ⟨p, hp, hpm⟩
            cases p with
            | projBorrows _ _ _ => simp only [renameF] at hpm; exact hpm ▸ hp
            | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [renameF] at hpm
            | projLoans _ _ _ => dsimp only [renameF] at hpm; split at hpm <;> cases hpm
          · intro hp; exact ⟨.projBorrows s t R, hp, rfl⟩
      · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
        simpa [hBf] using ⟨B_orig, hBo, hid, hval, hkp_o, hpb_o⟩
    have hkpMore₁ : ∀ B ∈ Ω₁.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs →
        (Ω₁.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum +
          ps_tail.countP (fun p => p.isProjBorrows && (p.symId == s)) <
        (Ω₁.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum := by
      intro B hB ℓ s t hkp_B
      obtain ⟨B_orig, hBo, _, _, hkp_o, _⟩ := habsMeta₁ B hB
      have hkp_orig_m : AbsProj.keyPres ℓ s t ∈ B_orig.projs := (hkp_o ℓ s t).mp hkp_B
      obtain ⟨hs_ne1, hs_ne2⟩ := hno_kp_orig B_orig hBo ℓ s t hkp_orig_m (σ_old, σ_new) hkp
      have hpb_eq : (Ω₁.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
          (Ω₀.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == s)) := by
        simp only [Ω₁, State.updateAbsProjs, List.map_map, Function.comp_def]
        refine List.map_congr_left fun C hC => ?_
        by_cases hCeq : (C.absId == ancId) = Bool.true
        · have hCA : C = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hC hCeq
          subst C; simp only [hCeq, ↓reduceIte, List.countP_map]; congr 1; funext p
          cases p with
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => rfl
          | projLoans _ _ _ => dsimp only [Function.comp_def, renameF]; split <;> rfl
        · have hCf : (C.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hCeq
          simp [hCf]
      have hpl_eq : (Ω₁.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)) =
          (Ω₀.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)) := by
        simp only [Ω₁, State.updateAbsProjs, List.map_map, Function.comp_def]
        refine List.map_congr_left fun C hC => ?_
        by_cases hCeq : (C.absId == ancId) = Bool.true
        · have hCA : C = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hC hCeq
          subst C; simp only [hCeq, ↓reduceIte, List.countP_map]; congr 1; funext p
          cases p with
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => rfl
          | projLoans σ' _ _ =>
            dsimp only [Function.comp_def, renameF]
            by_cases hso : σ' = σ_old
            · subst hso
              simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hs_ne1.symm, beq_false_of_ne hs_ne2.symm]
            · simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hso]
        · have hCf : (C.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hCeq
          simp [hCf]
      have hm_B₀ : ∃ B₀ ∈ Ω₀.abs, AbsProj.keyPres ℓ s t ∈ B₀.projs := by
        simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        by_cases hBeq : (B₀.absId == ancId) = Bool.true
        · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
          subst B₀
          simp only [hBeq, ↓reduceIte, List.mem_map] at hkp_B
          obtain ⟨p, hp, hpm⟩ := hkp_B
          cases p with
          | keyPres _ _ _ => simp only [renameF] at hpm; exact ⟨A_anc, hB₀, hpm ▸ hp⟩
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [renameF] at hpm
          | projLoans _ _ _ => dsimp only [renameF] at hpm; split at hpm <;> cases hpm
        · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
          simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hkp_B
          exact ⟨B₀, hB₀, hkp_B⟩
      obtain ⟨B₀, hB₀, hkp_B₀⟩ := hm_B₀
      have hmore₀ := hwf.kpHasMore B₀ hB₀ ℓ s t hkp_B₀
      simp only [List.countP_cons, AbsProj.isProjBorrows, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at hmore₀
      rw [hpb_eq, hpl_eq]
      exact hmore₀
    have hkpState₁ : ∀ p ∈ kpPairs,
        (∀ B ∈ Ω₁.abs, ∀ τ' R', AbsProj.projLoans p.2 τ' R' ∉ B.projs) ∨
        (∀ B ∈ Ω₁.abs, ∀ τ' R', AbsProj.projLoans p.1 τ' R' ∉ B.projs) := by
      intro p hp
      by_cases hp1 : p.1 = σ_old
      · refine .inr (fun B hB τ' R' hpl => ?_)
        simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        by_cases hBeq : (B₀.absId == ancId) = Bool.true
        · simp only [hBeq, ↓reduceIte, List.mem_map] at hpl
          obtain ⟨q, _, hqm⟩ := hpl
          cases q with
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [renameF] at hqm
          | projLoans σ' _ _ =>
            dsimp only [renameF] at hqm
            by_cases hso : σ' = σ_old
            · simp only [hso, beq_self_eq_true, ↓reduceIte, AbsProj.projLoans.injEq] at hqm
              exact hkp_no_chain (σ_old, σ_new) hkp p hp hqm.1
            · simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte, AbsProj.projLoans.injEq] at hqm
              exact hso (hqm.1.trans hp1)
        · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
          simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hpl
          have hne_anc : B₀.absId ≠ ancId := fun he => by simp [he] at hBf
          exact huniqLender B₀ hB₀ hne_anc (.projLoans p.1 τ' R') hpl ⟨rfl, hp1⟩
      · rcases hwf.kpState p hp with hleft | hright
        · refine .inl (fun B hB τ' R' hpl => ?_)
          simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := hB
          by_cases hBeq : (B₀.absId == ancId) = Bool.true
          · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
            subst B₀
            simp only [hBeq, ↓reduceIte, List.mem_map] at hpl
            obtain ⟨q, hq, hqm⟩ := hpl
            cases q with
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [renameF] at hqm
            | projLoans σ' _ _ =>
              dsimp only [renameF] at hqm
              by_cases hso : σ' = σ_old
              · simp only [hso, beq_self_eq_true, ↓reduceIte, AbsProj.projLoans.injEq] at hqm
                have heqp : p = (σ_old, σ_new) := by
                  have hsnd : p.2 = (σ_old, σ_new).2 := hqm.1.symm
                  have hdup : ∀ a ∈ kpPairs, ∀ b ∈ kpPairs, a.2 = b.2 → a = b := by
                    generalize kpPairs = ks at hkp_nodup
                    induction ks with
                    | nil => intro a ha; cases ha
                    | cons x xs ihk =>
                      rw [List.map_cons, List.nodup_cons] at hkp_nodup
                      intro a ha b hb heq2
                      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
                      · rfl
                      · exfalso; exact hkp_nodup.1 (List.mem_map.mpr ⟨b, hb', heq2.symm⟩)
                      · exfalso; exact hkp_nodup.1 (List.mem_map.mpr ⟨a, ha', heq2⟩)
                      · exact ihk hkp_nodup.2 a ha' b hb' heq2
                  exact hdup p hp (σ_old, σ_new) hkp hsnd
                exact hp1 (by rw [heqp])
              · simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte, AbsProj.projLoans.injEq] at hqm
                exact hleft A_anc hmem_anc τ' R' (hqm.1 ▸ hqm.2.1 ▸ hqm.2.2 ▸ hq)
          · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
            simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hpl
            exact hleft B₀ hB₀ τ' R' hpl
        · refine .inr (fun B hB τ' R' hpl => ?_)
          simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := hB
          by_cases hBeq : (B₀.absId == ancId) = Bool.true
          · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
            subst B₀
            simp only [hBeq, ↓reduceIte, List.mem_map] at hpl
            obtain ⟨q, hq, hqm⟩ := hpl
            cases q with
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [renameF] at hqm
            | projLoans σ' _ _ =>
              dsimp only [renameF] at hqm
              by_cases hso : σ' = σ_old
              · simp only [hso, beq_self_eq_true, ↓reduceIte, AbsProj.projLoans.injEq] at hqm
                exact hkp_no_chain (σ_old, σ_new) hkp p hp hqm.1
              · simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte, AbsProj.projLoans.injEq] at hqm
                exact hright A_anc hmem_anc τ' R' (hqm.1 ▸ hqm.2.1 ▸ hqm.2.2 ▸ hq)
          · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
            simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hpl
            exact hright B₀ hB₀ τ' R' hpl
    have hloans₁ : ∀ B ∈ Ω₁.abs, ∀ s τ' R', AbsProj.projLoans s τ' R' ∈ B.projs →
        ∀ t, symTy s t → EqUpToRegions τ' t ∧ tyRefRegionsMatch R' τ' t := by
      intro B hB s τ' R' hpl t hst
      simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      by_cases hBeq : (B₀.absId == ancId) = Bool.true
      · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
        subst B₀
        simp only [hBeq, ↓reduceIte, List.mem_map] at hpl
        obtain ⟨q, hq, hqm⟩ := hpl
        cases q with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [renameF] at hqm
        | projLoans σ' τq Rq =>
          dsimp only [renameF] at hqm
          by_cases hso : σ' = σ_old
          · simp only [hso, beq_self_eq_true, ↓reduceIte, AbsProj.projLoans.injEq] at hqm
            rcases hqm with ⟨hs_eq, hτ_eq, hR_eq⟩; subst hs_eq hτ_eq hR_eq
            exact hwf.loansMatch A_anc hmem_anc σ_old τq Rq (hso ▸ hq) t (hkp_symTy σ_old σ_new t hkp hst)
          · simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte, AbsProj.projLoans.injEq] at hqm
            rcases hqm with ⟨hs_eq, hτ_eq, hR_eq⟩; subst hs_eq hτ_eq hR_eq
            exact hwf.loansMatch A_anc hmem_anc σ' τq Rq hq t hst
      · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
        simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hpl
        exact hwf.loansMatch B₀ hB₀ s τ' R' hpl t hst
    have hreg₁ : ∀ s : SymId,
        (Ω₁.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Nodup := by
      intro s
      by_cases hs_old : s = σ_old
      · subst s
        have hemp : (Ω₁.abs.flatMap fun B =>
            (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_old)).flatMap AbsProj.regions) = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro r hr
          rw [List.mem_flatMap] at hr; obtain ⟨B, hB, hr⟩ := hr
          rw [List.mem_flatMap] at hr; obtain ⟨p, hp, _⟩ := hr
          rw [List.mem_filter] at hp
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          simp only [Ω₁, State.updateAbsProjs, List.mem_map] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := hB
          by_cases hBeq : (B₀.absId == ancId) = Bool.true
          · have hBA : B₀ = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB₀ hBeq
            subst B₀
            simp only [hBeq, ↓reduceIte, List.mem_map] at hp
            obtain ⟨⟨q, hq, hqm⟩, hpl, hsym⟩ := hp
            cases q with
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
              dsimp only [renameF] at hqm; rw [← hqm] at hpl; cases hpl
            | projLoans σ' _ _ =>
              dsimp only [renameF] at hqm
              by_cases hso : σ' = σ_old
              · subst σ'
                simp only [beq_self_eq_true, ↓reduceIte] at hqm; subst hqm
                dsimp only [AbsProj.symId] at hsym
                exact hσ_new_noLoans A_anc hmem_anc _ _ (by rw [hsym]; exact hq)
              · simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte] at hqm; subst hqm
                exact hso hsym
          · have hBf : (B₀.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
            simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hp
            have hne_anc : B₀.absId ≠ ancId := fun he => by simp [he] at hBf
            exact huniqLender B₀ hB₀ hne_anc p hp.1 ⟨hp.2.1, hp.2.2⟩
        rw [hemp]; exact .nil
      · by_cases hs_new : s = σ_new
        · subst s
          have hsub : (Ω₁.abs.flatMap fun B =>
              (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_new)).flatMap AbsProj.regions).Sublist
              (Ω₀.abs.flatMap fun B =>
                (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_old)).flatMap AbsProj.regions) := by
            have hanc_sub : (((A_anc.projs.map renameF).filter fun p => p.isProjLoans && (p.symId == σ_new)).flatMap AbsProj.regions) =
                ((A_anc.projs.filter fun p => p.isProjLoans && (p.symId == σ_old)).flatMap AbsProj.regions) := by
              clear hkpMore₁ hkpState₁ hloans₁ hwf hall₁ hin₁ habsMeta₁
              suffices h : ∀ ps : List AbsProj, (∀ q ∈ ps, q ∈ A_anc.projs) →
                  ((ps.map renameF).filter fun p => p.isProjLoans && (p.symId == σ_new)).flatMap AbsProj.regions =
                  (ps.filter fun p => p.isProjLoans && (p.symId == σ_old)).flatMap AbsProj.regions from
                h A_anc.projs (fun _ hq => hq)
              intro ps hsubA
              induction ps with
              | nil => rfl
              | cons p ps ihp =>
                have ihp' := ihp (fun q hq => hsubA q (.tail _ hq))
                cases p with
                | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
                  simp only [List.map_cons, renameF, List.filter_cons, AbsProj.isProjLoans, Bool.false_and,
                    Bool.false_eq_true, ↓reduceIte]; exact ihp'
                | projLoans σ' τ' R' =>
                  by_cases hso : σ' = σ_old
                  · subst σ'
                    simp only [List.map_cons, renameF, beq_self_eq_true, ↓reduceIte, List.filter_cons,
                      AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, List.flatMap_cons, AbsProj.regions]
                    exact congrArg (R' ++ ·) ihp'
                  · simp only [List.map_cons, renameF, beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte,
                      List.filter_cons, AbsProj.isProjLoans, AbsProj.symId, Bool.true_and]
                    have hne_sn : (σ' == σ_new) = Bool.false := beq_false_of_ne (fun he =>
                      hσ_new_noLoans A_anc hmem_anc τ' R' (he ▸ hsubA _ (.head _)))
                    simp only [hne_sn, Bool.false_eq_true, ↓reduceIte]
                    exact ihp'
            have hne_new : ∀ B ∈ Ω₀.abs, B.absId ≠ ancId →
                (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_new)).flatMap AbsProj.regions = [] := by
              intro B hB _
              rw [List.eq_nil_iff_forall_not_mem]
              intro r hr; rw [List.mem_flatMap] at hr; obtain ⟨p, hp, _⟩ := hr
              rw [List.mem_filter] at hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp
              cases p with
              | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp.2.1
              | projLoans σ' τ' R' =>
                dsimp only [AbsProj.symId] at hp
                exact hσ_new_noLoans B hB τ' R' (hp.2.2 ▸ hp.1)
            clear hkpMore₁ hkpState₁ hloans₁
            have hsub_list : ∀ As : List RegionAbs,
                (As.map RegionAbs.absId).Nodup →
                As.find? (fun A => A.absId == ancId) = some A_anc →
                (∀ B ∈ As, B.absId ≠ ancId →
                  (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_new)).flatMap AbsProj.regions = []) →
                ((As.map fun A => if A.absId == ancId then { A with projs := A_anc.projs.map renameF } else A).flatMap
                  fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_new)).flatMap AbsProj.regions).Sublist
                  (As.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_old)).flatMap AbsProj.regions) := by
              intro As hall_s hanc_s hne_s
              induction As with
              | nil => simp
              | cons B Bs ihB =>
                simp only [List.map_cons, List.flatMap_cons]
                by_cases hBeq : (B.absId == ancId) = Bool.true
                · have hBA : B = A_anc := by
                    rw [List.find?_cons, hBeq] at hanc_s; exact Option.some.inj hanc_s
                  subst B; simp only [hBeq, ↓reduceIte]
                  have hrest_nil : ((Bs.map fun A => if A.absId == ancId then { A with projs := A_anc.projs.map renameF } else A).flatMap
                      fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_new)).flatMap AbsProj.regions) = [] := by
                    rw [List.eq_nil_iff_forall_not_mem]
                    intro r hr; rw [List.mem_flatMap] at hr; obtain ⟨C, hC, hr⟩ := hr
                    rw [List.mem_map] at hC; obtain ⟨C₀, hC₀, rfl⟩ := hC
                    have hCne : C₀.absId ≠ ancId := fun he => by
                      rw [List.map_cons, List.nodup_cons] at hall_s
                      exact hall_s.1 (by rw [eq_of_beq hBeq, ← he]; exact List.mem_map_of_mem hC₀)
                    simp only [beq_false_of_ne hCne, Bool.false_eq_true, ↓reduceIte] at hr
                    rw [hne_s C₀ (.tail _ hC₀) hCne] at hr; cases hr
                  rw [hrest_nil, List.append_nil, hanc_sub]
                  exact List.sublist_append_left _ _
                · have hBf : (B.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
                  simp only [hBf, Bool.false_eq_true, ↓reduceIte]
                  have hBne : B.absId ≠ ancId := fun he => by simp [he] at hBf
                  rw [hne_s B (.head _) hBne, List.nil_append]
                  rw [List.map_cons, List.nodup_cons] at hall_s
                  rw [List.find?_cons, hBf] at hanc_s
                  exact (ihB hall_s.2 hanc_s (fun C hC => hne_s C (.tail _ hC))).trans (List.sublist_append_right _ _)
            exact hsub_list Ω₀.abs hwf.allUnique hanc hne_new
          exact hsub.nodup (hwf.regNodup σ_old)
        · have heq_reg : (Ω₁.abs.flatMap fun B =>
              (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) =
              (Ω₀.abs.flatMap fun B =>
                (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
            simp only [Ω₁, State.updateAbsProjs, List.flatMap_def]
            congr 1; rw [List.map_map]; refine List.map_congr_left fun B hB => ?_
            dsimp only [Function.comp_def]
            by_cases hBeq : (B.absId == ancId) = Bool.true
            · have hBA : B = A_anc := regionAbs_eq_of_findAbs? hwf.allUnique hanc hB hBeq
              subst B; simp only [hBeq, ↓reduceIte]
              clear hkpMore₁ hkpState₁ hloans₁ hwf hall₁ hin₁ habsMeta₁
              induction A_anc.projs with
              | nil => rfl
              | cons p ps ihp =>
                cases p with
                | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
                  simp only [List.map_cons, renameF, List.filter_cons, AbsProj.isProjLoans, Bool.false_and,
                    Bool.false_eq_true, ↓reduceIte]; exact ihp
                | projLoans σ' τ' R' =>
                  by_cases hso : σ' = σ_old
                  · subst hso
                    simp only [List.map_cons, renameF, beq_self_eq_true, ↓reduceIte, List.filter_cons,
                      AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, beq_false_of_ne (Ne.symm hs_new),
                      beq_false_of_ne (Ne.symm hs_old), Bool.false_eq_true, ↓reduceIte]
                    exact ihp
                  · simp only [List.map_cons, renameF, beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte,
                      List.filter_cons, AbsProj.isProjLoans, AbsProj.symId, Bool.true_and]
                    by_cases hss : (σ' == s) = Bool.true
                    · simp only [hss, ↓reduceIte, List.map_cons, List.flatten_cons, AbsProj.regions]
                      exact congrArg (R' ++ ·) ihp
                    · have hsf : (σ' == s) = Bool.false := Bool.eq_false_iff.mpr hss
                      simp only [hsf, Bool.false_eq_true, ↓reduceIte]; exact ihp
            · have hBf : (B.absId == ancId) = Bool.false := Bool.eq_false_iff.mpr hBeq
              simp [hBf]
          rw [heq_reg]; exact hwf.regNodup s
    exact ⟨hall₁, hin₁, hout₁, habsMeta₁, hkpMore₁, hkpState₁, hloans₁, hreg₁⟩
  | @projBorrows Ω₀ _ σ τ_c τ' R_c R' ps_tail _ ancId A_anc pre suf dty _ hanc huniq hprojs huniqSlot huniqLender _ _ _ _ hrest ih =>
    exact ih hkp_nodup hkp_no_chain hkp_symTy hno_kp_orig (hwf.step_removeProjLoans hanc hprojs)
  | @projBorrowsEmpty Ω₀ _ σ τ_c τ' R_c R' ps_tail _ ancId A_anc pre suf _ hanc huniq hprojs huniqSlot huniqLender _ _ _ _ hrest ih =>
    exact ih hkp_nodup hkp_no_chain hkp_symTy hno_kp_orig (hwf.step_removeProjLoans hanc hprojs)

theorem StateProjWF.preserves_endAbstraction {Ω Ω_mid Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hrel : ReleaseAbsValsI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs kpPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs kpPairs Ω' links) :
    StateProjWF Ω' := by
  have hmem_A : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hrem_nodup : ((Ω.removeAbs A.absId).abs.map RegionAbs.absId).Nodup :=
    (List.filter_sublist.map RegionAbs.absId).nodup hall
  have hrem_mem_iff : ∀ {B : RegionAbs}, B ∈ (Ω.removeAbs A.absId).abs ↔ B ∈ Ω.abs ∧ B.absId ≠ A.absId := by
    intro B; simp [State.removeAbs, List.mem_filter]
  have hA_noLoans : ∀ p ∈ A.projs, p.isProjLoans = Bool.false := by
    have h := hnoLoans
    simp only [RegionAbs.hasNoActiveLoans, RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at h
    intro p hp
    have := h.2 p hp
    cases p <;> simp_all [AbsProj.isActiveProj, AbsProj.isProjLoans]
  obtain ⟨hkp_nodup, hkp_fresh⟩ := ReleaseAbsValsI.keyPres_fresh_nodup hrel
  have hkp_props := ReleaseAbsValsI.keyPres_props hrel
  have hkp_in_rem : ∀ p ∈ kpPairs, ∃ B ∈ (Ω.removeAbs A.absId).abs,
      (B.projs.any fun q => q.isProjLoans && (q.symId == p.1)) = Bool.true := by
    intro ⟨σ_old, σ_new⟩ hkp
    obtain ⟨ℓ, u, τ, hmem_kp, _⟩ := hkp_props.1 (σ_old, σ_new) hkp
    have hmore := hproj.keyPresHasMoreProjLoans A hmem_A ℓ σ_old τ hmem_kp
    have hpos : 0 < (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old)).sum := by
      omega
    have hex : ∃ B ∈ Ω.abs, 0 < B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old) := by
      by_cases hfound : ∃ B ∈ Ω.abs, 0 < B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old)
      · exact hfound
      · exfalso
        have hzero_sum : ∀ xs : List Nat, (∀ x ∈ xs, x = 0) → xs.sum = 0 := fun xs hx => by
          induction xs with
          | nil => rfl
          | cons x xs ixs => simp [hx x (.head _), ixs (fun y hy => hx y (.tail _ hy))]
        have hz : (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old)).sum = 0 := by
          apply hzero_sum
          intro x hx; rw [List.mem_map] at hx; obtain ⟨B, hB, rfl⟩ := hx
          exact Nat.eq_zero_of_not_pos (fun hc => hfound ⟨B, hB, hc⟩)
        omega
    obtain ⟨B, hB, hc⟩ := hex
    have hBne : B.absId ≠ A.absId := fun he => by
      have hBA : B = A := regionAbs_eq_of_findAbs? hall hA hB (beq_iff_eq.mpr he)
      subst B
      have hzero : A.projs.countP (fun p => p.isProjLoans && (p.symId == σ_old)) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp; simp [hA_noLoans p hp]
      omega
    refine ⟨B, hrem_mem_iff.mpr ⟨hB, hBne⟩, List.any_eq_true.mpr ?_⟩
    by_cases hfound : ∃ p ∈ B.projs, (p.isProjLoans && (p.symId == σ_old)) = Bool.true
    · exact hfound
    · exfalso
      have hzero : B.projs.countP (fun p => p.isProjLoans && (p.symId == σ_old)) = 0 := by
        rw [List.countP_eq_zero]; intro p hp hpt; exact hfound ⟨p, hp, hpt⟩
      omega
  have hkp_no_chain : ∀ p₁ ∈ kpPairs, ∀ p₂ ∈ kpPairs, p₁.2 ≠ p₂.1 := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨B, hB, hany⟩ := hkp_in_rem p₂ hp₂
    apply hkp_fresh p₁ hp₁
    refine .inr ⟨B, hB, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    rw [List.any_eq_true] at hany
    obtain ⟨q, hq, hqm⟩ := hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hqm
    refine .inr ⟨q, hq, ?_⟩
    cases q <;> simp_all [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym]
  let symTy : SymId → Ty → Prop := fun s t =>
    (∃ σ_old ℓ, (σ_old, s) ∈ kpPairs ∧ AbsProj.keyPres ℓ σ_old t ∈ A.projs) ∨
    (s ∉ kpPairs.map Prod.snd ∧ StateSymBType Ω s t)
  have hkp_symTy : ∀ σ_old σ_new t, (σ_old, σ_new) ∈ kpPairs → symTy σ_new t → symTy σ_old t := by
    intro σ_old σ_new t hkp hst
    rcases hst with ⟨σ_old', ℓ', hkp', hmem'⟩ | ⟨hnot, _⟩
    · have hs_eq : σ_old' = σ_old := by
        have hdup : ∀ ks : List (SymId × SymId), (ks.map Prod.snd).Nodup →
            ∀ a b, (a, σ_new) ∈ ks → (b, σ_new) ∈ ks → a = b := fun ks hnd => by
          induction ks with
          | nil => intro _ _ ha; cases ha
          | cons x xs ihk =>
            rw [List.map_cons, List.nodup_cons] at hnd
            intro a b ha hb
            rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
            · exact (Prod.mk.inj (ha'.trans hb'.symm)).1
            · exfalso; rw [← ha'] at hnd; exact hnd.1 (List.mem_map.mpr ⟨(b, σ_new), hb', rfl⟩)
            · exfalso; rw [← hb'] at hnd; exact hnd.1 (List.mem_map.mpr ⟨(a, σ_new), ha', rfl⟩)
            · exact ihk hnd.2 a b ha' hb'
        exact hdup kpPairs hkp_nodup σ_old' σ_old hkp' hkp
      subst σ_old'
      refine .inr ⟨fun hm => ?_, .inr ⟨A, hmem_A, ℓ', hmem'⟩⟩
      obtain ⟨p₁, hp₁, hp₁eq⟩ := List.mem_map.mp hm
      exact hkp_no_chain p₁ hp₁ (σ_old, σ_new) hkp hp₁eq
    · exact False.elim (hnot (List.mem_map.mpr ⟨(σ_old, σ_new), hkp, rfl⟩))
  have hno_kp_orig : ∀ B₀ ∈ (Ω.removeAbs A.absId).abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B₀.projs →
      (∀ p ∈ kpPairs, s ≠ p.1 ∧ s ≠ p.2) := by
    intro B₀ hB₀ ℓ s t hkpB p hp
    obtain ⟨hB₀_mem, hB₀_ne⟩ := hrem_mem_iff.mp hB₀
    constructor
    · intro rfl
      obtain ⟨ℓ', u, τ', hm', _⟩ := hkp_props.1 p hp
      exact hB₀_ne (hproj.keyPresUniqueAbs B₀ hB₀_mem ℓ p.1 t hkpB A hmem_A ℓ' τ' hm')
    · intro rfl
      exact hkp_fresh p hp (.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkpB, by simp [AbsProj.containsSym]⟩⟩)
  have habs_mid := ReleaseAbsValsI.abs_eq hrel
  have hstep₀ : ReleaseProjsStepWF Ω A kpPairs symTy Ω_mid A.projs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold State.AllUniqueAbs; rw [habs_mid]; exact hrem_nodup
    · intro B hB; rw [habs_mid] at hB
      exact hproj.inSlotNodup B (hrem_mem_iff.mp hB).1
    · intro B hB; rw [habs_mid] at hB
      exact hproj.outSlotNodup B (hrem_mem_iff.mp hB).1
    · intro B hB; rw [habs_mid] at hB
      exact ⟨B, hB, rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    · intro B hB ℓ s t hkpB; rw [habs_mid] at hB
      obtain ⟨hB_mem, hB_ne⟩ := hrem_mem_iff.mp hB
      have hmore := hproj.keyPresHasMoreProjLoans B hB_mem ℓ s t hkpB
      have hrem_part_pb : ∀ (f : AbsProj → Bool),
          (Ω.abs.map fun C => C.projs.countP f).sum =
          ((Ω.removeAbs A.absId).abs.map fun C => C.projs.countP f).sum + A.projs.countP f := fun f => by
        clear hmore hno_kp_orig hkp_symTy hkp_no_chain hkp_in_rem hkp_props hkp_fresh hkp_nodup hA_noLoans habs_mid
        dsimp only [State.removeAbs]
        unfold State.AllUniqueAbs at hall
        generalize hAbs : Ω.abs = As at hall hmem_A ⊢
        clear hAbs
        induction As with
        | nil => cases hmem_A
        | cons C Cs ih =>
          rw [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hC : C.absId = A.absId
          · have hCA : C = A := by
              rcases List.mem_cons.mp hmem_A with rfl | hAmem
              · rfl
              · exfalso
                rw [List.map_cons, List.nodup_cons] at hall
                exact hall.1 (by rw [hC]; exact List.mem_map_of_mem hAmem)
            subst C
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hfilt : Cs.filter (fun B => B.absId != A.absId) = Cs := by
              refine List.filter_eq_self.mpr fun D hD => ?_
              have hne : D.absId ≠ A.absId := fun he => by
                rw [List.map_cons, List.nodup_cons] at hall
                exact hall.1 (by rw [← he]; exact List.mem_map_of_mem hD)
              simp [bne_iff_ne, hne]
            rw [hfilt]; omega
          · have hCf : (C.absId != A.absId) = Bool.true := bne_iff_ne.mpr hC
            simp only [hCf, ↓reduceIte, List.map_cons, List.sum_cons]
            have hall_tl : (Cs.map RegionAbs.absId).Nodup := by
              rw [List.map_cons, List.nodup_cons] at hall
              exact hall.2
            have hmem_tl : A ∈ Cs := by
              rcases List.mem_cons.mp hmem_A with rfl | h
              · exact absurd rfl hC
              · exact h
            have := ih hall_tl hmem_tl
            omega
      rw [hrem_part_pb (fun p => p.isProjBorrows && (p.symId == s)),
        hrem_part_pb (fun p => p.isProjLoans && (p.symId == s))] at hmore
      have hA_pl_zero : A.projs.countP (fun p => p.isProjLoans && (p.symId == s)) = 0 := by
        rw [List.countP_eq_zero]; intro p hp; simp [hA_noLoans p hp]
      rw [hA_pl_zero, Nat.add_zero] at hmore
      rw [habs_mid]
      exact hmore
    · intro p hp; refine .inl (fun B hB τ' R' hpl => ?_)
      rw [habs_mid] at hB
      exact hkp_fresh p hp (.inr ⟨B, hB, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hpl, by simp [AbsProj.containsSym]⟩⟩)
    · intro B hB s τ' R' hpl t hst; rw [habs_mid] at hB
      have hB_mem := (hrem_mem_iff.mp hB).1
      rcases hst with ⟨σ_old, ℓ, hkp, _⟩ | ⟨_, hst₀⟩
      · exfalso; exact hkp_fresh (σ_old, s) hkp (.inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hpl, by simp [AbsProj.containsSym]⟩⟩)
      · exact ⟨hproj.projLoansEqUpToRegions B hB_mem s t hst₀ τ' R' hpl,
          hproj.projLoansRefRegionMatch B hB_mem s t hst₀ τ' R' hpl⟩
    · intro s; rw [habs_mid]
      have hsub : ((Ω.removeAbs A.absId).abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
          (Ω.abs.flatMap fun B =>
            (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
        dsimp only [State.removeAbs]
        have hflt_sub : ∀ (p : RegionAbs → Bool) (f : RegionAbs → List RegionVar) (As : List RegionAbs),
            ((As.filter p).flatMap f).Sublist (As.flatMap f) := fun p f As => by
          induction As with
          | nil => exact .slnil
          | cons C Cs ihC =>
            rw [List.filter_cons, List.flatMap_cons]
            split
            · rw [List.flatMap_cons]; exact List.Sublist.append (.refl _) ihC
            · exact ihC.trans (List.sublist_append_right _ _)
        exact hflt_sub _ _ Ω.abs
      exact hsub.nodup (hproj.projLoanRegionsNodup s)
  have hfin := hproj.preserves_releaseAbsProjsI hkp_nodup hkp_no_chain hkp_symTy hno_kp_orig hstep₀ hrelProjs
  have hval_char := ReleaseAbsValsI.valSym_char hrel
  have henv_eq := ReleaseAbsProjsI.env_eq hrelProjs
  have hvalSymBs_sub : ∀ s, s ∈ stateValSymBs Ω' →
      s ∈ stateValSymBs (Ω.removeAbs A.absId) ∨ (∃ σ_old ℓ t, (σ_old, s) ∈ kpPairs ∧ AbsProj.keyPres ℓ σ_old t ∈ A.projs) := by
    intro s hm
    apply hval_char.1 s
    rcases mem_stateValSymBs_iff.mp hm with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
    · exact mem_stateValSymBs_iff.mpr (.inl ⟨id, v, (henv_eq id).symm ▸ hg, hcv⟩)
    · obtain ⟨B₀, hB₀, _, hval, _, _⟩ := hfin.absMeta B hB
      exact mem_stateValSymBs_iff.mpr (.inr ⟨B₀, habs_mid ▸ hB₀, v, hval ▸ hv, hcv⟩)
  have hany_sub : ∀ s t, stateContainsAnySymWithTy Ω' s t →
      stateContainsAnySymWithTy (Ω.removeAbs A.absId) s t ∨ (Ω.removeAbs A.absId).FreshSym s := by
    intro s t hc
    apply hval_char.2.1 s t
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
    · exact .inl ⟨id, v, (henv_eq id).symm ▸ hg, hcv⟩
    · obtain ⟨B₀, hB₀, _, hval, _, _⟩ := hfin.absMeta B hB
      exact .inr ⟨B₀, habs_mid ▸ hB₀, v, hval ▸ hv, hcv⟩
  have hst_imp : ∀ s t, StateSymBType Ω' s t → symTy s t := by
    intro s t hst
    rcases hst with hsb | ⟨B, hB, ℓ, hkp⟩
    · have hsb_mid : stateContainsSymBWithTy Ω_mid s t := by
        rcases hsb with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · exact .inl ⟨id, v, (henv_eq id).symm ▸ hg, hcv⟩
        · obtain ⟨B₀, hB₀, _, hval, _, _⟩ := hfin.absMeta B hB
          exact .inr ⟨B₀, habs_mid ▸ hB₀, v, hval ▸ hv, hcv⟩
      rcases hval_char.2.2 s t hsb_mid with h₀ | ⟨σ_old, ℓ, hkp, hm_kp⟩
      · have hnot : s ∉ kpPairs.map Prod.snd := fun hm => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          exact hkp_fresh p hp (stateContainsSym_of_stateContainsAnySymWithTy (stateContainsAnySymWithTy_of_stateContainsSymBWithTy h₀))
        have h₀_orig : stateContainsSymBWithTy Ω s t := by
          rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B₀, hB₀, v, hv, hcv⟩
          · exact .inl ⟨id, v, hg, hcv⟩
          · exact .inr ⟨B₀, (hrem_mem_iff.mp hB₀).1, v, hv, hcv⟩
        exact .inr ⟨hnot, .inl h₀_orig⟩
      · exact .inl ⟨σ_old, ℓ, hkp, hm_kp⟩
    · obtain ⟨B₀, hB₀, _, _, hkp_o, _⟩ := hfin.absMeta B hB
      have hkp₀ := (hkp_o ℓ s t).mp hkp
      have hnot : s ∉ kpPairs.map Prod.snd := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
        exact hkp_fresh p hp (.inr ⟨B₀, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym]⟩⟩)
      exact .inr ⟨hnot, .inr ⟨B₀, (hrem_mem_iff.mp hB₀).1, ℓ, hkp₀⟩⟩
  refine ⟨hfin.inNodup, hfin.outNodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB ℓ s t hkp hm
    obtain ⟨B₀, hB₀, _, _, hkp_o, _⟩ := hfin.absMeta B hB
    have hkp₀ := (hkp_o ℓ s t).mp hkp
    rcases hvalSymBs_sub s hm with h₀ | ⟨_, _, _, hkp_m, _⟩
    · have h₀_orig : s ∈ stateValSymBs Ω := by
        rcases List.mem_append.mp h₀ with he | ha
        · exact List.mem_append.mpr (.inl he)
        · rw [List.mem_flatMap] at ha; obtain ⟨C, hC, hmC⟩ := ha
          exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨C, (hrem_mem_iff.mp hC).1, hmC⟩))
      exact hproj.noKeyPresInValSymBs B₀ (hrem_mem_iff.mp hB₀).1 ℓ s t hkp₀ h₀_orig
    · exact hkp_fresh _ hkp_m (.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym]⟩⟩)
  · intro B hB ℓ s t hkp ⟨t', hc⟩
    obtain ⟨B₀, hB₀, _, _, hkp_o, _⟩ := hfin.absMeta B hB
    have hkp₀ := (hkp_o ℓ s t).mp hkp
    rcases hany_sub s t' hc with h₀ | hf
    · have h₀_orig : stateContainsAnySymWithTy Ω s t' := by
        rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨C, hC, v, hv, hcv⟩
        · exact .inl ⟨id, v, hg, hcv⟩
        · exact .inr ⟨C, (hrem_mem_iff.mp hC).1, v, hv, hcv⟩
      exact hproj.noKeyPresInValSyms B₀ (hrem_mem_iff.mp hB₀).1 ℓ s t hkp₀ ⟨t', h₀_orig⟩
    · exact hf (.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym]⟩⟩)
  · intro B₁ hB₁ ℓ₁ s t₁ hkp₁ B₂ hB₂ ℓ₂ t₂ hkp₂
    obtain ⟨B₁₀, hB₁₀, _, _, hkp_o₁, _⟩ := hfin.absMeta B₁ hB₁
    obtain ⟨B₂₀, hB₂₀, _, _, hkp_o₂, _⟩ := hfin.absMeta B₂ hB₂
    exact hproj.keyPresUnique B₁₀ (hrem_mem_iff.mp hB₁₀).1 ℓ₁ s t₁ ((hkp_o₁ ℓ₁ s t₁).mp hkp₁)
      B₂₀ (hrem_mem_iff.mp hB₂₀).1 ℓ₂ t₂ ((hkp_o₂ ℓ₂ s t₂).mp hkp₂)
  · intro B₁ hB₁ ℓ₁ s t₁ hkp₁ B₂ hB₂ ℓ₂ t₂ hkp₂
    obtain ⟨B₁₀, hB₁₀, hid₁, _, hkp_o₁, _⟩ := hfin.absMeta B₁ hB₁
    obtain ⟨B₂₀, hB₂₀, hid₂, _, hkp_o₂, _⟩ := hfin.absMeta B₂ hB₂
    rw [hid₁, hid₂]
    exact hproj.keyPresUniqueAbs B₁₀ (hrem_mem_iff.mp hB₁₀).1 ℓ₁ s t₁ ((hkp_o₁ ℓ₁ s t₁).mp hkp₁)
      B₂₀ (hrem_mem_iff.mp hB₂₀).1 ℓ₂ t₂ ((hkp_o₂ ℓ₂ s t₂).mp hkp₂)
  · intro B hB ℓ' s t hkp ℓ'' t' hkp'
    obtain ⟨B₀, hB₀, _, _, hkp_o, _⟩ := hfin.absMeta B hB
    exact hproj.keyPresUniqueLoan B₀ (hrem_mem_iff.mp hB₀).1 ℓ' s t ((hkp_o ℓ' s t).mp hkp)
      ℓ'' t' ((hkp_o ℓ'' s t').mp hkp')
  · intro B hB ℓ s t hkp
    have hmore := hfin.kpHasMore B hB ℓ s t hkp
    simpa using hmore
  · intro B hB s t R hpb hm
    obtain ⟨B₀, hB₀, _, _, _, hpb_o⟩ := hfin.absMeta B hB
    have hpb₀ := (hpb_o s t R).mp hpb
    rcases hvalSymBs_sub s hm with h₀ | ⟨_, _, _, hkp_m, _⟩
    · have h₀_orig : s ∈ stateValSymBs Ω := by
        rcases List.mem_append.mp h₀ with he | ha
        · exact List.mem_append.mpr (.inl he)
        · rw [List.mem_flatMap] at ha; obtain ⟨C, hC, hmC⟩ := ha
          exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨C, (hrem_mem_iff.mp hC).1, hmC⟩))
      exact hproj.noProjBorrowsInValSymBs B₀ (hrem_mem_iff.mp hB₀).1 s t R hpb₀ h₀_orig
    · exact hkp_fresh _ hkp_m (.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hpb₀, by simp [AbsProj.containsSym]⟩⟩)
  · intro B hB s t hst t' R hpl
    exact (hfin.loansMatch B hB s t' R hpl t (hst_imp s t hst)).1
  · intro B hB s t hst t' R hpl
    exact (hfin.loansMatch B hB s t' R hpl t (hst_imp s t hst)).2
  · intro s t hst
    rcases hst_imp s t hst with ⟨σ_old, ℓ, _, hm_kp⟩ | ⟨_, hst₀⟩
    · exact hproj.noRefInRef σ_old t (.inr ⟨A, hmem_A, ℓ, hm_kp⟩)
    · exact hproj.noRefInRef s t hst₀
  · exact hfin.regNodup






end StateProjWFPreservation

theorem absProjKeyPresFor?_eq_findKeyPres? (ℓ : Loan) :
    ∀ ps : List AbsProj, absProjKeyPresFor? ℓ ps = AbsProj.findKeyPres? ℓ ps
  | [] => rfl
  | .keyPres _ _ _ :: rest => by
      dsimp only [absProjKeyPresFor?, AbsProj.findKeyPres?]
      split <;> simp [absProjKeyPresFor?_eq_findKeyPres? ℓ rest]
  | .projLoans _ _ _ :: rest | .projBorrows _ _ _ :: rest
  | .pendingProjLoans _ _ _ :: rest | .pendingProjBorrows _ _ _ :: rest =>
      absProjKeyPresFor?_eq_findKeyPres? ℓ rest

end LeanDev.LLBCSharp.IrisWP
