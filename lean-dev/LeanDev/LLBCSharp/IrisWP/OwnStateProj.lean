import LeanDev.LLBCSharp.IrisWP.OwnState

/-!
# Stage 1a Symbolic Projector & Abstraction Lemmas (`OwnStateProj`)

Split out of `OwnState.lean` for fast incremental compilation:
`substSymB`, `keyPres`, `releaseProj`, `expandSym*`, `projHeld`, and `merge_projCancel` lemmas.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

section AbsProjModel

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ### Stage 1a Section 2 Lemmas: `symCtx`, `projHeld`, `substSymB`, `keyPres`, `releaseProj`, `expandSym`, & `merge_projCancel` -/

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem lookupSlotDataVal_append_left (extra rem : List ((SlotKey × DataTy) × DataVal))
    (p : SlotKey × DataTy) (hnone : ∀ e ∈ extra, e.1 ≠ p) :
    lookupSlotDataVal (extra ++ rem) p = lookupSlotDataVal rem p := by
  induction extra with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
    have hne : (hd.1 == p) = Bool.false := beq_false_of_ne (hnone hd List.mem_cons_self)
    rw [hne]
    exact ih (fun e he => hnone e (List.mem_cons_of_mem _ he))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem map_lookupSlotDataVal_pfx_zip_append :
    ∀ (pfx : List ((SlotKey × DataTy) × DataVal))
      (xs : List (SlotKey × DataTy)) (vs : List DataVal)
      (tail : List ((SlotKey × DataTy) × DataVal)),
      (∀ x ∈ xs, ∀ q ∈ pfx, q.1 ≠ x) →
      xs.Nodup →
      vs.length = xs.length →
      xs.map (lookupSlotDataVal (pfx ++ xs.zip vs ++ tail)) = vs
  | _, [], vs, _, _, _, hlen => by
    cases vs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | pfx, x :: xs, v :: vs, tail, hdisj, hnd, hlen => by
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons]
    congr 1
    · rw [List.append_assoc, lookupSlotDataVal_append_left _ _ _
        (fun e he => hdisj x List.mem_cons_self e he)]
      simp [lookupSlotDataVal]
    · have hih := map_lookupSlotDataVal_pfx_zip_append (pfx ++ [(x, v)]) xs vs tail
        (fun y hy q hq => by
          rcases List.mem_append.mp hq with hq' | hq'
          · exact hdisj y (List.mem_cons_of_mem _ hy) q hq'
          · simp only [List.mem_singleton] at hq'; subst hq'
            exact fun hxy => hnd.1 (by dsimp only at hxy; rw [hxy]; exact hy))
        hnd.2 (Nat.succ.inj hlen)
      simpa [List.append_assoc] using hih
  | _, _ :: _, [], _, _, _, hlen => by simp at hlen

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem list_map_lookupSlotDataVal_insert {pre suf : List (SlotKey × DataTy)}
    {k : SlotKey × DataTy} {dv : DataVal} {rem : List DataVal}
    (hnot : k ∉ pre ++ suf) (hnd : (pre ++ suf).Nodup)
    (hlen : rem.length = (pre ++ suf).length) :
    (pre ++ [k] ++ suf).map (lookupSlotDataVal ((k, dv) :: (pre ++ suf).zip rem)) =
      rem.take pre.length ++ [dv] ++ rem.drop pre.length := by
  let rx := rem.take pre.length
  let ry := rem.drop pre.length
  have hlen_le : pre.length ≤ rem.length := by
    rw [hlen, List.length_append]; exact Nat.le_add_right _ _
  have hrx : rx.length = pre.length := List.length_take_of_le hlen_le
  have hry : ry.length = suf.length := by
    rw [List.length_drop, hlen, List.length_append, Nat.add_sub_cancel_left]
  have hrem_split : rem = rx ++ ry := (List.take_append_drop pre.length rem).symm
  have hzip_split : (pre ++ suf).zip rem = pre.zip rx ++ suf.zip ry := by
    rw [hrem_split, List.zip_append hrx.symm]
  have hnd_split := List.nodup_append.mp hnd
  have hpre_map :
      pre.map (lookupSlotDataVal ((k, dv) :: (pre ++ suf).zip rem)) = rx := by
    rw [hzip_split]
    have hdisj : ∀ x ∈ pre, ∀ q ∈ ([(k, dv)] : List ((SlotKey × DataTy) × DataVal)), q.1 ≠ x :=
      fun x hx q hq heq => by
        simp only [List.mem_singleton] at hq; subst hq
        dsimp only at heq; exact hnot (heq ▸ List.mem_append_left _ hx)
    simpa [List.cons_append, List.append_assoc] using
      map_lookupSlotDataVal_pfx_zip_append [(k, dv)] pre rx (suf.zip ry) hdisj hnd_split.1 hrx
  have hsuf_map :
      suf.map (lookupSlotDataVal ((k, dv) :: (pre ++ suf).zip rem)) = ry := by
    rw [hzip_split]
    have hdisj : ∀ x ∈ suf, ∀ q ∈ ((k, dv) :: pre.zip rx), q.1 ≠ x := fun x hx q hq heq => by
      rcases List.mem_cons.mp hq with rfl | hqp
      · dsimp only at heq; exact hnot (heq ▸ List.mem_append_right _ hx)
      · have hqmem := List.of_mem_zip hqp
        exact hnd_split.2.2 q.1 hqmem.1 x hx heq
    simpa [List.cons_append, List.append_assoc] using
      map_lookupSlotDataVal_pfx_zip_append ((k, dv) :: pre.zip rx) suf ry [] hdisj hnd_split.2.1 hry
  have hk_map : lookupSlotDataVal ((k, dv) :: (pre ++ suf).zip rem) k = dv := by
    simp [lookupSlotDataVal, List.findSome?]
  rw [List.map_append, List.map_append, List.map_singleton, hpre_map, hk_map, hsuf_map]

theorem activeLoanMutTys_substSymB (σ_new σ_old : LLBCSharp.SymId) (v : LLBCSharp.Val) :
    activeLoanMutTys (v.substSymB σ_new σ_old) = activeLoanMutTys v := by
  induction v <;> simp [LLBCSharp.Val.substSymB, activeLoanMutTys, *]

theorem activeBorrowMutTys_substSymB (σ_new σ_old : LLBCSharp.SymId) (v : LLBCSharp.Val) :
    activeBorrowMutTys (v.substSymB σ_new σ_old) = activeBorrowMutTys v := by
  induction v with
  | borrowMut ℓ v ih =>
    simp [LLBCSharp.Val.substSymB, activeBorrowMutTys, LLBCSharp.Val.ty_substSymB]
  | _ => simp [LLBCSharp.Val.substSymB, activeBorrowMutTys, *]

theorem regionAbsLoanMutTys_substSymB (σ_new σ_old : LLBCSharp.SymId) (A : RegionAbs) :
    regionAbsLoanMutTys (A.substSymB σ_new σ_old) = regionAbsLoanMutTys A := by
  simp only [regionAbsLoanMutTys, LLBCSharp.RegionAbs.substSymB, List.flatMap_map]
  congr 1; funext v; exact activeLoanMutTys_substSymB σ_new σ_old v

theorem regionAbsBorrowMutTys_substSymB (σ_new σ_old : LLBCSharp.SymId) (A : RegionAbs) :
    regionAbsBorrowMutTys (A.substSymB σ_new σ_old) = regionAbsBorrowMutTys A := by
  simp only [regionAbsBorrowMutTys, LLBCSharp.RegionAbs.substSymB, List.flatMap_map]
  congr 1; funext v; exact activeBorrowMutTys_substSymB σ_new σ_old v

theorem valContainsBorrowShrRes_substSymB (σ_new σ_old : LLBCSharp.SymId) (ℓ : LLBCSharp.Loan)
    (v : LLBCSharp.Val) :
    (v.substSymB σ_new σ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v <;> simp [LLBCSharp.Val.substSymB, LLBCSharp.Val.containsBorrowShrRes, *]

theorem regionAbs_containsBorrowShrRes_substSymB (σ_new σ_old : LLBCSharp.SymId)
    (ℓ : LLBCSharp.Loan) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ := by
  simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, LLBCSharp.RegionAbs.substSymB,
    List.any_map]
  congr 1; funext v; exact valContainsBorrowShrRes_substSymB σ_new σ_old ℓ v

theorem absProjMutInputs_substSymB_vals (σ_new σ_old : LLBCSharp.SymId) (p : LLBCSharp.AbsProj) :
    ((p.substSymB σ_new σ_old).projLoansSlotData?).map Prod.snd =
      (p.projLoansSlotData?).map Prod.snd := by
  cases p with
  | projLoans σ τ R =>
    simp only [LLBCSharp.AbsProj.substSymB, LLBCSharp.AbsProj.projLoansSlotData?,
      Option.map_map, Function.comp_def]
  | projBorrows _ _ _ | keyPres _ _ _
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl

theorem RegionAbs.numInSlots_substSymB (σ_new σ_old : LLBCSharp.SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).numInSlots = A.numInSlots := by
  rw [RegionAbs.numInSlots_eq, RegionAbs.numInSlots_eq, ← regionAbsLoanMutTys_length,
    ← regionAbsLoanMutTys_length, regionAbsLoanMutTys_substSymB]
  congr 1
  dsimp only [LLBCSharp.RegionAbs.substSymB]
  induction A.projs with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projLoans σ τ R =>
      simp only [List.map_cons, LLBCSharp.AbsProj.substSymB, List.filterMap_cons,
        LLBCSharp.AbsProj.projLoansSlotData?]
      cases hgb : giveBackDataTy? R τ with
      | none => simp only [Option.map_none]; exact ih
      | some dty => simp only [Option.map_some, List.length_cons, ih]
    | projBorrows _ _ _ | keyPres _ _ _
    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [List.map_cons, LLBCSharp.AbsProj.substSymB, List.filterMap_cons,
        LLBCSharp.AbsProj.projLoansSlotData?]
      exact ih

theorem RegionAbs.numOutSlots_substSymB (σ_new σ_old : LLBCSharp.SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).numOutSlots = A.numOutSlots := by
  rw [RegionAbs.numOutSlots_eq, RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length,
    ← regionAbsBorrowMutTys_length, regionAbsBorrowMutTys_substSymB]
  congr 1
  dsimp only [LLBCSharp.RegionAbs.substSymB]
  induction A.projs with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projBorrows σ τ R =>
      simp only [List.map_cons, LLBCSharp.AbsProj.substSymB, List.filterMap_cons,
        LLBCSharp.AbsProj.projBorrowsSlotData?]
      cases hgb : giveBackDataTy? R τ with
      | none => simp only [Option.map_none]; exact ih
      | some dty => simp only [Option.map_some, List.length_cons, ih]
    | projLoans _ _ _ | keyPres _ _ _
    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [List.map_cons, LLBCSharp.AbsProj.substSymB, List.filterMap_cons,
        LLBCSharp.AbsProj.projBorrowsSlotData?]
      exact ih


theorem InterpAbs.congr_projHeld {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projShrHeld' projMutHeld projMutHeld' : IProp GF} {f_out : FracMap}
    (hshr : projShrHeld' ⊢ projShrHeld) (hmut : projMutHeld' ⊢ projMutHeld) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym A v_back q_req rawHeld projShrHeld' projMutHeld' f_out := by
  dsimp only [InterpAbs]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh' Hpsi
    ihave Hpsh := hshr $$ Hpsh'
    iapply Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut Hpm' Hshr Hraw Hpsh' Hpsi
    ihave Hpm := hmut $$ Hpm'
    ihave Hpsh := hshr $$ Hpsh'
    iapply Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi

theorem OwnAbsEntry.parkProjShr {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs} (Extra : IProp GF) :
    Extra -∗
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A -∗
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro Hext ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, %hpure, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, iprop(Extra ∗ projShrHeld), projMutHeld
  isplitl []; · ipureintro; exact hpure
  iframe Hraw Hext Hpsh Hpmh
  iapply (InterpAbs.congr_projHeld (by iintro ⟨_, H⟩; iexact H) .rfl) $$ Hinterp

theorem OwnAbsEntry.parkProjMut {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs} (Extra : IProp GF) :
    Extra -∗
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A -∗
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro Hext ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, %hpure, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, projShrHeld, iprop(Extra ∗ projMutHeld)
  isplitl []; · ipureintro; exact hpure
  iframe Hraw Hpsh Hext Hpmh
  iapply (InterpAbs.congr_projHeld .rfl (by iintro ⟨_, H⟩; iexact H)) $$ Hinterp


/-- `ReleaseAbsProjsI.keyPres` helper: renames `.projLoans σ_old` to `.projLoans σ_new` in
    `A.projs` while leaving `v_back` and `loanHVs` untouched, transporting residuals across
    `KeyPresMatch` (and `EqUpToRegions` if `τ' ≠ τ_kp`). -/
theorem InterpAbs.keyPres_rename {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    {σ_old σ_new : LLBCSharp.SymId}
    {projs' : List LLBCSharp.AbsProj}
    (hprojs' : projs' = A.projs.map fun
      | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
      | p => p)
    (hother : ∀ p ∈ A.projs, p.isProjLoans = Bool.false → S_sym' p.symId = S_sym p.symId)
    (hloans_ne : ∀ σ' τ' R', LLBCSharp.AbsProj.projLoans σ' τ' R' ∈ A.projs → σ' ≠ σ_old →
      S_sym' σ' = S_sym σ')
    (hkp : ∀ τ' R', LLBCSharp.AbsProj.projLoans σ_old τ' R' ∈ A.projs →
      ∃ r_old r_new, S_sym σ_old = some r_old ∧ S_sym' σ_new = some r_new ∧
        KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
          τ' r_old.lv r_old.shrOrig r_new.lv r_new.shrOrig) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym' { A with projs := projs' } v_back q_req rawHeld projShrHeld projMutHeld f_out := by
  let renameF : LLBCSharp.AbsProj → LLBCSharp.AbsProj := fun
    | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
    | p => p
  have hnin : ({ A with projs := projs' }).numInSlots = A.numInSlots := by
    rw [RegionAbs.numInSlots_eq, RegionAbs.numInSlots_eq, ← regionAbsLoanMutTys_length,
      ← regionAbsLoanMutTys_length]
    have hmut_eq : regionAbsLoanMutTys { A with projs := projs' } = regionAbsLoanMutTys A := rfl
    rw [hmut_eq, hprojs']
    congr 1
    change ((A.projs.map renameF).filterMap LLBCSharp.AbsProj.projLoansSlotData?).length =
      (A.projs.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length
    induction A.projs with
    | nil => rfl
    | cons p ps ih =>
      cases p with
      | projLoans σ' τ' R' =>
        rw [List.map_cons]; dsimp only [renameF]
        by_cases heq : σ' = σ_old
        · simp only [beq_iff_eq.mpr heq, ↓reduceIte, List.filterMap_cons,
            LLBCSharp.AbsProj.projLoansSlotData?]
          cases hgb : giveBackDataTy? R' τ' with
          | none => simp only [Option.map_none]; exact ih
          | some _ => simp only [Option.map_some, List.length_cons]; rw [ih]
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
            LLBCSharp.AbsProj.projLoansSlotData?]
          cases hgb : giveBackDataTy? R' τ' with
          | none => simp only [Option.map_none]; exact ih
          | some _ => simp only [Option.map_some, List.length_cons]; rw [ih]
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.map_cons]; dsimp only [renameF]
        simp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?]
        exact ih
  have hnout : ({ A with projs := projs' }).numOutSlots = A.numOutSlots := by
    rw [RegionAbs.numOutSlots_eq, RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length,
      ← regionAbsBorrowMutTys_length]
    have hbor_eq : regionAbsBorrowMutTys { A with projs := projs' } = regionAbsBorrowMutTys A := rfl
    rw [hbor_eq, hprojs']
    congr 1; apply congrArg List.length
    change (A.projs.map renameF).filterMap LLBCSharp.AbsProj.projBorrowsSlotData? =
      A.projs.filterMap LLBCSharp.AbsProj.projBorrowsSlotData?
    induction A.projs with
    | nil => rfl
    | cons p ps ih =>
      cases p with
      | projLoans σ' τ' R' =>
        rw [List.map_cons]; dsimp only [renameF]
        by_cases heq : σ' = σ_old
        · simp only [beq_iff_eq.mpr heq, ↓reduceIte, List.filterMap_cons,
            LLBCSharp.AbsProj.projBorrowsSlotData?]
          exact ih
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
            LLBCSharp.AbsProj.projBorrowsSlotData?]
          exact ih
      | projBorrows σ' τ' R' =>
        rw [List.map_cons]; dsimp only [renameF]
        simp only [List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?]
        cases hgb : giveBackDataTy? R' τ' with
        | none => exact ih
        | some _ => exact congrArg (List.cons _) ih
      | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.map_cons]; dsimp only [renameF]
        simp only [List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?]
        exact ih
  have Hpsi_step : absProjShrInputs (GF := GF) γt S_sym' projs' ⊢ absProjShrInputs γt S_sym A.projs := by
    rw [hprojs']
    change absProjShrInputs (GF := GF) γt S_sym' (A.projs.map renameF) ⊢ absProjShrInputs γt S_sym A.projs
    suffices h : ∀ ps : List LLBCSharp.AbsProj,
        (∀ p ∈ ps, p.isProjLoans = Bool.false → S_sym' p.symId = S_sym p.symId) →
        (∀ σ' τ' R', LLBCSharp.AbsProj.projLoans σ' τ' R' ∈ ps → σ' ≠ σ_old → S_sym' σ' = S_sym σ') →
        (∀ τ' R', LLBCSharp.AbsProj.projLoans σ_old τ' R' ∈ ps →
          ∃ r_old r_new, S_sym σ_old = some r_old ∧ S_sym' σ_new = some r_new ∧
            KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
              τ' r_old.lv r_old.shrOrig r_new.lv r_new.shrOrig) →
        absProjShrInputs (GF := GF) γt S_sym' (ps.map renameF) ⊢ absProjShrInputs γt S_sym ps from
      h A.projs hother hloans_ne hkp
    intro ps ho hne hk
    induction ps with
    | nil => exact .rfl
    | cons p ps ih =>
      have ih' := ih
        (fun q hq hnp => ho q (List.mem_cons.mpr (.inr hq)) hnp)
        (fun s t r hm hneq => hne s t r (List.mem_cons.mpr (.inr hm)) hneq)
        (fun t r hm => hk t r (List.mem_cons.mpr (.inr hm)))
      cases p with
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.map_cons]; dsimp only [renameF]; exact ih'
      | projLoans σ' τ' R' =>
        rw [List.map_cons]; dsimp only [renameF]
        by_cases heq : σ' = σ_old
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, absProjShrInputs]
          obtain ⟨r_old, r_new, hold, hnew, hmatch⟩ := hk τ' R' List.mem_cons_self
          dsimp only [projShrAtom]; rw [hnew, hold]
          exact BI.sep_mono (KeyPresMatch.projResShr_eq hmatch).1 ih'
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, absProjShrInputs]
          dsimp only [projShrAtom]
          rw [hne σ' τ' R' List.mem_cons_self heq]
          exact BI.sep_mono .rfl ih'
  have Hpmut_step : ∀ hvs,
      absProjMutInputs (GF := GF) γt S_sym' projs' hvs ⊢ absProjMutInputs γt S_sym A.projs hvs := by
    intro hvs
    rw [hprojs']
    change absProjMutInputs (GF := GF) γt S_sym' (A.projs.map renameF) hvs ⊢
      absProjMutInputs γt S_sym A.projs hvs
    suffices h : ∀ (ps : List LLBCSharp.AbsProj) (hvs : List DataVal),
        (∀ p ∈ ps, p.isProjLoans = Bool.false → S_sym' p.symId = S_sym p.symId) →
        (∀ σ' τ' R', LLBCSharp.AbsProj.projLoans σ' τ' R' ∈ ps → σ' ≠ σ_old → S_sym' σ' = S_sym σ') →
        (∀ τ' R', LLBCSharp.AbsProj.projLoans σ_old τ' R' ∈ ps →
          ∃ r_old r_new, S_sym σ_old = some r_old ∧ S_sym' σ_new = some r_new ∧
            KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
              τ' r_old.lv r_old.shrOrig r_new.lv r_new.shrOrig) →
        absProjMutInputs (GF := GF) γt S_sym' (ps.map renameF) hvs ⊢ absProjMutInputs γt S_sym ps hvs from
      h A.projs hvs hother hloans_ne hkp
    intro ps hvs ho hne hk
    induction ps generalizing hvs with
    | nil => cases hvs <;> exact .rfl
    | cons p ps ih =>
      have ih' := fun hvs' => ih hvs'
        (fun q hq hnp => ho q (List.mem_cons.mpr (.inr hq)) hnp)
        (fun s t r hm hneq => hne s t r (List.mem_cons.mpr (.inr hm)) hneq)
        (fun t r hm => hk t r (List.mem_cons.mpr (.inr hm)))
      cases p with
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.map_cons]; dsimp only [renameF]; exact ih' hvs
      | projLoans σ' τ' R' =>
        rw [List.map_cons]; dsimp only [renameF]
        by_cases heq : σ' = σ_old
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, absProjMutInputs]
          cases hgb : giveBackDataTy? R' τ' with
          | none => dsimp only; exact ih' hvs
          | some _ =>
            dsimp only
            cases hvs with
            | nil => exact BI.false_elim
            | cons hv hvs' =>
              obtain ⟨r_old, r_new, hold, hnew, hmatch⟩ := hk τ' R' List.mem_cons_self
              dsimp only [projMutAtom]; rw [hnew, hold]
              exact BI.sep_mono (KeyPresMatch.projResMut_eq hmatch).1 (ih' hvs')
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, absProjMutInputs]
          cases hgb : giveBackDataTy? R' τ' with
          | none => dsimp only; exact ih' hvs
          | some _ =>
            dsimp only
            cases hvs with
            | nil => exact BI.false_elim
            | cons hv hvs' =>
              dsimp only [projMutAtom]
              rw [hne σ' τ' R' List.mem_cons_self heq]
              exact BI.sep_mono .rfl (ih' hvs')
  have Hpso_step : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊢ absProjShrOutputs γt S_sym' projs' := by
    rw [hprojs']
    change absProjShrOutputs (GF := GF) γt S_sym A.projs ⊢ absProjShrOutputs γt S_sym' (A.projs.map renameF)
    suffices h : ∀ ps : List LLBCSharp.AbsProj,
        (∀ p ∈ ps, p.isProjLoans = Bool.false → S_sym' p.symId = S_sym p.symId) →
        absProjShrOutputs (GF := GF) γt S_sym ps ⊢ absProjShrOutputs γt S_sym' (ps.map renameF) from
      h A.projs hother
    intro ps ho
    induction ps with
    | nil => exact .rfl
    | cons p ps ih =>
      have ih' := ih (fun q hq hnp => ho q (List.mem_cons.mpr (.inr hq)) hnp)
      cases p with
      | projLoans σ' τ' R' =>
        rw [List.map_cons]; dsimp only [renameF]
        split <;> dsimp only [absProjShrOutputs] <;> exact ih'
      | projBorrows σ' τ' R' =>
        rw [List.map_cons]; dsimp only [renameF, absProjShrOutputs, projShrAtom]
        have hS := ho (.projBorrows σ' τ' R') List.mem_cons_self rfl
        dsimp only [LLBCSharp.AbsProj.symId] at hS
        rw [hS]
        exact BI.sep_mono .rfl ih'
      | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.map_cons]; dsimp only [renameF]; exact ih'
  have Hpout_step : ∀ hvs,
      absProjMutOutputs (GF := GF) γt S_sym A.projs hvs ⊢ absProjMutOutputs γt S_sym' projs' hvs := by
    intro hvs
    rw [hprojs']
    change absProjMutOutputs (GF := GF) γt S_sym A.projs hvs ⊢
      absProjMutOutputs γt S_sym' (A.projs.map renameF) hvs
    suffices h : ∀ (ps : List LLBCSharp.AbsProj) (hvs : List DataVal),
        (∀ p ∈ ps, p.isProjLoans = Bool.false → S_sym' p.symId = S_sym p.symId) →
        absProjMutOutputs (GF := GF) γt S_sym ps hvs ⊢ absProjMutOutputs γt S_sym' (ps.map renameF) hvs from
      h A.projs hvs hother
    intro ps hvs ho
    induction ps generalizing hvs with
    | nil => cases hvs <;> exact .rfl
    | cons p ps ih =>
      have ih' := fun hvs' => ih hvs' (fun q hq hnp => ho q (List.mem_cons.mpr (.inr hq)) hnp)
      cases p with
      | projLoans _ _ _ =>
        rw [List.map_cons]; dsimp only [renameF]
        split <;> dsimp only [absProjMutOutputs] <;> exact ih' hvs
      | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.map_cons]; dsimp only [renameF]; exact ih' hvs
      | projBorrows σ' τ' R' =>
        rw [List.map_cons]; dsimp only [renameF, absProjMutOutputs]
        cases hgb : giveBackDataTy? R' τ' with
        | none => dsimp only; exact ih' hvs
        | some _ =>
          dsimp only
          cases hvs with
          | nil => exact BI.false_elim
          | cons hv hvs' =>
            dsimp only [projMutAtom]
            have hS := ho (.projBorrows σ' τ' R') List.mem_cons_self rfl
            dsimp only [LLBCSharp.AbsProj.symId] at hS
            rw [hS]
            exact BI.sep_mono .rfl (ih' hvs')
  have Hkp_same : ∀ slots hvs,
      absMutBorrowOutputsWithKP (GF := GF) γt L S_sym A.projs slots hvs ⊢
        absMutBorrowOutputsWithKP γt L S_sym' projs' slots hvs := by
    intro slots hvs
    have hprojs_eq : ∀ p ∈ slots, absProjKeyPresFor? p.1 projs' = absProjKeyPresFor? p.1 A.projs := by
      intro p _
      rw [hprojs']
      change absProjKeyPresFor? p.1 (A.projs.map renameF) = absProjKeyPresFor? p.1 A.projs
      induction A.projs with
      | nil => rfl
      | cons q qs ih =>
        cases q with
        | projLoans _ _ _ =>
          rw [List.map_cons]; dsimp only [renameF]
          split <;> dsimp only [absProjKeyPresFor?] <;> exact ih
        | projBorrows _ _ _
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          rw [List.map_cons]; dsimp only [renameF]; exact ih
        | keyPres ℓ' _ _ =>
          rw [List.map_cons]; dsimp only [renameF, absProjKeyPresFor?]
          by_cases hℓ : ℓ' = p.1
          · simp only [beq_iff_eq.mpr hℓ, ↓reduceIte]
          · simp only [beq_false_of_ne hℓ, Bool.false_eq_true, ↓reduceIte]; exact ih
    rw [absMutBorrowOutputsWithKP_congr_projs hprojs_eq]
    exact absMutBorrowOutputsWithKP_congr_symCtx fun ℓ σ_k τ_k hm => by
      rw [hprojs'] at hm
      obtain ⟨q, hqA, hqr⟩ := List.mem_map.mp hm
      cases q with
      | projLoans _ _ _ => dsimp only [renameF] at hqr; split at hqr <;> cases hqr
      | projBorrows _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hqr
      | keyPres ℓ' σ' τ' =>
        cases hqr
        exact hother (.keyPres ℓ σ_k τ_k) hqA rfl
  dsimp only [InterpAbs]
  rw [hnin, hnout]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi'
    ihave Hpsi := Hpsi_step $$ Hpsi'
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    · iapply Hpso_step $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut' Hpm Hshr Hraw Hpsh Hpsi'
    have hnl_eq : ({ A with projs := projs' } : RegionAbs).numLoansMut = A.numLoansMut := rfl
    irevert Hpmut'; rw [hnl_eq]; iintro Hpmut'
    ihave Hpmut := Hpmut_step _ $$ Hpmut'
    ihave Hpsi := Hpsi_step $$ Hpsi'
    have hmut_tys_eq : regionAbsLoanMutTys ({ A with projs := projs' } : RegionAbs) = regionAbsLoanMutTys A := rfl
    irevert Hmut; rw [hmut_tys_eq]; iintro Hmut0
    imod Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut0 Hpmut Hpm Hshr Hraw Hpsh Hpsi with
      ⟨%retHVs, %ls_out, %hout, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hshr_out
    have hnb_eq : ({ A with projs := projs' } : RegionAbs).numBorrowsMut = A.numBorrowsMut := rfl
    have Hkp_eq : absMutBorrowOutputsWithKP (GF := GF) γt L S_sym' projs'
        (regionAbsBorrowMutTys { A with projs := projs' })
        (retHVs.take { A with projs := projs' }.numBorrowsMut) =
        absMutBorrowOutputsWithKP γt L S_sym' projs' (regionAbsBorrowMutTys A)
          (retHVs.take A.numBorrowsMut) := rfl
    isplitl [Hkp]; · rw [Hkp_eq]; iapply Hkp_same _ _ $$ Hkp
    isplitl [Hpout]; · rw [hnb_eq]; iapply Hpout_step _ $$ Hpout
    · iapply Hpso_step $$ Hpso

theorem OwnAbsEntry.keyPres_rename {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    {σ_old σ_new : LLBCSharp.SymId} {projs' : List LLBCSharp.AbsProj}
    (hprojs' : projs' = A.projs.map fun
      | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
      | p => p)
    (hother : ∀ p ∈ A.projs, p.isProjLoans = Bool.false → S_sym' p.symId = S_sym p.symId)
    (hloans_ne : ∀ σ' τ' R', LLBCSharp.AbsProj.projLoans σ' τ' R' ∈ A.projs → σ' ≠ σ_old →
      S_sym' σ' = S_sym σ')
    (hkp : ∀ τ' R', LLBCSharp.AbsProj.projLoans σ_old τ' R' ∈ A.projs →
      ∃ r_old r_new, S_sym σ_old = some r_old ∧ S_sym' σ_new = some r_new ∧
        KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
          τ' r_old.lv r_old.shrOrig r_new.lv r_new.shrOrig) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym' ρ q_req f_out { A with projs := projs' } := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, %hpure, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact hpure
  iframe Hraw Hpsh Hpmh
  iapply (InterpAbs.keyPres_rename hprojs' hother hloans_ne hkp) $$ Hinterp

/-- Release one `projLoans σ τ' R'` slot from `A.projs = pre ++ [.projLoans σ τ' R'] ++ suf`
    (when `giveBackDataTy? R' τ' = some dty`), wrapping `v_back` with `wrapBackSlot` and parking
    `ResShr ⊢ projShrAtom γt S_sym σ τ' R'` and `ResMut ⊢ projMutAtom γt S_sym σ τ' R' dv_child`
    into the ancestor's `projShrHeld` / `projMutHeld`. -/
theorem InterpAbs.releaseProj {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    {pre suf : List LLBCSharp.AbsProj} {σ : LLBCSharp.SymId} {τ' : LLBCSharp.Ty}
    {R' : List LLBCSharp.RegionVar} {dty : DataTy} {link : ProjReleaseLink}
    {dv_child : DataVal} {ResShr ResMut : IProp GF}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = some dty)
    (hlink_before : link.inSlotsBefore = A.inSlotData)
    (hlink_after : link.inSlotsAfter = ({ A with projs := pre ++ suf }).inSlotData)
    (hlink_ancSlot : link.ancSlot = .symProj σ R')
    (hlink_dty : link.dty = dty)
    (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R'))
    (hnd : ({ A with projs := pre ++ suf }.inSlotData).Nodup)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R')
    (hres_mut : ResMut ⊢ projMutAtom γt S_sym σ τ' R' dv_child) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym { A with projs := pre ++ suf }
        (wrapBackSlot link dv_child v_back) q_req rawHeld
        iprop(ResShr ∗ projShrHeld) iprop(ResMut ∗ projMutHeld) f_out := by
  let A' : RegionAbs := { A with projs := pre ++ suf }
  let preMutSlots := A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) ++
    pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?
  let sufMutSlots := suf.filterMap LLBCSharp.AbsProj.projLoansSlotData?
  have hin_A : A.inSlotData = preMutSlots ++ [(.symProj σ R', dty)] ++ sufMutSlots := by
    simp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.projLoansData, hprojs,
      List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?,
      hgb, Option.map_some, List.filterMap_nil, preMutSlots, sufMutSlots, List.append_assoc]
  have hin_A' : A'.inSlotData = preMutSlots ++ sufMutSlots := by
    simp only [A', LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.projLoansData,
      LLBCSharp.RegionAbs.loansMutData, List.filterMap_append, preMutSlots, sufMutSlots,
      List.append_assoc]
  have hnot_slot : (.symProj σ R', dty) ∉ preMutSlots ++ sufMutSlots := by
    intro hmem
    rw [← hin_A'] at hmem
    simp only [A', LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.projLoansData,
      List.mem_append, List.mem_map, List.mem_filterMap] at hmem
    rcases hmem with ⟨⟨ℓ, _⟩, _, heq⟩ | ⟨p, hp, hslot⟩
    · cases heq
    · cases p with
      | projLoans σ₁ τ₁ R₁ =>
        simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hslot
        obtain ⟨_, _, heq⟩ := hslot
        cases heq
        exact huniqSlot (.projLoans σ τ₁ R') (List.mem_append.mpr hp) ⟨rfl, rfl, rfl⟩
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [LLBCSharp.AbsProj.projLoansSlotData?] at hslot
  have hlen_pre_eq : preMutSlots.length = A.numLoansMut + (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length := by
    simp only [preMutSlots, List.length_append, List.length_map, LLBCSharp.RegionAbs.loansMutData_length,
      LLBCSharp.RegionAbs.numLoansMut]
  have hnin_A' : A.numInSlots = A'.numInSlots + 1 := by
    simp only [LLBCSharp.RegionAbs.numInSlots, hin_A, hin_A', List.length_append, List.length_singleton]
    omega
  have hnout_eq : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length, A', hprojs,
      List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?,
      List.filterMap_nil, List.length_append]
    rfl
  have hkp_eq : ∀ p ∈ regionAbsBorrowMutTys A,
      absProjKeyPresFor? p.1 A'.projs = absProjKeyPresFor? p.1 A.projs := by
    intro p _
    dsimp only [A']; rw [hprojs]
    suffices h : ∀ ps, absProjKeyPresFor? p.1 (ps ++ suf) =
        absProjKeyPresFor? p.1 (ps ++ [.projLoans σ τ' R'] ++ suf) from h pre
    intro ps
    induction ps with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | keyPres ℓ' _ _ =>
        dsimp only [List.cons_append, List.append_assoc, absProjKeyPresFor?]
        split
        · rfl
        · exact ih
      | projLoans _ _ _ | projBorrows _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih
  dsimp only [InterpAbs]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd_in Hshr Hraw ⟨Hres_s, Hpsh⟩ Hpsi'
    ihave Hshr_atom := hres_shr $$ Hres_s
    have hpsi_eq : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
        projShrAtom γt S_sym σ τ' R' ∗ absProjShrInputs γt S_sym (pre ++ suf) := by
      rw [hprojs, List.append_assoc]
      exact (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
        ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
          (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)))
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hshr_atom Hpsi']
    · iapply hpsi_eq.mpr; iframe Hshr_atom Hpsi'
    imod Hrel $$ %hp %ls_in %hnd_in Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    · have hpso_iff : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊣⊢
          absProjShrOutputs γt S_sym (pre ++ suf) := by
        rw [hprojs, List.append_assoc]
        exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
          ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
            (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)
      iapply hpso_iff.mp $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %remVals %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in, %hcov_in⟩ Hwp Hmut Hpmut' ⟨Hres_m, Hpm⟩ Hshr Hraw ⟨Hres_s, Hpsh⟩ Hpsi'
    let fullArgs := remVals.take preMutSlots.length ++ [dv_child] ++ remVals.drop preMutSlots.length
    have hwrap_eq : wrapBackSlot link dv_child v_back remVals = v_back fullArgs := by
      dsimp only [wrapBackSlot]
      rw [hlink_before, hlink_after, hlink_ancSlot, hlink_dty, hin_A, hin_A']
      have hlen_rem' : remVals.length = (preMutSlots ++ sufMutSlots).length := by
        rw [← hin_A']; exact hlen_rem
      rw [list_map_lookupSlotDataVal_insert hnot_slot (hin_A' ▸ hnd) hlen_rem']
      rw [List.drop_of_length_le (Nat.le_of_eq hlen_rem'), List.append_nil]
    have hlen_pre_le : preMutSlots.length ≤ remVals.length := by
      rw [hlen_rem, LLBCSharp.RegionAbs.numInSlots, hin_A']
      conv => rhs; rw [List.length_append]
      exact Nat.le_add_right _ _
    have hnl_le : A.numLoansMut ≤ preMutSlots.length := by
      rw [hlen_pre_eq]; exact Nat.le_add_right _ _
    have hlen_full : fullArgs.length = A.numInSlots := by
      have hrem_add : remVals.length + 1 = A.numInSlots := by
        rw [hlen_rem, hnin_A']
      simp only [fullArgs, List.length_append, List.length_singleton, List.length_take_of_le hlen_pre_le,
        List.length_drop]
      omega
    have htake_full : fullArgs.take A.numLoansMut = remVals.take A.numLoansMut := by
      simp only [fullArgs, List.append_assoc, List.take_append_of_le_length
        (by rw [List.length_take_of_le hlen_pre_le]; exact hnl_le)]
      exact List.take_take.trans (by simp [Nat.min_eq_left hnl_le])
    have hdrop_full : fullArgs.drop A.numLoansMut =
        (remVals.drop A.numLoansMut).take (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length ++
          dv_child :: (remVals.drop A.numLoansMut).drop (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length := by
      let n₁ := A.numLoansMut
      let n₂ := (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length
      change (remVals.take preMutSlots.length ++ [dv_child] ++ remVals.drop preMutSlots.length).drop n₁ =
        (remVals.drop n₁).take n₂ ++ dv_child :: (remVals.drop n₁).drop n₂
      have hlen_t : (remVals.take preMutSlots.length).length = n₁ + n₂ := by
        rw [List.length_take_of_le hlen_pre_le, hlen_pre_eq]
      rw [List.append_assoc, List.drop_append, hlen_t, Nat.sub_eq_zero_of_le (Nat.le_add_right n₁ n₂),
        List.drop_zero, List.drop_take, List.drop_drop, hlen_pre_eq, Nat.add_sub_cancel_left]
      rfl
    have hpmut_split := absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
      (ps₀ := pre) (ps₁ := suf)
      (hvs₀ := (remVals.drop A.numLoansMut).take (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length)
      (hvs₁ := (remVals.drop A.numLoansMut).drop (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length)
      (List.length_take_of_le (by
        rw [List.length_drop, hlen_rem, RegionAbs.numInSlots_eq]
        dsimp only [A']; rw [List.filterMap_append, List.length_append]
        have hnl : A'.numLoansMut = A.numLoansMut := rfl
        rw [hnl]; omega))
    rw [List.take_append_drop] at hpmut_split
    have hpmut_full := absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
      (ps₀ := pre) (ps₁ := [.projLoans σ τ' R'] ++ suf)
      (hvs₀ := (remVals.drop A.numLoansMut).take (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length)
      (hvs₁ := dv_child :: (remVals.drop A.numLoansMut).drop (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length)
      (List.length_take_of_le (by
        rw [List.length_drop, hlen_rem, RegionAbs.numInSlots_eq]
        dsimp only [A']; rw [List.filterMap_append, List.length_append]
        have hnl : A'.numLoansMut = A.numLoansMut := rfl
        rw [hnl]; omega))
    have hpsi_eq : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
        projShrAtom γt S_sym σ τ' R' ∗ absProjShrInputs γt S_sym (pre ++ suf) := by
      rw [hprojs, List.append_assoc]
      exact (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
        ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
          (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)))
    irevert Hwp; rw [hwrap_eq]; iintro Hwp
    have hmut_eq : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A') (remVals.take A'.numLoansMut) =
        absMutLoanInputs γt L (regionAbsLoanMutTys A) (fullArgs.take A.numLoansMut) := by
      change absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A) (remVals.take A.numLoansMut) = _
      rw [htake_full]
    irevert Hmut; rw [hmut_eq]; iintro Hmut0
    ihave Hmut_atom := hres_mut $$ Hres_m
    have hnl_eq : A'.numLoansMut = A.numLoansMut := rfl
    irevert Hpmut'; rw [hnl_eq]; iintro Hpmut'
    icases hpmut_split.mp $$ Hpmut' with ⟨Hpm_pre, Hpm_suf⟩
    ihave Hpmut0 : absProjMutInputs (GF := GF) γt S_sym A.projs (fullArgs.drop A.numLoansMut) $$
        [Hpm_pre Hmut_atom Hpm_suf]
    · rw [hdrop_full, hprojs, List.append_assoc]
      iapply hpmut_full.mpr
      isplitl [Hpm_pre]; · iexact Hpm_pre
      dsimp only [List.singleton_append, absProjMutInputs]; rw [hgb]; dsimp only
      iframe Hmut_atom Hpm_suf
    ihave Hshr_atom := hres_shr $$ Hres_s
    ihave Hpsi0 : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hshr_atom Hpsi']
    · iapply hpsi_eq.mpr; iframe Hshr_atom Hpsi'
    imod Hfun $$ %fullArgs %Φ_panic %Ψ %ls_in %⟨hlen_full, hnd_in, hcov_in⟩
      Hwp Hmut0 Hpmut0 Hpm Hshr Hraw Hpsh Hpsi0 with
      ⟨%retHVs, %ls_out, ⟨%hret, %hnodup_out, %hcov_out⟩, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact ⟨by rw [hnout_eq]; exact hret, hnodup_out, hcov_out⟩
    iframe HΨ Hshr_out
    have hnb_eq : A'.numBorrowsMut = A.numBorrowsMut := rfl
    have hbm_eq : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    isplitl [Hkp]
    · dsimp only [A'] at hkp_eq ⊢
      rw [hnb_eq, hbm_eq, absMutBorrowOutputsWithKP_congr_projs hkp_eq]; iexact Hkp
    isplitl [Hpout]
    · have hpout_eq : ∀ (pre suf : List LLBCSharp.AbsProj) (hvs : List DataVal),
          absProjMutOutputs (GF := GF) γt S_sym (pre ++ [.projLoans σ τ' R'] ++ suf) hvs =
          absProjMutOutputs γt S_sym (pre ++ suf) hvs := by
        intro pre suf hvs
        induction pre generalizing hvs with
        | nil => rfl
        | cons q qs ih =>
          cases q with
          | projLoans _ _ _ | keyPres _ _ _
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih hvs
          | projBorrows s t r =>
            dsimp only [List.cons_append, absProjMutOutputs]
            cases giveBackDataTy? r t with
            | none => exact ih hvs
            | some _ => cases hvs with
              | nil => rfl
              | cons hv hvs' => dsimp only; rw [ih hvs']
      rw [hnb_eq, hprojs, hpout_eq]; iexact Hpout
    · have hpso_iff : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊣⊢
          absProjShrOutputs γt S_sym (pre ++ suf) := by
        rw [hprojs, List.append_assoc]
        exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
            pre ([.projLoans σ τ' R'] ++ suf)).trans
          ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
            (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)
      iapply hpso_iff.mp $$ Hpso

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutInputs_insert_empty {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : LLBCSharp.SymId} {τ' : LLBCSharp.Ty} {R' : List LLBCSharp.RegionVar}
    (hnone : giveBackDataTy? R' τ' = none) :
    ∀ (pre suf : List LLBCSharp.AbsProj) (hvs : List DataVal),
      absProjMutInputs (GF := GF) γt S_sym (pre ++ [.projLoans σ τ' R'] ++ suf) hvs =
      absProjMutInputs γt S_sym (pre ++ suf) hvs
  | [], suf, hvs => by dsimp only [List.nil_append, List.singleton_append, absProjMutInputs]; rw [hnone]
  | .projBorrows _ _ _ :: qs, suf, hvs =>
    absProjMutInputs_insert_empty hnone qs suf hvs
  | .keyPres _ _ _ :: qs, suf, hvs =>
    absProjMutInputs_insert_empty hnone qs suf hvs
  | .pendingProjLoans _ _ _ :: qs, suf, hvs
  | .pendingProjBorrows _ _ _ :: qs, suf, hvs =>
    absProjMutInputs_insert_empty hnone qs suf hvs
  | .projLoans s t r :: qs, suf, hvs => by
    dsimp only [List.cons_append, absProjMutInputs]
    cases giveBackDataTy? r t with
    | none => dsimp only; exact absProjMutInputs_insert_empty hnone qs suf hvs
    | some _ =>
      dsimp only
      cases hvs with
      | nil => rfl
      | cons hv hvs' => dsimp only; rw [absProjMutInputs_insert_empty hnone qs suf hvs']

/-- Release one empty-giveback `projLoans σ τ' R'` slot from `A.projs = pre ++ [.projLoans σ τ' R'] ++ suf`
    (when `giveBackDataTy? R' τ' = none`), leaving `v_back` untouched and parking
    `ResShr ⊢ projShrAtom γt S_sym σ τ' R'` in `projShrHeld`. -/
theorem InterpAbs.releaseProjEmpty {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    {pre suf : List LLBCSharp.AbsProj} {σ : LLBCSharp.SymId} {τ' : LLBCSharp.Ty}
    {R' : List LLBCSharp.RegionVar} {ResShr : IProp GF}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = none)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R') :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym { A with projs := pre ++ suf }
        v_back q_req rawHeld iprop(ResShr ∗ projShrHeld) projMutHeld f_out := by
  let A' : RegionAbs := { A with projs := pre ++ suf }
  have hnin : A'.numInSlots = A.numInSlots := by
    rw [RegionAbs.numInSlots_eq, RegionAbs.numInSlots_eq, ← regionAbsLoanMutTys_length,
      ← regionAbsLoanMutTys_length]
    have hmut_eq : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
    rw [hmut_eq]
    dsimp only [A']; rw [hprojs]
    simp only [List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?,
      hgb, Option.map_none, List.filterMap_nil, List.append_nil]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    rw [RegionAbs.numOutSlots_eq, RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length,
      ← regionAbsBorrowMutTys_length]
    have hbor_eq : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    rw [hbor_eq]
    dsimp only [A']; rw [hprojs]
    simp only [List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?,
      List.filterMap_nil, List.append_nil]
  have hkp_eq : ∀ p ∈ regionAbsBorrowMutTys A,
      absProjKeyPresFor? p.1 A'.projs = absProjKeyPresFor? p.1 A.projs := by
    intro p _; dsimp only [A']; rw [hprojs]
    suffices h : ∀ ps, absProjKeyPresFor? p.1 (ps ++ suf) =
        absProjKeyPresFor? p.1 (ps ++ [.projLoans σ τ' R'] ++ suf) from h pre
    intro ps
    induction ps with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | keyPres ℓ' _ _ =>
        dsimp only [List.cons_append, List.append_assoc, absProjKeyPresFor?]
        split
        · rfl
        · exact ih
      | projLoans _ _ _ | projBorrows _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih
  dsimp only [InterpAbs]
  rw [hnin, hnout]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw ⟨Hres_s, Hpsh⟩ Hpsi'
    ihave Hshr_atom := hres_shr $$ Hres_s
    have hpsi_eq : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
        projShrAtom γt S_sym σ τ' R' ∗ absProjShrInputs γt S_sym (pre ++ suf) := by
      rw [hprojs, List.append_assoc]
      exact (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
        ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
          (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)))
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hshr_atom Hpsi']
    · iapply hpsi_eq.mpr; iframe Hshr_atom Hpsi'
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    · have hpso_iff : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊣⊢
          absProjShrOutputs γt S_sym (pre ++ suf) := by
        rw [hprojs, List.append_assoc]
        exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
          ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
            (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)
      iapply hpso_iff.mp $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut' Hpm Hshr Hraw ⟨Hres_s, Hpsh⟩ Hpsi'
    have hmut_eq : regionAbsLoanMutTys { A with projs := pre ++ suf } = regionAbsLoanMutTys A := rfl
    have hnl_eq : ({ A with projs := pre ++ suf } : RegionAbs).numLoansMut = A.numLoansMut := rfl
    irevert Hmut
    rw [hmut_eq, hnl_eq]
    iintro Hmut
    irevert Hpmut'
    rw [← absProjMutInputs_insert_empty hgb, ← hprojs]
    iintro Hpmut
    ihave Hshr_atom := hres_shr $$ Hres_s
    have hpsi_eq : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
        projShrAtom γt S_sym σ τ' R' ∗ absProjShrInputs γt S_sym (pre ++ suf) := by
      rw [hprojs, List.append_assoc]
      exact (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
        ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
          (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)))
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hshr_atom Hpsi']
    · iapply hpsi_eq.mpr; iframe Hshr_atom Hpsi'
    imod Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi with
      ⟨%retHVs, %ls_out, %hout, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hshr_out
    have hbor_eq : regionAbsBorrowMutTys { A with projs := pre ++ suf } = regionAbsBorrowMutTys A := rfl
    have hnb_eq : ({ A with projs := pre ++ suf } : RegionAbs).numBorrowsMut = A.numBorrowsMut := rfl
    isplitl [Hkp]
    · dsimp only [A'] at hkp_eq ⊢
      rw [hbor_eq, hnb_eq, absMutBorrowOutputsWithKP_congr_projs hkp_eq]; iexact Hkp
    isplitl [Hpout]
    · have hpout_eq : ∀ (pre suf : List LLBCSharp.AbsProj) (hvs : List DataVal),
          absProjMutOutputs (GF := GF) γt S_sym (pre ++ [.projLoans σ τ' R'] ++ suf) hvs =
          absProjMutOutputs γt S_sym (pre ++ suf) hvs := by
        intro pre suf hvs
        induction pre generalizing hvs with
        | nil => rfl
        | cons q qs ih =>
          cases q with
          | projLoans _ _ _ | keyPres _ _ _
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih hvs
          | projBorrows s t r =>
            dsimp only [List.cons_append, absProjMutOutputs]
            cases giveBackDataTy? r t with
            | none => exact ih hvs
            | some _ => cases hvs with
              | nil => rfl
              | cons hv hvs' => dsimp only; rw [ih hvs']
      rw [hnb_eq, hprojs, hpout_eq]; iexact Hpout
    · have hpso_iff : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊣⊢
          absProjShrOutputs γt S_sym (pre ++ suf) := by
        rw [hprojs, List.append_assoc]
        exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
            pre ([.projLoans σ τ' R'] ++ suf)).trans
          ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
            (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)
      iapply hpso_iff.mp $$ Hpso

theorem OwnAbsEntry.releaseProj {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    {pre suf : List LLBCSharp.AbsProj} {σ : LLBCSharp.SymId} {τ' : LLBCSharp.Ty}
    {R' : List LLBCSharp.RegionVar} {dty : DataTy} {link : ProjReleaseLink}
    {dv_child : DataVal} {ResShr ResMut : IProp GF} {backAnc : BackClosure Eff}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = some dty)
    (hlink_before : link.inSlotsBefore = A.inSlotData)
    (hlink_after : link.inSlotsAfter = ({ A with projs := pre ++ suf }).inSlotData)
    (hlink_ancSlot : link.ancSlot = .symProj σ R')
    (hlink_dty : link.dty = dty)
    (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R'))
    (hnd : ({ A with projs := pre ++ suf }.inSlotData).Nodup)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R')
    (hres_mut : ResMut ⊢ projMutAtom γt S_sym σ τ' R' dv_child)
    (hback : ρ.getBack A.absId = some (wrapBackSlot link dv_child backAnc)) :
    (∀ B : BackClosure Eff, B = backAnc →
      ResShr -∗ ResMut -∗
        OwnAbsEntry γt M L S S_sym (ρ.setBack A.absId backAnc) q_req f_out A -∗
        OwnAbsEntry γt M L S S_sym ρ q_req f_out { A with projs := pre ++ suf }) := by
  intro _ _
  dsimp only [OwnAbsEntry]
  iintro Hrs Hrm ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  have hvb : v_back = backAnc := by
    rw [SemEnv.getBack_setBack] at hlook; simp only [↓reduceIte] at hlook; cases hlook; rfl
  subst v_back
  isplitl []; · iexact Hag
  iexists (wrapBackSlot link dv_child backAnc), rawHeld,
    iprop(ResShr ∗ projShrHeld), iprop(ResMut ∗ projMutHeld)
  isplitl []
  · ipureintro; refine ⟨hback, fun ℓ hs => ?_⟩
    exact hq ℓ hs
  iframe Hraw Hrs Hpsh Hrm Hpmh
  iapply (InterpAbs.releaseProj hprojs hgb hlink_before hlink_after hlink_ancSlot hlink_dty
    huniqSlot hnd hres_shr hres_mut) $$ Hinterp

/-- Simpler `OwnAbsEntry.releaseProj` when the outer `ρ'` already satisfies `ρ'.getBack A.absId = some (wrapBackSlot ...)`
    via `OwnAbsEntry.congr_env` composition. -/
theorem OwnAbsEntry.releaseProj' {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    {pre suf : List LLBCSharp.AbsProj} {σ : LLBCSharp.SymId} {τ' : LLBCSharp.Ty}
    {R' : List LLBCSharp.RegionVar} {dty : DataTy} {link : ProjReleaseLink}
    {dv_child : DataVal} {ResShr ResMut : IProp GF} {backAnc : BackClosure Eff}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = some dty)
    (hlink_before : link.inSlotsBefore = A.inSlotData)
    (hlink_after : link.inSlotsAfter = ({ A with projs := pre ++ suf }).inSlotData)
    (hlink_ancSlot : link.ancSlot = .symProj σ R')
    (hlink_dty : link.dty = dty)
    (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R'))
    (hnd : ({ A with projs := pre ++ suf }.inSlotData).Nodup)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R')
    (hres_mut : ResMut ⊢ projMutAtom γt S_sym σ τ' R' dv_child)
    (hback_old : ρ.getBack A.absId = some backAnc)
    (hback_new : ρ'.getBack A.absId = some (wrapBackSlot link dv_child backAnc)) :
    ResShr -∗ ResMut -∗
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A -∗
      OwnAbsEntry γt M L S S_sym ρ' q_req f_out { A with projs := pre ++ suf } := by
  dsimp only [OwnAbsEntry]
  iintro Hrs Hrm ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  have hvb : v_back = backAnc := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  isplitl []; · iexact Hag
  iexists (wrapBackSlot link dv_child backAnc), rawHeld,
    iprop(ResShr ∗ projShrHeld), iprop(ResMut ∗ projMutHeld)
  isplitl []; · ipureintro; exact ⟨hback_new, hq⟩
  iframe Hraw Hrs Hpsh Hrm Hpmh
  iapply (InterpAbs.releaseProj hprojs hgb hlink_before hlink_after hlink_ancSlot hlink_dty
    huniqSlot hnd hres_shr hres_mut) $$ Hinterp

theorem OwnAbsEntry.releaseProjEmpty {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    {pre suf : List LLBCSharp.AbsProj} {σ : LLBCSharp.SymId} {τ' : LLBCSharp.Ty}
    {R' : List LLBCSharp.RegionVar} {ResShr : IProp GF}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = none)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R') :
    ResShr -∗
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A -∗
      OwnAbsEntry γt M L S S_sym ρ q_req f_out { A with projs := pre ++ suf } := by
  dsimp only [OwnAbsEntry]
  iintro Hrs ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, iprop(ResShr ∗ projShrHeld), projMutHeld
  isplitl []; · ipureintro; exact ⟨hlook, hq⟩
  iframe Hraw Hrs Hpsh Hpmh
  iapply (InterpAbs.releaseProjEmpty hprojs hgb hres_shr) $$ Hinterp

/-- α-renaming `substSymB σ_new σ_old` on `InterpAbs` (assuming `S_sym'` maps renamed identifiers
    back to `S_sym`'s realizations and no `keyPres` entry aliases another). -/
theorem InterpAbs.substSymB {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    {σ_new σ_old : LLBCSharp.SymId}
    (hsym_eq : ∀ σ, A.containsProjsSym σ = Bool.true →
      S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym' (A.substSymB σ_new σ_old) v_back q_req rawHeld projShrHeld projMutHeld f_out := by
  have hmem_sym : ∀ p ∈ A.projs, p.isPending = Bool.false →
      S_sym' (if p.symId == σ_old then σ_new else p.symId) = S_sym p.symId :=
    fun p hp hnp => hsym_eq p.symId (by
      simp only [LLBCSharp.RegionAbs.containsProjsSym, List.any_eq_true]
      exact ⟨p, hp, (LLBCSharp.AbsProj.containsSym_iff_symId_of_not_pending hnp).mpr rfl⟩)
  have hmut := regionAbsLoanMutTys_substSymB σ_new σ_old A
  have hbor := regionAbsBorrowMutTys_substSymB σ_new σ_old A
  have hmut_len : (A.substSymB σ_new σ_old).numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length, hmut, regionAbsLoanMutTys_length]
  have hbor_len : (A.substSymB σ_new σ_old).numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length, hbor, regionAbsBorrowMutTys_length]
  have hnin := RegionAbs.numInSlots_substSymB σ_new σ_old A
  have hnout := RegionAbs.numOutSlots_substSymB σ_new σ_old A
  dsimp only [InterpAbs]
  rw [hmut, hbor, hmut_len, hbor_len, hnin, hnout]
  iintro ⟨%hfout, Hboth⟩
  isplitl []
  · ipureintro; intro ℓ; rw [regionAbs_containsBorrowShrRes_substSymB, hfout]
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi'
    have Hpsi_rev : absProjShrInputs (GF := GF) γt S_sym' (A.projs.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) ⊢
        absProjShrInputs γt S_sym A.projs := by
      suffices h : ∀ ps : List LLBCSharp.AbsProj,
          (∀ p ∈ ps, p.isPending = Bool.false →
            S_sym' (if p.symId == σ_old then σ_new else p.symId) = S_sym p.symId) →
          absProjShrInputs (GF := GF) γt S_sym' (ps.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) ⊢
            absProjShrInputs γt S_sym ps from
        h A.projs hmem_sym
      intro ps hm
      induction ps with
      | nil => exact .rfl
      | cons q qs ih =>
        have ih' := ih (fun p hp hnp => hm p (List.mem_cons_of_mem _ hp) hnp)
        cases q with
        | projLoans σ τ R =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjShrInputs, projShrAtom]
          have hS := hm (.projLoans σ τ R) List.mem_cons_self rfl
          dsimp only [LLBCSharp.AbsProj.symId] at hS
          by_cases hσ : σ = σ_old
          · subst hσ
            simp only [beq_self_eq_true, ↓reduceIte] at hS ⊢
            rw [hS]; exact BI.sep_mono .rfl ih'
          · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte] at hS ⊢
            rw [hS]; exact BI.sep_mono .rfl ih'
        | projBorrows σ τ R =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjShrInputs]; exact ih'
        | keyPres ℓ σ τ =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjShrInputs]; exact ih'
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjShrInputs]; exact ih'
    irevert Hpsi'; simp only [LLBCSharp.RegionAbs.substSymB]; iintro Hpsi'
    ihave Hpsi := Hpsi_rev $$ Hpsi'
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    · iapply (absProjShrOutputs_substSymB fun σ τ R hm => hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut' Hpm Hshr Hraw Hpsh Hpsi'
    have Hpsi_rev : absProjShrInputs (GF := GF) γt S_sym' (A.projs.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) ⊢
        absProjShrInputs γt S_sym A.projs := by
      suffices h : ∀ ps : List LLBCSharp.AbsProj,
          (∀ p ∈ ps, p.isPending = Bool.false →
            S_sym' (if p.symId == σ_old then σ_new else p.symId) = S_sym p.symId) →
          absProjShrInputs (GF := GF) γt S_sym' (ps.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) ⊢
            absProjShrInputs γt S_sym ps from
        h A.projs hmem_sym
      intro ps hm
      induction ps with
      | nil => exact .rfl
      | cons q qs ih =>
        have ih' := ih (fun p hp hnp => hm p (List.mem_cons_of_mem _ hp) hnp)
        cases q with
        | projLoans σ τ R =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjShrInputs, projShrAtom]
          have hS := hm (.projLoans σ τ R) List.mem_cons_self rfl
          dsimp only [LLBCSharp.AbsProj.symId] at hS
          by_cases hσ : σ = σ_old
          · subst hσ
            simp only [beq_self_eq_true, ↓reduceIte] at hS ⊢
            rw [hS]; exact BI.sep_mono .rfl ih'
          · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte] at hS ⊢
            rw [hS]; exact BI.sep_mono .rfl ih'
        | projBorrows σ τ R =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjShrInputs]; exact ih'
        | keyPres ℓ σ τ =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjShrInputs]; exact ih'
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjShrInputs]; exact ih'
    have Hpmut_rev : ∀ hvs,
        absProjMutInputs (GF := GF) γt S_sym' (A.projs.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) hvs ⊢
          absProjMutInputs γt S_sym A.projs hvs := by
      intro hvs
      suffices h : ∀ (ps : List LLBCSharp.AbsProj) (hvs : List DataVal),
          (∀ p ∈ ps, p.isPending = Bool.false →
            S_sym' (if p.symId == σ_old then σ_new else p.symId) = S_sym p.symId) →
          absProjMutInputs (GF := GF) γt S_sym' (ps.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) hvs ⊢
            absProjMutInputs γt S_sym ps hvs from
        h A.projs hvs hmem_sym
      intro ps hvs hm
      induction ps generalizing hvs with
      | nil => cases hvs <;> exact .rfl
      | cons q qs ih =>
        have ih' : ∀ hvs', absProjMutInputs (GF := GF) γt S_sym' (qs.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) hvs' ⊢
            absProjMutInputs γt S_sym qs hvs' := fun hvs' =>
          ih hvs' (fun p hp hnp => hm p (List.mem_cons_of_mem _ hp) hnp)
        cases q with
        | projLoans σ τ R =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjMutInputs]
          cases hgb : giveBackDataTy? R τ with
          | none => dsimp only; exact ih' hvs
          | some _ =>
            dsimp only
            cases hvs with
            | nil => exact BI.false_elim
            | cons hv hvs' =>
              dsimp only [projMutAtom]
              have hS := hm (.projLoans σ τ R) List.mem_cons_self rfl
              dsimp only [LLBCSharp.AbsProj.symId] at hS
              by_cases hσ : σ = σ_old
              · subst hσ
                simp only [beq_self_eq_true, ↓reduceIte] at hS ⊢
                rw [hS]; exact BI.sep_mono .rfl (ih' hvs')
              · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte] at hS ⊢
                rw [hS]; exact BI.sep_mono .rfl (ih' hvs')
        | projBorrows σ τ R =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjMutInputs]; exact ih' hvs
        | keyPres ℓ σ τ =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjMutInputs]; exact ih' hvs
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjMutInputs]; exact ih' hvs
    irevert Hpmut'; simp only [LLBCSharp.RegionAbs.substSymB]; iintro Hpmut'
    ihave Hpmut := Hpmut_rev _ $$ Hpmut'
    ihave Hpsi := Hpsi_rev $$ Hpsi'
    imod Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi with
      ⟨%retHVs, %ls_out, %hout, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hshr_out
    isplitl [Hkp]
    · have hkp_eq : absMutBorrowOutputsWithKP (GF := GF) γt L S_sym A.projs
            (regionAbsBorrowMutTys A) (retHVs.take A.numBorrowsMut) =
          absMutBorrowOutputsWithKP γt L S_sym' (A.projs.map (LLBCSharp.AbsProj.substSymB σ_new σ_old))
            (regionAbsBorrowMutTys A) (retHVs.take A.numBorrowsMut) := by
        suffices h : ∀ (slots : List (LLBCSharp.Loan × LLBCSharp.Ty)) (hvs : List DataVal),
            absMutBorrowOutputsWithKP (GF := GF) γt L S_sym A.projs slots hvs =
            absMutBorrowOutputsWithKP γt L S_sym' (A.projs.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) slots hvs from
          h _ _
        intro slots hvs
        induction slots generalizing hvs with
        | nil => cases hvs <;> rfl
        | cons s rest ihs =>
          cases hvs with
          | nil => rfl
          | cons hv hvs' =>
            dsimp only [absMutBorrowOutputsWithKP]
            rw [absProjKeyPresFor?_substSymB]
            cases hlook : absProjKeyPresFor? s.1 A.projs with
            | none => simp only [Option.map_none, ihs hvs']
            | some pair =>
              obtain ⟨σ_k, τ_k⟩ := pair
              simp only [Option.map_some]
              have hS := hmem_sym (.keyPres s.1 σ_k τ_k) (absProjKeyPresFor?_mem hlook) rfl
              dsimp only [LLBCSharp.AbsProj.symId] at hS
              by_cases hσ : σ_k = σ_old
              · subst hσ
                simp only [beq_self_eq_true, ↓reduceIte] at hS ⊢
                rw [hS, ihs hvs']
              · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte] at hS ⊢
                rw [hS, ihs hvs']
      rw [← hkp_eq]; iexact Hkp
    isplitl [Hpout]
    · iapply (absProjMutOutputs_substSymB fun σ τ R hm _ => hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpout
    · iapply (absProjShrOutputs_substSymB fun σ τ R hm => hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem lookupSlotDataVal_of_mem_nodup :
    ∀ {table : List ((SlotKey × DataTy) × DataVal)} {k : SlotKey × DataTy} {dv : DataVal},
      (table.map Prod.fst).Nodup →
      (k, dv) ∈ table →
      lookupSlotDataVal table k = dv
  | [], _, _, _, hm => by cases hm
  | (q, w) :: rest, k, dv, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp only [lookupSlotDataVal, List.findSome?_cons]
    by_cases hqk : q = k
    · subst hqk
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hm with heq | hm_rest
      · cases heq; rfl
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(q, dv), hm_rest, rfl⟩)
    · have hbf : (q == k) = Bool.false := beq_false_of_ne hqk
      rw [hbf]
      rcases List.mem_cons.mp hm with heq | hm_rest
      · cases heq; exact absurd rfl hqk
      · exact lookupSlotDataVal_of_mem_nodup hnd.2 hm_rest

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrOutputs_flatMap_eq_of_projLoans_only {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {f : LLBCSharp.AbsProj → List LLBCSharp.AbsProj}
    {ps : List LLBCSharp.AbsProj}
    (hloans : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
      ∀ q ∈ f (.projLoans σ τ R), q.isProjBorrows = Bool.false)
    (hpb : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
      f (.projBorrows σ τ R) = [.projBorrows σ τ R] ∧ S₁ σ = S₀ σ)
    (hkp : ∀ ℓ σ τ, LLBCSharp.AbsProj.keyPres ℓ σ τ ∈ ps →
      f (.keyPres ℓ σ τ) = [.keyPres ℓ σ τ])
    (hpending : ∀ p ∈ ps, p.isPending = Bool.true → f p = [p] := by
      intro p _ hp
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact rfl
      | projLoans _ _ _ | projBorrows _ _ _ | keyPres _ _ _ =>
        dsimp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans,
          LLBCSharp.AbsProj.isPendingProjBorrows] at hp
        cases hp) :
    absProjShrOutputs (GF := GF) γt S₀ ps = absProjShrOutputs γt S₁ (ps.flatMap f) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih
      (fun s t r hm => hloans s t r (List.mem_cons_of_mem _ hm))
      (fun s t r hm => hpb s t r (List.mem_cons_of_mem _ hm))
      (fun l s t hm => hkp l s t (List.mem_cons_of_mem _ hm))
      (fun q hq hp => hpending q (List.mem_cons_of_mem _ hq) hp)
    cases p with
    | projBorrows σ τ R =>
      obtain ⟨hf, hS⟩ := hpb σ τ R List.mem_cons_self
      rw [List.flatMap_cons, hf, List.singleton_append]
      dsimp only [absProjShrOutputs]
      rw [projShrAtom_congr_symCtx hS, ih']
    | keyPres ℓ σ τ =>
      rw [List.flatMap_cons, hkp ℓ σ τ List.mem_cons_self, List.singleton_append]
      exact ih'
    | pendingProjLoans ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjLoans ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      exact ih'
    | pendingProjBorrows ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjBorrows ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      exact ih'
    | projLoans σ τ R =>
      have hno := hloans σ τ R List.mem_cons_self
      rw [List.flatMap_cons]
      have heq_f : absProjShrOutputs (GF := GF) γt S₁ (f (.projLoans σ τ R) ++ ps.flatMap f) =
          absProjShrOutputs γt S₁ (ps.flatMap f) := by
        generalize f (.projLoans σ τ R) = qs at hno
        induction qs with
        | nil => rfl
        | cons q qs ihq =>
          cases q with
          | projBorrows _ _ _ => simp [LLBCSharp.AbsProj.isProjBorrows] at hno
          | projLoans _ _ _ | keyPres _ _ _
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            exact ihq (fun u hu => hno u (List.mem_cons_of_mem _ hu))
      rw [heq_f]; exact ih'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutOutputs_flatMap_eq_of_projLoans_only {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {f : LLBCSharp.AbsProj → List LLBCSharp.AbsProj}
    {ps : List LLBCSharp.AbsProj} {hvs : List DataVal}
    (hloans : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
      ∀ q ∈ f (.projLoans σ τ R), q.isProjBorrows = Bool.false)
    (hpb : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
      f (.projBorrows σ τ R) = [.projBorrows σ τ R] ∧ S₁ σ = S₀ σ)
    (hkp : ∀ ℓ σ τ, LLBCSharp.AbsProj.keyPres ℓ σ τ ∈ ps →
      f (.keyPres ℓ σ τ) = [.keyPres ℓ σ τ])
    (hpending : ∀ p ∈ ps, p.isPending = Bool.true → f p = [p] := by
      intro p _ hp
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact rfl
      | projLoans _ _ _ | projBorrows _ _ _ | keyPres _ _ _ =>
        dsimp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans,
          LLBCSharp.AbsProj.isPendingProjBorrows] at hp
        cases hp) :
    absProjMutOutputs (GF := GF) γt S₀ ps hvs = absProjMutOutputs γt S₁ (ps.flatMap f) hvs := by
  induction ps generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    have ih' : ∀ hvs', absProjMutOutputs (GF := GF) γt S₀ ps hvs' =
        absProjMutOutputs γt S₁ (ps.flatMap f) hvs' := fun hvs' => ih
      (fun s t r hm => hloans s t r (List.mem_cons_of_mem _ hm))
      (fun s t r hm => hpb s t r (List.mem_cons_of_mem _ hm))
      (fun l s t hm => hkp l s t (List.mem_cons_of_mem _ hm))
      (fun q hq hp => hpending q (List.mem_cons_of_mem _ hq) hp)
    cases p with
    | projBorrows σ τ R =>
      obtain ⟨hf, hS⟩ := hpb σ τ R List.mem_cons_self
      rw [List.flatMap_cons, hf, List.singleton_append]
      dsimp only [absProjMutOutputs]
      cases hgb : giveBackDataTy? R τ with
      | none => dsimp only; exact ih' hvs
      | some _ =>
        dsimp only
        cases hvs with
        | nil => rfl
        | cons hv hvs' => dsimp only [projMutAtom]; rw [hS, ih' hvs']
    | keyPres ℓ σ τ =>
      rw [List.flatMap_cons, hkp ℓ σ τ List.mem_cons_self, List.singleton_append]
      exact ih' hvs
    | pendingProjLoans ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjLoans ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      exact ih' hvs
    | pendingProjBorrows ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjBorrows ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      exact ih' hvs
    | projLoans σ τ R =>
      have hno := hloans σ τ R List.mem_cons_self
      rw [List.flatMap_cons]
      have heq_f : absProjMutOutputs (GF := GF) γt S₁ (f (.projLoans σ τ R) ++ ps.flatMap f) hvs =
          absProjMutOutputs γt S₁ (ps.flatMap f) hvs := by
        generalize f (.projLoans σ τ R) = qs at hno
        induction qs with
        | nil => rfl
        | cons q qs ihq =>
          cases q with
          | projBorrows _ _ _ => simp [LLBCSharp.AbsProj.isProjBorrows] at hno
          | projLoans _ _ _ | keyPres _ _ _
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            exact ihq (fun u hu => hno u (List.mem_cons_of_mem _ hu))
      rw [heq_f]; exact ih' hvs

theorem filterMap_projBorrows_flatMap_eq_of_projLoans_only
    {f : LLBCSharp.AbsProj → List LLBCSharp.AbsProj}
    {ps : List LLBCSharp.AbsProj}
    (hloans : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
      ∀ q ∈ f (.projLoans σ τ R), q.isProjBorrows = Bool.false)
    (hpb : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
      f (.projBorrows σ τ R) = [.projBorrows σ τ R])
    (hkp : ∀ ℓ σ τ, LLBCSharp.AbsProj.keyPres ℓ σ τ ∈ ps →
      f (.keyPres ℓ σ τ) = [.keyPres ℓ σ τ])
    (hpending : ∀ p ∈ ps, p.isPending = Bool.true → f p = [p] := by
      intro p _ hp
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact rfl
      | projLoans _ _ _ | projBorrows _ _ _ | keyPres _ _ _ =>
        dsimp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans,
          LLBCSharp.AbsProj.isPendingProjBorrows] at hp
        cases hp) :
    (ps.flatMap f).filterMap LLBCSharp.AbsProj.projBorrowsSlotData? =
      ps.filterMap LLBCSharp.AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih
      (fun s t r hm => hloans s t r (List.mem_cons_of_mem _ hm))
      (fun s t r hm => hpb s t r (List.mem_cons_of_mem _ hm))
      (fun l s t hm => hkp l s t (List.mem_cons_of_mem _ hm))
      (fun q hq hp => hpending q (List.mem_cons_of_mem _ hq) hp)
    cases p with
    | projBorrows σ τ R =>
      rw [List.flatMap_cons, hpb σ τ R List.mem_cons_self, List.singleton_append]
      simp only [List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?]
      cases hgb : giveBackDataTy? R τ with
      | none => simp only [Option.map_none]; exact ih'
      | some _ => simp only [Option.map_some, ih']
    | keyPres ℓ σ τ =>
      rw [List.flatMap_cons, hkp ℓ σ τ List.mem_cons_self, List.singleton_append]
      rw [List.filterMap_cons]; dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?]
      exact ih'
    | pendingProjLoans ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjLoans ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      rw [List.filterMap_cons]; dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?]
      exact ih'
    | pendingProjBorrows ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjBorrows ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      rw [List.filterMap_cons]; dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?]
      exact ih'
    | projLoans σ τ R =>
      have hno := hloans σ τ R List.mem_cons_self
      rw [List.flatMap_cons, List.filterMap_append]
      have heq : (f (.projLoans σ τ R)).filterMap LLBCSharp.AbsProj.projBorrowsSlotData? = [] := by
        generalize f (.projLoans σ τ R) = qs at hno
        induction qs with
        | nil => rfl
        | cons q qs ihq =>
          cases q with
          | projBorrows _ _ _ => simp [LLBCSharp.AbsProj.isProjBorrows] at hno
          | projLoans _ _ _ | keyPres _ _ _
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            rw [List.filterMap_cons]; dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?]
            exact ihq (fun u hu => hno u (List.mem_cons_of_mem _ hu))
      rw [heq, List.nil_append, List.filterMap_cons]; dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?]
      exact ih'

theorem absProjKeyPresFor?_flatMap_eq_of_projLoans_only
    {f : LLBCSharp.AbsProj → List LLBCSharp.AbsProj}
    {ps : List LLBCSharp.AbsProj} (ℓ : LLBCSharp.Loan)
    (hloans : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
      ∀ q ∈ f (.projLoans σ τ R), q.isKeyPres = Bool.false)
    (hpb : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
      f (.projBorrows σ τ R) = [.projBorrows σ τ R])
    (hkp : ∀ ℓ' σ τ, LLBCSharp.AbsProj.keyPres ℓ' σ τ ∈ ps →
      f (.keyPres ℓ' σ τ) = [.keyPres ℓ' σ τ])
    (hpending : ∀ p ∈ ps, p.isPending = Bool.true → f p = [p] := by
      intro p _ hp
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact rfl
      | projLoans _ _ _ | projBorrows _ _ _ | keyPres _ _ _ =>
        dsimp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans,
          LLBCSharp.AbsProj.isPendingProjBorrows] at hp
        cases hp) :
    absProjKeyPresFor? ℓ (ps.flatMap f) = absProjKeyPresFor? ℓ ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih
      (fun s t r hm => hloans s t r (List.mem_cons_of_mem _ hm))
      (fun s t r hm => hpb s t r (List.mem_cons_of_mem _ hm))
      (fun l s t hm => hkp l s t (List.mem_cons_of_mem _ hm))
      (fun q hq hp => hpending q (List.mem_cons_of_mem _ hq) hp)
    cases p with
    | keyPres ℓ' σ τ =>
      rw [List.flatMap_cons, hkp ℓ' σ τ List.mem_cons_self, List.singleton_append]
      dsimp only [absProjKeyPresFor?]
      split
      · rfl
      · exact ih'
    | projBorrows σ τ R =>
      rw [List.flatMap_cons, hpb σ τ R List.mem_cons_self, List.singleton_append]
      exact ih'
    | pendingProjLoans ℓ' τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjLoans ℓ' τ R) List.mem_cons_self rfl, List.singleton_append]
      exact ih'
    | pendingProjBorrows ℓ' τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjBorrows ℓ' τ R) List.mem_cons_self rfl, List.singleton_append]
      exact ih'
    | projLoans σ τ R =>
      have hno := hloans σ τ R List.mem_cons_self
      rw [List.flatMap_cons]
      have heq : absProjKeyPresFor? ℓ (f (.projLoans σ τ R) ++ ps.flatMap f) =
          absProjKeyPresFor? ℓ (ps.flatMap f) := by
        generalize f (.projLoans σ τ R) = qs at hno
        induction qs with
        | nil => rfl
        | cons q qs ihq =>
          cases q with
          | keyPres _ _ _ => simp [LLBCSharp.AbsProj.isKeyPres] at hno
          | projLoans _ _ _ | projBorrows _ _ _
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            exact ihq (fun u hu => hno u (List.mem_cons_of_mem _ hu))
      rw [heq]; exact ih'

theorem nodup_map_fst_flatMap_single_of_filterMap_nodup
    {f : LLBCSharp.AbsProj → List ((SlotKey × DataTy) × DataVal)}
    {ps : List LLBCSharp.AbsProj}
    (hnd : (ps.filterMap LLBCSharp.AbsProj.projLoansSlotData?).Nodup)
    (hf : ∀ p ∈ ps, ∀ e ∈ f p, p.projLoansSlotData? = some e.1)
    (hlen : ∀ p ∈ ps, (f p).length ≤ 1) :
    ((ps.flatMap f).map Prod.fst).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    have hfp_len := hlen p List.mem_cons_self
    have ih' : ((ps.flatMap f).map Prod.fst).Nodup := ih
      (by
        dsimp only [List.filterMap_cons] at hnd
        cases hpslot : p.projLoansSlotData? with
        | none => simp only [hpslot] at hnd; exact hnd
        | some _ => simp only [hpslot] at hnd; exact (List.nodup_cons.mp hnd).2)
      (fun q hq e he => hf q (List.mem_cons_of_mem _ hq) e he)
      (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
    rw [List.flatMap_cons, List.map_append]
    cases hfp : f p with
    | nil => exact ih'
    | cons e es =>
      rw [hfp, List.length_cons] at hfp_len
      have hes : es = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (Nat.le_of_succ_le_succ hfp_len))
      subst hes
      have hslot := hf p List.mem_cons_self e (by simp [hfp])
      simp only [List.filterMap_cons, hslot, List.nodup_cons] at hnd
      refine List.nodup_cons.mpr ⟨fun hin => ?_, ih'⟩
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hin
      obtain ⟨q, hq, hqe⟩ := List.mem_flatMap.mp he'
      have hqslot := hf q (List.mem_cons_of_mem _ hq) e' hqe
      rw [heq] at hqslot
      exact hnd.1 (List.mem_filterMap.mpr ⟨q, hq, hqslot⟩)

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem EqUpToRegions.symShrLeafCount_eq {τ τ' : LLBCSharp.Ty}
    (h : LLBCSharp.EqUpToRegions τ τ') (v : LLBC.Val) :
    symShrLeafCount τ v = symShrLeafCount τ' v := by
  induction h generalizing v with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | ref _ _ _ | refMut _ _ _ =>
    cases v <;> rfl
  | pair _ _ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ => simp [symShrLeafCount, ih₀ v₀, ih₁ v₁]
    | _ => rfl
  | sum _ _ ih₀ ih₁ =>
    cases v with
    | left v₀ _ => exact ih₀ v₀
    | right v₁ _ => exact ih₁ v₁
    | _ => rfl

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem foldl_adtBack_isSome {name : LLBC.AdtName} {R : List LLBCSharp.RegionVar}
    (l : List (LLBC.RegionVar × Option LLBC.ModelTy)) (init : Option DataTy)
    (h : init.isSome = true) :
    (l.foldl (fun acc (p : LLBC.RegionVar × Option LLBC.ModelTy) =>
      match p.2 with
      | some m => if R.contains p.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
      | none => acc) init).isSome = true := by
  induction l generalizing init with
  | nil => exact h
  | cons hd tl ih =>
    apply ih
    rcases hd with ⟨ρ, bm⟩
    cases bm with
    | none => exact h
    | some m =>
      dsimp only
      split
      · cases init with
        | none => simp at h
        | some a => simp [combinePairBackTy]
      · exact h

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem foldl_adtBack_isSome_of_mem {name : LLBC.AdtName} {R : List LLBCSharp.RegionVar}
    {l : List (LLBC.RegionVar × Option LLBC.ModelTy)} {ρ : LLBC.RegionVar} {m : LLBC.ModelTy}
    (hmem : (ρ, some m) ∈ l) (hR : R.contains ρ = true) (init : Option DataTy) :
    (l.foldl (fun acc (p : LLBC.RegionVar × Option LLBC.ModelTy) =>
      match p.2 with
      | some m' => if R.contains p.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m')) else acc
      | none => acc) init).isSome = true := by
  induction l generalizing init with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · dsimp only [List.foldl]
      simp only [hR, ↓reduceIte]
      apply foldl_adtBack_isSome
      cases init <;> simp [combinePairBackTy]
    · exact ih htl _

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem combineAdtBackTys_eq_none_imp {R : List LLBCSharp.RegionVar} {s : LLBC.AdtSpec}
    (h : LLBCSharp.combineAdtBackTys R s = none) :
    (adtMutBackIdxs R s).isEmpty = true ∧ (LLBCSharp.giveBackDataTyList? R s.typeArgs).isNone = true := by
  have hnone : (List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
      match x.2 with
      | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy s.name m)) else acc
      | none => acc) none (s.regionArgs.zip s.regionBackModels)) = none ∧
      LLBCSharp.giveBackDataTyList? R s.typeArgs = none := by
    cases s with | mk name args szm1 model flags rs bms =>
    have h_defeq : combinePairBackTy (List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
        match x.2 with
        | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | none => acc) none (rs.zip bms)) (LLBCSharp.giveBackDataTyList? R args) = none := h
    cases h1 : List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
        match x.2 with
        | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | none => acc) none (rs.zip bms) with
    | some _ =>
      rw [h1] at h_defeq
      cases h2 : LLBCSharp.giveBackDataTyList? R args <;> simp [h2, combinePairBackTy] at h_defeq
    | none =>
      rw [h1] at h_defeq
      cases h2 : LLBCSharp.giveBackDataTyList? R args with
      | some _ => simp [h2, combinePairBackTy] at h_defeq
      | none => exact ⟨h1, h2⟩
  refine ⟨?_, by simp [hnone.2]⟩
  cases heq : adtMutBackIdxs R s with
  | nil => rfl
  | cons idx _ =>
    exfalso
    have hmem : idx ∈ adtMutBackIdxs R s := by rw [heq]; exact List.mem_cons_self
    simp only [adtMutBackIdxs, List.mem_filter, List.mem_range] at hmem
    rcases hmem with ⟨hlt, hcond⟩
    cases hrg : s.regionArgs[idx]? with
    | none => rw [hrg] at hcond; cases hcond
    | some ρ =>
      cases hbm : s.regionBackModels[idx]? with
      | none => rw [hrg, hbm] at hcond; cases hcond
      | some o =>
        cases o with
        | none => rw [hrg, hbm] at hcond; cases hcond
        | some m =>
          rw [hrg, hbm] at hcond
          dsimp only at hcond
          have hlt_bm : idx < s.regionBackModels.length := by
            cases Nat.lt_or_ge idx s.regionBackModels.length with
            | inl hlt' => exact hlt'
            | inr hge => rw [List.getElem?_eq_none hge] at hbm; cases hbm
          have hzip_len : idx < (s.regionArgs.zip s.regionBackModels).length := by simp [List.length_zip]; omega
          have hget : (s.regionArgs.zip s.regionBackModels)[idx] = (ρ, some m) := by
            simp [List.getElem_zip, (List.getElem?_eq_some_iff.mp hrg).2,
              (List.getElem?_eq_some_iff.mp hbm).2]
          have hmem_zip : (ρ, some m) ∈ s.regionArgs.zip s.regionBackModels := by
            rw [← hget]; exact List.getElem_mem hzip_len
          have hsome := foldl_adtBack_isSome_of_mem (name := s.name) hmem_zip hcond none
          rw [hnone.1] at hsome; cases hsome

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ProjResMut_unit_of_giveBackDataTy?_none {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar} {τ : LLBCSharp.Ty} (v : LLBC.Val)
    (h : giveBackDataTy? R τ = none) :
    (emp : IProp GF) ⊢ ProjResMut γt R τ v (.lit .unit) := by
  induction τ generalizing v with
  | bool | int | unit | rawPtr _ | unsafeCell _ =>
    dsimp only [ProjResMut]; iintro _; ipureintro; rfl
  | ref ρ τ =>
    dsimp only [ProjResMut]; iintro _; ipureintro; rfl
  | refMut ρ τ =>
    dsimp only [giveBackDataTy?] at h
    have hR : R.contains ρ = false := by
      cases hc : R.contains ρ <;> simp_all
    dsimp only [ProjResMut]; simp only [hR, Bool.false_eq_true, ↓reduceIte]; iintro _; ipureintro; trivial
  | pair τ₀ τ₁ ih₀ ih₁ =>
    dsimp only [giveBackDataTy?] at h
    have h01 : giveBackDataTy? R τ₀ = none ∧ giveBackDataTy? R τ₁ = none := by
      cases h0 : giveBackDataTy? R τ₀ <;> cases h1 : giveBackDataTy? R τ₁ <;>
        simp_all [combinePairBackTy]
    dsimp only [ProjResMut]; rw [h01.1, h01.2]; iintro _; ipureintro; rfl
  | sum τ₀ τ₁ =>
    dsimp only [ProjResMut]; rw [h]; iintro _; ipureintro; rfl
  | adt s =>
    dsimp only [giveBackDataTy?] at h
    obtain ⟨h1, h2⟩ := combineAdtBackTys_eq_none_imp h
    dsimp only [ProjResMut]; simp only [h1, h2, Bool.and_self, ↓reduceIte]
    iintro _; ipureintro; trivial

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem adtShrBackIdxs_isEmpty_of_not_containsAnyRegion {R : List LLBCSharp.RegionVar}
    {s : LLBC.AdtSpec} (h : (LLBCSharp.Ty.adt s).containsAnyRegion R = Bool.false) :
    (adtShrBackIdxs R s).isEmpty = Bool.true := by
  cases heq : adtShrBackIdxs R s with
  | nil => rfl
  | cons idx _ =>
    exfalso
    have hmem : idx ∈ adtShrBackIdxs R s := by rw [heq]; exact List.mem_cons_self
    simp only [adtShrBackIdxs, List.mem_filter, List.mem_range] at hmem
    rcases hmem with ⟨hlt, hcond⟩
    cases hrg : s.regionArgs[idx]? with
    | none => rw [hrg] at hcond; cases hcond
    | some ρ =>
      cases hbm : s.regionBackModels[idx]? with
      | none => rw [hrg, hbm] at hcond; cases hcond
      | some o =>
        cases o with
        | some _ => rw [hrg, hbm] at hcond; cases hcond
        | none =>
          rw [hrg, hbm] at hcond
          dsimp only at hcond
          have hρR : ρ ∈ R := List.contains_iff_mem.mp hcond
          have hρ_s : ρ ∈ s.regionArgs := by
            have := (List.getElem?_eq_some_iff.mp hrg).2
            rw [← this]; exact List.getElem_mem _
          have hc : (LLBCSharp.Ty.adt s).containsAnyRegion R = Bool.true := by
            simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_true]
            refine ⟨ρ, hρR, ?_⟩
            cases s with | mk name args szm1 model flags rs bms =>
            change rs.contains ρ || args.containsRegion ρ = true
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
            exact Or.inl hρ_s
          rw [hc] at h; cases h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjResShr_of_not_containsAnyRegion_own {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar} {τ τ' : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (hm : SymTyMatchesOwn τ v hv) (heq : LLBCSharp.EqUpToRegions τ' τ)
    (hnc : τ'.containsAnyRegion R = Bool.false) (shr : ShrList) :
    (emp : IProp GF) ⊢ ProjResShr γt R shr τ' v := by
  induction heq generalizing v hv shr with
  | bool | int | unit | rawPtr _ | unsafeCell _ | refMut _ _ _ =>
    dsimp only [ProjResShr]; iintro _; ipureintro; trivial
  | adt _ =>
    dsimp only [ProjResShr]; simp only [adtShrBackIdxs_isEmpty_of_not_containsAnyRegion hnc, ↓reduceIte]
    iintro _; ipureintro; trivial
  | @ref ρ ρ' τ_a τ_b _ =>
    have hR : R.contains ρ = Bool.false := by
      cases hRc : R.contains ρ with
      | false => rfl
      | true =>
        exfalso
        have hc : (LLBCSharp.Ty.ref ρ τ_a).containsAnyRegion R = Bool.true := by
          simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_true]
          refine ⟨ρ, List.contains_iff_mem.mp hRc, ?_⟩
          simp [LLBCSharp.Ty.containsRegion]
        rw [hc] at hnc; cases hnc
    dsimp only [ProjResShr]; simp only [hR, Bool.false_eq_true, ↓reduceIte]
    iintro _; ipureintro; trivial
  | @pair a₀ a₁ b₀ b₁ _ _ ih₀ ih₁ =>
    cases hm with | @pair _ _ v₀ v₁ hv₀ hv₁ hm₀ hm₁ =>
    have hnc01 : a₀.containsAnyRegion R = Bool.false ∧ a₁.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      constructor <;> intro ρ hρ <;> have h1 := hnc ρ hρ <;>
        simp [LLBCSharp.Ty.containsRegion] at h1 <;> simp [h1]
    dsimp only [ProjResShr]
    iintro _; isplitl []
    · exact (ih₀ hm₀ hnc01.1 _).trans .rfl
    · exact (ih₁ hm₁ hnc01.2 _).trans .rfl
  | @sum a₀ a₁ b₀ b₁ _ _ ih₀ ih₁ =>
    have hnc01 : a₀.containsAnyRegion R = Bool.false ∧ a₁.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      constructor <;> intro ρ hρ <;> have h1 := hnc ρ hρ <;>
        simp [LLBCSharp.Ty.containsRegion] at h1 <;> simp [h1]
    cases hm with
    | left hm₀ _ => dsimp only [ProjResShr]; exact ih₀ hm₀ hnc01.1 shr
    | right hm₁ _ => dsimp only [ProjResShr]; exact ih₁ hm₁ hnc01.2 shr

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjResShr_of_not_containsAnyRegion_shr {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar} {τ τ' : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (hm : SymTyMatchesShr τ v hv) (heq : LLBCSharp.EqUpToRegions τ' τ)
    (hnc : τ'.containsAnyRegion R = Bool.false) (shr : ShrList) :
    (emp : IProp GF) ⊢ ProjResShr γt R shr τ' v := by
  induction heq generalizing v hv shr with
  | bool | int | unit | rawPtr _ | unsafeCell _ | refMut _ _ _ =>
    dsimp only [ProjResShr]; iintro _; ipureintro; trivial
  | adt _ =>
    dsimp only [ProjResShr]; simp only [adtShrBackIdxs_isEmpty_of_not_containsAnyRegion hnc, ↓reduceIte]
    iintro _; ipureintro; trivial
  | @ref ρ ρ' τ_a τ_b _ =>
    have hR : R.contains ρ = Bool.false := by
      cases hRc : R.contains ρ with
      | false => rfl
      | true =>
        exfalso
        have hc : (LLBCSharp.Ty.ref ρ τ_a).containsAnyRegion R = Bool.true := by
          simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_true]
          refine ⟨ρ, List.contains_iff_mem.mp hRc, ?_⟩
          simp [LLBCSharp.Ty.containsRegion]
        rw [hc] at hnc; cases hnc
    dsimp only [ProjResShr]; simp only [hR, Bool.false_eq_true, ↓reduceIte]
    iintro _; ipureintro; trivial
  | @pair a₀ a₁ b₀ b₁ _ _ ih₀ ih₁ =>
    cases hm with | @pair _ _ v₀ v₁ hv₀ hv₁ hm₀ hm₁ =>
    have hnc01 : a₀.containsAnyRegion R = Bool.false ∧ a₁.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      constructor <;> intro ρ hρ <;> have h1 := hnc ρ hρ <;>
        simp [LLBCSharp.Ty.containsRegion] at h1 <;> simp [h1]
    dsimp only [ProjResShr]
    iintro _; isplitl []
    · exact (ih₀ hm₀ hnc01.1 _).trans .rfl
    · exact (ih₁ hm₁ hnc01.2 _).trans .rfl
  | @sum a₀ a₁ b₀ b₁ _ _ ih₀ ih₁ =>
    have hnc01 : a₀.containsAnyRegion R = Bool.false ∧ a₁.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      constructor <;> intro ρ hρ <;> have h1 := hnc ρ hρ <;>
        simp [LLBCSharp.Ty.containsRegion] at h1 <;> simp [h1]
    cases hm with
    | left hm₀ _ => dsimp only [ProjResShr]; exact ih₀ hm₀ hnc01.1 shr
    | right hm₁ _ => dsimp only [ProjResShr]; exact ih₁ hm₁ hnc01.2 shr

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem combineAdtBackTys_none_of_not_hasMutBorrowsIn (s s' : LLBC.AdtSpec)
    (R_all R' : List LLBCSharp.RegionVar)
    (hall : ∀ ρ ∈ s.allRegions, ρ ∈ R_all)
    (hmut : s.hasMutBorrowsIn R_all = Bool.false)
    (heqs : LLBC.AdtSpec.EqUpToRegions s' s) :
    LLBCSharp.combineAdtBackTys R' s' = none := by
  let M1 (l : LLBC.TyList) : Prop := ∀ l' R_all R', (∀ ρ ∈ l.allRegions, ρ ∈ R_all) →
    l.hasMutBorrowsIn R_all = Bool.false → LLBC.TyList.EqUpToRegions l' l →
    LLBCSharp.giveBackDataTyList? R' l' = none
  let M2 (s : LLBC.AdtSpec) : Prop := ∀ s' R_all R', (∀ ρ ∈ s.allRegions, ρ ∈ R_all) →
    s.hasMutBorrowsIn R_all = Bool.false → LLBC.AdtSpec.EqUpToRegions s' s →
    LLBCSharp.combineAdtBackTys R' s' = none
  let M3 (τ : LLBC.Ty) : Prop := ∀ τ' R_all R', (∀ ρ ∈ τ.allRegions, ρ ∈ R_all) →
    τ.hasMutBorrowsIn R_all = Bool.false → LLBC.Ty.EqUpToRegions τ' τ →
    LLBCSharp.giveBackDataTyLLBC? R' τ' = none
  refine @LLBC.AdtSpec.rec M1 M2 M3 ?nil ?cons ?mk ?bool ?int ?unit ?pair ?sum ?ref ?refMut ?rawPtr ?unsafeCell ?adt s s' R_all R' hall hmut heqs
  case nil => intro l' _ _ _ _ heq; cases heq; rfl
  case cons =>
    intro τ l ihτ ihl l' R_all R' hall' hmut' heq
    cases heq with | cons heqτ heql =>
    simp only [LLBC.TyList.allRegions, List.mem_append] at hall'
    simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at hmut'
    have h0 := ihτ _ _ R' (fun ρ h => hall' ρ (Or.inl h)) hmut'.1 heqτ
    have h1 := ihl _ _ R' (fun ρ h => hall' ρ (Or.inr h)) hmut'.2 heql
    simp [LLBCSharp.giveBackDataTyList?, h0, h1, combinePairBackTy]
  case mk =>
    intro name args szm1 model flags rs bms ih s'' R_all' R'' hall' hmut' heq
    rcases s'' with ⟨name', args', szm1', model', flags', rs', bms'⟩
    cases heq with | mk hlen heqa =>
    simp only [LLBC.AdtSpec.allRegions, List.mem_append] at hall'
    simp only [LLBC.AdtSpec.hasMutBorrowsIn, Bool.or_eq_false_iff, List.any_eq_false] at hmut'
    have ha := ih _ _ R'' (fun ρ h => hall' ρ (Or.inr h)) hmut'.2 heqa
    simp only [LLBCSharp.combineAdtBackTys]
    have hfold_none : ∀ (l : List (LLBC.RegionVar × Option LLBC.ModelTy)),
        (∀ p ∈ l, p.2.isSome = false) →
        List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
          match x.2 with
          | some m => if R''.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
          | none => acc) none l = none := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd tl ih_l =>
        have hbm : hd.2 = none := Option.not_isSome_iff_eq_none.mp (by simp [hl hd List.mem_cons_self])
        rw [List.foldl_cons, hbm]
        exact ih_l (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have hzip_none : ∀ p ∈ rs'.zip bms, p.2.isSome = false := by
      intro ⟨ρ', bm⟩ hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_zip] at hi
      simp only [List.getElem_zip] at hget
      have hlt_rs : i < rs.length := by omega
      have hlt_bm : i < bms.length := by omega
      have hmem_orig : (rs[i], bms[i]) ∈ rs.zip bms := by
        have hi0 : i < (rs.zip bms).length := by simp [List.length_zip]; omega
        have hg0 : (rs.zip bms)[i] = (rs[i], bms[i]) := by simp [List.getElem_zip]
        rw [← hg0]; exact List.getElem_mem hi0
      have h1 := hmut'.1 (rs[i], bms[i]) hmem_orig
      have hR : R_all'.contains rs[i] = true :=
        List.contains_iff_mem.mpr (hall' rs[i] (Or.inl (List.getElem_mem hlt_rs)))
      simp only [hR, Bool.true_and, Bool.not_eq_true] at h1
      have hbm_eq : bm = bms[i] := (Prod.mk.inj hget).2.symm
      rw [hbm_eq]; exact h1
    change combinePairBackTy (List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
        match x.2 with
        | some m => if R''.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | none => acc) none (rs'.zip bms)) (LLBCSharp.giveBackDataTyList? R'' args') = none
    rw [hfold_none _ hzip_none, ha]; rfl
  case bool => intro τ' _ _ _ _ heq; cases heq; rfl
  case int => intro τ' _ _ _ _ heq; cases heq; rfl
  case unit => intro τ' _ _ _ _ heq; cases heq; rfl
  case pair =>
    intro τ₀ τ₁ ih₀ ih₁ τ' R_all R' hall' hmut' heq
    cases heq with | pair heq₀ heq₁ =>
    simp only [LLBC.Ty.allRegions, List.mem_append] at hall'
    simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hmut'
    have h0 := ih₀ _ _ R' (fun ρ h => hall' ρ (Or.inl h)) hmut'.1 heq₀
    have h1 := ih₁ _ _ R' (fun ρ h => hall' ρ (Or.inr h)) hmut'.2 heq₁
    simp [LLBCSharp.giveBackDataTyLLBC?, h0, h1, combinePairBackTy]
  case sum =>
    intro τ₀ τ₁ ih₀ ih₁ τ' R_all R' hall' hmut' heq
    cases heq with | sum heq₀ heq₁ =>
    simp only [LLBC.Ty.allRegions, List.mem_append] at hall'
    simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hmut'
    have h0 := ih₀ _ _ R' (fun ρ h => hall' ρ (Or.inl h)) hmut'.1 heq₀
    have h1 := ih₁ _ _ R' (fun ρ h => hall' ρ (Or.inr h)) hmut'.2 heq₁
    simp [LLBCSharp.giveBackDataTyLLBC?, h0, h1]
  case ref => intro ρ τ _ τ' _ _ _ _ heq; cases heq; rfl
  case refMut =>
    intro ρ τ _ τ' R_all R' hall' hmut' heq
    have hρ_in : ρ ∈ (LLBC.Ty.refMut ρ τ).allRegions := by simp [LLBC.Ty.allRegions]
    have hR : R_all.contains ρ = true := List.contains_iff_mem.mpr (hall' ρ hρ_in)
    simp only [LLBC.Ty.hasMutBorrowsIn, hR, Bool.true_or] at hmut'; cases hmut'
  case rawPtr => intro τ _ τ' _ _ _ _ heq; cases heq; rfl
  case unsafeCell => intro τ _ τ' _ _ _ _ heq; cases heq; rfl
  case adt =>
    intro s ih τ' R_all R' hall' hmut' heq
    cases heq with | adt heqs' =>
    exact ih _ _ R' hall' hmut' heqs'

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem giveBackDataTy?_none_of_not_hasMutBorrowsIn_aux {τ τ' : LLBCSharp.Ty}
    {R_all : List LLBCSharp.RegionVar}
    (hall : ∀ ρ ∈ τ.allRegions, ρ ∈ R_all)
    (hmut : τ.hasMutBorrowsIn R_all = Bool.false)
    (heq : LLBCSharp.EqUpToRegions τ' τ) (R : List LLBCSharp.RegionVar) :
    giveBackDataTy? R τ' = none := by
  induction heq generalizing R_all with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ _ => rfl
  | @refMut ρ ρ' a a' _ =>
    have hρ_in : ρ' ∈ (LLBCSharp.Ty.refMut ρ' a').allRegions := by simp [LLBCSharp.Ty.allRegions]
    have hR : R_all.contains ρ' = true := List.contains_iff_mem.mpr (hall ρ' hρ_in)
    simp only [LLBCSharp.Ty.hasMutBorrowsIn, hR, Bool.true_or] at hmut; cases hmut
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.allRegions, List.mem_append] at hall
    simp only [LLBCSharp.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hmut
    simp [giveBackDataTy?, ih₀ (fun ρ h => hall ρ (Or.inl h)) hmut.1,
      ih₁ (fun ρ h => hall ρ (Or.inr h)) hmut.2, combinePairBackTy]
  | sum _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.allRegions, List.mem_append] at hall
    simp only [LLBCSharp.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hmut
    simp [giveBackDataTy?, ih₀ (fun ρ h => hall ρ (Or.inl h)) hmut.1,
      ih₁ (fun ρ h => hall ρ (Or.inr h)) hmut.2]
  | adt hadt =>
    exact combineAdtBackTys_none_of_not_hasMutBorrowsIn _ _ R_all R hall hmut hadt

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem giveBackDataTy?_none_of_not_hasMutBorrowsIn {τ τ' : LLBCSharp.Ty}
    (hmut : τ.hasMutBorrowsIn τ.allRegions = Bool.false)
    (heq : LLBCSharp.EqUpToRegions τ' τ) (R : List LLBCSharp.RegionVar) :
    giveBackDataTy? R τ' = none :=
  giveBackDataTy?_none_of_not_hasMutBorrowsIn_aux (fun _ h => h) hmut heq R

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem containsRegion_of_giveBackDataTyLLBC?_some (s : LLBC.AdtSpec)
    (R : List LLBCSharp.RegionVar) (d : DataTy)
    (h : LLBCSharp.combineAdtBackTys R s = some d) :
    ∃ ρ ∈ R, LLBC.AdtSpec.containsRegion ρ s = true := by
  let M1 (l : LLBC.TyList) : Prop := ∀ d, LLBCSharp.giveBackDataTyList? R l = some d → ∃ ρ ∈ R, l.containsRegion ρ = true
  let M2 (s : LLBC.AdtSpec) : Prop := ∀ d, LLBCSharp.combineAdtBackTys R s = some d → ∃ ρ ∈ R, s.containsRegion ρ = true
  let M3 (τ : LLBC.Ty) : Prop := ∀ d, LLBCSharp.giveBackDataTyLLBC? R τ = some d → ∃ ρ ∈ R, τ.containsRegion ρ = true
  refine @LLBC.AdtSpec.rec M1 M2 M3 ?nil ?cons ?mk ?bool ?int ?unit ?pair ?sum ?ref ?refMut ?rawPtr ?unsafeCell ?adt s d h
  case nil => intro d' h'; cases h'
  case cons =>
    intro τ l ihτ ihl d' h'
    simp only [LLBCSharp.giveBackDataTyList?] at h'
    cases h0 : LLBCSharp.giveBackDataTyLLBC? R τ with
    | some d₀ =>
      obtain ⟨ρ, hρ, hc⟩ := ihτ d₀ h0
      exact ⟨ρ, hρ, by simp [LLBC.TyList.containsRegion, hc]⟩
    | none =>
      cases h1 : LLBCSharp.giveBackDataTyList? R l with
      | none => simp [h0, h1, combinePairBackTy] at h'
      | some d₁ =>
        obtain ⟨ρ, hρ, hc⟩ := ihl d₁ h1
        exact ⟨ρ, hρ, by simp [LLBC.TyList.containsRegion, hc]⟩
  case mk =>
    intro name args szm1 model flags rs bms ih d' h'
    simp only [LLBCSharp.combineAdtBackTys] at h'
    cases harg : LLBCSharp.giveBackDataTyList? R args with
    | some d_a =>
      obtain ⟨ρ, hρ, hc⟩ := ih d_a harg
      refine ⟨ρ, hρ, ?_⟩
      change rs.contains ρ || args.containsRegion ρ = true
      simp [hc]
    | none =>
      rw [harg] at h'
      have hfold_ne : List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
          match x.2 with
          | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
          | none => acc) none (rs.zip bms) ≠ none := by
        intro hnone
        have h'2 : combinePairBackTy (List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
            match x.2 with
            | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
            | none => acc) none (rs.zip bms)) none = some d' := h'
        rw [hnone] at h'2; cases h'2
      have hex : ∃ p ∈ rs.zip bms, ∃ m, p.2 = some m ∧ R.contains p.1 = true := by
        suffices hs : ∀ (l : List (LLBC.RegionVar × Option LLBC.ModelTy)) (init : Option DataTy),
            List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
              match x.2 with
              | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
              | none => acc) init l ≠ init →
            ∃ p ∈ l, ∃ m, p.2 = some m ∧ R.contains p.1 = true from
          hs (rs.zip bms) none hfold_ne
        intro l init hne
        induction l generalizing init with
        | nil => exact absurd rfl hne
        | cons hd tl ih_l =>
          rcases hd with ⟨ρ, bm⟩
          cases bm with
          | none =>
            obtain ⟨p, hp, hpm⟩ := ih_l init hne
            exact ⟨p, List.mem_cons_of_mem _ hp, hpm⟩
          | some m =>
            by_cases hRc : R.contains ρ = true
            · exact ⟨(ρ, some m), List.mem_cons_self, m, rfl, hRc⟩
            · simp only [List.foldl_cons, hRc, Bool.false_eq_true, ↓reduceIte] at hne
              obtain ⟨p, hp, hpm⟩ := ih_l init hne
              exact ⟨p, List.mem_cons_of_mem _ hp, hpm⟩
      obtain ⟨⟨ρ, bm⟩, hp, m, rfl, hRc⟩ := hex
      have hρ_rs : ρ ∈ rs := (List.of_mem_zip hp).1
      refine ⟨ρ, List.contains_iff_mem.mp hRc, ?_⟩
      change rs.contains ρ || args.containsRegion ρ = true
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      exact Or.inl hρ_rs
  case bool => intro d' h'; cases h'
  case int => intro d' h'; cases h'
  case unit => intro d' h'; cases h'
  case pair =>
    intro τ₀ τ₁ ih₀ ih₁ d' h'
    simp only [LLBCSharp.giveBackDataTyLLBC?] at h'
    cases h0 : LLBCSharp.giveBackDataTyLLBC? R τ₀ with
    | some d₀ =>
      obtain ⟨ρ, hρ, hc⟩ := ih₀ d₀ h0
      exact ⟨ρ, hρ, by simp [LLBC.Ty.containsRegion, hc]⟩
    | none =>
      cases h1 : LLBCSharp.giveBackDataTyLLBC? R τ₁ with
      | none => simp [h0, h1, combinePairBackTy] at h'
      | some d₁ =>
        obtain ⟨ρ, hρ, hc⟩ := ih₁ d₁ h1
        exact ⟨ρ, hρ, by simp [LLBC.Ty.containsRegion, hc]⟩
  case sum =>
    intro τ₀ τ₁ ih₀ ih₁ d' h'
    simp only [LLBCSharp.giveBackDataTyLLBC?] at h'
    cases h0 : LLBCSharp.giveBackDataTyLLBC? R τ₀ with
    | some d₀ =>
      obtain ⟨ρ, hρ, hc⟩ := ih₀ d₀ h0
      exact ⟨ρ, hρ, by simp [LLBC.Ty.containsRegion, hc]⟩
    | none =>
      cases h1 : LLBCSharp.giveBackDataTyLLBC? R τ₁ with
      | none => simp [h0, h1] at h'
      | some d₁ =>
        obtain ⟨ρ, hρ, hc⟩ := ih₁ d₁ h1
        exact ⟨ρ, hρ, by simp [LLBC.Ty.containsRegion, hc]⟩
  case ref => intro _ _ _ d' h'; cases h'
  case refMut =>
    intro ρ τ _ d' h'
    simp only [LLBCSharp.giveBackDataTyLLBC?] at h'
    split at h'
    · rename_i hR
      exact ⟨ρ, List.contains_iff_mem.mp hR, by simp [LLBC.Ty.containsRegion]⟩
    · cases h'
  case rawPtr => intro _ _ d' h'; cases h'
  case unsafeCell => intro _ _ d' h'; cases h'
  case adt => intro s ih d' h'; exact ih d' h'

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem containsAnyRegion_of_giveBackDataTy?_some {R : List LLBCSharp.RegionVar}
    {τ : LLBCSharp.Ty} {d : DataTy} (h : giveBackDataTy? R τ = some d) :
    τ.containsAnyRegion R = Bool.true := by
  suffices hex : ∃ ρ ∈ R, τ.containsRegion ρ = true by
    simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_true]
    exact hex
  induction τ generalizing d with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ => cases h
  | refMut ρ τ _ =>
    simp only [giveBackDataTy?] at h
    split at h
    · rename_i hR
      exact ⟨ρ, List.contains_iff_mem.mp hR, by simp [LLBCSharp.Ty.containsRegion]⟩
    · cases h
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [giveBackDataTy?] at h
    cases h0 : giveBackDataTy? R τ₀ with
    | some d₀ =>
      obtain ⟨ρ, hρ, hc⟩ := ih₀ h0
      exact ⟨ρ, hρ, by simp [LLBCSharp.Ty.containsRegion, hc]⟩
    | none =>
      cases h1 : giveBackDataTy? R τ₁ with
      | none => simp [h0, h1, combinePairBackTy] at h
      | some d₁ =>
        obtain ⟨ρ, hρ, hc⟩ := ih₁ h1
        exact ⟨ρ, hρ, by simp [LLBCSharp.Ty.containsRegion, hc]⟩
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [giveBackDataTy?] at h
    cases h0 : giveBackDataTy? R τ₀ with
    | some d₀ =>
      obtain ⟨ρ, hρ, hc⟩ := ih₀ h0
      exact ⟨ρ, hρ, by simp [LLBCSharp.Ty.containsRegion, hc]⟩
    | none =>
      cases h1 : giveBackDataTy? R τ₁ with
      | none => simp [h0, h1] at h
      | some d₁ =>
        obtain ⟨ρ, hρ, hc⟩ := ih₁ h1
        exact ⟨ρ, hρ, by simp [LLBCSharp.Ty.containsRegion, hc]⟩
  | adt s =>
    exact containsRegion_of_giveBackDataTyLLBC?_some s R d h

/-- Expanding `.symB σ (.pair τ₀ τ₁)` into `(σ₀, σ₁)` across `A.expandSymPair`:
    converts `InterpAbs` of `A` to `InterpAbs` of `A.expandSymPair σ σ₀ σ₁ τ₀ τ₁` with
    `wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A v_back`. -/
theorem InterpAbs.expandSymPair {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    {σ σ₀ σ₁ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {v₀ v₁ : LLBC.Val} {shr₀ shr₁ : ShrList} {isOwn : Bool}
    (hS_old : S_sym σ = some (if isOwn then .owned (.pair v₀ v₁) (shr₀ ++ shr₁)
      else .shared (.pair v₀ v₁) (shr₀ ++ shr₁)))
    (hc₀ : symShrLeafCount τ₀ v₀ = shr₀.length)
    (hS₀ : ∃ r₀ : SymReal, S_sym' σ₀ = some r₀ ∧ r₀.lv = v₀ ∧ r₀.shrOrig = shr₀)
    (hS₁ : ∃ r₁ : SymReal, S_sym' σ₁ = some r₁ ∧ r₁.lv = v₁ ∧ r₁.shrOrig = shr₁)
    (hS_other : ∀ p ∈ A.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hproj_pair : ∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ A.projs →
      LLBCSharp.EqUpToRegions τ' (.pair τ₀ τ₁))
    (hno_pb : ∀ τ' R, LLBCSharp.AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hno_kp : ∀ ℓ τ', LLBCSharp.AbsProj.keyPres ℓ σ τ' ∈ A.projs → False)
    (hnd_in : A.inSlotData.Nodup)
    (hnd_in' : (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).inSlotData.Nodup)
    (hne₀ : σ₀ ≠ σ) (hne₁ : σ₁ ≠ σ)
    (hshr_none₀ : ∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.pair τ₀' τ₁') R ∈ A.projs →
      τ₀'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₀ τ₀' v₀)
    (hshr_none₁ : ∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.pair τ₀' τ₁') R ∈ A.projs →
      τ₁'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₁ τ₁' v₁) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym' (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁)
        (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A v_back) q_req rawHeld projShrHeld projMutHeld f_out := by
  let A' := A.expandSymPair σ σ₀ σ₁ τ₀ τ₁
  obtain ⟨r₀, hS₀_eq, hlv₀, hshr₀_eq⟩ := hS₀
  obtain ⟨r₁, hS₁_eq, hlv₁, hshr₁_eq⟩ := hS₁
  have hS_old' : ∃ r_old : SymReal, S_sym σ = some r_old ∧
      r_old.lv = .pair v₀ v₁ ∧ r_old.shrOrig = shr₀ ++ shr₁ := by
    rw [hS_old]; cases isOwn <;> exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨r_old, hS_old_eq, hlv_old, hshr_old⟩ := hS_old'
  let f := AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁
  have hf_loans : ∀ s t r, LLBCSharp.AbsProj.projLoans s t r ∈ A.projs →
      ∀ q ∈ f (.projLoans s t r), q.isProjBorrows = Bool.false ∧ q.isKeyPres = Bool.false := by
    intro s t r _ q hq; dsimp only [f, AbsProj.expandSymPair] at hq
    cases t with
    | pair a b =>
      dsimp only at hq
      split at hq
      · rcases List.mem_append.mp hq with h0 | h1
        · split at h0 <;> simp_all [LLBCSharp.AbsProj.isProjBorrows, LLBCSharp.AbsProj.isKeyPres]
        · split at h1 <;> simp_all [LLBCSharp.AbsProj.isProjBorrows, LLBCSharp.AbsProj.isKeyPres]
      · simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
    | _ => simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
  have hf_pb : ∀ s t r, LLBCSharp.AbsProj.projBorrows s t r ∈ A.projs →
      f (.projBorrows s t r) = [.projBorrows s t r] ∧ S_sym' s = S_sym s := fun s t r hm =>
    ⟨rfl, hS_other _ hm (fun heq => hno_pb t r (heq ▸ hm))⟩
  have hf_kp : ∀ ℓ s t, LLBCSharp.AbsProj.keyPres ℓ s t ∈ A.projs →
      f (.keyPres ℓ s t) = [.keyPres ℓ s t] := fun _ _ _ _ => rfl
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length]
    change (regionAbsBorrowMutTys A').length + ((A.projs.flatMap f).filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).length = _
    have hbv : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    rw [hbv, filterMap_projBorrows_flatMap_eq_of_projLoans_only
      (fun s t r hm q hq => (hf_loans s t r hm q hq).1) (fun s t r hm => (hf_pb s t r hm).1) hf_kp]
  have hpso_same : absProjShrOutputs (GF := GF) γt S_sym A.projs =
      absProjShrOutputs γt S_sym' A'.projs :=
    absProjShrOutputs_flatMap_eq_of_projLoans_only
      (fun s t r hm q hq => (hf_loans s t r hm q hq).1) hf_pb hf_kp
  have hpout_same : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A.projs hvs =
      absProjMutOutputs γt S_sym' A'.projs hvs := fun hvs =>
    absProjMutOutputs_flatMap_eq_of_projLoans_only
      (fun s t r hm q hq => (hf_loans s t r hm q hq).1) hf_pb hf_kp
  have hpe_kp : ∀ p ∈ regionAbsBorrowMutTys A,
      absProjKeyPresFor? p.1 A'.projs = absProjKeyPresFor? p.1 A.projs := fun p _ =>
    absProjKeyPresFor?_flatMap_eq_of_projLoans_only p.1
      (fun s t r hm q hq => (hf_loans s t r hm q hq).2) (fun s t r hm => (hf_pb s t r hm).1) hf_kp
  have hpsi_step : absProjShrInputs (GF := GF) γt S_sym' A'.projs ⊢
      absProjShrInputs γt S_sym A.projs := by
    dsimp only [A', LLBCSharp.RegionAbs.expandSymPair]
    suffices h : ∀ ps : List LLBCSharp.AbsProj,
        (∀ q ∈ ps, q.symId ≠ σ → S_sym' q.symId = S_sym q.symId) →
        (∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ ps → LLBCSharp.EqUpToRegions τ' (.pair τ₀ τ₁)) →
        (∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.pair τ₀' τ₁') R ∈ ps →
          τ₀'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₀ τ₀' v₀) →
        (∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.pair τ₀' τ₁') R ∈ ps →
          τ₁'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₁ τ₁' v₁) →
        absProjShrInputs (GF := GF) γt S_sym' (ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)) ⊢
          absProjShrInputs γt S_sym ps from
      h A.projs hS_other hproj_pair hshr_none₀ hshr_none₁
    intro ps hSo hpp hsn₀ hsn₁
    induction ps with
    | nil => exact .rfl
    | cons p ps ih =>
      have ih' := ih (fun q hq hn => hSo q (List.mem_cons_of_mem _ hq) hn)
        (fun t r hm => hpp t r (List.mem_cons_of_mem _ hm))
        (fun a b r hm hc => hsn₀ a b r (List.mem_cons_of_mem _ hm) hc)
        (fun a b r hm hc => hsn₁ a b r (List.mem_cons_of_mem _ hm) hc)
      cases p with
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rw [List.flatMap_cons]; exact ih'
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq
          dsimp only [LLBCSharp.AbsProj.expandSymPair]
          have htp := hpp τ' R' List.mem_cons_self
          cases htp with | @pair τ₀' τ₁' _ _ heq₀ heq₁ =>
          simp only [beq_self_eq_true, ↓reduceIte]
          iintro Hfull
          icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ Hfull with ⟨H01, Htl⟩
          icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H01 with ⟨H0, H1⟩
          dsimp only [absProjShrInputs, projShrAtom]
          rw [hS_old_eq]; dsimp only
          rw [hlv_old, hshr_old]
          have hc₀' : symShrLeafCount τ₀' v₀ = shr₀.length :=
            (EqUpToRegions.symShrLeafCount_eq heq₀ v₀).trans hc₀
          have hL0 : absProjShrInputs (GF := GF) γt S_sym'
              (if τ₀'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₀ τ₀' R'] else []) ⊢
              ProjResShr γt R' shr₀ τ₀' v₀ := by
            cases hnc : τ₀'.containsAnyRegion R' with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hsn₀ τ₀' τ₁' R' List.mem_cons_self hnc
            | true =>
              simp only [↓reduceIte, absProjShrInputs, projShrAtom, hS₀_eq, hlv₀, hshr₀_eq]
              iintro ⟨H, _⟩; iexact H
          have hL1 : absProjShrInputs (GF := GF) γt S_sym'
              (if τ₁'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₁ τ₁' R'] else []) ⊢
              ProjResShr γt R' shr₁ τ₁' v₁ := by
            cases hnc : τ₁'.containsAnyRegion R' with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hsn₁ τ₀' τ₁' R' List.mem_cons_self hnc
            | true =>
              simp only [↓reduceIte, absProjShrInputs, projShrAtom, hS₁_eq, hlv₁, hshr₁_eq]
              iintro ⟨H, _⟩; iexact H
          isplitl [H0 H1]
          · iapply ProjResShr.expandSymPair.mpr
            rw [hc₀', List.take_left, List.drop_left]
            isplitl [H0]; · iapply hL0 $$ H0
            · iapply hL1 $$ H1
          · iapply ih' $$ Htl
        · have hstep : AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁ (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [AbsProj.expandSymPair, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]
          dsimp only [absProjShrInputs, projShrAtom]
          have hS := hSo (.projLoans σ' τ' R') List.mem_cons_self heq
          dsimp only [LLBCSharp.AbsProj.symId] at hS
          rw [hS]
          exact BI.sep_mono .rfl ih'
  dsimp only [InterpAbs]
  rw [hnout]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi'
    ihave Hpsi := hpsi_step $$ Hpsi'
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    rw [← hpso_same]; iframe Hshr_out Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %remVals %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in_ls, %hcov_in⟩ Hwp Hmut Hpmut' Hpm Hshr Hraw Hpsh Hpsi'
    let remTable := A'.inSlotData.zip remVals
    let extraTable := A.projs.flatMap (expandSymPairEntry σ σ₀ σ₁ τ₀ τ₁ remTable)
    let fullArgs := A.inSlotData.map (lookupSlotDataVal (extraTable ++ remTable))
    have hrem_nd : (remTable.map Prod.fst).Nodup := by
      rw [List.map_fst_zip (Nat.le_of_eq hlen_rem.symm)]; exact hnd_in'
    have hextra_disj : ∀ e ∈ extraTable, ∀ k ∈ remTable, e.1 ≠ k.1 := by
      intro e he k hk heq
      simp only [extraTable, List.mem_flatMap] at he
      obtain ⟨p, _, hep⟩ := he
      cases p with
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymPairEntry] at hep
      | projLoans σ' τ' R' =>
        cases τ' with
        | pair τ₀' τ₁' =>
          dsimp only [expandSymPairEntry] at hep
          split at hep
          · have hex : ∃ d dv, e = ((LLBCSharp.SlotKey.symProj σ R', d), dv) := by
              cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
                simp only [h0, h1, List.mem_singleton] at hep
              · simp at hep
              · exact ⟨_, _, hep⟩
              · exact ⟨_, _, hep⟩
              · exact ⟨_, _, hep⟩
            obtain ⟨d, dv, rfl⟩ := hex
            have hkmem : k.1 ∈ A'.inSlotData := (List.of_mem_zip hk).1
            rw [← heq] at hkmem
            simp only [A', LLBCSharp.RegionAbs.expandSymPair, LLBCSharp.RegionAbs.inSlotData,
              LLBCSharp.RegionAbs.projLoansData, List.mem_append, List.mem_map, List.mem_filterMap] at hkmem
            rcases hkmem with ⟨⟨ℓ, _⟩, _, hkeq⟩ | ⟨q, hq, hqslot⟩
            · cases hkeq
            · obtain ⟨p₀, hp₀A, hqp₀⟩ := List.mem_flatMap.mp hq
              cases p₀ with
              | projLoans s₀ t₀ r₀ =>
                cases t₀ with
                | pair a₀ b₀ =>
                  dsimp only [AbsProj.expandSymPair] at hqp₀
                  split at hqp₀
                  · rcases List.mem_append.mp hqp₀ with h0 | h1
                    · split at h0
                      · simp only [List.mem_singleton] at h0; subst h0
                        simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                        obtain ⟨_, _, hslot_eq⟩ := hqslot; cases hslot_eq; exact hne₀ rfl
                      · simp at h0
                    · split at h1
                      · simp only [List.mem_singleton] at h1; subst h1
                        simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                        obtain ⟨_, _, hslot_eq⟩ := hqslot; cases hslot_eq; exact hne₁ rfl
                      · simp at h1
                  · rename_i hne_s
                    simp only [List.mem_singleton] at hqp₀; subst hqp₀
                    simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                    obtain ⟨_, _, hslot_eq⟩ := hqslot; cases hslot_eq; exact hne_s (beq_self_eq_true σ)
                | _ =>
                  dsimp only [AbsProj.expandSymPair] at hqp₀
                  simp only [List.mem_singleton] at hqp₀; subst hqp₀
                  simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                  obtain ⟨_, _, hslot_eq⟩ := hqslot
                  have hs₀ : s₀ = σ := by cases hslot_eq; rfl
                  subst hs₀
                  have htp := hproj_pair _ r₀ hp₀A
                  cases htp
              | projBorrows _ _ _ | keyPres _ _ _
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp only [AbsProj.expandSymPair, List.mem_singleton] at hqp₀; subst hqp₀
                simp [LLBCSharp.AbsProj.projLoansSlotData?] at hqslot
          · simp at hep
        | _ => simp [expandSymPairEntry] at hep
    have hextra_nd : (extraTable.map Prod.fst).Nodup := by
      refine nodup_map_fst_flatMap_single_of_filterMap_nodup
        (List.nodup_append.mp hnd_in).2.1 ?_ ?_
      · intro p hp e he
        cases p with
        | projBorrows _ _ _ | keyPres _ _ _
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymPairEntry] at he
        | projLoans σ' τ' R' =>
          by_cases hs : (σ' == σ) = true
          · have hsc : σ' = σ := beq_iff_eq.mp hs; subst hsc
            have htp := hproj_pair τ' R' hp
            cases htp with | @pair τ₀' τ₁' _ _ _ _ =>
            dsimp only [expandSymPairEntry] at he
            simp only [hs, ↓reduceIte] at he
            dsimp only [LLBCSharp.AbsProj.projLoansSlotData?]
            cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
              simp [h0, h1] at he
            · subst he; simp [giveBackDataTy?, h0, h1, combinePairBackTy]
            · subst he; simp [giveBackDataTy?, h0, h1, combinePairBackTy]
            · subst he; simp [giveBackDataTy?, h0, h1, combinePairBackTy]
          · cases τ' <;> simp [expandSymPairEntry, hs] at he
      · intro p _
        cases p with
        | projBorrows _ _ _ | keyPres _ _ _
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymPairEntry]
        | projLoans σ' τ' R' =>
          cases τ' with
          | pair a b =>
            dsimp only [expandSymPairEntry]
            by_cases hs : (σ' == σ) = true
            · simp only [hs, ↓reduceIte]
              cases giveBackDataTy? R' a <;> cases giveBackDataTy? R' b <;> simp
            · simp [hs]
          | _ => simp [expandSymPairEntry]
    have hcomb_nd : ((extraTable ++ remTable).map Prod.fst).Nodup := by
      rw [List.map_append]
      exact List.nodup_append.mpr ⟨hextra_nd, hrem_nd, fun k₁ hk₁ k₂ hk₂ heq => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk₁
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk₂
        exact hextra_disj e he k hk heq⟩
    have hloans_map : (A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).map
        (lookupSlotDataVal (extraTable ++ remTable)) = remVals.take A.numLoansMut := by
      let loans := A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))
      have hlen_l : loans.length = A.numLoansMut := by
        simp [loans, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut]
      have hdisj_l : ∀ x ∈ loans, ∀ e ∈ extraTable, e.1 ≠ x := by
        intro x hx e he heq
        obtain ⟨⟨ℓ, _⟩, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, _, hep⟩ := List.mem_flatMap.mp he
        cases p with
        | projLoans _ τ' R' =>
          cases τ' with
          | pair τ₀' τ₁' =>
            dsimp only [expandSymPairEntry] at hep; split at hep
            · cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁'
              · simp [h0, h1] at hep
              · simp only [h0, h1, List.mem_singleton] at hep; rw [hep] at heq; cases heq
              · simp only [h0, h1, List.mem_singleton] at hep; rw [hep] at heq; cases heq
              · simp only [h0, h1, List.mem_singleton] at hep; rw [hep] at heq; cases heq
            · simp at hep
          | _ => simp [expandSymPairEntry] at hep
        | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymPairEntry] at hep
      have h1 : (remVals.take A.numLoansMut).length = loans.length := by
        rw [hlen_l, List.length_take_of_le]
        rw [hlen_rem, LLBCSharp.RegionAbs.numInSlots, LLBCSharp.RegionAbs.inSlotData_length]
        exact Nat.le_add_right _ _
      have hrem_split : remTable = loans.zip (remVals.take A.numLoansMut) ++
          A'.projLoansData.zip (remVals.drop A.numLoansMut) := by
        have hzip_lhs : remTable = (loans ++ A'.projLoansData).zip
            (remVals.take A.numLoansMut ++ remVals.drop A.numLoansMut) := by
          simp only [remTable, LLBCSharp.RegionAbs.inSlotData, List.take_append_drop]; rfl
        rw [hzip_lhs, List.zip_append h1.symm]
      rw [hrem_split, ← List.append_assoc]
      have hnd_loans : loans.Nodup := (List.nodup_append.mp hnd_in).1
      exact map_lookupSlotDataVal_pfx_zip_append extraTable loans (remVals.take A.numLoansMut)
        (A'.projLoansData.zip (remVals.drop A.numLoansMut)) hdisj_l hnd_loans h1
    have hdrop_rem : remVals.drop A.numLoansMut =
        A'.projLoansData.map (lookupSlotDataVal remTable) := by
      let loans := A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))
      have h1 : (remVals.take A.numLoansMut).length = loans.length := by
        simp only [loans, List.length_map, LLBCSharp.RegionAbs.loansMutData_length,
          LLBCSharp.RegionAbs.numLoansMut]
        rw [List.length_take_of_le]
        rw [hlen_rem, LLBCSharp.RegionAbs.numInSlots, LLBCSharp.RegionAbs.inSlotData_length]
        exact Nat.le_add_right _ _
      have h2 : (remVals.drop A.numLoansMut).length = A'.projLoansData.length := by
        rw [List.length_drop, hlen_rem, LLBCSharp.RegionAbs.numInSlots,
          LLBCSharp.RegionAbs.inSlotData_length]
        change A.numLoansMutI + A'.projLoansData.length - A.numLoansMutI = _
        exact Nat.add_sub_cancel_left _ _
      have hrem_split : remTable = loans.zip (remVals.take A.numLoansMut) ++
          A'.projLoansData.zip (remVals.drop A.numLoansMut) := by
        have hzip_lhs : remTable = (loans ++ A'.projLoansData).zip
            (remVals.take A.numLoansMut ++ remVals.drop A.numLoansMut) := by
          simp only [remTable, LLBCSharp.RegionAbs.inSlotData, List.take_append_drop]; rfl
        rw [hzip_lhs, List.zip_append h1.symm]
      have hnd_pl' : A'.projLoansData.Nodup := (List.nodup_append.mp hnd_in').2.1
      have hdisj' : ∀ x ∈ A'.projLoansData, ∀ q ∈ loans.zip (remVals.take A.numLoansMut), q.1 ≠ x := by
        intro x hx q hq heq
        have hnd' := (List.nodup_append.mp hnd_in').2.2
        have hqmem := (List.of_mem_zip hq).1
        exact hnd' q.1 hqmem x hx heq
      rw [hrem_split]
      simpa [List.append_nil] using (map_lookupSlotDataVal_pfx_zip_append
        (loans.zip (remVals.take A.numLoansMut)) A'.projLoansData (remVals.drop A.numLoansMut) []
        hdisj' hnd_pl' h2).symm
    have hpmut_step : ∀ ps : List LLBCSharp.AbsProj,
        (∀ p ∈ ps, p ∈ A.projs) →
        absProjMutInputs (GF := GF) γt S_sym' (ps.flatMap f)
          ((ps.flatMap f).filterMap LLBCSharp.AbsProj.projLoansSlotData? |>.map (lookupSlotDataVal remTable)) ⊢
        absProjMutInputs γt S_sym ps
          ((ps.filterMap LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable))) := by
      intro ps hsub
      induction ps with
      | nil => exact .rfl
      | cons p ps ih =>
        have ih' := ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        have hpA : p ∈ A.projs := hsub p List.mem_cons_self
        cases p with
        | projBorrows _ _ _ | keyPres _ _ _
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
        | projLoans σ' τ' R' =>
          rw [List.flatMap_cons]
          by_cases heq : σ' = σ
          · subst σ'
            dsimp only [f, LLBCSharp.AbsProj.expandSymPair]
            have htp := hproj_pair τ' R' hpA
            cases htp with | @pair τ₀' τ₁' _ _ _ _ =>
            simp only [beq_self_eq_true, ↓reduceIte]
            cases h0 : giveBackDataTy? R' τ₀' with
            | none =>
              cases h1 : giveBackDataTy? R' τ₁' with
              | none =>
                have hgb : giveBackDataTy? R' (.pair τ₀' τ₁') = none := by
                  simp [giveBackDataTy?, h0, h1, combinePairBackTy]
                simp only [absProjMutInputs, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?, hgb, Option.map_none]
                have hsplit_pm : absProjMutInputs (GF := GF) γt S_sym'
                    (((if τ₀'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                      (if τ₁'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₁ τ₁' R'] else [])) ++
                      ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁))
                    (((((if τ₀'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                        (if τ₁'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₁ τ₁' R'] else [])) ++
                        ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).filterMap
                      LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) =
                    absProjMutInputs γt S_sym' (ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁))
                      (((ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).filterMap
                        LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) := by
                  by_cases hc0 : τ₀'.containsAnyRegion R' = Bool.true <;>
                    by_cases hc1 : τ₁'.containsAnyRegion R' = Bool.true <;>
                    simp [hc0, hc1, absProjMutInputs, LLBCSharp.AbsProj.projLoansSlotData?, h0, h1]
                rw [hsplit_pm]
                exact ih'
              | some d₁ =>
                have hc1 : τ₁'.containsAnyRegion R' = Bool.true := containsAnyRegion_of_giveBackDataTy?_some h1
                have hgb : giveBackDataTy? R' (.pair τ₀' τ₁') = some d₁ := by
                  simp [giveBackDataTy?, h0, h1, combinePairBackTy]
                have hmem_ex : ((LLBCSharp.SlotKey.symProj σ R', d₁),
                    lookupSlotDataVal remTable (.symProj σ₁ R', d₁)) ∈ extraTable :=
                  List.mem_flatMap.mpr ⟨.projLoans σ (.pair τ₀' τ₁') R', hpA, by
                    simp [expandSymPairEntry, h0, h1]⟩
                have hlu := lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)
                have hlhs : absProjMutInputs (GF := GF) γt S_sym'
                    (((if τ₀'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                      (if τ₁'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₁ τ₁' R'] else [])) ++
                      ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁))
                    (((((if τ₀'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                        (if τ₁'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₁ τ₁' R'] else [])) ++
                        ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).filterMap
                      LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) =
                    iprop(projMutAtom γt S_sym' σ₁ τ₁' R' (lookupSlotDataVal remTable (.symProj σ₁ R', d₁)) ∗
                      absProjMutInputs γt S_sym' (ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁))
                        (((ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).filterMap
                          LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable))) := by
                  by_cases hc0 : τ₀'.containsAnyRegion R' = Bool.true <;>
                    simp [hc0, hc1, absProjMutInputs, LLBCSharp.AbsProj.projLoansSlotData?, h0, h1]
                rw [hlhs]
                simp only [absProjMutInputs, List.filterMap_cons, List.map_cons,
                  LLBCSharp.AbsProj.projLoansSlotData?, hgb, Option.map_some]
                rw [hlu]
                dsimp only [projMutAtom]; rw [hS₁_eq]; dsimp only; rw [hlv₁, hS_old_eq]; dsimp only; rw [hlv_old]
                rw [ProjResMut.expandSymPair_none_some h0 h1]
                exact BI.sep_mono .rfl ih'
            | some d₀ =>
              cases h1 : giveBackDataTy? R' τ₁' with
              | none =>
                have hc0 : τ₀'.containsAnyRegion R' = Bool.true := containsAnyRegion_of_giveBackDataTy?_some h0
                have hgb : giveBackDataTy? R' (.pair τ₀' τ₁') = some d₀ := by
                  simp [giveBackDataTy?, h0, h1, combinePairBackTy]
                have hmem_ex : ((LLBCSharp.SlotKey.symProj σ R', d₀),
                    lookupSlotDataVal remTable (.symProj σ₀ R', d₀)) ∈ extraTable :=
                  List.mem_flatMap.mpr ⟨.projLoans σ (.pair τ₀' τ₁') R', hpA, by
                    simp [expandSymPairEntry, h0, h1]⟩
                have hlu := lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)
                have hlhs : absProjMutInputs (GF := GF) γt S_sym'
                    (((if τ₀'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                      (if τ₁'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₁ τ₁' R'] else [])) ++
                      ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁))
                    (((((if τ₀'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                        (if τ₁'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₁ τ₁' R'] else [])) ++
                        ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).filterMap
                      LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) =
                    iprop(projMutAtom γt S_sym' σ₀ τ₀' R' (lookupSlotDataVal remTable (.symProj σ₀ R', d₀)) ∗
                      absProjMutInputs γt S_sym' (ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁))
                        (((ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁)).filterMap
                          LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable))) := by
                  by_cases hc1 : τ₁'.containsAnyRegion R' = Bool.true <;>
                    simp [hc0, hc1, absProjMutInputs, LLBCSharp.AbsProj.projLoansSlotData?, h0, h1]
                rw [hlhs]
                simp only [absProjMutInputs, List.filterMap_cons, List.map_cons,
                  LLBCSharp.AbsProj.projLoansSlotData?, hgb, Option.map_some]
                rw [hlu]
                dsimp only [projMutAtom]; rw [hS₀_eq]; dsimp only; rw [hlv₀, hS_old_eq]; dsimp only; rw [hlv_old]
                rw [ProjResMut.expandSymPair_some_none h0 h1]
                exact BI.sep_mono .rfl ih'
              | some d₁ =>
                have hc0 : τ₀'.containsAnyRegion R' = Bool.true := containsAnyRegion_of_giveBackDataTy?_some h0
                have hc1 : τ₁'.containsAnyRegion R' = Bool.true := containsAnyRegion_of_giveBackDataTy?_some h1
                have hgb : giveBackDataTy? R' (.pair τ₀' τ₁') = some (.pair d₀ d₁) := by
                  simp [giveBackDataTy?, h0, h1, combinePairBackTy]
                simp only [hc0, hc1, ↓reduceIte, List.cons_append, List.nil_append,
                  List.filterMap_cons, List.map_cons, LLBCSharp.AbsProj.projLoansSlotData?,
                  Option.map_some, absProjMutInputs, h0, h1, hgb]
                have hmem_ex : ((LLBCSharp.SlotKey.symProj σ R', DataTy.pair d₀ d₁), DataVal.pair
                    (lookupSlotDataVal remTable (.symProj σ₀ R', d₀))
                    (lookupSlotDataVal remTable (.symProj σ₁ R', d₁))) ∈ extraTable :=
                  List.mem_flatMap.mpr ⟨.projLoans σ (.pair τ₀' τ₁') R', hpA, by
                    simp [expandSymPairEntry, h0, h1]⟩
                rw [lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)]
                dsimp only [projMutAtom]; rw [hS₀_eq]; dsimp only; rw [hlv₀, hS₁_eq]; dsimp only; rw [hlv₁, hS_old_eq]; dsimp only; rw [hlv_old]
                rw [ProjResMut.expandSymPair_some_some h0 h1]
                exact BI.sep_assoc.2.trans (BI.sep_mono .rfl ih')
          · have hstep : f (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
              cases τ' <;> simp [f, AbsProj.expandSymPair, beq_false_of_ne heq]
            rw [hstep, List.singleton_append]
            dsimp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?, absProjMutInputs]
            cases hgb : giveBackDataTy? R' τ' with
            | none => simp only [Option.map_none]; exact ih'
            | some d' =>
              simp only [Option.map_some, List.map_cons, projMutAtom]
              have hdisj_ex : ∀ e ∈ extraTable, e.1 ≠ (LLBCSharp.SlotKey.symProj σ' R', d') := by
                intro e he heq_k
                obtain ⟨q, _, hqe⟩ := List.mem_flatMap.mp he
                cases q with
                | projBorrows _ _ _ | keyPres _ _ _
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymPairEntry] at hqe
                | projLoans _ t₀ r₀ =>
                  cases t₀ with
                  | pair a₀ b₀ =>
                    dsimp only [expandSymPairEntry] at hqe; split at hqe
                    · cases h0 : giveBackDataTy? r₀ a₀ <;> cases h1 : giveBackDataTy? r₀ b₀ <;>
                        simp only [h0, h1, List.mem_singleton] at hqe
                      · simp at hqe
                      · subst hqe; exact heq (by cases heq_k; rfl)
                      · subst hqe; exact heq (by cases heq_k; rfl)
                      · subst hqe; exact heq (by cases heq_k; rfl)
                    · simp at hqe
                  | _ => simp [expandSymPairEntry] at hqe
              rw [lookupSlotDataVal_append_left extraTable remTable _ hdisj_ex]
              have hS := hS_other (.projLoans σ' τ' R') hpA heq
              dsimp only [LLBCSharp.AbsProj.symId] at hS
              rw [hS]
              exact BI.sep_mono .rfl ih'
    have hlen_full : fullArgs.length = A.numInSlots := by simp [fullArgs, LLBCSharp.RegionAbs.numInSlots]
    have htake_full : fullArgs.take A.numLoansMut = remVals.take A.numLoansMut := by
      simp only [fullArgs, List.map_append]
      rw [List.take_append_of_le_length
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut])]
      rw [List.take_of_length_le
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut])]
      exact hloans_map
    have hdrop_full : fullArgs.drop A.numLoansMut =
        (A.projs.filterMap LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable)) := by
      simp only [fullArgs, List.map_append]
      rw [List.drop_append_of_le_length
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut])]
      rw [List.drop_of_length_le
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut]),
        List.nil_append]
      rfl
    have hwp' : wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A v_back remVals = v_back fullArgs := by
      dsimp only [wrapBackExpandPair]
      rw [List.drop_of_length_le (by simpa [LLBCSharp.RegionAbs.numInSlots] using Nat.le_of_eq hlen_rem),
        List.append_nil]
    irevert Hwp; rw [hwp']; iintro Hwp
    have hmut_eq : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A') (remVals.take A'.numLoansMut) =
        absMutLoanInputs γt L (regionAbsLoanMutTys A) (fullArgs.take A.numLoansMut) := by
      change absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A) (remVals.take A.numLoansMut) = _
      rw [htake_full]
    irevert Hmut; rw [hmut_eq]; iintro Hmut0
    have hpmut_eq : absProjMutInputs (GF := GF) γt S_sym' A'.projs (remVals.drop A'.numLoansMut) =
        absProjMutInputs γt S_sym' (A.projs.flatMap f)
          ((A.projs.flatMap f).filterMap LLBCSharp.AbsProj.projLoansSlotData? |>.map (lookupSlotDataVal remTable)) := by
      change absProjMutInputs (GF := GF) γt S_sym' (A.projs.flatMap f) (remVals.drop A.numLoansMut) = _
      rw [hdrop_rem]; rfl
    irevert Hpmut'; rw [hpmut_eq]
    iintro Hpmut_in
    ihave Hpmut0 := (hpmut_step A.projs (fun _ h => h)) $$ Hpmut_in
    irevert Hpmut0; rw [← hdrop_full]; iintro Hpmut0
    ihave Hpsi0 := hpsi_step $$ Hpsi'
    imod Hfun $$ %fullArgs %Φ_panic %Ψ %ls_in %⟨hlen_full, hnd_in_ls, hcov_in⟩
      Hwp Hmut0 Hpmut0 Hpm Hshr Hraw Hpsh Hpsi0 with
      ⟨%retHVs, %ls_out, %hout, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hshr_out
    have hbor_tys_eq : regionAbsBorrowMutTys (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁) = regionAbsBorrowMutTys A := rfl
    have hnb_eq : (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).numBorrowsMut = A.numBorrowsMut := rfl
    have hpe_kp' : ∀ p ∈ regionAbsBorrowMutTys A,
        absProjKeyPresFor? p.1 (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).projs = absProjKeyPresFor? p.1 A.projs := hpe_kp
    isplitl [Hkp]
    · rw [hbor_tys_eq, hnb_eq, ← absMutBorrowOutputsWithKP_congr_projs hpe_kp']
      iapply (absMutBorrowOutputsWithKP_congr_symCtx (projs := A.projs)
        (fun ℓ s t hm => by
          have hS := hS_other (.keyPres ℓ s t) hm (fun heq => by
            dsimp only [LLBCSharp.AbsProj.symId] at heq
            exact hno_kp ℓ t (heq ▸ hm))
          dsimp only [LLBCSharp.AbsProj.symId] at hS; exact hS)) $$ Hkp
    isplitl [Hpout]; · rw [hnb_eq, ← hpout_same]; iexact Hpout
    · rw [← hpso_same]; iexact Hpso

theorem OwnAbsEntry.expandSymPair {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    {σ σ₀ σ₁ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {v₀ v₁ : LLBC.Val} {shr₀ shr₁ : ShrList} {isOwn : Bool} {backA : BackClosure Eff}
    (hS_old : S_sym σ = some (if isOwn then .owned (.pair v₀ v₁) (shr₀ ++ shr₁)
      else .shared (.pair v₀ v₁) (shr₀ ++ shr₁)))
    (hc₀ : symShrLeafCount τ₀ v₀ = shr₀.length)
    (hS₀ : ∃ r₀ : SymReal, S_sym' σ₀ = some r₀ ∧ r₀.lv = v₀ ∧ r₀.shrOrig = shr₀)
    (hS₁ : ∃ r₁ : SymReal, S_sym' σ₁ = some r₁ ∧ r₁.lv = v₁ ∧ r₁.shrOrig = shr₁)
    (hS_other : ∀ p ∈ A.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hproj_pair : ∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ A.projs →
      LLBCSharp.EqUpToRegions τ' (.pair τ₀ τ₁))
    (hno_pb : ∀ τ' R, LLBCSharp.AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hno_kp : ∀ ℓ τ', LLBCSharp.AbsProj.keyPres ℓ σ τ' ∈ A.projs → False)
    (hnd_in : A.inSlotData.Nodup)
    (hnd_in' : (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).inSlotData.Nodup)
    (hne₀ : σ₀ ≠ σ) (hne₁ : σ₁ ≠ σ)
    (hshr_none₀ : ∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.pair τ₀' τ₁') R ∈ A.projs →
      τ₀'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₀ τ₀' v₀)
    (hshr_none₁ : ∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.pair τ₀' τ₁') R ∈ A.projs →
      τ₁'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₁ τ₁' v₁)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId = some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A backA)) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym' ρ' q_req f_out (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁) := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  isplitl []; · dsimp only [LLBCSharp.RegionAbs.expandSymPair]; iexact Hag
  iexists (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A backA), rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨hback_new, hq⟩
  iframe Hraw Hpsh Hpmh
  iapply (InterpAbs.expandSymPair hS_old hc₀ hS₀ hS₁ hS_other hproj_pair hno_pb hno_kp hnd_in hnd_in'
    hne₀ hne₁ hshr_none₀ hshr_none₁) $$ Hinterp

/-- Expanding `.symB σ (.sum τ₀ τ₁)` on the left branch into `σ₀` across `A.expandSymSumLeft`. -/
theorem InterpAbs.expandSymSumLeft {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    {σ σ₀ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {v₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {shr₀ : ShrList} {isOwn : Bool}
    (hS_old : S_sym σ = some (if isOwn then .owned (.left v₀ τ₁_llbc) shr₀
      else .shared (.left v₀ τ₁_llbc) shr₀))
    (hS₀ : ∃ r₀ : SymReal, S_sym' σ₀ = some r₀ ∧ r₀.lv = v₀ ∧ r₀.shrOrig = shr₀)
    (hS_other : ∀ p ∈ A.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hproj_sum : ∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ A.projs →
      LLBCSharp.EqUpToRegions τ' (.sum τ₀ τ₁))
    (hno_pb : ∀ τ' R, LLBCSharp.AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hno_kp : ∀ ℓ τ', LLBCSharp.AbsProj.keyPres ℓ σ τ' ∈ A.projs → False)
    (hnd_in : A.inSlotData.Nodup)
    (hnd_in' : (A.expandSymSumLeft σ σ₀ τ₀).inSlotData.Nodup)
    (hne₀ : σ₀ ≠ σ)
    (hshr_none₀ : ∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.sum τ₀' τ₁') R ∈ A.projs →
      τ₀'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₀ τ₀' v₀) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym' (A.expandSymSumLeft σ σ₀ τ₀)
        (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ A v_back) q_req rawHeld projShrHeld projMutHeld f_out := by
  let A' := A.expandSymSumLeft σ σ₀ τ₀
  obtain ⟨r₀, hS₀_eq, hlv₀, hshr₀_eq⟩ := hS₀
  have hS_old' : ∃ r_old : SymReal, S_sym σ = some r_old ∧
      r_old.lv = .left v₀ τ₁_llbc ∧ r_old.shrOrig = shr₀ := by
    rw [hS_old]; cases isOwn <;> exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨r_old, hS_old_eq, hlv_old, hshr_old⟩ := hS_old'
  let f := AbsProj.expandSymSumLeft σ σ₀ τ₀
  have hf_loans : ∀ s t r, LLBCSharp.AbsProj.projLoans s t r ∈ A.projs →
      ∀ q ∈ f (.projLoans s t r), q.isProjBorrows = Bool.false ∧ q.isKeyPres = Bool.false := by
    intro s t r _ q hq; dsimp only [f, AbsProj.expandSymSumLeft] at hq
    cases t with
    | sum a b =>
      dsimp only at hq
      split at hq
      · split at hq <;> simp_all [LLBCSharp.AbsProj.isProjBorrows, LLBCSharp.AbsProj.isKeyPres]
      · simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
    | _ => simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
  have hf_pb : ∀ s t r, LLBCSharp.AbsProj.projBorrows s t r ∈ A.projs →
      f (.projBorrows s t r) = [.projBorrows s t r] ∧ S_sym' s = S_sym s := fun s t r hm =>
    ⟨rfl, hS_other _ hm (fun heq => hno_pb t r (heq ▸ hm))⟩
  have hf_kp : ∀ ℓ s t, LLBCSharp.AbsProj.keyPres ℓ s t ∈ A.projs →
      f (.keyPres ℓ s t) = [.keyPres ℓ s t] := fun _ _ _ _ => rfl
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length]
    change (regionAbsBorrowMutTys A').length + ((A.projs.flatMap f).filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).length = _
    have hbv : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    rw [hbv, filterMap_projBorrows_flatMap_eq_of_projLoans_only
      (fun s t r hm q hq => (hf_loans s t r hm q hq).1) (fun s t r hm => (hf_pb s t r hm).1) hf_kp]
  have hpso_same : absProjShrOutputs (GF := GF) γt S_sym A.projs =
      absProjShrOutputs γt S_sym' A'.projs :=
    absProjShrOutputs_flatMap_eq_of_projLoans_only (GF := GF) (γt := γt)
      (fun s t r hm q hq => (hf_loans s t r hm q hq).1) hf_pb hf_kp
  have hpout_same : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A.projs hvs =
      absProjMutOutputs γt S_sym' A'.projs hvs := fun hvs =>
    absProjMutOutputs_flatMap_eq_of_projLoans_only
      (fun s t r hm q hq => (hf_loans s t r hm q hq).1) hf_pb hf_kp
  have hpe_kp : ∀ p ∈ regionAbsBorrowMutTys A,
      absProjKeyPresFor? p.1 A'.projs = absProjKeyPresFor? p.1 A.projs := fun p _ =>
    absProjKeyPresFor?_flatMap_eq_of_projLoans_only p.1
      (fun s t r hm q hq => (hf_loans s t r hm q hq).2) (fun s t r hm => (hf_pb s t r hm).1) hf_kp
  have hpsi_step : absProjShrInputs (GF := GF) γt S_sym' A'.projs ⊢
      absProjShrInputs γt S_sym A.projs := by
    dsimp only [A', LLBCSharp.RegionAbs.expandSymSumLeft]
    suffices h : ∀ ps : List LLBCSharp.AbsProj,
        (∀ q ∈ ps, q.symId ≠ σ → S_sym' q.symId = S_sym q.symId) →
        (∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ ps → LLBCSharp.EqUpToRegions τ' (.sum τ₀ τ₁)) →
        (∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.sum τ₀' τ₁') R ∈ ps →
          τ₀'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₀ τ₀' v₀) →
        absProjShrInputs (GF := GF) γt S_sym' (ps.flatMap (AbsProj.expandSymSumLeft σ σ₀ τ₀)) ⊢
          absProjShrInputs γt S_sym ps from
      h A.projs hS_other hproj_sum hshr_none₀
    intro ps hSo hps hsn₀
    induction ps with
    | nil => exact .rfl
    | cons p ps ih =>
      have ih' := ih (fun q hq hn => hSo q (List.mem_cons_of_mem _ hq) hn)
        (fun t r hm => hps t r (List.mem_cons_of_mem _ hm))
        (fun a b r hm hc => hsn₀ a b r (List.mem_cons_of_mem _ hm) hc)
      cases p with
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rw [List.flatMap_cons]; exact ih'
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq
          dsimp only [LLBCSharp.AbsProj.expandSymSumLeft]
          have htp := hps τ' R' List.mem_cons_self
          cases htp with | @sum τ₀' τ₁' _ _ _ _ =>
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [absProjShrInputs, projShrAtom]
          rw [hS_old_eq]; dsimp only
          rw [hlv_old, hshr_old, ProjResShr.expandSymSum_left]
          cases hnc : τ₀'.containsAnyRegion R' with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
            iintro Htl; isplitl []
            · iapply (hsn₀ τ₀' τ₁' R' List.mem_cons_self hnc); ipureintro; trivial
            · iapply ih' $$ Htl
          | true =>
            simp only [↓reduceIte, List.singleton_append, absProjShrInputs,
              projShrAtom, hS₀_eq, hlv₀, hshr₀_eq]
            exact BI.sep_mono .rfl ih'
        · have hstep : AbsProj.expandSymSumLeft σ σ₀ τ₀ (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [AbsProj.expandSymSumLeft, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]
          dsimp only [absProjShrInputs, projShrAtom]
          have hS := hSo (.projLoans σ' τ' R') List.mem_cons_self heq
          dsimp only [LLBCSharp.AbsProj.symId] at hS
          rw [hS]; exact BI.sep_mono .rfl ih'
  dsimp only [InterpAbs]
  rw [hnout]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi'
    ihave Hpsi := hpsi_step $$ Hpsi'
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    rw [← hpso_same]; iframe Hshr_out Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %remVals %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in_ls, %hcov_in⟩ Hwp Hmut Hpmut' Hpm Hshr Hraw Hpsh Hpsi'
    let remTable := A'.inSlotData.zip remVals
    let extraTable := A.projs.flatMap (expandSymSumLeftEntry σ σ₀ τ₀ τ₁ remTable)
    let fullArgs := A.inSlotData.map (lookupSlotDataVal (extraTable ++ remTable))
    have hrem_nd : (remTable.map Prod.fst).Nodup := by
      rw [List.map_fst_zip (Nat.le_of_eq hlen_rem.symm)]; exact hnd_in'
    have hextra_disj : ∀ e ∈ extraTable, ∀ k ∈ remTable, e.1 ≠ k.1 := by
      intro e he k hk heq
      obtain ⟨p, _, hep⟩ := List.mem_flatMap.mp he
      cases p with
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymSumLeftEntry] at hep
      | projLoans σ' τ' R' =>
        cases τ' with
        | sum τ₀' τ₁' =>
          dsimp only [expandSymSumLeftEntry] at hep; split at hep
          · have hex : ∃ d dv, e = ((LLBCSharp.SlotKey.symProj σ R', d), dv) := by
              cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
                simp only [h0, h1, List.mem_singleton] at hep
              · simp at hep
              · exact ⟨_, _, hep⟩
              · exact ⟨_, _, hep⟩
              · exact ⟨_, _, hep⟩
            obtain ⟨d, dv, rfl⟩ := hex
            have hkmem : k.1 ∈ A'.inSlotData := (List.of_mem_zip hk).1
            rw [← heq] at hkmem
            simp only [A', LLBCSharp.RegionAbs.expandSymSumLeft, LLBCSharp.RegionAbs.inSlotData,
              LLBCSharp.RegionAbs.projLoansData, List.mem_append, List.mem_map, List.mem_filterMap] at hkmem
            rcases hkmem with ⟨⟨ℓ, _⟩, _, hkeq⟩ | ⟨q, hq, hqslot⟩
            · cases hkeq
            · obtain ⟨p₀, hp₀A, hqp₀⟩ := List.mem_flatMap.mp hq
              cases p₀ with
              | projLoans s₀ t₀ r₀ =>
                cases t₀ with
                | sum a₀ b₀ =>
                  dsimp only [AbsProj.expandSymSumLeft] at hqp₀; split at hqp₀
                  · split at hqp₀
                    · simp only [List.mem_singleton] at hqp₀; subst hqp₀
                      simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                      obtain ⟨_, _, hslot_eq⟩ := hqslot; cases hslot_eq; exact hne₀ rfl
                    · simp at hqp₀
                  · rename_i hne_s
                    simp only [List.mem_singleton] at hqp₀; subst hqp₀
                    simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                    obtain ⟨_, _, hslot_eq⟩ := hqslot; cases hslot_eq; exact hne_s (beq_self_eq_true σ)
                | _ =>
                  dsimp only [AbsProj.expandSymSumLeft] at hqp₀
                  simp only [List.mem_singleton] at hqp₀; subst hqp₀
                  simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                  obtain ⟨_, _, hslot_eq⟩ := hqslot
                  have hs₀ : s₀ = σ := by cases hslot_eq; rfl
                  subst hs₀
                  have htp := hproj_sum _ r₀ hp₀A
                  cases htp
              | projBorrows _ _ _ | keyPres _ _ _
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp only [AbsProj.expandSymSumLeft, List.mem_singleton] at hqp₀; subst hqp₀
                simp [LLBCSharp.AbsProj.projLoansSlotData?] at hqslot
          · simp at hep
        | _ => simp [expandSymSumLeftEntry] at hep
    have hextra_nd : (extraTable.map Prod.fst).Nodup := by
      refine nodup_map_fst_flatMap_single_of_filterMap_nodup
        (List.nodup_append.mp hnd_in).2.1 ?_ ?_
      · intro p hp e he
        cases p with
        | projBorrows _ _ _ | keyPres _ _ _
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymSumLeftEntry] at he
        | projLoans σ' τ' R' =>
          by_cases hs : (σ' == σ) = true
          · have hsc : σ' = σ := beq_iff_eq.mp hs; subst hsc
            have htp := hproj_sum τ' R' hp
            cases htp with | @sum τ₀' τ₁' _ _ _ _ =>
            dsimp only [expandSymSumLeftEntry] at he
            simp only [hs, ↓reduceIte] at he
            dsimp only [LLBCSharp.AbsProj.projLoansSlotData?]
            cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
              simp [h0, h1] at he
            · subst he; simp [giveBackDataTy?, h0, h1]
            · subst he; simp [giveBackDataTy?, h0, h1]
            · subst he; simp [giveBackDataTy?, h0, h1]
          · cases τ' <;> simp [expandSymSumLeftEntry, hs] at he
      · intro p _
        cases p with
        | projBorrows _ _ _ | keyPres _ _ _
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymSumLeftEntry]
        | projLoans σ' τ' R' =>
          cases τ' with
          | sum a b =>
            dsimp only [expandSymSumLeftEntry]
            by_cases hs : (σ' == σ) = true
            · simp only [hs, ↓reduceIte]
              cases giveBackDataTy? R' a <;> cases giveBackDataTy? R' b <;> simp
            · simp [hs]
          | _ => simp [expandSymSumLeftEntry]
    have hcomb_nd : ((extraTable ++ remTable).map Prod.fst).Nodup := by
      rw [List.map_append]
      exact List.nodup_append.mpr ⟨hextra_nd, hrem_nd, fun k₁ hk₁ k₂ hk₂ heq => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk₁
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk₂
        exact hextra_disj e he k hk heq⟩
    have hloans_map : (A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).map
        (lookupSlotDataVal (extraTable ++ remTable)) = remVals.take A.numLoansMut := by
      let loans := A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))
      have hlen_l : loans.length = A.numLoansMut := by
        simp [loans, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut]
      have hdisj_l : ∀ x ∈ loans, ∀ e ∈ extraTable, e.1 ≠ x := by
        intro x hx e he heq
        obtain ⟨⟨ℓ, _⟩, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, _, hep⟩ := List.mem_flatMap.mp he
        cases p with
        | projLoans _ τ' R' =>
          cases τ' with
          | sum τ₀' τ₁' =>
            dsimp only [expandSymSumLeftEntry] at hep; split at hep
            · cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
                simp only [h0, h1, List.mem_singleton, List.not_mem_nil] at hep
              · rw [hep] at heq; cases heq
              · rw [hep] at heq; cases heq
              · rw [hep] at heq; cases heq
            · simp at hep
          | _ => simp [expandSymSumLeftEntry] at hep
        | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymSumLeftEntry] at hep
      have h1 : (remVals.take A.numLoansMut).length = loans.length := by
        rw [hlen_l, List.length_take_of_le]
        rw [hlen_rem, LLBCSharp.RegionAbs.numInSlots, LLBCSharp.RegionAbs.inSlotData_length]
        exact Nat.le_add_right _ _
      have hrem_split : remTable = loans.zip (remVals.take A.numLoansMut) ++
          A'.projLoansData.zip (remVals.drop A.numLoansMut) := by
        have hzip_lhs : remTable = (loans ++ A'.projLoansData).zip
            (remVals.take A.numLoansMut ++ remVals.drop A.numLoansMut) := by
          simp only [remTable, LLBCSharp.RegionAbs.inSlotData, List.take_append_drop]; rfl
        rw [hzip_lhs, List.zip_append h1.symm]
      rw [hrem_split, ← List.append_assoc]
      exact map_lookupSlotDataVal_pfx_zip_append extraTable loans (remVals.take A.numLoansMut)
        (A'.projLoansData.zip (remVals.drop A.numLoansMut)) hdisj_l (List.nodup_append.mp hnd_in).1 h1
    have hdrop_rem : remVals.drop A.numLoansMut =
        A'.projLoansData.map (lookupSlotDataVal remTable) := by
      let loans := A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))
      have h1 : (remVals.take A.numLoansMut).length = loans.length := by
        simp only [loans, List.length_map, LLBCSharp.RegionAbs.loansMutData_length,
          LLBCSharp.RegionAbs.numLoansMut]
        rw [List.length_take_of_le]
        rw [hlen_rem, LLBCSharp.RegionAbs.numInSlots, LLBCSharp.RegionAbs.inSlotData_length]
        exact Nat.le_add_right _ _
      have h2 : (remVals.drop A.numLoansMut).length = A'.projLoansData.length := by
        rw [List.length_drop, hlen_rem, LLBCSharp.RegionAbs.numInSlots,
          LLBCSharp.RegionAbs.inSlotData_length]
        change A.numLoansMutI + A'.projLoansData.length - A.numLoansMutI = _
        exact Nat.add_sub_cancel_left _ _
      have hrem_split : remTable = loans.zip (remVals.take A.numLoansMut) ++
          A'.projLoansData.zip (remVals.drop A.numLoansMut) := by
        have hzip_lhs : remTable = (loans ++ A'.projLoansData).zip
            (remVals.take A.numLoansMut ++ remVals.drop A.numLoansMut) := by
          simp only [remTable, LLBCSharp.RegionAbs.inSlotData, List.take_append_drop]; rfl
        rw [hzip_lhs, List.zip_append h1.symm]
      have hdisj' : ∀ x ∈ A'.projLoansData, ∀ q ∈ loans.zip (remVals.take A.numLoansMut), q.1 ≠ x := by
        intro x hx q hq heq
        exact (List.nodup_append.mp hnd_in').2.2 q.1 (List.of_mem_zip hq).1 x hx heq
      rw [hrem_split]
      simpa [List.append_nil] using (map_lookupSlotDataVal_pfx_zip_append
        (loans.zip (remVals.take A.numLoansMut)) A'.projLoansData (remVals.drop A.numLoansMut) []
        hdisj' (List.nodup_append.mp hnd_in').2.1 h2).symm
    have hpmut_step : ∀ ps : List LLBCSharp.AbsProj,
        (∀ p ∈ ps, p ∈ A.projs) →
        absProjMutInputs (GF := GF) γt S_sym' (ps.flatMap f)
          ((ps.flatMap f).filterMap LLBCSharp.AbsProj.projLoansSlotData? |>.map (lookupSlotDataVal remTable)) ⊢
        absProjMutInputs γt S_sym ps
          ((ps.filterMap LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable))) := by
      intro ps hsub
      induction ps with
      | nil => exact .rfl
      | cons p ps ih =>
        have ih' := ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        have hpA : p ∈ A.projs := hsub p List.mem_cons_self
        cases p with
        | projBorrows _ _ _ | keyPres _ _ _
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
        | projLoans σ' τ' R' =>
          rw [List.flatMap_cons]
          by_cases heq : σ' = σ
          · subst σ'
            dsimp only [f, LLBCSharp.AbsProj.expandSymSumLeft]
            have htp := hproj_sum τ' R' hpA
            cases htp with | @sum τ₀' τ₁' _ _ _ _ =>
            simp only [beq_self_eq_true, ↓reduceIte]
            cases h0 : giveBackDataTy? R' τ₀' with
            | none =>
              have hsplit_pm : absProjMutInputs (GF := GF) γt S_sym'
                  ((if τ₀'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                    ps.flatMap (AbsProj.expandSymSumLeft σ σ₀ τ₀))
                  ((((if τ₀'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                      ps.flatMap (AbsProj.expandSymSumLeft σ σ₀ τ₀)).filterMap
                    LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) =
                  absProjMutInputs γt S_sym' (ps.flatMap (AbsProj.expandSymSumLeft σ σ₀ τ₀))
                    (((ps.flatMap (AbsProj.expandSymSumLeft σ σ₀ τ₀)).filterMap
                      LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) := by
                by_cases hc0 : τ₀'.containsAnyRegion R' = Bool.true <;>
                  simp [hc0, absProjMutInputs, LLBCSharp.AbsProj.projLoansSlotData?, h0]
              rw [hsplit_pm]
              cases h1 : giveBackDataTy? R' τ₁' with
              | none =>
                have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = none := by simp [giveBackDataTy?, h0, h1]
                simp only [absProjMutInputs, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?, hgb, Option.map_none]
                exact ih'
              | some d₁ =>
                have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = some (.sum .unit d₁) := by
                  simp [giveBackDataTy?, h0, h1]
                simp only [absProjMutInputs, List.filterMap_cons, List.map_cons,
                  LLBCSharp.AbsProj.projLoansSlotData?, hgb, Option.map_some]
                have hmem_ex : ((LLBCSharp.SlotKey.symProj σ R', DataTy.unit.sum d₁),
                    DataVal.inl (DataVal.lit .unit)) ∈ extraTable :=
                  List.mem_flatMap.mpr ⟨.projLoans σ (.sum τ₀' τ₁') R', hpA, by
                    simp [expandSymSumLeftEntry, h0, h1]⟩
                rw [lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)]
                dsimp only [projMutAtom]; rw [hS_old_eq]; dsimp only; rw [hlv_old]
                rw [ProjResMut.expandSymSum_left_some hgb]
                exact BI.emp_sep.2.trans (BI.sep_mono (ProjResMut_unit_of_giveBackDataTy?_none v₀ h0) ih')
            | some d₀ =>
              have hc0 : τ₀'.containsAnyRegion R' = Bool.true := containsAnyRegion_of_giveBackDataTy?_some h0
              let o₁ := giveBackDataTy? R' τ₁'
              have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = some (.sum d₀ (o₁.getD .unit)) := by
                dsimp only [giveBackDataTy?]; rw [h0]; rfl
              simp only [hc0, ↓reduceIte, List.singleton_append,
                List.filterMap_cons, List.map_cons, LLBCSharp.AbsProj.projLoansSlotData?,
                Option.map_some, absProjMutInputs, h0, hgb]
              have hmem_ex : ((LLBCSharp.SlotKey.symProj σ R', .sum d₀ (o₁.getD .unit)), DataVal.inl
                  (lookupSlotDataVal remTable (.symProj σ₀ R', d₀))) ∈ extraTable :=
                List.mem_flatMap.mpr ⟨.projLoans σ (.sum τ₀' τ₁') R', hpA, by
                  simp [expandSymSumLeftEntry, h0, o₁]⟩
              rw [lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)]
              dsimp only [projMutAtom]; rw [hS₀_eq]; dsimp only; rw [hlv₀, hS_old_eq]; dsimp only; rw [hlv_old]
              rw [ProjResMut.expandSymSum_left_some hgb]
              exact BI.sep_mono .rfl ih'
          · have hstep : f (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
              cases τ' <;> simp [f, AbsProj.expandSymSumLeft, beq_false_of_ne heq]
            rw [hstep, List.singleton_append]
            dsimp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?, absProjMutInputs]
            cases hgb : giveBackDataTy? R' τ' with
            | none => simp only [Option.map_none]; exact ih'
            | some d' =>
              simp only [Option.map_some, List.map_cons, projMutAtom]
              have hdisj_ex : ∀ e ∈ extraTable, e.1 ≠ (LLBCSharp.SlotKey.symProj σ' R', d') := by
                intro e he heq_k
                obtain ⟨q, _, hqe⟩ := List.mem_flatMap.mp he
                cases q with
                | projBorrows _ _ _ | keyPres _ _ _
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymSumLeftEntry] at hqe
                | projLoans _ t₀ r₀ =>
                  cases t₀ with
                  | sum a₀ b₀ =>
                    dsimp only [expandSymSumLeftEntry] at hqe; split at hqe
                    · cases h0 : giveBackDataTy? r₀ a₀ <;> cases h1 : giveBackDataTy? r₀ b₀ <;>
                        simp only [h0, h1, List.mem_singleton] at hqe
                      · simp at hqe
                      · subst hqe; exact heq (by cases heq_k; rfl)
                      · subst hqe; exact heq (by cases heq_k; rfl)
                      · subst hqe; exact heq (by cases heq_k; rfl)
                    · simp at hqe
                  | _ => simp [expandSymSumLeftEntry] at hqe
              rw [lookupSlotDataVal_append_left extraTable remTable _ hdisj_ex]
              have hS := hS_other (.projLoans σ' τ' R') hpA heq
              dsimp only [LLBCSharp.AbsProj.symId] at hS
              rw [hS]
              exact BI.sep_mono .rfl ih'
    have hlen_full : fullArgs.length = A.numInSlots := by simp [fullArgs, LLBCSharp.RegionAbs.numInSlots]
    have htake_full : fullArgs.take A.numLoansMut = remVals.take A.numLoansMut := by
      simp only [fullArgs, List.map_append]
      rw [List.take_append_of_le_length
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut])]
      rw [List.take_of_length_le
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut])]
      exact hloans_map
    have hdrop_full : fullArgs.drop A.numLoansMut =
        (A.projs.filterMap LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable)) := by
      simp only [fullArgs, List.map_append]
      rw [List.drop_append_of_le_length
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut])]
      rw [List.drop_of_length_le
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut]),
        List.nil_append]; rfl
    have hwp' : wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ A v_back remVals = v_back fullArgs := by
      dsimp only [wrapBackExpandSumLeft]
      rw [List.drop_of_length_le (by simpa [LLBCSharp.RegionAbs.numInSlots] using Nat.le_of_eq hlen_rem),
        List.append_nil]
    irevert Hwp; rw [hwp']; iintro Hwp
    have hmut_eq : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A') (remVals.take A'.numLoansMut) =
        absMutLoanInputs γt L (regionAbsLoanMutTys A) (fullArgs.take A.numLoansMut) := by
      change absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A) (remVals.take A.numLoansMut) = _
      rw [htake_full]
    irevert Hmut; rw [hmut_eq]; iintro Hmut0
    have hpmut_eq : absProjMutInputs (GF := GF) γt S_sym' A'.projs (remVals.drop A'.numLoansMut) =
        absProjMutInputs γt S_sym' (A.projs.flatMap f)
          ((A.projs.flatMap f).filterMap LLBCSharp.AbsProj.projLoansSlotData? |>.map (lookupSlotDataVal remTable)) := by
      change absProjMutInputs (GF := GF) γt S_sym' (A.projs.flatMap f) (remVals.drop A.numLoansMut) = _
      rw [hdrop_rem]; rfl
    irevert Hpmut'; rw [hpmut_eq]
    iintro Hpmut_in
    ihave Hpmut0 := (hpmut_step A.projs (fun _ h => h)) $$ Hpmut_in
    irevert Hpmut0; rw [← hdrop_full]; iintro Hpmut0
    ihave Hpsi0 := hpsi_step $$ Hpsi'
    imod Hfun $$ %fullArgs %Φ_panic %Ψ %ls_in %⟨hlen_full, hnd_in_ls, hcov_in⟩
      Hwp Hmut0 Hpmut0 Hpm Hshr Hraw Hpsh Hpsi0 with
      ⟨%retHVs, %ls_out, %hout, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro; iexists retHVs, ls_out; isplitl []; · ipureintro; exact hout
    iframe HΨ Hshr_out
    have hbor_tys_eq : regionAbsBorrowMutTys (A.expandSymSumLeft σ σ₀ τ₀) = regionAbsBorrowMutTys A := rfl
    have hnb_eq : (A.expandSymSumLeft σ σ₀ τ₀).numBorrowsMut = A.numBorrowsMut := rfl
    have hpe_kp' : ∀ p ∈ regionAbsBorrowMutTys A,
        absProjKeyPresFor? p.1 (A.expandSymSumLeft σ σ₀ τ₀).projs = absProjKeyPresFor? p.1 A.projs := hpe_kp
    isplitl [Hkp]
    · rw [hbor_tys_eq, hnb_eq, ← absMutBorrowOutputsWithKP_congr_projs hpe_kp']
      iapply (absMutBorrowOutputsWithKP_congr_symCtx (projs := A.projs)
        (fun ℓ s t hm => by
          have hS := hS_other (.keyPres ℓ s t) hm (fun heq => by
            dsimp only [LLBCSharp.AbsProj.symId] at heq
            exact hno_kp ℓ t (heq ▸ hm))
          dsimp only [LLBCSharp.AbsProj.symId] at hS; exact hS)) $$ Hkp
    isplitl [Hpout]; · rw [hnb_eq, ← hpout_same]; iexact Hpout
    · rw [← hpso_same]; iexact Hpso

theorem OwnAbsEntry.expandSymSumLeft {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    {σ σ₀ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {v₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {shr₀ : ShrList} {isOwn : Bool} {backA : BackClosure Eff}
    (hS_old : S_sym σ = some (if isOwn then .owned (.left v₀ τ₁_llbc) shr₀
      else .shared (.left v₀ τ₁_llbc) shr₀))
    (hS₀ : ∃ r₀ : SymReal, S_sym' σ₀ = some r₀ ∧ r₀.lv = v₀ ∧ r₀.shrOrig = shr₀)
    (hS_other : ∀ p ∈ A.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hproj_sum : ∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ A.projs →
      LLBCSharp.EqUpToRegions τ' (.sum τ₀ τ₁))
    (hno_pb : ∀ τ' R, LLBCSharp.AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hno_kp : ∀ ℓ τ', LLBCSharp.AbsProj.keyPres ℓ σ τ' ∈ A.projs → False)
    (hnd_in : A.inSlotData.Nodup)
    (hnd_in' : (A.expandSymSumLeft σ σ₀ τ₀).inSlotData.Nodup)
    (hne₀ : σ₀ ≠ σ)
    (hshr_none₀ : ∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.sum τ₀' τ₁') R ∈ A.projs →
      τ₀'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₀ τ₀' v₀)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId = some (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ A backA)) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym' ρ' q_req f_out (A.expandSymSumLeft σ σ₀ τ₀) := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  isplitl []; · dsimp only [LLBCSharp.RegionAbs.expandSymSumLeft]; iexact Hag
  iexists (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ A backA), rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨hback_new, hq⟩
  iframe Hraw Hpsh Hpmh
  iapply (InterpAbs.expandSymSumLeft hS_old hS₀ hS_other hproj_sum hno_pb hno_kp hnd_in hnd_in'
    hne₀ hshr_none₀) $$ Hinterp

/-- Expanding `.symB σ (.sum τ₀ τ₁)` on the right branch into `σ₁` across `A.expandSymSumRight`. -/
theorem InterpAbs.expandSymSumRight {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    {σ σ₁ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {v₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {shr₁ : ShrList} {isOwn : Bool}
    (hS_old : S_sym σ = some (if isOwn then .owned (.right v₁ τ₀_llbc) shr₁
      else .shared (.right v₁ τ₀_llbc) shr₁))
    (hS₁ : ∃ r₁ : SymReal, S_sym' σ₁ = some r₁ ∧ r₁.lv = v₁ ∧ r₁.shrOrig = shr₁)
    (hS_other : ∀ p ∈ A.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hproj_sum : ∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ A.projs →
      LLBCSharp.EqUpToRegions τ' (.sum τ₀ τ₁))
    (hno_pb : ∀ τ' R, LLBCSharp.AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hno_kp : ∀ ℓ τ', LLBCSharp.AbsProj.keyPres ℓ σ τ' ∈ A.projs → False)
    (hnd_in : A.inSlotData.Nodup)
    (hnd_in' : (A.expandSymSumRight σ σ₁ τ₁).inSlotData.Nodup)
    (hne₁ : σ₁ ≠ σ)
    (hshr_none₁ : ∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.sum τ₀' τ₁') R ∈ A.projs →
      τ₁'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₁ τ₁' v₁) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym' (A.expandSymSumRight σ σ₁ τ₁)
        (wrapBackExpandSumRight σ σ₁ τ₀ τ₁ A v_back) q_req rawHeld projShrHeld projMutHeld f_out := by
  let A' := A.expandSymSumRight σ σ₁ τ₁
  obtain ⟨r₁, hS₁_eq, hlv₁, hshr₁_eq⟩ := hS₁
  have hS_old' : ∃ r_old : SymReal, S_sym σ = some r_old ∧
      r_old.lv = .right v₁ τ₀_llbc ∧ r_old.shrOrig = shr₁ := by
    rw [hS_old]; cases isOwn <;> exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨r_old, hS_old_eq, hlv_old, hshr_old⟩ := hS_old'
  let f := AbsProj.expandSymSumRight σ σ₁ τ₁
  have hf_loans : ∀ s t r, LLBCSharp.AbsProj.projLoans s t r ∈ A.projs →
      ∀ q ∈ f (.projLoans s t r), q.isProjBorrows = Bool.false ∧ q.isKeyPres = Bool.false := by
    intro s t r _ q hq; dsimp only [f, AbsProj.expandSymSumRight] at hq
    cases t with
    | sum a b =>
      dsimp only at hq
      split at hq
      · split at hq <;> simp_all [LLBCSharp.AbsProj.isProjBorrows, LLBCSharp.AbsProj.isKeyPres]
      · simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
    | _ => simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
  have hf_pb : ∀ s t r, LLBCSharp.AbsProj.projBorrows s t r ∈ A.projs →
      f (.projBorrows s t r) = [.projBorrows s t r] ∧ S_sym' s = S_sym s := fun s t r hm =>
    ⟨rfl, hS_other _ hm (fun heq => hno_pb t r (heq ▸ hm))⟩
  have hf_kp : ∀ ℓ s t, LLBCSharp.AbsProj.keyPres ℓ s t ∈ A.projs →
      f (.keyPres ℓ s t) = [.keyPres ℓ s t] := fun _ _ _ _ => rfl
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length]
    change (regionAbsBorrowMutTys A').length + ((A.projs.flatMap f).filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).length = _
    have hbv : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    rw [hbv, filterMap_projBorrows_flatMap_eq_of_projLoans_only
      (fun s t r hm q hq => (hf_loans s t r hm q hq).1) (fun s t r hm => (hf_pb s t r hm).1) hf_kp]
  have hpso_same : absProjShrOutputs (GF := GF) γt S_sym A.projs =
      absProjShrOutputs γt S_sym' A'.projs :=
    absProjShrOutputs_flatMap_eq_of_projLoans_only (GF := GF) (γt := γt)
      (fun s t r hm q hq => (hf_loans s t r hm q hq).1) hf_pb hf_kp
  have hpout_same : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A.projs hvs =
      absProjMutOutputs γt S_sym' A'.projs hvs := fun hvs =>
    absProjMutOutputs_flatMap_eq_of_projLoans_only
      (fun s t r hm q hq => (hf_loans s t r hm q hq).1) hf_pb hf_kp
  have hpe_kp : ∀ p ∈ regionAbsBorrowMutTys A,
      absProjKeyPresFor? p.1 A'.projs = absProjKeyPresFor? p.1 A.projs := fun p _ =>
    absProjKeyPresFor?_flatMap_eq_of_projLoans_only p.1
      (fun s t r hm q hq => (hf_loans s t r hm q hq).2) (fun s t r hm => (hf_pb s t r hm).1) hf_kp
  have hpsi_step : absProjShrInputs (GF := GF) γt S_sym' A'.projs ⊢
      absProjShrInputs γt S_sym A.projs := by
    dsimp only [A', LLBCSharp.RegionAbs.expandSymSumRight]
    suffices h : ∀ ps : List LLBCSharp.AbsProj,
        (∀ q ∈ ps, q.symId ≠ σ → S_sym' q.symId = S_sym q.symId) →
        (∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ ps → LLBCSharp.EqUpToRegions τ' (.sum τ₀ τ₁)) →
        (∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.sum τ₀' τ₁') R ∈ ps →
          τ₁'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₁ τ₁' v₁) →
        absProjShrInputs (GF := GF) γt S_sym' (ps.flatMap (AbsProj.expandSymSumRight σ σ₁ τ₁)) ⊢
          absProjShrInputs γt S_sym ps from
      h A.projs hS_other hproj_sum hshr_none₁
    intro ps hSo hps hsn₁
    induction ps with
    | nil => exact .rfl
    | cons p ps ih =>
      have ih' := ih (fun q hq hn => hSo q (List.mem_cons_of_mem _ hq) hn)
        (fun t r hm => hps t r (List.mem_cons_of_mem _ hm))
        (fun a b r hm hc => hsn₁ a b r (List.mem_cons_of_mem _ hm) hc)
      cases p with
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rw [List.flatMap_cons]; exact ih'
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq
          dsimp only [LLBCSharp.AbsProj.expandSymSumRight]
          have htp := hps τ' R' List.mem_cons_self
          cases htp with | @sum τ₀' τ₁' _ _ _ _ =>
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [absProjShrInputs, projShrAtom]
          rw [hS_old_eq]; dsimp only
          rw [hlv_old, hshr_old, ProjResShr.expandSymSum_right]
          cases hnc : τ₁'.containsAnyRegion R' with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
            iintro Htl; isplitl []
            · iapply (hsn₁ τ₀' τ₁' R' List.mem_cons_self hnc); ipureintro; trivial
            · iapply ih' $$ Htl
          | true =>
            simp only [↓reduceIte, List.singleton_append, absProjShrInputs,
              projShrAtom, hS₁_eq, hlv₁, hshr₁_eq]
            exact BI.sep_mono .rfl ih'
        · have hstep : AbsProj.expandSymSumRight σ σ₁ τ₁ (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [AbsProj.expandSymSumRight, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]
          dsimp only [absProjShrInputs, projShrAtom]
          have hS := hSo (.projLoans σ' τ' R') List.mem_cons_self heq
          dsimp only [LLBCSharp.AbsProj.symId] at hS
          rw [hS]; exact BI.sep_mono .rfl ih'
  dsimp only [InterpAbs]
  rw [hnout]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi'
    ihave Hpsi := hpsi_step $$ Hpsi'
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    rw [← hpso_same]; iframe Hshr_out Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %remVals %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in_ls, %hcov_in⟩ Hwp Hmut Hpmut' Hpm Hshr Hraw Hpsh Hpsi'
    let remTable := A'.inSlotData.zip remVals
    let extraTable := A.projs.flatMap (expandSymSumRightEntry σ σ₁ τ₀ τ₁ remTable)
    let fullArgs := A.inSlotData.map (lookupSlotDataVal (extraTable ++ remTable))
    have hrem_nd : (remTable.map Prod.fst).Nodup := by
      rw [List.map_fst_zip (Nat.le_of_eq hlen_rem.symm)]; exact hnd_in'
    have hextra_disj : ∀ e ∈ extraTable, ∀ k ∈ remTable, e.1 ≠ k.1 := by
      intro e he k hk heq
      obtain ⟨p, _, hep⟩ := List.mem_flatMap.mp he
      cases p with
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymSumRightEntry] at hep
      | projLoans σ' τ' R' =>
        cases τ' with
        | sum τ₀' τ₁' =>
          dsimp only [expandSymSumRightEntry] at hep; split at hep
          · have hex : ∃ d dv, e = ((LLBCSharp.SlotKey.symProj σ R', d), dv) := by
              cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
                simp only [h0, h1, List.mem_singleton] at hep
              · simp at hep
              · exact ⟨_, _, hep⟩
              · exact ⟨_, _, hep⟩
              · exact ⟨_, _, hep⟩
            obtain ⟨d, dv, rfl⟩ := hex
            have hkmem : k.1 ∈ A'.inSlotData := (List.of_mem_zip hk).1
            rw [← heq] at hkmem
            simp only [A', LLBCSharp.RegionAbs.expandSymSumRight, LLBCSharp.RegionAbs.inSlotData,
              LLBCSharp.RegionAbs.projLoansData, List.mem_append, List.mem_map, List.mem_filterMap] at hkmem
            rcases hkmem with ⟨⟨ℓ, _⟩, _, hkeq⟩ | ⟨q, hq, hqslot⟩
            · cases hkeq
            · obtain ⟨p₀, hp₀A, hqp₀⟩ := List.mem_flatMap.mp hq
              cases p₀ with
              | projLoans s₀ t₀ r₀ =>
                cases t₀ with
                | sum a₀ b₀ =>
                  dsimp only [AbsProj.expandSymSumRight] at hqp₀; split at hqp₀
                  · split at hqp₀
                    · simp only [List.mem_singleton] at hqp₀; subst hqp₀
                      simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                      obtain ⟨_, _, hslot_eq⟩ := hqslot; cases hslot_eq; exact hne₁ rfl
                    · simp at hqp₀
                  · rename_i hne_s
                    simp only [List.mem_singleton] at hqp₀; subst hqp₀
                    simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                    obtain ⟨_, _, hslot_eq⟩ := hqslot; cases hslot_eq; exact hne_s (beq_self_eq_true σ)
                | _ =>
                  dsimp only [AbsProj.expandSymSumRight] at hqp₀
                  simp only [List.mem_singleton] at hqp₀; subst hqp₀
                  simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                  obtain ⟨_, _, hslot_eq⟩ := hqslot
                  have hs₀ : s₀ = σ := by cases hslot_eq; rfl
                  subst hs₀
                  have htp := hproj_sum _ r₀ hp₀A
                  cases htp
              | projBorrows _ _ _ | keyPres _ _ _
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp only [AbsProj.expandSymSumRight, List.mem_singleton] at hqp₀; subst hqp₀
                simp [LLBCSharp.AbsProj.projLoansSlotData?] at hqslot
          · simp at hep
        | _ => simp [expandSymSumRightEntry] at hep
    have hextra_nd : (extraTable.map Prod.fst).Nodup := by
      refine nodup_map_fst_flatMap_single_of_filterMap_nodup
        (List.nodup_append.mp hnd_in).2.1 ?_ ?_
      · intro p hp e he
        cases p with
        | projBorrows _ _ _ | keyPres _ _ _
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymSumRightEntry] at he
        | projLoans σ' τ' R' =>
          by_cases hs : (σ' == σ) = true
          · have hsc : σ' = σ := beq_iff_eq.mp hs; subst hsc
            have htp := hproj_sum τ' R' hp
            cases htp with | @sum τ₀' τ₁' _ _ _ _ =>
            dsimp only [expandSymSumRightEntry] at he
            simp only [hs, ↓reduceIte] at he
            dsimp only [LLBCSharp.AbsProj.projLoansSlotData?]
            cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
              simp [h0, h1] at he
            · subst he; simp [giveBackDataTy?, h0, h1]
            · subst he; simp [giveBackDataTy?, h0, h1]
            · subst he; simp [giveBackDataTy?, h0, h1]
          · cases τ' <;> simp [expandSymSumRightEntry, hs] at he
      · intro p _
        cases p with
        | projBorrows _ _ _ | keyPres _ _ _
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymSumRightEntry]
        | projLoans σ' τ' R' =>
          cases τ' with
          | sum a b =>
            dsimp only [expandSymSumRightEntry]
            by_cases hs : (σ' == σ) = true
            · simp only [hs, ↓reduceIte]
              cases giveBackDataTy? R' a <;> cases giveBackDataTy? R' b <;> simp
            · simp [hs]
          | _ => simp [expandSymSumRightEntry]
    have hcomb_nd : ((extraTable ++ remTable).map Prod.fst).Nodup := by
      rw [List.map_append]
      exact List.nodup_append.mpr ⟨hextra_nd, hrem_nd, fun k₁ hk₁ k₂ hk₂ heq => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk₁
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk₂
        exact hextra_disj e he k hk heq⟩
    have hloans_map : (A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).map
        (lookupSlotDataVal (extraTable ++ remTable)) = remVals.take A.numLoansMut := by
      let loans := A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))
      have hlen_l : loans.length = A.numLoansMut := by
        simp [loans, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut]
      have hdisj_l : ∀ x ∈ loans, ∀ e ∈ extraTable, e.1 ≠ x := by
        intro x hx e he heq
        obtain ⟨⟨ℓ, _⟩, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, _, hep⟩ := List.mem_flatMap.mp he
        cases p with
        | projLoans _ τ' R' =>
          cases τ' with
          | sum τ₀' τ₁' =>
            dsimp only [expandSymSumRightEntry] at hep; split at hep
            · cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
                simp only [h0, h1, List.mem_singleton, List.not_mem_nil] at hep
              · rw [hep] at heq; cases heq
              · rw [hep] at heq; cases heq
              · rw [hep] at heq; cases heq
            · simp at hep
          | _ => simp [expandSymSumRightEntry] at hep
        | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymSumRightEntry] at hep
      have h1 : (remVals.take A.numLoansMut).length = loans.length := by
        rw [hlen_l, List.length_take_of_le]
        rw [hlen_rem, LLBCSharp.RegionAbs.numInSlots, LLBCSharp.RegionAbs.inSlotData_length]
        exact Nat.le_add_right _ _
      have hrem_split : remTable = loans.zip (remVals.take A.numLoansMut) ++
          A'.projLoansData.zip (remVals.drop A.numLoansMut) := by
        have hzip_lhs : remTable = (loans ++ A'.projLoansData).zip
            (remVals.take A.numLoansMut ++ remVals.drop A.numLoansMut) := by
          simp only [remTable, LLBCSharp.RegionAbs.inSlotData, List.take_append_drop]; rfl
        rw [hzip_lhs, List.zip_append h1.symm]
      rw [hrem_split, ← List.append_assoc]
      exact map_lookupSlotDataVal_pfx_zip_append extraTable loans (remVals.take A.numLoansMut)
        (A'.projLoansData.zip (remVals.drop A.numLoansMut)) hdisj_l (List.nodup_append.mp hnd_in).1 h1
    have hdrop_rem : remVals.drop A.numLoansMut =
        A'.projLoansData.map (lookupSlotDataVal remTable) := by
      let loans := A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))
      have h1 : (remVals.take A.numLoansMut).length = loans.length := by
        simp only [loans, List.length_map, LLBCSharp.RegionAbs.loansMutData_length,
          LLBCSharp.RegionAbs.numLoansMut]
        rw [List.length_take_of_le]
        rw [hlen_rem, LLBCSharp.RegionAbs.numInSlots, LLBCSharp.RegionAbs.inSlotData_length]
        exact Nat.le_add_right _ _
      have h2 : (remVals.drop A.numLoansMut).length = A'.projLoansData.length := by
        rw [List.length_drop, hlen_rem, LLBCSharp.RegionAbs.numInSlots,
          LLBCSharp.RegionAbs.inSlotData_length]
        change A.numLoansMutI + A'.projLoansData.length - A.numLoansMutI = _
        exact Nat.add_sub_cancel_left _ _
      have hrem_split : remTable = loans.zip (remVals.take A.numLoansMut) ++
          A'.projLoansData.zip (remVals.drop A.numLoansMut) := by
        have hzip_lhs : remTable = (loans ++ A'.projLoansData).zip
            (remVals.take A.numLoansMut ++ remVals.drop A.numLoansMut) := by
          simp only [remTable, LLBCSharp.RegionAbs.inSlotData, List.take_append_drop]; rfl
        rw [hzip_lhs, List.zip_append h1.symm]
      have hdisj' : ∀ x ∈ A'.projLoansData, ∀ q ∈ loans.zip (remVals.take A.numLoansMut), q.1 ≠ x := by
        intro x hx q hq heq
        exact (List.nodup_append.mp hnd_in').2.2 q.1 (List.of_mem_zip hq).1 x hx heq
      rw [hrem_split]
      simpa [List.append_nil] using (map_lookupSlotDataVal_pfx_zip_append
        (loans.zip (remVals.take A.numLoansMut)) A'.projLoansData (remVals.drop A.numLoansMut) []
        hdisj' (List.nodup_append.mp hnd_in').2.1 h2).symm
    have hpmut_step : ∀ ps : List LLBCSharp.AbsProj,
        (∀ p ∈ ps, p ∈ A.projs) →
        absProjMutInputs (GF := GF) γt S_sym' (ps.flatMap f)
          ((ps.flatMap f).filterMap LLBCSharp.AbsProj.projLoansSlotData? |>.map (lookupSlotDataVal remTable)) ⊢
        absProjMutInputs γt S_sym ps
          ((ps.filterMap LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable))) := by
      intro ps hsub
      induction ps with
      | nil => exact .rfl
      | cons p ps ih =>
        have ih' := ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        have hpA : p ∈ A.projs := hsub p List.mem_cons_self
        cases p with
        | projBorrows _ _ _ | keyPres _ _ _
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
        | projLoans σ' τ' R' =>
          rw [List.flatMap_cons]
          by_cases heq : σ' = σ
          · subst σ'
            dsimp only [f, LLBCSharp.AbsProj.expandSymSumRight]
            have htp := hproj_sum τ' R' hpA
            cases htp with | @sum τ₀' τ₁' _ _ _ _ =>
            simp only [beq_self_eq_true, ↓reduceIte]
            cases h1 : giveBackDataTy? R' τ₁' with
            | none =>
              have hsplit_pm : absProjMutInputs (GF := GF) γt S_sym'
                  ((if τ₁'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₁ τ₁' R'] else []) ++
                    ps.flatMap (AbsProj.expandSymSumRight σ σ₁ τ₁))
                  ((((if τ₁'.containsAnyRegion R' = Bool.true then [LLBCSharp.AbsProj.projLoans σ₁ τ₁' R'] else []) ++
                      ps.flatMap (AbsProj.expandSymSumRight σ σ₁ τ₁)).filterMap
                    LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) =
                  absProjMutInputs γt S_sym' (ps.flatMap (AbsProj.expandSymSumRight σ σ₁ τ₁))
                    (((ps.flatMap (AbsProj.expandSymSumRight σ σ₁ τ₁)).filterMap
                      LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) := by
                by_cases hc1 : τ₁'.containsAnyRegion R' = Bool.true <;>
                  simp [hc1, absProjMutInputs, LLBCSharp.AbsProj.projLoansSlotData?, h1]
              rw [hsplit_pm]
              cases h0 : giveBackDataTy? R' τ₀' with
              | none =>
                have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = none := by simp [giveBackDataTy?, h0, h1]
                simp only [absProjMutInputs, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?, hgb, Option.map_none]
                exact ih'
              | some d₀ =>
                have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = some (.sum d₀ .unit) := by
                  simp [giveBackDataTy?, h0, h1]
                simp only [absProjMutInputs, List.filterMap_cons, List.map_cons,
                  LLBCSharp.AbsProj.projLoansSlotData?, hgb, Option.map_some]
                have hmem_ex : ((LLBCSharp.SlotKey.symProj σ R', d₀.sum DataTy.unit),
                    DataVal.inr (DataVal.lit .unit)) ∈ extraTable :=
                  List.mem_flatMap.mpr ⟨.projLoans σ (.sum τ₀' τ₁') R', hpA, by
                    simp [expandSymSumRightEntry, h0, h1]⟩
                rw [lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)]
                dsimp only [projMutAtom]; rw [hS_old_eq]; dsimp only; rw [hlv_old]
                rw [ProjResMut.expandSymSum_right_some hgb]
                exact BI.emp_sep.2.trans (BI.sep_mono (ProjResMut_unit_of_giveBackDataTy?_none v₁ h1) ih')
            | some d₁ =>
              have hc1 : τ₁'.containsAnyRegion R' = Bool.true := containsAnyRegion_of_giveBackDataTy?_some h1
              let o₀ := giveBackDataTy? R' τ₀'
              have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = some (.sum (o₀.getD .unit) d₁) := by
                dsimp only [giveBackDataTy?, o₀]; rw [h1]; cases giveBackDataTy? R' τ₀' <;> rfl
              simp only [hc1, ↓reduceIte, List.singleton_append,
                List.filterMap_cons, List.map_cons, LLBCSharp.AbsProj.projLoansSlotData?,
                Option.map_some, absProjMutInputs, h1, hgb]
              have hmem_ex : ((LLBCSharp.SlotKey.symProj σ R', .sum (o₀.getD .unit) d₁), DataVal.inr
                  (lookupSlotDataVal remTable (.symProj σ₁ R', d₁))) ∈ extraTable :=
                List.mem_flatMap.mpr ⟨.projLoans σ (.sum τ₀' τ₁') R', hpA, by
                  simp [expandSymSumRightEntry, h1, o₀]⟩
              rw [lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)]
              dsimp only [projMutAtom]; rw [hS₁_eq]; dsimp only; rw [hlv₁, hS_old_eq]; dsimp only; rw [hlv_old]
              rw [ProjResMut.expandSymSum_right_some hgb]
              exact BI.sep_mono .rfl ih'
          · have hstep : f (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
              cases τ' <;> simp [f, AbsProj.expandSymSumRight, beq_false_of_ne heq]
            rw [hstep, List.singleton_append]
            dsimp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?, absProjMutInputs]
            cases hgb : giveBackDataTy? R' τ' with
            | none => simp only [Option.map_none]; exact ih'
            | some d' =>
              simp only [Option.map_some, List.map_cons, projMutAtom]
              have hdisj_ex : ∀ e ∈ extraTable, e.1 ≠ (LLBCSharp.SlotKey.symProj σ' R', d') := by
                intro e he heq_k
                obtain ⟨q, _, hqe⟩ := List.mem_flatMap.mp he
                cases q with
                | projBorrows _ _ _ | keyPres _ _ _
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymSumRightEntry] at hqe
                | projLoans _ t₀ r₀ =>
                  cases t₀ with
                  | sum a₀ b₀ =>
                    dsimp only [expandSymSumRightEntry] at hqe; split at hqe
                    · cases h0 : giveBackDataTy? r₀ a₀ <;> cases h1 : giveBackDataTy? r₀ b₀ <;>
                        simp only [h0, h1, List.mem_singleton] at hqe
                      · simp at hqe
                      · subst hqe; exact heq (by cases heq_k; rfl)
                      · subst hqe; exact heq (by cases heq_k; rfl)
                      · subst hqe; exact heq (by cases heq_k; rfl)
                    · simp at hqe
                  | _ => simp [expandSymSumRightEntry] at hqe
              rw [lookupSlotDataVal_append_left extraTable remTable _ hdisj_ex]
              have hS := hS_other (.projLoans σ' τ' R') hpA heq
              dsimp only [LLBCSharp.AbsProj.symId] at hS
              rw [hS]
              exact BI.sep_mono .rfl ih'
    have hlen_full : fullArgs.length = A.numInSlots := by simp [fullArgs, LLBCSharp.RegionAbs.numInSlots]
    have htake_full : fullArgs.take A.numLoansMut = remVals.take A.numLoansMut := by
      simp only [fullArgs, List.map_append]
      rw [List.take_append_of_le_length
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut])]
      rw [List.take_of_length_le
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut])]
      exact hloans_map
    have hdrop_full : fullArgs.drop A.numLoansMut =
        (A.projs.filterMap LLBCSharp.AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable)) := by
      simp only [fullArgs, List.map_append]
      rw [List.drop_append_of_le_length
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut])]
      rw [List.drop_of_length_le
        (by simp [List.length_map, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut]),
        List.nil_append]; rfl
    have hwp' : wrapBackExpandSumRight σ σ₁ τ₀ τ₁ A v_back remVals = v_back fullArgs := by
      dsimp only [wrapBackExpandSumRight]
      rw [List.drop_of_length_le (by simpa [LLBCSharp.RegionAbs.numInSlots] using Nat.le_of_eq hlen_rem),
        List.append_nil]
    irevert Hwp; rw [hwp']; iintro Hwp
    have hmut_eq : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A') (remVals.take A'.numLoansMut) =
        absMutLoanInputs γt L (regionAbsLoanMutTys A) (fullArgs.take A.numLoansMut) := by
      change absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A) (remVals.take A.numLoansMut) = _
      rw [htake_full]
    irevert Hmut; rw [hmut_eq]; iintro Hmut0
    have hpmut_eq : absProjMutInputs (GF := GF) γt S_sym' A'.projs (remVals.drop A'.numLoansMut) =
        absProjMutInputs γt S_sym' (A.projs.flatMap f)
          ((A.projs.flatMap f).filterMap LLBCSharp.AbsProj.projLoansSlotData? |>.map (lookupSlotDataVal remTable)) := by
      change absProjMutInputs (GF := GF) γt S_sym' (A.projs.flatMap f) (remVals.drop A.numLoansMut) = _
      rw [hdrop_rem]; rfl
    irevert Hpmut'; rw [hpmut_eq]
    iintro Hpmut_in
    ihave Hpmut0 := (hpmut_step A.projs (fun _ h => h)) $$ Hpmut_in
    irevert Hpmut0; rw [← hdrop_full]; iintro Hpmut0
    ihave Hpsi0 := hpsi_step $$ Hpsi'
    imod Hfun $$ %fullArgs %Φ_panic %Ψ %ls_in %⟨hlen_full, hnd_in_ls, hcov_in⟩
      Hwp Hmut0 Hpmut0 Hpm Hshr Hraw Hpsh Hpsi0 with
      ⟨%retHVs, %ls_out, %hout, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro; iexists retHVs, ls_out; isplitl []; · ipureintro; exact hout
    iframe HΨ Hshr_out
    have hbor_tys_eq : regionAbsBorrowMutTys (A.expandSymSumRight σ σ₁ τ₁) = regionAbsBorrowMutTys A := rfl
    have hnb_eq : (A.expandSymSumRight σ σ₁ τ₁).numBorrowsMut = A.numBorrowsMut := rfl
    have hpe_kp' : ∀ p ∈ regionAbsBorrowMutTys A,
        absProjKeyPresFor? p.1 (A.expandSymSumRight σ σ₁ τ₁).projs = absProjKeyPresFor? p.1 A.projs := hpe_kp
    isplitl [Hkp]
    · rw [hbor_tys_eq, hnb_eq, ← absMutBorrowOutputsWithKP_congr_projs hpe_kp']
      iapply (absMutBorrowOutputsWithKP_congr_symCtx (projs := A.projs)
        (fun ℓ s t hm => by
          have hS := hS_other (.keyPres ℓ s t) hm (fun heq => by
            dsimp only [LLBCSharp.AbsProj.symId] at heq
            exact hno_kp ℓ t (heq ▸ hm))
          dsimp only [LLBCSharp.AbsProj.symId] at hS; exact hS)) $$ Hkp
    isplitl [Hpout]; · rw [hnb_eq, ← hpout_same]; iexact Hpout
    · rw [← hpso_same]; iexact Hpso

theorem OwnAbsEntry.expandSymSumRight {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    {σ σ₁ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {v₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {shr₁ : ShrList} {isOwn : Bool} {backA : BackClosure Eff}
    (hS_old : S_sym σ = some (if isOwn then .owned (.right v₁ τ₀_llbc) shr₁
      else .shared (.right v₁ τ₀_llbc) shr₁))
    (hS₁ : ∃ r₁ : SymReal, S_sym' σ₁ = some r₁ ∧ r₁.lv = v₁ ∧ r₁.shrOrig = shr₁)
    (hS_other : ∀ p ∈ A.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hproj_sum : ∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ A.projs →
      LLBCSharp.EqUpToRegions τ' (.sum τ₀ τ₁))
    (hno_pb : ∀ τ' R, LLBCSharp.AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hno_kp : ∀ ℓ τ', LLBCSharp.AbsProj.keyPres ℓ σ τ' ∈ A.projs → False)
    (hnd_in : A.inSlotData.Nodup)
    (hnd_in' : (A.expandSymSumRight σ σ₁ τ₁).inSlotData.Nodup)
    (hne₁ : σ₁ ≠ σ)
    (hshr_none₁ : ∀ τ₀' τ₁' R, LLBCSharp.AbsProj.projLoans σ (.sum τ₀' τ₁') R ∈ A.projs →
      τ₁'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₁ τ₁' v₁)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId = some (wrapBackExpandSumRight σ σ₁ τ₀ τ₁ A backA)) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym' ρ' q_req f_out (A.expandSymSumRight σ σ₁ τ₁) := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  isplitl []; · dsimp only [LLBCSharp.RegionAbs.expandSymSumRight]; iexact Hag
  iexists (wrapBackExpandSumRight σ σ₁ τ₀ τ₁ A backA), rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨hback_new, hq⟩
  iframe Hraw Hpsh Hpmh
  iapply (InterpAbs.expandSymSumRight hS_old hS₁ hS_other hproj_sum hno_pb hno_kp hnd_in hnd_in'
    hne₁ hshr_none₁) $$ Hinterp

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutLoanInputs_append {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {slots₀ slots₁ : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs₀ hvs₁ : List DataVal},
      hvs₀.length = slots₀.length →
      absMutLoanInputs (GF := GF) γt L (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) ⊣⊢
        absMutLoanInputs γt L slots₀ hvs₀ ∗ absMutLoanInputs γt L slots₁ hvs₁
  | [], _, hvs₀, _, h => by
    cases hvs₀ with
    | nil => exact BI.emp_sep.symm
    | cons _ _ => simp at h
  | (ℓ, τ) :: rest, slots₁, hvs₀, hvs₁, h => by
    cases hvs₀ with
    | nil => simp at h
    | cons hv hvs₀' =>
      dsimp only [List.cons_append, absMutLoanInputs]
      exact (BI.sep_congr_right (absMutLoanInputs_append (slots₀ := rest) (hvs₀ := hvs₀')
        (Nat.succ.inj h))).trans BI.sep_assoc.symm

/-- Expanding `.symB σ (.refMut r τ₀)` across `ReorgITreeM.expandSymRefMut`: converts the owned
    `.projLoans σ (.refMut r τ₀) R_reg` into a concrete `.loanMut ℓ τ₀` slot inside `A_owner`,
    threading `dv_ℓ` via `wrapBackExpandRefMut`. -/
theorem InterpAbs.expandSymRefMut {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    {pre suf : List LLBCSharp.AbsProj} {σ : LLBCSharp.SymId} {r : LLBCSharp.RegionVar}
    {τ₀ : LLBCSharp.Ty} {R_reg : List LLBCSharp.RegionVar}
    {ℓ : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {r_sym : SymReal}
    (hprojs : A.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
    (hmemReg : r ∈ R_reg)
    (hnoBor : τ₀.hasBorrows = Bool.false)
    (hS_old : S_sym σ = some r_sym)
    (hlv : r_sym.lv = .borrowMut ℓ_pl v_in)
    (hL_new : L' ℓ = ℓ_pl)
    (hL_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ')
    (hq : ∀ ℓ', (q_req ℓ').isSome = Bool.true → A.containsLoanShr ℓ' = Bool.true)
    (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R_reg))
    (hnd_in' : ({ A with vals := A.vals ++ [LLBCSharp.Val.loanMut ℓ τ₀], projs := pre ++ suf }).inSlotData.Nodup) :
    let A' := { A with vals := A.vals ++ [LLBCSharp.Val.loanMut ℓ τ₀], projs := pre ++ suf }
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L' S S_sym A' (wrapBackExpandRefMut σ R_reg ℓ τ₀ A A' v_back)
        q_req rawHeld projShrHeld projMutHeld f_out := by
  intro A'
  refine (InterpAbs.congr_loanMap hL_old hq).trans ?_
  have hgb : giveBackDataTy? R_reg (.refMut r τ₀) = some (eraseTyData τ₀) := by
    simp [giveBackDataTy?, hmemReg]
  have hmut_tys : regionAbsLoanMutTys A' = regionAbsLoanMutTys A ++ [(ℓ, τ₀)] := by
    simp [A', regionAbsLoanMutTys, activeLoanMutTys]
  have hmut_len : A'.numLoansMut = A.numLoansMut + 1 := by
    rw [← regionAbsLoanMutTys_length A', hmut_tys, List.length_append, List.length_singleton,
      regionAbsLoanMutTys_length A]
  have hbor_tys : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := by
    simp [A', regionAbsBorrowMutTys, activeBorrowMutTys]
  have hbor_len : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor_tys, regionAbsBorrowMutTys_length A]
  have hbshr : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ' := fun ℓ' => by
    simp [A', LLBCSharp.RegionAbs.containsBorrowShrRes, LLBCSharp.Val.containsBorrowShrRes]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length, hbor_tys, A', hprojs,
      List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?,
      List.filterMap_nil, List.append_nil, List.length_append]
  let loansA := A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))
  let preSlots := pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?
  let sufSlots := suf.filterMap LLBCSharp.AbsProj.projLoansSlotData?
  have hin_A : A.inSlotData = (loansA ++ preSlots) ++ [(.symProj σ R_reg, eraseTyData τ₀)] ++ sufSlots := by
    simp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.projLoansData, hprojs,
      List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?,
      hgb, Option.map_some, List.filterMap_nil, loansA, preSlots, sufSlots, List.append_assoc]
  have hin_A' : A'.inSlotData = (loansA ++ [(.loan ℓ, eraseTyData τ₀)]) ++ (preSlots ++ sufSlots) := by
    simp only [A', LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.loansMutData,
      LLBCSharp.RegionAbs.projLoansData, Val.activeLoansMutData, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.map_cons,
      List.map_nil, List.filterMap_append, loansA, preSlots, sufSlots, List.append_assoc]
  have hnot_slot : (.symProj σ R_reg, eraseTyData τ₀) ∉ (loansA ++ preSlots) ++ sufSlots := by
    intro hmem
    dsimp only [loansA, preSlots, sufSlots] at hmem
    simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hmem
    rcases hmem with (⟨⟨ℓ', _⟩, _, heq⟩ | ⟨p, hp, hsl⟩) | ⟨p, hp, hsl⟩
    · cases heq
    · cases p with
      | projLoans σ₁ τ₁ R₁ =>
        simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsl
        obtain ⟨_, _, heq⟩ := hsl; cases heq
        exact huniqSlot (.projLoans σ τ₁ R_reg) (List.mem_append_left _ hp) ⟨rfl, rfl, rfl⟩
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hsl
    · cases p with
      | projLoans σ₁ τ₁ R₁ =>
        simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsl
        obtain ⟨_, _, heq⟩ := hsl; cases heq
        exact huniqSlot (.projLoans σ τ₁ R_reg) (List.mem_append_right _ hp) ⟨rfl, rfl, rfl⟩
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hsl
  have hkp_eq : ∀ p ∈ regionAbsBorrowMutTys A,
      absProjKeyPresFor? p.1 A'.projs = absProjKeyPresFor? p.1 A.projs := fun p _ => by
    dsimp only [A']; rw [hprojs]
    suffices h : ∀ ps, absProjKeyPresFor? p.1 (ps ++ suf) =
        absProjKeyPresFor? p.1 (ps ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf) from h pre
    intro ps
    induction ps with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | keyPres _ _ _ =>
        dsimp only [List.cons_append, List.append_assoc, absProjKeyPresFor?]
        split
        · rfl
        · exact ih
      | projLoans _ _ _ | projBorrows _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih
  dsimp only [InterpAbs]
  rw [hmut_tys, hmut_len, hbor_tys, hbor_len, hnout]
  iintro ⟨%hfout, Hboth⟩
  isplitl []
  · ipureintro; exact fun ℓ' => by rw [hfout, hbshr]
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd_in Hshr Hraw Hpsh Hpsi'
    have hpsi_eq : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
        absProjShrInputs γt S_sym (pre ++ suf) := by
      rw [hprojs, List.append_assoc]
      refine (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
        pre ([.projLoans σ (.refMut r τ₀) R_reg] ++ suf)).trans ?_
      dsimp only [List.singleton_append, absProjShrInputs, projShrAtom]
      rw [hS_old]; dsimp only; rw [hlv]
      exact (BI.sep_congr_right BI.emp_sep).trans
        (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi']
    · iapply hpsi_eq.mpr; iexact Hpsi'
    imod Hrel $$ %hp %ls_in %hnd_in Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []
    · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    · have hpso_iff : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊣⊢
          absProjShrOutputs γt S_sym (pre ++ suf) := by
        rw [hprojs, List.append_assoc]
        exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
            pre ([.projLoans σ (.refMut r τ₀) R_reg] ++ suf)).trans
          ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
            (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)
      iapply hpso_iff.mp $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %remVals %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_ls, %hcov_ls⟩ Hwp Hmut' Hpmut' Hpm Hshr Hraw Hpsh Hpsi'
    let remTable := A'.inSlotData.zip remVals
    have hlen_loansA : loansA.length = A.numLoansMut := by
      simp [loansA, LLBCSharp.RegionAbs.loansMutData_length, LLBCSharp.RegionAbs.numLoansMut]
    have hnd_A'_slots : A'.inSlotData.Nodup := hnd_in'
    have hlen_rem' : remVals.length = A'.inSlotData.length := hlen_rem
    have hlen_loansA_le : A.numLoansMut + 1 ≤ remVals.length := by
      rw [hlen_rem', hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]
      omega
    let dv_ℓ := remVals[A.numLoansMut]'(by omega)
    have hrem_split : remVals = remVals.take A.numLoansMut ++ [dv_ℓ] ++ remVals.drop (A.numLoansMut + 1) := by
      conv => lhs; rw [← List.take_append_drop A.numLoansMut remVals]
      rw [List.append_assoc]
      congr 1
      have hne_nil : remVals.drop A.numLoansMut = dv_ℓ :: remVals.drop (A.numLoansMut + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      rw [hne_nil, List.singleton_append]
    have hdv_lookup : lookupSlotDataVal remTable (.loan ℓ, eraseTyData τ₀) = dv_ℓ := by
      have hnd_rem : (remTable.map Prod.fst).Nodup := by
        rw [List.map_fst_zip (Nat.le_of_eq hlen_rem.symm)]; exact hnd_A'_slots
      refine lookupSlotDataVal_of_mem_nodup hnd_rem ?_
      have hidx_slot : A'.inSlotData[A.numLoansMut]'(by
          rw [hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]; omega) =
          (.loan ℓ, eraseTyData τ₀) := by
        simp only [hin_A', List.append_assoc]
        rw [List.getElem_append_right (by omega)]
        simp only [hlen_loansA, Nat.sub_self]; rfl
      have hmem_zip : (A'.inSlotData[A.numLoansMut]'(by
          rw [hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]; omega),
          remVals[A.numLoansMut]'(by omega)) ∈ remTable := by
        have hz : (A'.inSlotData[A.numLoansMut]'(by
            rw [hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]; omega),
            remVals[A.numLoansMut]'(by omega)) = remTable[A.numLoansMut]'(by
            simp only [remTable, List.length_zip, hlen_rem']; omega) :=
          (List.getElem_zip (l := A'.inSlotData) (l' := remVals)).symm
        rw [hz]
        exact List.getElem_mem _
      rwa [hidx_slot] at hmem_zip
    have hnot_pre : (.symProj σ R_reg, eraseTyData τ₀) ∉
        (loansA ++ [(.loan ℓ, eraseTyData τ₀)]) ++ (preSlots ++ sufSlots) := by
      intro hm; simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with (h | h) | h
      · exact hnot_slot (List.mem_append_left _ (List.mem_append_left _ h))
      · cases h
      · rcases h with h1 | h2
        · exact hnot_slot (List.mem_append_left _ (List.mem_append_right _ h1))
        · exact hnot_slot (List.mem_append_right _ h2)
    have hmap_rem : A.inSlotData.map (lookupSlotDataVal (((.symProj σ R_reg, eraseTyData τ₀), dv_ℓ) :: remTable)) =
        (remVals.take A.numLoansMut ++ preSlots.map (lookupSlotDataVal remTable)) ++
        [dv_ℓ] ++ sufSlots.map (lookupSlotDataVal remTable) := by
      let k0 := (LLBCSharp.SlotKey.symProj σ R_reg, eraseTyData τ₀)
      have hl_eq : loansA.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) = remVals.take A.numLoansMut := by
        have hlen1 : (remVals.take A.numLoansMut).length = loansA.length := by
          rw [List.length_take_of_le (by omega), hlen_loansA]
        have hrem_zip : remTable = loansA.zip (remVals.take A.numLoansMut) ++
            ([(LLBCSharp.SlotKey.loan ℓ, eraseTyData τ₀)] ++ (preSlots ++ sufSlots)).zip (dv_ℓ :: remVals.drop (A.numLoansMut + 1)) := by
          dsimp only [remTable]
          rw [hin_A', List.append_assoc]
          conv => lhs; rw [hrem_split, List.append_assoc]
          rw [List.zip_append hlen1.symm]; rfl
        rw [hrem_zip, ← List.append_assoc]
        have hdisj1 : ∀ x ∈ loansA, ∀ q ∈ ([(k0, dv_ℓ)] : List ((SlotKey × DataTy) × DataVal)), q.1 ≠ x :=
          fun x hx q hq heq => by
            simp only [List.mem_singleton] at hq; subst hq
            dsimp only [k0] at heq; rw [← heq] at hx
            exact hnot_slot (List.mem_append_left _ (List.mem_append_left _ hx))
        have hnd_loansA : loansA.Nodup :=
          (List.nodup_append.mp (List.nodup_append.mp (by simpa only [hin_A'] using hnd_A'_slots)).1).1
        exact map_lookupSlotDataVal_pfx_zip_append [(k0, dv_ℓ)] loansA (remVals.take A.numLoansMut) _
          hdisj1 hnd_loansA hlen1
      have hlookup_k0 : lookupSlotDataVal ((k0, dv_ℓ) :: remTable) k0 = dv_ℓ := by
        simp [lookupSlotDataVal, List.findSome?]
      have hp_eq : preSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) =
          preSlots.map (lookupSlotDataVal remTable) := by
        apply List.map_congr_left; intro p hp
        dsimp only [lookupSlotDataVal, List.findSome?_cons]
        have hne : (k0 == p) = Bool.false := beq_false_of_ne fun heq => by
          have hp' : (LLBCSharp.SlotKey.symProj σ R_reg, eraseTyData τ₀) ∈ preSlots := by
            dsimp only [k0] at heq; rwa [← heq] at hp
          exact hnot_slot (List.mem_append_left _ (List.mem_append_right _ hp'))
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hs_eq : sufSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) =
          sufSlots.map (lookupSlotDataVal remTable) := by
        apply List.map_congr_left; intro p hp
        dsimp only [lookupSlotDataVal, List.findSome?_cons]
        have hne : (k0 == p) = Bool.false := beq_false_of_ne fun heq => by
          have hp' : (LLBCSharp.SlotKey.symProj σ R_reg, eraseTyData τ₀) ∈ sufSlots := by
            dsimp only [k0] at heq; rwa [← heq] at hp
          exact hnot_slot (List.mem_append_right _ hp')
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [hin_A, List.map_append, List.map_append, List.map_append, List.map_singleton,
        hl_eq, hp_eq, hs_eq, hlookup_k0]
    have hrem_proj : remVals.drop (A.numLoansMut + 1) =
        (preSlots ++ sufSlots).map (lookupSlotDataVal remTable) := by
      let headSlots := loansA ++ [(LLBCSharp.SlotKey.loan ℓ, eraseTyData τ₀)]
      have hlen_head : (remVals.take A.numLoansMut ++ [dv_ℓ]).length = headSlots.length := by
        simp [headSlots, hlen_loansA]; omega
      have hlen_tail : (remVals.drop (A.numLoansMut + 1)).length = (preSlots ++ sufSlots).length := by
        simp only [List.length_drop, hlen_rem', hin_A', List.length_append, List.length_singleton, hlen_loansA]
        omega
      have hrem_zip : remTable = headSlots.zip (remVals.take A.numLoansMut ++ [dv_ℓ]) ++
          (preSlots ++ sufSlots).zip (remVals.drop (A.numLoansMut + 1)) := by
        dsimp only [remTable]; rw [hin_A']
        conv => lhs; rw [hrem_split]
        rw [List.zip_append hlen_head.symm]
      have hnd_slots' : (headSlots ++ (preSlots ++ sufSlots)).Nodup := by
        dsimp only [headSlots]; rwa [← hin_A']
      have hdisj_t : ∀ x ∈ preSlots ++ sufSlots, ∀ q ∈ headSlots.zip (remVals.take A.numLoansMut ++ [dv_ℓ]), q.1 ≠ x := by
        intro x hx q hq heq
        have hnd := (List.nodup_append.mp hnd_slots').2.2
        exact hnd q.1 (List.of_mem_zip hq).1 x hx heq
      rw [hrem_zip]
      simpa [List.append_nil] using (map_lookupSlotDataVal_pfx_zip_append
        (headSlots.zip (remVals.take A.numLoansMut ++ [dv_ℓ]))
        (preSlots ++ sufSlots) (remVals.drop (A.numLoansMut + 1)) [] hdisj_t
        (List.nodup_append.mp hnd_slots').2.1 hlen_tail).symm
    let fullArgs := A.inSlotData.map (lookupSlotDataVal (((.symProj σ R_reg, eraseTyData τ₀), dv_ℓ) :: remTable))
    have hwp' : wrapBackExpandRefMut σ R_reg ℓ τ₀ A A' v_back remVals = v_back fullArgs := by
      dsimp only [wrapBackExpandRefMut]; rw [hdv_lookup]
      rw [List.drop_of_length_le (Nat.le_of_eq hlen_rem'), List.append_nil]
    irevert Hwp; rw [hwp']; iintro Hwp
    have hlen_take_in : (remVals.take A.numLoansMut).length = (regionAbsLoanMutTys A).length := by
      rw [List.length_take_of_le (by omega), regionAbsLoanMutTys_length]
    have htake_rem : remVals.take (A.numLoansMut + 1) = remVals.take A.numLoansMut ++ [dv_ℓ] := by
      rw [← List.take_append_drop A.numLoansMut (remVals.take (A.numLoansMut + 1)),
        List.take_take, Nat.min_eq_left (Nat.le_succ _)]
      congr 1
      rw [List.drop_take]
      have hdrop : (remVals.drop A.numLoansMut).take 1 = [dv_ℓ] := by
        rw [List.drop_eq_getElem_cons (by omega)]; rfl
      simpa [Nat.add_sub_cancel_left] using hdrop
    irevert Hmut'; rw [htake_rem]; iintro Hmut'
    icases (absMutLoanInputs_append hlen_take_in).mp $$ Hmut' with ⟨Hmut0, Hloan_new⟩
    have hdrop_rem_eq : remVals.drop (A.numLoansMut + 1) =
        preSlots.map (lookupSlotDataVal remTable) ++ sufSlots.map (lookupSlotDataVal remTable) := by
      rw [hrem_proj, List.map_append]
    have hlen_pre_p : (preSlots.map (lookupSlotDataVal remTable)).length =
        (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length := by
      simp [preSlots]
    irevert Hpmut'; rw [hdrop_rem_eq]; iintro Hpmut'
    icases (absProjMutInputs_append hlen_pre_p).mp $$ Hpmut' with ⟨Hpm_pre, Hpm_suf⟩
    ihave Hloan_proj : projMutAtom (GF := GF) γt S_sym σ (.refMut r τ₀) R_reg dv_ℓ $$ [Hloan_new]
    · dsimp only [projMutAtom]
      rw [hS_old]; dsimp only; rw [hlv]
      iapply (ProjResMut.expandSymRefMut (by simp [hmemReg])).mpr
      irevert Hloan_new; dsimp only [absMutLoanInputs]; rw [hL_new]
      iintro ⟨⟨%v_in_llbc, Hpt, %Hop⟩, _⟩
      iexists v_in_llbc; iframe Hpt; ipureintro; exact ⟨hnoBor, Hop⟩
    have hlen_full : fullArgs.length = A.numInSlots := by simp [fullArgs, LLBCSharp.RegionAbs.numInSlots]
    have htake_full : fullArgs.take A.numLoansMut = remVals.take A.numLoansMut := by
      dsimp only [fullArgs]; rw [hmap_rem, List.append_assoc, List.take_append_of_le_length
        (by rw [List.length_append, List.length_take_of_le (by omega)]; exact Nat.le_add_right _ _)]
      exact List.take_left' (List.length_take_of_le (by omega))
    have hdrop_full : fullArgs.drop A.numLoansMut =
        preSlots.map (lookupSlotDataVal remTable) ++ dv_ℓ :: sufSlots.map (lookupSlotDataVal remTable) := by
      dsimp only [fullArgs]; rw [hmap_rem, List.append_assoc, List.drop_append_of_le_length
        (by rw [List.length_append, List.length_take_of_le (by omega)]; exact Nat.le_add_right _ _)]
      rw [List.drop_append_of_le_length (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _),
        List.drop_of_length_le (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _),
        List.nil_append, List.singleton_append]
    ihave Hmut0' : absMutLoanInputs (GF := GF) γt L' (regionAbsLoanMutTys A) (fullArgs.take A.numLoansMut) $$ [Hmut0]
    · rw [htake_full]; iexact Hmut0
    ihave Hpmut0 : absProjMutInputs (GF := GF) γt S_sym A.projs (fullArgs.drop A.numLoansMut) $$
        [Hpm_pre Hloan_proj Hpm_suf]
    · rw [hdrop_full, hprojs, List.append_assoc]
      iapply (absProjMutInputs_append hlen_pre_p).mpr
      isplitl [Hpm_pre]; · iexact Hpm_pre
      dsimp only [List.singleton_append, absProjMutInputs]; rw [hgb]; dsimp only
      iframe Hloan_proj Hpm_suf
    have hpsi_eq : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
        absProjShrInputs γt S_sym (pre ++ suf) := by
      rw [hprojs, List.append_assoc]
      refine (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
        pre ([.projLoans σ (.refMut r τ₀) R_reg] ++ suf)).trans ?_
      dsimp only [List.singleton_append, absProjShrInputs, projShrAtom]
      rw [hS_old]; dsimp only; rw [hlv]
      exact (BI.sep_congr_right BI.emp_sep).trans
        (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm
    ihave Hpsi0 : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi']
    · iapply hpsi_eq.mpr; iexact Hpsi'
    imod Hfun $$ %fullArgs %Φ_panic %Ψ %ls_in %⟨hlen_full, hnd_ls, hcov_ls⟩
      Hwp Hmut0' Hpmut0 Hpm Hshr Hraw Hpsh Hpsi0 with
      ⟨%retHVs, %ls_out, ⟨%hret, %hnd_out, %hcov_out⟩, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact ⟨hret, hnd_out, hcov_out⟩
    iframe HΨ Hshr_out
    isplitl [Hkp]
    · dsimp only [A'] at hkp_eq ⊢
      rw [← absMutBorrowOutputsWithKP_congr_projs hkp_eq]; iexact Hkp
    isplitl [Hpout]
    · have hpout_eq : ∀ (pre suf : List LLBCSharp.AbsProj) (hvs : List DataVal),
          absProjMutOutputs (GF := GF) γt S_sym (pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf) hvs =
          absProjMutOutputs γt S_sym (pre ++ suf) hvs := by
        intro pre suf hvs; induction pre generalizing hvs with
        | nil => rfl
        | cons q qs ih =>
          cases q with
          | projLoans _ _ _ | keyPres _ _ _
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih hvs
          | projBorrows s t r' =>
            dsimp only [List.cons_append, absProjMutOutputs]
            cases giveBackDataTy? r' t with
            | none => exact ih hvs
            | some _ => cases hvs with | nil => rfl | cons _ hvs' => dsimp only; rw [ih hvs']
      rw [hprojs, hpout_eq]; iexact Hpout
    · have hpso_iff : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊣⊢
          absProjShrOutputs γt S_sym (pre ++ suf) := by
        rw [hprojs, List.append_assoc]
        exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
            pre ([.projLoans σ (.refMut r τ₀) R_reg] ++ suf)).trans
          ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
            (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)
      iapply hpso_iff.mp $$ Hpso

/-- Expanding `.symB σ (.ref r τ₀)` across `ReorgITreeM.expandSymRef` for an abstraction `A`
    updating `A.projs` to `A.expandSymRef σ σ₀ r τ₀` (`vals` unchanged). -/
theorem InterpAbs.expandSymRef {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    {σ σ₀ : LLBCSharp.SymId} {r : LLBCSharp.RegionVar} {τ₀ : LLBCSharp.Ty}
    (hno_pb : ∀ τ' R, LLBCSharp.AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hno_kp : ∀ ℓ τ', LLBCSharp.AbsProj.keyPres ℓ σ τ' ∈ A.projs → False)
    (hS_other : ∀ p ∈ A.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hproj_ref : ∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ A.projs →
      LLBCSharp.EqUpToRegions τ' (.ref r τ₀))
    (hnd_in' : (A.expandSymRef σ σ₀ r τ₀).inSlotData.Nodup)
    (hgb_τ₀ : ∀ τ' R, LLBCSharp.EqUpToRegions τ' τ₀ → giveBackDataTy? R τ' = none)
    (hpsi_rel : absProjShrInputs (GF := GF) γt S_sym' (A.expandSymRef σ σ₀ r τ₀).projs ∗ projShrHeld ⊢
      absProjShrInputs γt S_sym A.projs ∗ projShrHeld) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym' (A.expandSymRef σ σ₀ r τ₀)
        (wrapBackExpandRef σ σ₀ r τ₀ A v_back) q_req rawHeld projShrHeld projMutHeld f_out := by
  let A' := A.expandSymRef σ σ₀ r τ₀
  let f := AbsProj.expandSymRef σ σ₀ r τ₀
  have hf_loans : ∀ s t r', LLBCSharp.AbsProj.projLoans s t r' ∈ A.projs →
      ∀ q ∈ f (.projLoans s t r'), q.isProjBorrows = Bool.false ∧ q.isKeyPres = Bool.false := by
    intro s t r' _ q hq; dsimp only [f, AbsProj.expandSymRef] at hq
    cases t with
    | ref ρ' τ₀' =>
      dsimp only at hq
      split at hq
      · split at hq
        · simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
        · simp at hq
      · simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
    | _ => simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
  have hf_pb : ∀ s t r', LLBCSharp.AbsProj.projBorrows s t r' ∈ A.projs →
      f (.projBorrows s t r') = [.projBorrows s t r'] ∧ S_sym' s = S_sym s := fun s t r' hm =>
    ⟨rfl, hS_other _ hm (fun heq => hno_pb t r' (heq ▸ hm))⟩
  have hf_kp : ∀ ℓ s t, LLBCSharp.AbsProj.keyPres ℓ s t ∈ A.projs →
      f (.keyPres ℓ s t) = [.keyPres ℓ s t] := fun _ _ _ _ => rfl
  have hnin : A'.numInSlots = A.numInSlots := by
    simp only [RegionAbs.numInSlots_eq, ← regionAbsLoanMutTys_length]
    have hmv : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
    rw [hmv]; congr 2
    dsimp only [A', LLBCSharp.RegionAbs.expandSymRef]
    suffices h : ∀ ps : List LLBCSharp.AbsProj,
        (∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ ps → LLBCSharp.EqUpToRegions τ' (.ref r τ₀)) →
        (ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)).filterMap LLBCSharp.AbsProj.projLoansSlotData? =
          ps.filterMap LLBCSharp.AbsProj.projLoansSlotData? from
      h A.projs hproj_ref
    intro ps hpr
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have ih' := ih (fun t r' hm => hpr t r' (List.mem_cons_of_mem _ hm))
      cases p with
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.flatMap_cons]; simp only [AbsProj.expandSymRef, List.singleton_append,
          List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?]
        exact ih'
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq
          dsimp only [AbsProj.expandSymRef]
          have htp := hpr τ' R' List.mem_cons_self
          cases htp with | @ref ρ' _ τ₀' _ heq₀ =>
          simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_append, List.filterMap_cons,
            LLBCSharp.AbsProj.projLoansSlotData?, giveBackDataTy?, Option.map_none]
          split <;> simp only [List.filterMap_nil, List.filterMap_cons,
            LLBCSharp.AbsProj.projLoansSlotData?, hgb_τ₀ τ₀' _ heq₀, Option.map_none, List.nil_append] <;>
            exact ih'
        · have hstep : AbsProj.expandSymRef σ σ₀ r τ₀ (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]
          cases hgb : giveBackDataTy? R' τ' with
          | none =>
            simp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?, hgb, Option.map_none]
            exact ih'
          | some _ =>
            simp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?, hgb, Option.map_some, ih']
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length]
    change (regionAbsBorrowMutTys A').length + ((A.projs.flatMap f).filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).length = _
    have hbv : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    rw [hbv, filterMap_projBorrows_flatMap_eq_of_projLoans_only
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
  have hin_eq : A'.inSlotData = A.inSlotData := by
    simp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.projLoansData, A',
      LLBCSharp.RegionAbs.expandSymRef]
    congr 1
    suffices h : ∀ ps : List LLBCSharp.AbsProj,
        (∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ ps → LLBCSharp.EqUpToRegions τ' (.ref r τ₀)) →
        (ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)).filterMap LLBCSharp.AbsProj.projLoansSlotData? =
          ps.filterMap LLBCSharp.AbsProj.projLoansSlotData? from
      h A.projs hproj_ref
    intro ps hpr
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have ih' := ih (fun t r' hm => hpr t r' (List.mem_cons_of_mem _ hm))
      cases p with
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.flatMap_cons]; simp only [AbsProj.expandSymRef, List.singleton_append,
          List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?]
        exact ih'
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq
          dsimp only [AbsProj.expandSymRef]
          have htp := hpr τ' R' List.mem_cons_self
          cases htp with | @ref ρ' _ τ₀' _ heq₀ =>
          simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_append, List.filterMap_cons,
            LLBCSharp.AbsProj.projLoansSlotData?, giveBackDataTy?, Option.map_none]
          split <;> simp only [List.filterMap_nil, List.filterMap_cons,
            LLBCSharp.AbsProj.projLoansSlotData?, hgb_τ₀ τ₀' _ heq₀, Option.map_none, List.nil_append] <;>
            exact ih'
        · have hstep : AbsProj.expandSymRef σ σ₀ r τ₀ (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]
          cases hgb : giveBackDataTy? R' τ' with
          | none =>
            simp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?, hgb, Option.map_none]
            exact ih'
          | some _ =>
            simp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?, hgb, Option.map_some, ih']
  have hpmut_eq : ∀ hvs, absProjMutInputs (GF := GF) γt S_sym' A'.projs hvs =
      absProjMutInputs γt S_sym A.projs hvs := fun hvs => by
    dsimp only [A', LLBCSharp.RegionAbs.expandSymRef]
    suffices h : ∀ (ps : List LLBCSharp.AbsProj) (hvs : List DataVal),
        (∀ q ∈ ps, q.symId ≠ σ → S_sym' q.symId = S_sym q.symId) →
        (∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ ps → LLBCSharp.EqUpToRegions τ' (.ref r τ₀)) →
        absProjMutInputs (GF := GF) γt S_sym' (ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)) hvs =
          absProjMutInputs γt S_sym ps hvs from
      h A.projs hvs hS_other hproj_ref
    intro ps hvs hSo hpr
    induction ps generalizing hvs with
    | nil => cases hvs <;> rfl
    | cons p ps ih =>
      have ih' : ∀ hvs', absProjMutInputs (GF := GF) γt S_sym' (ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)) hvs' =
          absProjMutInputs γt S_sym ps hvs' := fun hvs' => ih hvs'
        (fun q hq hn => hSo q (List.mem_cons_of_mem _ hq) hn)
        (fun t r' hm => hpr t r' (List.mem_cons_of_mem _ hm))
      cases p with
      | projBorrows _ _ _ | keyPres _ _ _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rw [List.flatMap_cons]; exact ih' hvs
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq
          dsimp only [AbsProj.expandSymRef]
          have htp := hpr τ' R' List.mem_cons_self
          cases htp with | @ref ρ' _ τ₀' _ heq₀ =>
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
              dsimp only [LLBCSharp.AbsProj.symId] at hS
              rw [hS, ih' hvs']
  dsimp only [InterpAbs]
  rw [hnin, hnout]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi'
    icases hpsi_rel $$ [Hpsi' Hpsh] with ⟨Hpsi, Hpsh'⟩; · iframe Hpsi' Hpsh
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh' Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    rw [← hpso_same]; iframe Hshr_out Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %remVals %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in_ls, %hcov_in⟩ Hwp Hmut Hpmut' Hpm Hshr Hraw Hpsh Hpsi'
    have hwrap_eq : wrapBackExpandRef σ σ₀ r τ₀ A v_back remVals = v_back remVals := by
      dsimp only [wrapBackExpandRef]
      rw [← hin_eq]
      have hmap_id : A'.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip remVals)) = remVals := by
        simpa [List.append_nil] using map_lookupSlotDataVal_pfx_zip_append [] A'.inSlotData remVals []
          (fun _ _ _ hq => by cases hq) hnd_in'
          (by rw [hin_eq]; simpa [LLBCSharp.RegionAbs.numInSlots] using hlen_rem)
      rw [hmap_id]
      rw [List.drop_of_length_le (by rw [hin_eq]; simpa [LLBCSharp.RegionAbs.numInSlots] using Nat.le_of_eq hlen_rem),
        List.append_nil]
    irevert Hwp; rw [hwrap_eq]; iintro Hwp
    icases hpsi_rel $$ [Hpsi' Hpsh] with ⟨Hpsi, Hpsh'⟩; · iframe Hpsi' Hpsh
    have hmut_tys_eq : regionAbsLoanMutTys (A.expandSymRef σ σ₀ r τ₀) = regionAbsLoanMutTys A := rfl
    have hnl_eq : (A.expandSymRef σ σ₀ r τ₀).numLoansMut = A.numLoansMut := rfl
    have hbor_tys_eq : regionAbsBorrowMutTys (A.expandSymRef σ σ₀ r τ₀) = regionAbsBorrowMutTys A := rfl
    have hnb_eq : (A.expandSymRef σ σ₀ r τ₀).numBorrowsMut = A.numBorrowsMut := rfl
    irevert Hmut; rw [hmut_tys_eq, hnl_eq]; iintro Hmut0
    irevert Hpmut'; dsimp only [A'] at hpmut_eq ⊢; rw [hpmut_eq]; iintro Hpmut0
    imod Hfun $$ %remVals %Φ_panic %Ψ %ls_in %⟨hlen_rem, hnd_in_ls, hcov_in⟩
      Hwp Hmut0 Hpmut0 Hpm Hshr Hraw Hpsh' Hpsi with
      ⟨%retHVs, %ls_out, %hout, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro; iexists retHVs, ls_out; isplitl []; · ipureintro; exact hout
    iframe HΨ Hshr_out
    isplitl [Hkp]
    · rw [hbor_tys_eq, hnb_eq, ← absMutBorrowOutputsWithKP_congr_projs hpe_kp]
      iapply (absMutBorrowOutputsWithKP_congr_symCtx (projs := A.projs)
        (fun ℓ s t hm => by
          have hS := hS_other (.keyPres ℓ s t) hm (fun heq => by
            dsimp only [LLBCSharp.AbsProj.symId] at heq
            exact hno_kp ℓ t (heq ▸ hm))
          dsimp only [LLBCSharp.AbsProj.symId] at hS; exact hS)) $$ Hkp
    isplitl [Hpout]; · rw [hnb_eq, ← hpout_same]; iexact Hpout
    · rw [← hpso_same]; iexact Hpso

theorem OwnAbsEntry.expandSymRef {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    {σ σ₀ : LLBCSharp.SymId} {r : LLBCSharp.RegionVar} {τ₀ : LLBCSharp.Ty}
    {backA : BackClosure Eff}
    (hno_pb : ∀ τ' R, LLBCSharp.AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hno_kp : ∀ ℓ τ', LLBCSharp.AbsProj.keyPres ℓ σ τ' ∈ A.projs → False)
    (hS_other : ∀ p ∈ A.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hproj_ref : ∀ τ' R, LLBCSharp.AbsProj.projLoans σ τ' R ∈ A.projs →
      LLBCSharp.EqUpToRegions τ' (.ref r τ₀))
    (hnd_in' : (A.expandSymRef σ σ₀ r τ₀).inSlotData.Nodup)
    (hgb_τ₀ : ∀ τ' R, LLBCSharp.EqUpToRegions τ' τ₀ → giveBackDataTy? R τ' = none)
    (hpsi_rel : ∀ projShrHeld : IProp GF,
      absProjShrInputs (GF := GF) γt S_sym' (A.expandSymRef σ σ₀ r τ₀).projs ∗ projShrHeld ⊢
        absProjShrInputs γt S_sym A.projs ∗ projShrHeld)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId = some (wrapBackExpandRef σ σ₀ r τ₀ A backA)) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym' ρ' q_req f_out (A.expandSymRef σ σ₀ r τ₀) := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  isplitl []; · dsimp only [LLBCSharp.RegionAbs.expandSymRef]; iexact Hag
  iexists (wrapBackExpandRef σ σ₀ r τ₀ A backA), rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨hback_new, hq⟩
  iframe Hraw Hpsh Hpmh
  iapply (InterpAbs.expandSymRef hno_pb hno_kp hS_other hproj_ref hnd_in' hgb_τ₀ (hpsi_rel projShrHeld)) $$ Hinterp

theorem OwnAbsEntry.expandSymRefMut {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    {pre suf : List LLBCSharp.AbsProj} {σ : LLBCSharp.SymId} {r : LLBCSharp.RegionVar}
    {τ₀ : LLBCSharp.Ty} {R_reg : List LLBCSharp.RegionVar}
    {ℓ : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {r_sym : SymReal}
    {backA : BackClosure Eff}
    (hprojs : A.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
    (hmemReg : r ∈ R_reg)
    (hnoBor : τ₀.hasBorrows = Bool.false)
    (hS_old : S_sym σ = some r_sym)
    (hlv : r_sym.lv = .borrowMut ℓ_pl v_in)
    (hL_new : L' ℓ = ℓ_pl)
    (hL_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ')
    (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R_reg))
    (hnd_in' : ({ A with vals := A.vals ++ [LLBCSharp.Val.loanMut ℓ τ₀], projs := pre ++ suf }).inSlotData.Nodup)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId =
      some (wrapBackExpandRefMut σ R_reg ℓ τ₀ A { A with vals := A.vals ++ [LLBCSharp.Val.loanMut ℓ τ₀], projs := pre ++ suf } backA)) :
    let A' := { A with vals := A.vals ++ [LLBCSharp.Val.loanMut ℓ τ₀], projs := pre ++ suf }
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L' S S_sym ρ' q_req f_out A' := by
  intro A'
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ' hT => by
      have hnt : NestedShrTriple A.vals ℓ_s p ℓ' := by
        rcases hT with ⟨v, hv, htv⟩
        simp only [A', List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact ⟨v, hv, htv⟩
        · simp [valShrTriples] at htv
      exact ⟨ℓ_s, ℓ', hnt, hL_old ℓ_s (NestedShrTriple.regionAbs_containsLoan hnt).1,
        hL_old ℓ' (NestedShrTriple.regionAbs_containsLoan hnt).2, rfl⟩) $$ Hag
  iexists (wrapBackExpandRefMut σ R_reg ℓ τ₀ A A' backA), rawHeld, projShrHeld, projMutHeld
  isplitl []
  · ipureintro; refine ⟨hback_new, fun ℓ' hs => ?_⟩
    have hq_mem : A.containsLoanShr ℓ' = Bool.true := hq ℓ' hs
    dsimp only [LLBCSharp.RegionAbs.containsLoanShr] at hq_mem
    simp only [A', LLBCSharp.RegionAbs.containsLoanShr, List.any_append, List.any_cons,
      List.any_nil, Bool.or_false, LLBCSharp.Val.containsLoanShr]
    exact hq_mem
  iframe Hraw Hpsh Hpmh
  iapply (InterpAbs.expandSymRefMut hprojs hmemReg hnoBor hS_old hlv hL_new hL_old hq huniqSlot hnd_in') $$ Hinterp

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem valShrTriples_substSymB (σ_new σ_old : LLBCSharp.SymId) (v : LLBCSharp.Val)
    (ℓ_s : LLBCSharp.Loan) (p : LLBC.ValHole) (ℓ : LLBCSharp.Loan) :
    valShrTriples (v.substSymB σ_new σ_old) ℓ_s p ℓ = valShrTriples v ℓ_s p ℓ := by
  induction v generalizing p with
  | loanShr ℓ' w ih =>
    simp [LLBCSharp.Val.substSymB, valShrTriples, propext (valShrNodes_substSymB σ_new σ_old w ℓ p), ih]
  | pair a b iha ihb => simp [LLBCSharp.Val.substSymB, valShrTriples, iha, ihb]
  | left a _ ih | right a _ ih | borrowMut _ a ih => simp [LLBCSharp.Val.substSymB, valShrTriples, ih]
  | _ => rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem nestedShrTriple_substSymB (σ_new σ_old : LLBCSharp.SymId) {A : RegionAbs}
    {ℓ_s : LLBCSharp.Loan} {p : LLBC.ValHole} {ℓ : LLBCSharp.Loan}
    (h : NestedShrTriple (A.substSymB σ_new σ_old).vals ℓ_s p ℓ) :
    NestedShrTriple A.vals ℓ_s p ℓ := by
  obtain ⟨z, hz, htz⟩ := h
  obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz
  rw [valShrTriples_substSymB] at htz
  exact ⟨z₀, hz₀, htz⟩

theorem OwnAbsEntry.substSymB {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs} {σ_new σ_old : LLBCSharp.SymId}
    (hsym_eq : ∀ σ, A.containsProjsSym σ = Bool.true →
      S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple (A.substSymB σ_new σ_old).vals ℓ_s p ℓ →
      NestedShrTriple A.vals ℓ_s p ℓ := fun _ _ _ h => nestedShrTriple_substSymB σ_new σ_old h) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym' ρ q_req f_out (A.substSymB σ_new σ_old) := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ Hag
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []
  · ipureintro; refine ⟨hlook, fun ℓ hs => ?_⟩
    simpa [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.RegionAbs.substSymB] using hq ℓ hs
  iframe Hraw Hpsh Hpmh
  iapply (InterpAbs.substSymB hsym_eq) $$ Hinterp

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
/-- Cancel a matched `(.projLoans σ τ R, .projBorrows σ τ' R')` pair in `absProjShrInputs` /
    `absProjShrOutputs` during `MergeAbs.projCancel`. -/
theorem absProjShrCancel {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {pre₀ suf₀ pre₁ suf₁ : List LLBCSharp.AbsProj}
    {σ : LLBCSharp.SymId} {τ τ' : LLBCSharp.Ty} {R R' : List LLBCSharp.RegionVar}
    (hmatch : LLBCSharp.projMaskMatch τ R τ' R' = Bool.true) :
    absProjShrInputs (GF := GF) γt S_sym (pre₀ ++ suf₀) ∗
      absProjShrOutputs γt S_sym (pre₁ ++ [.projBorrows σ τ' R'] ++ suf₁) ⊢
      absProjShrInputs γt S_sym (pre₀ ++ [.projLoans σ τ R] ++ suf₀) ∗
      absProjShrOutputs γt S_sym (pre₁ ++ suf₁) := by
  have h0 : absProjShrInputs (GF := GF) γt S_sym (pre₀ ++ [.projLoans σ τ R] ++ suf₀) ⊣⊢
      projShrAtom γt S_sym σ τ R ∗ absProjShrInputs γt S_sym (pre₀ ++ suf₀) := by
    rw [List.append_assoc]
    exact (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre₀ ([.projLoans σ τ R] ++ suf₀)).trans
      ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
        (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre₀ suf₀).symm)))
  have h1 : absProjShrOutputs (GF := GF) γt S_sym (pre₁ ++ [.projBorrows σ τ' R'] ++ suf₁) ⊣⊢
      projShrAtom γt S_sym σ τ' R' ∗ absProjShrOutputs γt S_sym (pre₁ ++ suf₁) := by
    rw [List.append_assoc]
    exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre₁ ([.projBorrows σ τ' R'] ++ suf₁)).trans
      ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
        (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre₁ suf₁).symm)))
  iintro ⟨Hi, Ho⟩
  icases h1.mp $$ Ho with ⟨Hatom', Ho'⟩
  ihave Hatom : projShrAtom (GF := GF) γt S_sym σ τ R $$ [Hatom']
  · dsimp only [projShrAtom]
    cases hS : S_sym σ with
    | none => irevert Hatom'; iintro Hatom'; iexact Hatom'
    | some _ =>
      irevert Hatom'; iintro Hatom'
      iapply (ProjResShr_eq_of_projMaskMatch hmatch).mpr $$ Hatom'
  isplitl [Hi Hatom]
  · iapply h0.mpr; iframe Hatom Hi
  · iexact Ho'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
/-- Cancel a matched `(.projLoans σ τ R, .projBorrows σ τ' R')` pair in `absProjMutInputs` /
    `absProjMutOutputs` for give-back `dv` during `MergeAbs.projCancel`. -/
theorem absProjMutCancel {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : LLBCSharp.SymId} {τ τ' : LLBCSharp.Ty} {R R' : List LLBCSharp.RegionVar}
    {dv : DataVal} (hmatch : LLBCSharp.projMaskMatch τ R τ' R' = Bool.true)
    (hnr : tyNoRawPtrRegions τ = Bool.true) :
    projMutAtom (GF := GF) γt S_sym σ τ' R' dv ⊢ projMutAtom γt S_sym σ τ R dv := by
  dsimp only [projMutAtom]
  cases S_sym σ with
  | none => exact .rfl
  | some _ => exact (ProjResMut_eq_of_projMaskMatch hmatch hnr).mpr


end AbsProjModel

end LeanDev.LLBCSharp.IrisWP
