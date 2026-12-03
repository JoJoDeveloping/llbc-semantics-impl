import LeanDev.LLBCSharp.IrisWP.OwnVal
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts
import LeanDev.LLBCSharp.IrisWP.PureCallSpecFacts
import LeanDev.LLBCSharp.StateWF.Counting
import LeanDev.ITree.Iris.WeakestPre

/-!
# State-Level Ownership & Abstraction Semantic Model (`OwnState`)

Defines:
1. `InterpAbs`, `OwnAbsEntry`, `OwnAbsList`: semantic interpretation of region abstractions
   with active mutable loan/borrow slots (detached `(L ℓ) ↦mut[γt] v`), active shared-loan
   fractional requirements, and outgoing shared-borrow permissions (Option A: single outgoing
   `shrTokBag`, hole-free tokens).
2. `OwnVarEntry`, `OwnAnonEntry`, `OwnIdEntry`: runtime block/anonymous ownership tying
   `LLBCSharp.State` + `DataEnv` to thread-local `LLBC.Iris` points-to tokens (`γt`) and
   `OwnValLoanFrac`.
3. `OwnStateWith`: full thread-local simulation invariant combining environment ownership,
   abstraction ownership, conserved fractional shared-borrow pool (`shrTokBag`), and external
   loan/shared-context pins (`L_ext`, `S_ext`) — without `LLBCInv` or `LLBCThread γt`.
4. Core focusing, update, hole, pool, abstraction, and block registration/unregistration lemmas.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Value, Region-Abstraction, Hole, & Fractional-Map Helpers -/

/-- Whether `v : LLBCSharp.Val` contains no `.loanMut`, `.borrowMut`, `.loanShr`, `.borrowRes`, or `.symB`
    (the exact class of values permitted when an anonymous entry has `uMap u = none`). -/
def valHasNoBorrowMutAndLoans : LLBCSharp.Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .sym _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ => valHasNoBorrowMutAndLoans v
  | .pair v₀ v₁ => valHasNoBorrowMutAndLoans v₀ && valHasNoBorrowMutAndLoans v₁
  | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowRes _ _ | .symB _ _ => Bool.false

theorem valHasNoBorrowMutAndLoans_of_isPlainVal {v : LLBCSharp.Val}
    (hp : v.isPlainVal = Bool.true) : valHasNoBorrowMutAndLoans v = Bool.true := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, valHasNoBorrowMutAndLoans]

/-- Ordered list of active `(Loan, Ty)` pairs for mutable loans inside `v`. -/
def activeLoanMutTys : LLBCSharp.Val → List (LLBCSharp.Loan × LLBCSharp.Ty)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => activeLoanMutTys v
  | .pair v₀ v₁ => activeLoanMutTys v₀ ++ activeLoanMutTys v₁
  | .loanMut ℓ τ => [(ℓ, τ)]

/-- Ordered list of active `(Loan, Ty)` pairs for mutable borrows inside `v`. -/
def activeBorrowMutTys : LLBCSharp.Val → List (LLBCSharp.Loan × LLBCSharp.Ty)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => []
  | .left v _ | .right v _ | .loanShr _ v => activeBorrowMutTys v
  | .pair v₀ v₁ => activeBorrowMutTys v₀ ++ activeBorrowMutTys v₁
  | .borrowMut ℓ v => [(ℓ, v.ty)]

/-- Ordered list of active mutable `(Loan, Ty)` pairs in region abstraction `A`. -/
def regionAbsLoanMutTys (A : RegionAbs) : List (LLBCSharp.Loan × LLBCSharp.Ty) :=
  A.vals.flatMap activeLoanMutTys

/-- Ordered list of active mutable-borrow `(Loan, Ty)` pairs in region abstraction `A`. -/
def regionAbsBorrowMutTys (A : RegionAbs) : List (LLBCSharp.Loan × LLBCSharp.Ty) :=
  A.vals.flatMap activeBorrowMutTys

theorem activeLoanMutTys_map_fst (v : LLBCSharp.Val) :
    (activeLoanMutTys v).map Prod.fst = v.activeLoansMut := by
  induction v <;> simp [activeLoanMutTys, LLBCSharp.Val.activeLoansMutI, *]

theorem activeBorrowMutTys_map_fst (v : LLBCSharp.Val) :
    (activeBorrowMutTys v).map Prod.fst = (v.activeBorrowsMut.map Prod.fst) := by
  induction v <;> simp [activeBorrowMutTys, LLBCSharp.Val.activeBorrowsMutI, *]

theorem regionAbsLoanMutTys_map_fst (A : RegionAbs) :
    (regionAbsLoanMutTys A).map Prod.fst = A.loansMut := by
  simp only [regionAbsLoanMutTys, LLBCSharp.RegionAbs.loansMut, LLBCSharp.RegionAbs.loansMutI,
    List.map_flatMap]
  congr 1; funext v; exact activeLoanMutTys_map_fst v

theorem regionAbsLoanMutTys_length (A : RegionAbs) :
    (regionAbsLoanMutTys A).length = A.numLoansMut := by
  rw [← List.length_map (f := Prod.fst), regionAbsLoanMutTys_map_fst]; rfl

theorem regionAbsBorrowMutTys_length (A : RegionAbs) :
    (regionAbsBorrowMutTys A).length = A.numBorrowsMut := by
  simp only [regionAbsBorrowMutTys, LLBCSharp.RegionAbs.numBorrowsMut,
    LLBCSharp.RegionAbs.numBorrowsMutI, LLBCSharp.RegionAbs.borrowsMutI, List.length_flatMap]
  congr 1; apply List.map_congr_left; intro v _
  rw [← List.length_map (f := Prod.fst), activeBorrowMutTys_map_fst, List.length_map]

theorem holeDecompose (h : LLBCSharp.Hole) (hnotAbs : h.insideAbs = Bool.false) :
    ∃ (id : LLBCSharp.Ident) (vh : LLBCSharp.ValHole), h = LLBCSharp.Hole.append (.id id) vh := by
  induction h with
  | id x => exact ⟨x, .here, rfl⟩
  | abs _ _ => simp [LLBCSharp.Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [LLBCSharp.Hole.insideAbs] at hnotAbs
    obtain ⟨id, vh, rfl⟩ := ih hnotAbs
    exact ⟨id, .step vh δ, rfl⟩

section ShrTokBagExtra

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

theorem optShrTok_congr_loanMap {γt : LLBC.ThreadId} {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ℓ : LLBCSharp.Loan} {oq : Option ShrFrac} (h : oq ≠ none → L₀ ℓ = L₁ ℓ) :
    optShrTok (GF := GF) γt L₀ S ℓ oq ⊢ optShrTok γt L₁ S ℓ oq := by
  cases oq with
  | none => exact .rfl
  | some q => dsimp only [optShrTok]; rw [h (by simp)]

theorem optShrTok_congr_shrCtx {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx}
    {ℓ : LLBCSharp.Loan} {oq : Option ShrFrac} (h : oq ≠ none → S₀ ℓ = S₁ ℓ) :
    optShrTok (GF := GF) γt L S₀ ℓ oq ⊢ optShrTok γt L S₁ ℓ oq := by
  cases oq with
  | none => exact .rfl
  | some q => dsimp only [optShrTok]; rw [h (by simp)]

theorem shrTokBag_congr_loanMap {γt : LLBC.ThreadId} {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {f : FracMap} {ls : List LLBCSharp.Loan}
    (h : ∀ ℓ ∈ ls, (f ℓ).isSome = Bool.true → L₀ ℓ = L₁ ℓ) :
    shrTokBag (GF := GF) γt L₀ S f ls ⊢ shrTokBag γt L₁ S f ls := by
  induction ls with
  | nil => exact .rfl
  | cons ℓ ls ih =>
    dsimp only [shrTokBag]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · iapply optShrTok_congr_loanMap (fun hne => h ℓ List.mem_cons_self (Option.isSome_iff_ne_none.mpr hne)) $$ Hhd
    · iapply ih (fun ℓ' hmem => h ℓ' (List.mem_cons_of_mem _ hmem)) $$ Htl

theorem shrTokBag_congr_shrCtx {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx}
    {f : FracMap} {ls : List LLBCSharp.Loan}
    (h : ∀ ℓ ∈ ls, (f ℓ).isSome = Bool.true → S₀ ℓ = S₁ ℓ) :
    shrTokBag (GF := GF) γt L S₀ f ls ⊢ shrTokBag γt L S₁ f ls := by
  induction ls with
  | nil => exact .rfl
  | cons ℓ ls ih =>
    dsimp only [shrTokBag]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · iapply optShrTok_congr_shrCtx (fun hne => h ℓ List.mem_cons_self (Option.isSome_iff_ne_none.mpr hne)) $$ Hhd
    · iapply ih (fun ℓ' hmem => h ℓ' (List.mem_cons_of_mem _ hmem)) $$ Htl

theorem shrTokBag_perm (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (f : FracMap)
    {ls₁ ls₂ : List LLBCSharp.Loan} (hp : ls₁.Perm ls₂) :
    shrTokBag (GF := GF) γt L S f ls₁ ⊣⊢ shrTokBag γt L S f ls₂ := by
  induction hp with
  | nil => exact .rfl
  | cons x _ ih =>
    dsimp only [shrTokBag]
    refine ⟨?_, ?_⟩ <;> iintro ⟨H₁, H₂⟩
    · isplitl [H₁]; · iexact H₁
      · iapply ih.mp $$ H₂
    · isplitl [H₁]; · iexact H₁
      · iapply ih.mpr $$ H₂
  | swap x y l =>
    dsimp only [shrTokBag]
    refine ⟨?_, ?_⟩ <;> iintro ⟨H₁, H₂, H₃⟩ <;> iframe H₁ H₂ H₃
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem shrTokBag_subset {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap}
    {ls₁ ls₂ : List LLBCSharp.Loan}
    (hsub : ∀ ℓ, ℓ ∈ ls₁ → ℓ ∈ ls₂) (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hnone : ∀ ℓ ∈ ls₂, ℓ ∉ ls₁ → f ℓ = none) :
    shrTokBag (GF := GF) γt L S f ls₁ ⊣⊢ shrTokBag γt L S f ls₂ := by
  induction ls₂ generalizing ls₁ with
  | nil =>
    have hnil : ls₁ = [] := List.eq_nil_iff_forall_not_mem.mpr (fun ℓ h => by simpa using hsub ℓ h)
    subst hnil; exact .rfl
  | cons hd tl ih =>
    rw [List.nodup_cons] at hn₂
    by_cases hmem : hd ∈ ls₁
    · have hp : ls₁.Perm (hd :: ls₁.erase hd) := List.perm_cons_erase hmem
      have hn' : (ls₁.erase hd).Nodup := hn₁.erase hd
      have hnot_hd : hd ∉ ls₁.erase hd := (List.nodup_cons.mp (hp.nodup_iff.mp hn₁)).1
      have hsub' : ∀ ℓ, ℓ ∈ ls₁.erase hd → ℓ ∈ tl := fun ℓ hℓ => by
        have hmem₁ : ℓ ∈ ls₁ := List.mem_of_mem_erase hℓ
        have hne : ℓ ≠ hd := fun heq => hnot_hd (heq ▸ hℓ)
        rcases List.mem_cons.mp (hsub ℓ hmem₁) with rfl | htl
        · exact absurd rfl hne
        · exact htl
      have hnone' : ∀ ℓ ∈ tl, ℓ ∉ ls₁.erase hd → f ℓ = none := fun ℓ htl hnot =>
        hnone ℓ (List.mem_cons_of_mem _ htl) fun hin => by
          have hne : ℓ ≠ hd := fun heq => hn₂.1 (heq ▸ htl)
          exact hnot (List.mem_erase_of_ne hne |>.mpr hin)
      have htl_eq := ih hsub' hn' hn₂.2 hnone'
      refine (shrTokBag_perm γt L S f hp).trans ⟨?_, ?_⟩
      · dsimp only [shrTokBag]; iintro ⟨Hhd, Htl⟩
        isplitl [Hhd]; · iexact Hhd
        · iapply htl_eq.mp $$ Htl
      · dsimp only [shrTokBag]; iintro ⟨Hhd, Htl⟩
        isplitl [Hhd]; · iexact Hhd
        · iapply htl_eq.mpr $$ Htl
    · have hsub' : ∀ ℓ, ℓ ∈ ls₁ → ℓ ∈ tl := fun ℓ hℓ => by
        rcases List.mem_cons.mp (hsub ℓ hℓ) with rfl | htl
        · exact absurd hℓ hmem
        · exact htl
      have hnone' : ∀ ℓ ∈ tl, ℓ ∉ ls₁ → f ℓ = none := fun ℓ htl hnot =>
        hnone ℓ (List.mem_cons_of_mem _ htl) hnot
      have hhd_none := hnone hd List.mem_cons_self hmem
      have htl_eq := ih hsub' hn₁ hn₂.2 hnone'
      refine htl_eq.trans ⟨?_, ?_⟩
      · dsimp only [shrTokBag]; rw [hhd_none]; dsimp only [optShrTok]
        iintro Htl; isplitl []; · ipureintro; trivial
        · iexact Htl
      · dsimp only [shrTokBag]; iintro ⟨Hhd, Htl⟩; iexact Htl

theorem shrTokBag_relist {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap}
    {ls₁ ls₂ : List LLBCSharp.Loan} (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hcov₁ : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls₁)
    (hcov₂ : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls₂) :
    shrTokBag (GF := GF) γt L S f ls₁ ⊣⊢ shrTokBag γt L S f ls₂ := by
  let ls₀ := ls₁.filter (fun ℓ => (f ℓ).isSome)
  have hn₀ : ls₀.Nodup := hn₁.filter _
  have hsub₁ : ∀ ℓ, ℓ ∈ ls₀ → ℓ ∈ ls₁ := fun ℓ h => (List.mem_filter.mp h).1
  have hsub₂ : ∀ ℓ, ℓ ∈ ls₀ → ℓ ∈ ls₂ := fun ℓ h => hcov₂ ℓ (List.mem_filter.mp h).2
  have hnone₁ : ∀ ℓ ∈ ls₁, ℓ ∉ ls₀ → f ℓ = none := fun ℓ h₁ hnot => by
    cases hf : f ℓ with
    | none => rfl
    | some q => exact absurd (List.mem_filter.mpr ⟨h₁, by simp [hf]⟩) hnot
  have hnone₂ : ∀ ℓ ∈ ls₂, ℓ ∉ ls₀ → f ℓ = none := fun ℓ h₂ hnot => by
    cases hf : f ℓ with
    | none => rfl
    | some q =>
      have h₁ := hcov₁ ℓ (by simp [hf])
      exact absurd (List.mem_filter.mpr ⟨h₁, by simp [hf]⟩) hnot
  exact (shrTokBag_subset hsub₁ hn₀ hn₁ hnone₁).symm.trans (shrTokBag_subset hsub₂ hn₀ hn₂ hnone₂)

def llbcHoleHasAddr (loc : RtLoc) : LLBC.ValHole → Bool
  | .here => match loc with | .block _ => Bool.true | .anon _ => Bool.false
  | .step _ .borrowMut => Bool.true
  | .step vh _ => llbcHoleHasAddr loc vh

private theorem hasHoleAddrOpt_ne_none_of_llbcHoleHasAddr {loc : RtLoc} {v_loc u : LLBC.Val}
    {vh : LLBC.ValHole} {a? : Option PL.Addr}
    (hlook : v_loc.lookup vh = some u) (haddr : llbcHoleHasAddr loc vh = Bool.true) :
    HasHoleAddrOpt (GF := GF) loc v_loc vh a? ⊢ ⌜∃ a, a? = some a⌝ := by
  induction vh generalizing u a? with
  | here =>
    cases loc with
    | anon _ => simp [llbcHoleHasAddr] at haddr
    | block bi =>
      dsimp only [HasHoleAddrOpt, RtLoc.toAddr?]
      iintro %h; ipureintro; exact ⟨⟨bi, 0⟩, h.symm⟩
  | step vh δ ih =>
    cases δ with
    | fst =>
      dsimp only [llbcHoleHasAddr] at haddr
      dsimp only [HasHoleAddrOpt]
      cases hmatch : v_loc.lookup vh with
      | none => simp [LLBC.Val.lookup, hmatch] at hlook
      | some w => cases w <;> simp [LLBC.Val.lookup, hmatch] at hlook
        <;> exact ih hmatch haddr
    | snd =>
      dsimp only [llbcHoleHasAddr] at haddr
      dsimp only [HasHoleAddrOpt]
      cases hmatch : v_loc.lookup vh with
      | none => simp [LLBC.Val.lookup, hmatch] at hlook
      | some w =>
        cases w with
        | pair v₀ v₁ =>
          dsimp only
          iintro ⟨%a₀?, H₀, %ha⟩
          icases ih hmatch haddr $$ H₀ with ⟨%a₀, %rfl⟩
          ipureintro; exact ⟨a₀.shift v₀.sizeof, ha⟩
        | _ => simp [LLBC.Val.lookup, hmatch] at hlook
    | left =>
      dsimp only [llbcHoleHasAddr] at haddr
      dsimp only [HasHoleAddrOpt]
      cases hmatch : v_loc.lookup vh with
      | none => simp [LLBC.Val.lookup, hmatch] at hlook
      | some w => cases w <;> simp [LLBC.Val.lookup, hmatch] at hlook
        <;> (iintro ⟨%a₀?, H₀, %ha⟩
             icases ih hmatch haddr $$ H₀ with ⟨%a₀, %rfl⟩
             ipureintro; exact ⟨a₀.shift 1, ha⟩)
    | right =>
      dsimp only [llbcHoleHasAddr] at haddr
      dsimp only [HasHoleAddrOpt]
      cases hmatch : v_loc.lookup vh with
      | none => simp [LLBC.Val.lookup, hmatch] at hlook
      | some w => cases w <;> simp [LLBC.Val.lookup, hmatch] at hlook
        <;> (iintro ⟨%a₀?, H₀, %ha⟩
             icases ih hmatch haddr $$ H₀ with ⟨%a₀, %rfl⟩
             ipureintro; exact ⟨a₀.shift 1, ha⟩)
    | borrowMut =>
      dsimp only [HasHoleAddrOpt]
      cases hmatch : v_loc.lookup vh with
      | none => simp [LLBC.Val.lookup, hmatch] at hlook
      | some w =>
        cases w with
        | borrowMut ℓ v =>
          dsimp only
          iintro ⟨%a', _, %ha⟩
          ipureintro; exact ⟨a', ha⟩
        | _ => simp [LLBC.Val.lookup, hmatch] at hlook
    | loanShr =>
      dsimp only [llbcHoleHasAddr] at haddr
      dsimp only [HasHoleAddrOpt]
      cases hmatch : v_loc.lookup vh with
      | none => simp [LLBC.Val.lookup, hmatch] at hlook
      | some w => cases w <;> simp [LLBC.Val.lookup, hmatch] at hlook
        <;> exact ih hmatch haddr
    | loc =>
      dsimp only [llbcHoleHasAddr] at haddr
      dsimp only [HasHoleAddrOpt]
      cases hmatch : v_loc.lookup vh with
      | none => simp [LLBC.Val.lookup, hmatch] at hlook
      | some w => cases w <;> simp [LLBC.Val.lookup, hmatch] at hlook
        <;> exact ih hmatch haddr

theorem llbcThread_pin_holeAddr {γt : LLBC.ThreadId}
    {loc : RtLoc} {dq : DFrac} {v_loc u : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v_loc.lookup vh = some u) (haddr : llbcHoleHasAddr loc vh = Bool.true)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt]{dq} v_loc) -∗
      LLBCThread γt ∗ (loc ↦llbc[γt]{dq} v_loc) ∗ ∃ a : PL.Addr, HasHoleAddr loc v_loc vh a := by
  unfold LLBCThread
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hpt
  icases pointsToLoc_lookup $$ Hloc Hpt with %hget
  icases ownStateCells_lookup_acc hget $$ Hcells with ⟨Hloc_cells, Hclose_s⟩
  ieval (unfold locCells) at Hloc_cells
  icases Hloc_cells with ⟨Hsz, Hv_root⟩
  icases ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hv_root with ⟨%a?, #HhaOpt, Hu, Hclose_v⟩
  icases hasHoleAddrOpt_ne_none_of_llbcHoleHasAddr hlook haddr $$ HhaOpt with ⟨%a, %ha⟩
  subst ha
  ihave #Hha := (hasHoleAddrOpt_some_iff (GF := GF)).mp $$ HhaOpt
  ihave Hv_root' := Hclose_v $$ %u %v_loc [] Hu
  · ipureintro; exact ⟨rfl, LLBC.Val.update_self_of_lookup hlook⟩
  ihave Hcells' := Hclose_s $$ [Hsz Hv_root']
  · unfold locCells; iframe Hsz Hv_root'
  isplitl [Hloc Hcells' Hna]
  · iexists Ω; iframe Hloc Hcells' Hna; ipureintro; exact hwf
  isplitl [Hpt]; · iexact Hpt
  iexists a; iexact Hha

end ShrTokBagExtra

section FracFoldHelpers

theorem foldr_fracMap_perm {α : Type} {xs ys : List α} (g : α → FracMap) (hp : xs.Perm ys) :
    xs.foldr (fun x acc => FracMap.add (g x) acc) FracMap.empty =
      ys.foldr (fun x acc => FracMap.add (g x) acc) FracMap.empty := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y l =>
    simp only [List.foldr_cons]
    rw [← FracMap.add_assoc, FracMap.add_comm (g y) (g x), FracMap.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem foldr_fracMap_congr {α : Type} {xs : List α} {g₁ g₂ : α → FracMap}
    (h : ∀ x ∈ xs, g₁ x = g₂ x) :
    xs.foldr (fun x acc => FracMap.add (g₁ x) acc) FracMap.empty =
      xs.foldr (fun x acc => FracMap.add (g₂ x) acc) FracMap.empty := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Aggregate per-identifier fractional maps across `env : Env`. -/
def foldEnvFrac (env : Env) (fracs : LLBCSharp.Ident → FracMap) : FracMap :=
  (Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) env).foldr
    (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty

theorem foldEnvFrac_congr {env : Env} {f₁ f₂ : LLBCSharp.Ident → FracMap}
    (h : ∀ id v, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v → f₁ id = f₂ id) :
    foldEnvFrac env f₁ = foldEnvFrac env f₂ := by
  unfold foldEnvFrac
  exact foldr_fracMap_congr fun p hp =>
    h p.1 p.2 ((Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)).mp hp)

theorem foldEnvFrac_insert {env : Env} (fracs : LLBCSharp.Ident → FracMap)
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hnone : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = none) :
    foldEnvFrac (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) env id v) fracs =
      FracMap.add (fracs id) (foldEnvFrac env fracs) := by
  unfold foldEnvFrac
  exact foldr_fracMap_perm _ (Iris.Std.LawfulFiniteMap.toList_insert (M := LLBCSharp.StateF) hnone)

theorem foldEnvFrac_delete {env : Env} (fracs : LLBCSharp.Ident → FracMap)
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hsome : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v) :
    foldEnvFrac env fracs =
      FracMap.add (fracs id) (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) env id) fracs) := by
  unfold foldEnvFrac
  exact foldr_fracMap_perm _ (Iris.Std.LawfulFiniteMap.toList_delete (M := LLBCSharp.StateF) hsome)

/-- Aggregate per-abstraction fractional maps across `abs : List RegionAbs`. -/
def foldAbsFrac (abs : List RegionAbs) (fracs : AbsId → FracMap) : FracMap :=
  abs.foldr (fun A acc => FracMap.add (fracs A.absId) acc) FracMap.empty

@[simp]
theorem foldAbsFrac_nil (fracs : AbsId → FracMap) :
    foldAbsFrac [] fracs = FracMap.empty := rfl

@[simp]
theorem foldAbsFrac_cons (A : RegionAbs) (abs : List RegionAbs) (fracs : AbsId → FracMap) :
    foldAbsFrac (A :: abs) fracs = FracMap.add (fracs A.absId) (foldAbsFrac abs fracs) := rfl

theorem foldAbsFrac_append (abs₀ abs₁ : List RegionAbs) (fracs : AbsId → FracMap) :
    foldAbsFrac (abs₀ ++ abs₁) fracs =
      FracMap.add (foldAbsFrac abs₀ fracs) (foldAbsFrac abs₁ fracs) := by
  induction abs₀ with
  | nil => simp
  | cons A tl ih => simp [ih, FracMap.add_assoc]

theorem foldAbsFrac_congr {abs : List RegionAbs} {f₁ f₂ : AbsId → FracMap}
    (h : ∀ A ∈ abs, f₁ A.absId = f₂ A.absId) :
    foldAbsFrac abs f₁ = foldAbsFrac abs f₂ :=
  foldr_fracMap_congr h

theorem foldAbsFrac_removeAbs {abs : List RegionAbs} (fracs : AbsId → FracMap)
    {A : RegionAbs} (hmem : A ∈ abs) (hnodup : (abs.map RegionAbs.absId).Nodup) :
    foldAbsFrac abs fracs =
      FracMap.add (fracs A.absId) (foldAbsFrac (abs.filter fun B => B.absId != A.absId) fracs) := by
  induction abs with
  | nil => nomatch hmem
  | cons B tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [foldAbsFrac_cons, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hfilt : tl.filter (fun C => C.absId != A.absId) = tl :=
        List.filter_eq_self.mpr fun C hC => bne_iff_ne.mpr fun heq =>
          hnodup.1 (heq ▸ List.mem_map_of_mem hC)
      rw [hfilt]
    · have hne : B.absId ≠ A.absId := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      have hne_b : (B.absId != A.absId) = Bool.true := bne_iff_ne.mpr hne
      simp only [foldAbsFrac_cons, List.filter_cons, hne_b, ↓reduceIte]
      rw [ih htl hnodup.2, ← FracMap.add_assoc,
        FracMap.add_comm (fracs B.absId) (fracs A.absId), FracMap.add_assoc]

theorem foldAbsFrac_updateAbsVals {abs : List RegionAbs} (fracs : AbsId → FracMap)
    (absId : AbsId) (vals' : List LLBCSharp.Val) :
    foldAbsFrac (abs.map fun B => if B.absId == absId then { B with vals := vals' } else B) fracs =
      foldAbsFrac abs fracs := by
  induction abs with
  | nil => rfl
  | cons B tl ih =>
    simp only [List.map_cons, foldAbsFrac_cons]
    rw [ih]
    congr 1
    by_cases h : B.absId = absId <;> simp [h]

theorem foldAbsFrac_updateAbsProjs {abs : List RegionAbs} (fracs : AbsId → FracMap)
    (absId : AbsId) (projs' : List AbsProj) :
    foldAbsFrac (abs.map fun B => if B.absId == absId then { B with projs := projs' } else B) fracs =
      foldAbsFrac abs fracs := by
  induction abs with
  | nil => rfl
  | cons B tl ih =>
    simp only [List.map_cons, foldAbsFrac_cons]
    rw [ih]
    congr 1
    by_cases h : B.absId = absId <;> simp [h]

theorem foldAbsFrac_updateAbs {abs : List RegionAbs} (fracs : AbsId → FracMap)
    (absId : AbsId) (vals' : List LLBCSharp.Val) (projs' : List AbsProj) :
    foldAbsFrac (abs.map fun B => if B.absId == absId then { B with vals := vals', projs := projs' } else B) fracs =
      foldAbsFrac abs fracs := by
  induction abs with
  | nil => rfl
  | cons B tl ih =>
    simp only [List.map_cons, foldAbsFrac_cons]
    rw [ih]
    congr 1
    by_cases h : B.absId = absId <;> simp [h]

theorem foldEnvFrac_set_of_some {env : Env} (fracs : LLBCSharp.Ident → FracMap)
    {id : LLBCSharp.Ident} {v w : LLBCSharp.Val} (f_new : FracMap)
    (hsome : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v) :
    let fracs' := fun id' => if id' == id then f_new else fracs id'
    foldEnvFrac (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) env id w) fracs' =
      FracMap.add f_new (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) env id) fracs) := by
  have hdel_none : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) env id) id = none :=
    Iris.Std.LawfulPartialMap.get?_delete_eq (M := LLBCSharp.StateF) (m := env) rfl
  have hperm : (Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) env id w)).Perm
      ((id, w) :: Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF)
        (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) env id)) :=
    (Iris.Std.LawfulFiniteMap.toList_insert_delete (M := LLBCSharp.StateF)).trans
      (Iris.Std.LawfulFiniteMap.toList_insert (M := LLBCSharp.StateF) hdel_none)
  have _ := hsome
  dsimp only [foldEnvFrac]
  rw [foldr_fracMap_perm _ hperm, List.foldr_cons]
  simp only [beq_self_eq_true, ↓reduceIte]
  congr 1
  refine foldr_fracMap_congr fun p hp => ?_
  have hget' := (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)).mp hp
  have hne : p.1 ≠ id := fun heq => by rw [heq, hdel_none] at hget'; cases hget'
  simp [hne]

end FracFoldHelpers

section SymBListHelpers

private theorem list_perm_flatMap {α β : Type} {xs ys : List α} (f : α → List β) (hp : xs.Perm ys) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm).append_right _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Ordered list of `.symB` identifiers occurring in `env : Env`. -/
def stateEnvSymBs (env : Env) : List SymId :=
  (Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) env).flatMap (fun p => valAllSymBs p.2)

/-- Ordered list of `.symB` identifiers occurring across `Ω.env` and `Ω.abs.vals`
    (never `A.projs`). -/
def stateValSymBs (Ω : State) : List SymId :=
  stateEnvSymBs Ω.env ++ Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs)

theorem stateEnvSymBs_insert {env : Env} {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hnone : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = none) :
    (stateEnvSymBs (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) env id v)).Perm
      (valAllSymBs v ++ stateEnvSymBs env) := by
  dsimp only [stateEnvSymBs]
  exact list_perm_flatMap (fun p => valAllSymBs p.2)
    (Iris.Std.LawfulFiniteMap.toList_insert (M := LLBCSharp.StateF) hnone)

theorem stateEnvSymBs_delete {env : Env} {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hsome : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v) :
    (stateEnvSymBs env).Perm
      (valAllSymBs v ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) env id)) := by
  dsimp only [stateEnvSymBs]
  exact list_perm_flatMap (fun p => valAllSymBs p.2)
    (Iris.Std.LawfulFiniteMap.toList_delete (M := LLBCSharp.StateF) hsome)

theorem stateEnvSymBs_insert_delete {env : Env} {id : LLBCSharp.Ident} {w : LLBCSharp.Val} :
    (stateEnvSymBs (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) env id w)).Perm
      (valAllSymBs w ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) env id)) := by
  have hdel_none : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) env id) id = none :=
    Iris.Std.LawfulPartialMap.get?_delete_eq (M := LLBCSharp.StateF) (m := env) rfl
  dsimp only [stateEnvSymBs]
  have hp := (Iris.Std.LawfulFiniteMap.toList_insert_delete (M := LLBCSharp.StateF) (m := env) (k := id) (v := w)).trans
    (Iris.Std.LawfulFiniteMap.toList_insert (M := LLBCSharp.StateF) hdel_none)
  exact list_perm_flatMap (fun p => valAllSymBs p.2) hp

theorem mem_stateEnvSymBs_iff {env : Env} {σ : SymId} :
    σ ∈ stateEnvSymBs env ↔
      ∃ id v, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v ∧
        valContainsSymB σ v = Bool.true := by
  simp only [stateEnvSymBs, List.mem_flatMap, mem_valAllSymBs_iff]
  constructor
  · rintro ⟨⟨id, v⟩, hm, hc⟩
    exact ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)).mp hm, hc⟩
  · rintro ⟨id, v, hg, hc⟩
    exact ⟨(id, v), (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)).mpr hg, hc⟩

theorem mem_stateValSymBs_iff {Ω : State} {σ : SymId} :
    σ ∈ stateValSymBs Ω ↔
      (∃ id v, Ω id = some v ∧ valContainsSymB σ v = Bool.true) ∨
      (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, valContainsSymB σ v = Bool.true) := by
  simp only [stateValSymBs, List.mem_append, mem_stateEnvSymBs_iff, List.mem_flatMap, mem_valAllSymBs_iff]
  rfl

theorem mem_stateValSymBs_imp_containsSym {Ω : State} {σ : SymId}
    (h : σ ∈ stateValSymBs Ω) : Ω.containsSym σ := by
  rcases mem_stateValSymBs_iff.mp h with ⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩
  · exact Or.inl ⟨id, v, hg, valContainsSym_of_valContainsSymB hc⟩
  · exact Or.inr ⟨A, hA, by
      simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
        Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨v, hv, valContainsSym_of_valContainsSymB hc⟩⟩

theorem stateValSymBs_updateAbsProjs (Ω : State) (absId : AbsId) (projs' : List AbsProj) :
    stateValSymBs (Ω.updateAbsProjs absId projs') = stateValSymBs Ω := by
  simp only [stateValSymBs, LLBCSharp.State.updateAbsProjs, List.flatMap_map]
  congr 1; congr 1; funext A
  by_cases h : A.absId = absId <;> simp [h]

theorem absValSymBs_removeAbs {abs : List RegionAbs} {A : RegionAbs}
    (hmem : A ∈ abs) (hnodup : (abs.map RegionAbs.absId).Nodup) :
    (abs.flatMap (fun B => B.vals.flatMap valAllSymBs)).Perm
      (A.vals.flatMap valAllSymBs ++
        ((abs.filter fun B => B.absId != A.absId).flatMap fun B => B.vals.flatMap valAllSymBs)) := by
  induction abs with
  | nil => cases hmem
  | cons B tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hfilt : tl.filter (fun C => C.absId != A.absId) = tl :=
        List.filter_eq_self.mpr fun C hC => bne_iff_ne.mpr fun heq =>
          hnodup.1 (heq ▸ List.mem_map_of_mem hC)
      simp only [List.flatMap_cons, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hfilt]
      exact .refl _
    · have hne : B.absId ≠ A.absId := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      have hne_b : (B.absId != A.absId) = Bool.true := bne_iff_ne.mpr hne
      simp only [List.flatMap_cons, List.filter_cons, hne_b, ↓reduceIte]
      have hrec := (ih htl hnodup.2).append_left (B.vals.flatMap valAllSymBs)
      refine hrec.trans ?_
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := B.vals.flatMap valAllSymBs)
        (l₂ := A.vals.flatMap valAllSymBs)).append_right _

theorem absValSymBs_updateAbsVals {abs : List RegionAbs} {A : RegionAbs} (vals' : List LLBCSharp.Val)
    (hmem : A ∈ abs) (hnodup : (abs.map RegionAbs.absId).Nodup) :
    ((abs.map fun B => if B.absId == A.absId then { B with vals := vals' } else B).flatMap
        (fun B => B.vals.flatMap valAllSymBs)).Perm
      (vals'.flatMap valAllSymBs ++
        ((abs.filter fun B => B.absId != A.absId).flatMap fun B => B.vals.flatMap valAllSymBs)) := by
  induction abs with
  | nil => cases hmem
  | cons B tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hmap : tl.map (fun C => if C.absId == A.absId then { C with vals := vals' } else C) = tl :=
        (List.map_congr_left fun C hC => by
          have hne : C.absId ≠ A.absId := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem hC)
          rw [beq_false_of_ne hne]; rfl).trans (List.map_id tl)
      have hfilt : tl.filter (fun C => C.absId != A.absId) = tl :=
        List.filter_eq_self.mpr fun C hC => bne_iff_ne.mpr fun heq =>
          hnodup.1 (heq ▸ List.mem_map_of_mem hC)
      simp only [List.map_cons, List.flatMap_cons, List.filter_cons, beq_self_eq_true,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hmap, hfilt]
      exact .refl _
    · have hne : B.absId ≠ A.absId := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      have hne_b : (B.absId != A.absId) = Bool.true := bne_iff_ne.mpr hne
      simp only [List.map_cons, List.flatMap_cons, List.filter_cons, beq_false_of_ne hne,
        Bool.false_eq_true, hne_b, ↓reduceIte]
      have hrec := (ih htl hnodup.2).append_left (B.vals.flatMap valAllSymBs)
      refine hrec.trans ?_
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := B.vals.flatMap valAllSymBs)
        (l₂ := vals'.flatMap valAllSymBs)).append_right _

theorem absValSymBs_updateAbs {abs : List RegionAbs} {A : RegionAbs} (vals' : List LLBCSharp.Val)
    (projs' : List AbsProj) (hmem : A ∈ abs) (hnodup : (abs.map RegionAbs.absId).Nodup) :
    ((abs.map fun B => if B.absId == A.absId then { B with vals := vals', projs := projs' } else B).flatMap
        (fun B => B.vals.flatMap valAllSymBs)).Perm
      (vals'.flatMap valAllSymBs ++
        ((abs.filter fun B => B.absId != A.absId).flatMap fun B => B.vals.flatMap valAllSymBs)) := by
  have heq : (abs.map fun B => if B.absId == A.absId then { B with vals := vals', projs := projs' } else B).flatMap
      (fun B => B.vals.flatMap valAllSymBs) =
      (abs.map fun B => if B.absId == A.absId then { B with vals := vals' } else B).flatMap
      (fun B => B.vals.flatMap valAllSymBs) := by
    simp only [List.flatMap_map]; congr 1; funext B
    by_cases h : B.absId = A.absId <;> simp [h]
  rw [heq]
  exact absValSymBs_updateAbsVals vals' hmem hnodup

end SymBListHelpers

/-! ## Section 1b: Abstraction Nested Shared-Loan Address Agreement -/

section AbsAddrAgree

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Persistent address-agreement witness for pre-existing nested `.loanShr ℓ` inside a shared loan
    `.loanShr ℓ_s w_s` stored in `Ω.abs` (trivially holds whenever `Ω.abs = []`). Derivable from
    `OwnStateWith` (`OwnStateWith.absAddrAgree`) since every `OwnAbsEntry` carries the agreement of
    its own values. -/
def AbsNestedShrAddrAgree (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (Ω : LLBCSharp.State) : IProp GF :=
  iprop(□ ∀ (A : RegionAbs) (z w_s w : LLBCSharp.Val) (vh_loan vh_sub : LLBCSharp.ValHole)
      (ℓ_s ℓ : LLBCSharp.Loan) (a_r a : PL.Addr) (u_pl : LLBC.Val) (hv_s : DataVal),
    ⌜A ∈ Ω.abs ∧ z ∈ A.vals ∧
      z.lookup vh_loan = some (.loanShr ℓ_s w_s) ∧
      w_s.lookup vh_sub = some (.loanShr ℓ w) ∧
      S ℓ_s = some (u_pl, hv_s)⌝ -∗
    (L ℓ_s ↦addr a_r) -∗
    LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a -∗
    (L ℓ ↦addr a))

instance AbsNestedShrAddrAgree.instPersistent {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {Ω : LLBCSharp.State} : BI.Persistent (AbsNestedShrAddrAgree (GF := GF) L S Ω) := by
  unfold AbsNestedShrAddrAgree; infer_instance

/-! ### Compositional nested shared-loan triples -/

/-- Prepend one LLBC step to an LLBC hole. -/
def agPrepend (δ : LLBC.ValStep) (p : LLBC.ValHole) : LLBC.ValHole :=
  (LLBC.ValHole.here.step δ).append p

/-- `(ℓ, p)` for every `.loanShr ℓ` node of `v`, `p` = stripped path from the root of `v`. -/
def valShrNodes : LLBCSharp.Val → LLBCSharp.Loan → LLBC.ValHole → Prop
  | .loanShr ℓ w, ℓ', p => (ℓ' = ℓ ∧ p = .here) ∨ valShrNodes w ℓ' p
  | .pair a b, ℓ', p =>
      (∃ q, p = agPrepend .fst q ∧ valShrNodes a ℓ' q) ∨ (∃ q, p = agPrepend .snd q ∧ valShrNodes b ℓ' q)
  | .left a _, ℓ', p => ∃ q, p = agPrepend .left q ∧ valShrNodes a ℓ' q
  | .right a _, ℓ', p => ∃ q, p = agPrepend .right q ∧ valShrNodes a ℓ' q
  | .borrowMut _ a, ℓ', p => ∃ q, p = agPrepend .borrowMut q ∧ valShrNodes a ℓ' q
  | .lit _, _, _ | .rawPtr _ _ _, _, _ | .bot _, _, _ | .loanMut _ _, _, _ | .borrowShr _ _, _, _ | .borrowRes _ _, _, _
  | .sym _ _, _, _ | .symB _ _, _, _ | .ignored _, _, _ => False

/-- Nested shared-loan triples `(ℓ_s, p, ℓ)` of `v`: `ℓ` is a `.loanShr` strictly inside the payload of
    a `.loanShr ℓ_s` of `v`, at stripped path `p` relative to that payload. -/
def valShrTriples : LLBCSharp.Val → LLBCSharp.Loan → LLBC.ValHole → LLBCSharp.Loan → Prop
  | .loanShr ℓ w, ℓs, p, ℓ' => (ℓs = ℓ ∧ valShrNodes w ℓ' p) ∨ valShrTriples w ℓs p ℓ'
  | .pair a b, ℓs, p, ℓ' => valShrTriples a ℓs p ℓ' ∨ valShrTriples b ℓs p ℓ'
  | .left a _, ℓs, p, ℓ' | .right a _, ℓs, p, ℓ' | .borrowMut _ a, ℓs, p, ℓ' => valShrTriples a ℓs p ℓ'
  | .lit _, _, _, _ | .rawPtr _ _ _, _, _, _ | .bot _, _, _, _ | .loanMut _ _, _, _, _ | .borrowShr _ _, _, _, _
  | .borrowRes _ _, _, _, _ | .sym _ _, _, _, _ | .symB _ _, _, _, _ | .ignored _, _, _, _ => False

/-- Nested shared-loan triples of a value list. -/
def NestedShrTriple (vals : List LLBCSharp.Val) (ℓ_s : LLBCSharp.Loan) (p : LLBC.ValHole)
    (ℓ : LLBCSharp.Loan) : Prop :=
  ∃ z ∈ vals, valShrTriples z ℓ_s p ℓ

/-- Nested shared-loan triples of a list of region abstractions. -/
def absTriples (abs : List RegionAbs) (ℓ_s : LLBCSharp.Loan) (p : LLBC.ValHole)
    (ℓ : LLBCSharp.Loan) : Prop :=
  ∃ A ∈ abs, NestedShrTriple A.vals ℓ_s p ℓ

/-- Address agreement for an arbitrary pure triple relation `R ℓ_s p ℓ`. -/
def TriplesAddrAgree (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (R : LLBCSharp.Loan → LLBC.ValHole → LLBCSharp.Loan → Prop) : IProp GF :=
  iprop(□ ∀ (ℓ_s ℓ : LLBCSharp.Loan) (p : LLBC.ValHole) (a_r a : PL.Addr) (u_pl : LLBC.Val)
      (hv_s : DataVal),
    ⌜R ℓ_s p ℓ ∧ S ℓ_s = some (u_pl, hv_s)⌝ -∗
    (L ℓ_s ↦addr a_r) -∗ LLBC.Iris.HasShrHoleAddr a_r u_pl p a -∗ (L ℓ ↦addr a))

instance TriplesAddrAgree.instPersistent {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {R : LLBCSharp.Loan → LLBC.ValHole → LLBCSharp.Loan → Prop} :
    BI.Persistent (TriplesAddrAgree (GF := GF) L S R) := by
  unfold TriplesAddrAgree; infer_instance

/-- General transfer: every new triple is the image of an old triple with identical LLBC loans
    and identical shared payload. -/
theorem TriplesAddrAgree.transfer {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx}
    {R R' : LLBCSharp.Loan → LLBC.ValHole → LLBCSharp.Loan → Prop}
    (h : ∀ ℓ_s' p ℓ', R' ℓ_s' p ℓ' →
      ∃ ℓ_s ℓ, R ℓ_s p ℓ ∧ L' ℓ_s' = L ℓ_s ∧ L' ℓ' = L ℓ ∧ S' ℓ_s' = S ℓ_s) :
    TriplesAddrAgree (GF := GF) L S R ⊢ TriplesAddrAgree L' S' R' := by
  unfold TriplesAddrAgree
  iintro #H
  imodintro
  iintro %ℓ_s' %ℓ' %p %a_r %a %u_pl %hv_s ⟨%hR', %hS'⟩ #Ha #Hh
  obtain ⟨ℓ_s, ℓ, hR, hLs, hL, hSs⟩ := h ℓ_s' p ℓ' hR'
  rw [hLs, hL]
  iapply H $$ %ℓ_s %ℓ %p %a_r %a %u_pl %hv_s [] Ha Hh
  ipureintro; exact ⟨hR, hSs ▸ hS'⟩

theorem TriplesAddrAgree.mono {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {R R' : LLBCSharp.Loan → LLBC.ValHole → LLBCSharp.Loan → Prop}
    (h : ∀ ℓ_s p ℓ, R' ℓ_s p ℓ → R ℓ_s p ℓ) :
    TriplesAddrAgree (GF := GF) L S R ⊢ TriplesAddrAgree L S R' :=
  TriplesAddrAgree.transfer fun ℓ_s p ℓ hR' => ⟨ℓ_s, ℓ, h ℓ_s p ℓ hR', rfl, rfl, rfl⟩

theorem TriplesAddrAgree.union {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {R₁ R₂ R : LLBCSharp.Loan → LLBC.ValHole → LLBCSharp.Loan → Prop}
    (h : ∀ ℓ_s p ℓ, R ℓ_s p ℓ → R₁ ℓ_s p ℓ ∨ R₂ ℓ_s p ℓ) :
    TriplesAddrAgree (GF := GF) L S R₁ ∗ TriplesAddrAgree L S R₂ ⊢ TriplesAddrAgree L S R := by
  unfold TriplesAddrAgree
  iintro ⟨#H₁, #H₂⟩
  imodintro
  iintro %ℓ_s %ℓ %p %a_r %a %u_pl %hv_s ⟨%hR, %hS⟩ #Ha #Hh
  rcases h ℓ_s p ℓ hR with h₁ | h₂
  · iapply H₁ $$ %ℓ_s %ℓ %p %a_r %a %u_pl %hv_s [] Ha Hh
    ipureintro; exact ⟨h₁, hS⟩
  · iapply H₂ $$ %ℓ_s %ℓ %p %a_r %a %u_pl %hv_s [] Ha Hh
    ipureintro; exact ⟨h₂, hS⟩

theorem TriplesAddrAgree.of_empty {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {R : LLBCSharp.Loan → LLBC.ValHole → LLBCSharp.Loan → Prop}
    (h : ∀ ℓ_s p ℓ, ¬ R ℓ_s p ℓ) :
    ⊢@{IProp GF} TriplesAddrAgree L S R := by
  unfold TriplesAddrAgree
  imodintro
  iintro %ℓ_s %ℓ %p %a_r %a %u_pl %hv_s ⟨%hR, _⟩ _ _
  exact absurd hR (h ℓ_s p ℓ)

/-! ### Pure facts about the compositional triples -/

theorem agHole_depth_prepend (δ : LLBCSharp.ValStep) (vh : LLBCSharp.ValHole) :
    (LLBCSharp.Hole.ValHole.prepend δ vh).depth = vh.depth + 1 := by
  induction vh with
  | here => rfl
  | step vh δ' ih => simp [LLBCSharp.Hole.ValHole.prepend, LLBCSharp.ValHole.depth, ih]

/-- Head-first induction on `LLBCSharp.ValHole` (via `prepend`). -/
theorem agHole_prepend_induction {motive : LLBCSharp.ValHole → Prop}
    (here : motive .here)
    (prepend : ∀ δ vh, motive vh → motive (LLBCSharp.Hole.ValHole.prepend δ vh)) :
    ∀ vh, motive vh := by
  suffices h : ∀ n vh, vh.depth ≤ n → motive vh from fun vh => h _ vh (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro vh hd
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact here
    · rw [agHole_depth_prepend] at hd; omega
  | succ n ih =>
    intro vh hd
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact here
    · exact prepend δ₀ vh' (ih vh' (by rw [agHole_depth_prepend] at hd; omega))

theorem stripShrValHole_prepend (δ : LLBCSharp.ValStep) (vh : LLBCSharp.ValHole) :
    stripShrValHole (LLBCSharp.Hole.ValHole.prepend δ vh) =
      (if δ = .loanShr then stripShrValHole vh else agPrepend (toLLBCValStep δ) (stripShrValHole vh)) := by
  induction vh with
  | here => cases δ <;> rfl
  | step vh δ' ih =>
    cases δ' <;> cases δ <;>
      simp_all [LLBCSharp.Hole.ValHole.prepend, stripShrValHole, agPrepend, LLBC.ValHole.append]

theorem containsLoanShr_false_of_noLoanShr' {v : LLBCSharp.Val} (h : valHasNoLoanShr v = Bool.true)
    (ℓ : LLBCSharp.Loan) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [valHasNoLoanShr, LLBCSharp.Val.containsLoanShr]

theorem absAgree_containsLoanShr_of_lookup {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    {ℓ : LLBCSharp.Loan} (hlook : v.lookup vh = some u) (hcon : u.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction vh generalizing u with
  | here => simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> split at hlook <;>
      (try contradiction) <;>
      (cases hlook; exact ih ‹_› (by simp [LLBCSharp.Val.containsLoanShr, hcon]))

theorem valShrNodes_containsLoanShr {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan} {p : LLBC.ValHole}
    (h : valShrNodes v ℓ p) : v.containsLoanShr ℓ = Bool.true := by
  induction v generalizing p with
  | loanShr ℓ₀ w ih =>
    rcases h with ⟨rfl, _⟩ | h
    · simp [LLBCSharp.Val.containsLoanShr]
    · simp [LLBCSharp.Val.containsLoanShr, ih h]
  | pair a b iha ihb =>
    rcases h with ⟨q, _, h⟩ | ⟨q, _, h⟩
    · simp [LLBCSharp.Val.containsLoanShr, iha h]
    · simp [LLBCSharp.Val.containsLoanShr, ihb h]
  | left a τ ih | right a τ ih | borrowMut _ a ih =>
    obtain ⟨q, _, h⟩ := h
    simp [LLBCSharp.Val.containsLoanShr, ih h]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => cases h

theorem valShrTriples_containsLoanShr {v : LLBCSharp.Val} {ℓ_s ℓ : LLBCSharp.Loan} {p : LLBC.ValHole}
    (h : valShrTriples v ℓ_s p ℓ) :
    v.containsLoanShr ℓ_s = Bool.true ∧ v.containsLoanShr ℓ = Bool.true := by
  induction v with
  | loanShr ℓ₀ w ih =>
    rcases h with ⟨rfl, hn⟩ | h
    · exact ⟨by simp [LLBCSharp.Val.containsLoanShr],
        by simp [LLBCSharp.Val.containsLoanShr, valShrNodes_containsLoanShr hn]⟩
    · obtain ⟨h₁, h₂⟩ := ih h
      exact ⟨by simp [LLBCSharp.Val.containsLoanShr, h₁], by simp [LLBCSharp.Val.containsLoanShr, h₂]⟩
  | pair a b iha ihb =>
    rcases h with h | h
    · obtain ⟨h₁, h₂⟩ := iha h
      exact ⟨by simp [LLBCSharp.Val.containsLoanShr, h₁], by simp [LLBCSharp.Val.containsLoanShr, h₂]⟩
    · obtain ⟨h₁, h₂⟩ := ihb h
      exact ⟨by simp [LLBCSharp.Val.containsLoanShr, h₁], by simp [LLBCSharp.Val.containsLoanShr, h₂]⟩
  | left a τ ih | right a τ ih | borrowMut _ a ih =>
    obtain ⟨h₁, h₂⟩ := ih h
    exact ⟨by simp [LLBCSharp.Val.containsLoanShr, h₁], by simp [LLBCSharp.Val.containsLoanShr, h₂]⟩
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => cases h

/-- Every lookup-witnessed `.loanShr` node is a `valShrNodes` node. -/
theorem valShrNodes_of_lookup {x : LLBCSharp.Val} {ℓ : LLBCSharp.Loan} :
    ∀ {v : LLBCSharp.Val} {vh : LLBCSharp.ValHole}, v.lookup vh = some (.loanShr ℓ x) →
      valShrNodes v ℓ (stripShrValHole vh) := by
  intro v vh
  induction vh using agHole_prepend_induction generalizing v with
  | here =>
    intro hl
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl
    exact .inl ⟨rfl, rfl⟩
  | prepend δ₀ vh' ih =>
    intro hl
    rw [LLBCSharp.Val.lookup_prepend] at hl
    rw [stripShrValHole_prepend]
    cases δ₀ <;> cases v <;> simp [LLBCSharp.Val.lookup] at hl <;>
      simp only [reduceCtorEq, ↓reduceIte, toLLBCValStep, valShrNodes]
    · exact .inl ⟨_, rfl, ih hl⟩
    · exact .inr ⟨_, rfl, ih hl⟩
    · exact ⟨_, rfl, ih hl⟩
    · exact ⟨_, rfl, ih hl⟩
    · exact ⟨_, rfl, ih hl⟩
    · exact .inr (ih hl)

/-- Triples of a sub-value are triples of the value. -/
theorem valShrTriples_of_lookup {u : LLBCSharp.Val} :
    ∀ {v : LLBCSharp.Val} {vh : LLBCSharp.ValHole}, v.lookup vh = some u →
      ∀ ℓs p ℓ, valShrTriples u ℓs p ℓ → valShrTriples v ℓs p ℓ := by
  intro v vh
  induction vh using agHole_prepend_induction generalizing v with
  | here =>
    intro hl ℓs p ℓ hT
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl; exact hT
  | prepend δ₀ vh' ih =>
    intro hl ℓs p ℓ hT
    rw [LLBCSharp.Val.lookup_prepend] at hl
    cases δ₀ <;> cases v <;> simp [LLBCSharp.Val.lookup] at hl <;> simp only [valShrTriples]
    · exact .inl (ih hl ℓs p ℓ hT)
    · exact .inr (ih hl ℓs p ℓ hT)
    · exact ih hl ℓs p ℓ hT
    · exact ih hl ℓs p ℓ hT
    · exact ih hl ℓs p ℓ hT
    · exact .inr (ih hl ℓs p ℓ hT)

/-- Every lookup-witnessed nested pair is a compositional triple. -/
theorem valShrTriples_of_lookups {z w_s w : LLBCSharp.Val} {vh_loan vh_sub : LLBCSharp.ValHole}
    {ℓ_s ℓ : LLBCSharp.Loan}
    (hl : z.lookup vh_loan = some (.loanShr ℓ_s w_s)) (hw : w_s.lookup vh_sub = some (.loanShr ℓ w)) :
    valShrTriples z ℓ_s (stripShrValHole vh_sub) ℓ :=
  valShrTriples_of_lookup hl _ _ _ (.inl ⟨rfl, valShrNodes_of_lookup hw⟩)

theorem NestedShrTriple.regionAbs_containsLoan {A : RegionAbs} {ℓ_s ℓ : LLBCSharp.Loan}
    {p : LLBC.ValHole} (h : NestedShrTriple A.vals ℓ_s p ℓ) :
    A.containsLoan ℓ_s = Bool.true ∧ A.containsLoan ℓ = Bool.true := by
  obtain ⟨z, hz, hT⟩ := h
  obtain ⟨h₁, h₂⟩ := valShrTriples_containsLoanShr hT
  exact ⟨LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (List.any_eq_true.mpr ⟨z, hz, h₁⟩),
    LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (List.any_eq_true.mpr ⟨z, hz, h₂⟩)⟩

/-- The abstraction-level agreement is implied by the agreement on all abstraction triples. -/
theorem AbsNestedShrAddrAgree.of_triples {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {Ω : LLBCSharp.State} :
    TriplesAddrAgree (GF := GF) L S (absTriples Ω.abs) ⊢ AbsNestedShrAddrAgree L S Ω := by
  unfold AbsNestedShrAddrAgree TriplesAddrAgree
  iintro #H
  imodintro
  iintro %A %z %w_s %w %vh_loan %vh_sub %ℓ_s %ℓ %a_r %a %u_pl %hv_s ⟨%hA, %hz, %hl, %hw, %hS⟩ #Ha #Hh
  iapply H $$ %ℓ_s %ℓ %(stripShrValHole vh_sub) %a_r %a %u_pl %hv_s [] Ha Hh
  ipureintro; exact ⟨⟨A, hA, z, hz, valShrTriples_of_lookups hl hw⟩, hS⟩

/-! ### Monotone congruence of triples under value updates -/

/-- Componentwise inclusion of `(valShrNodes, valShrTriples)`. -/
def ShrSkelLe (a' a : LLBCSharp.Val) : Prop :=
  (∀ ℓ p, valShrNodes a' ℓ p → valShrNodes a ℓ p) ∧
  (∀ ℓs p ℓ, valShrTriples a' ℓs p ℓ → valShrTriples a ℓs p ℓ)

theorem ShrSkelLe.refl (a : LLBCSharp.Val) : ShrSkelLe a a := ⟨fun _ _ h => h, fun _ _ _ h => h⟩

/-- Update monotonicity: replacing a sub-value `s` by `w` with `w ≤ s` yields `u' ≤ u`. -/
theorem ShrSkelLe.of_update {u s w u' : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hlook : u.lookup vh = some s) (hupd : u.update vh w = some u') (hle : ShrSkelLe w s) :
    ShrSkelLe u' u := by
  induction vh generalizing s w u' with
  | here =>
    simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd; exact hle
  | step vh δ ih =>
    obtain ⟨hn, ht⟩ := hle
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> simp only [LLBCSharp.Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩
      · rcases h with ⟨q, rfl, h⟩ | h
        · exact .inl ⟨q, rfl, hn _ _ h⟩
        · exact .inr h
      · rcases h with h | h
        · exact .inl (ht _ _ _ h)
        · exact .inr h
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩
      · rcases h with h | ⟨q, rfl, h⟩
        · exact .inl h
        · exact .inr ⟨q, rfl, hn _ _ h⟩
      · rcases h with h | h
        · exact .inl h
        · exact .inr (ht _ _ _ h)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ht _ _ _ h⟩
      obtain ⟨q, rfl, h⟩ := h; exact ⟨q, rfl, hn _ _ h⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ht _ _ _ h⟩
      obtain ⟨q, rfl, h⟩ := h; exact ⟨q, rfl, hn _ _ h⟩
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch; cases hlook; rw [hmatch] at hupd
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ht _ _ _ h⟩
      obtain ⟨q, rfl, h⟩ := h; exact ⟨q, rfl, hn _ _ h⟩
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch; cases hlook; rw [hmatch] at hupd
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩
      · rcases h with h | h
        · exact .inl h
        · exact .inr (hn _ _ h)
      · rcases h with ⟨rfl, h⟩ | h
        · exact .inl ⟨rfl, hn _ _ h⟩
        · exact .inr (ht _ _ _ h)

theorem ShrSkelLe.of_noLoanShr {w s : LLBCSharp.Val} (hw : valHasNoLoanShr w = Bool.true) : ShrSkelLe w s :=
  ⟨fun _ _ h => absurd (valShrNodes_containsLoanShr h) (by
      rw [containsLoanShr_false_of_noLoanShr' hw]; simp),
   fun _ _ _ h => absurd (valShrTriples_containsLoanShr h).1 (by
      rw [containsLoanShr_false_of_noLoanShr' hw]; simp)⟩

theorem valHasNoLoanShr_of_canEndMutBor {v : LLBCSharp.Val} (h : v.canEndMutBor = Bool.true) :
    valHasNoLoanShr v = Bool.true := by
  induction v <;> simp_all [LLBCSharp.Val.canEndMutBor, valHasNoLoanShr]

/-- Ending a shared loan (`.loanShr ℓ₀ u ↦ u`) never creates triples. -/
theorem ShrSkelLe.endLoanShr (ℓ₀ : LLBCSharp.Loan) (u : LLBCSharp.Val) :
    ShrSkelLe u (.loanShr ℓ₀ u) :=
  ⟨fun _ _ h => .inr h, fun _ _ _ h => .inr h⟩

theorem NestedShrTriple.set_of_le {vals : List LLBCSharp.Val} {idx : Nat} {z z' : LLBCSharp.Val}
    (hz : vals[idx]? = some z) (hle : ShrSkelLe z' z) :
    ∀ ℓs p ℓ, NestedShrTriple (vals.set idx z') ℓs p ℓ → NestedShrTriple vals ℓs p ℓ := by
  rintro ℓs p ℓ ⟨y, hy, hT⟩
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact ⟨y, hy, hT⟩
  · exact ⟨z, List.mem_of_getElem? hz, hle.2 _ _ _ hT⟩

/-! ### List-level transfer helpers -/

theorem NestedShrTriple.of_mem {vals vals' : List LLBCSharp.Val} (h : ∀ z ∈ vals', z ∈ vals) :
    ∀ ℓs p ℓ, NestedShrTriple vals' ℓs p ℓ → NestedShrTriple vals ℓs p ℓ := by
  rintro ℓs p ℓ ⟨z, hz, hT⟩; exact ⟨z, h z hz, hT⟩

theorem NestedShrTriple.map_of_le {vals : List LLBCSharp.Val} {f : LLBCSharp.Val → LLBCSharp.Val}
    (h : ∀ z, ShrSkelLe (f z) z) :
    ∀ ℓs p ℓ, NestedShrTriple (vals.map f) ℓs p ℓ → NestedShrTriple vals ℓs p ℓ := by
  rintro ℓs p ℓ ⟨z', hz', hT⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
  exact ⟨z, hz, (h z).2 _ _ _ hT⟩

theorem NestedShrTriple.perm {vals vals' : List LLBCSharp.Val} (h : vals.Perm vals') :
    ∀ ℓs p ℓ, NestedShrTriple vals' ℓs p ℓ → NestedShrTriple vals ℓs p ℓ :=
  NestedShrTriple.of_mem fun _ hz => h.mem_iff.mpr hz

/-- `substSym` with a loanShr-free witness never changes the shared-loan skeleton. -/
theorem ShrSkelLe.substSym {σ : SymId} {w : LLBCSharp.Val} (hw : valHasNoLoanShr w = Bool.true)
    (v : LLBCSharp.Val) : ShrSkelLe (LLBCSharp.Val.substSym σ w v) v := by
  induction v with
  | sym σ' τ =>
    simp only [LLBCSharp.Val.substSym]
    split
    · exact ShrSkelLe.of_noLoanShr hw
    · exact ShrSkelLe.refl _
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp only [LLBCSharp.Val.substSym]; exact ShrSkelLe.refl _
  | symB _ _ =>
    simp only [LLBCSharp.Val.substSym]
    split
    · exact ShrSkelLe.of_noLoanShr hw
    · exact ShrSkelLe.refl _
  | left a τ ih | right a τ ih | borrowMut _ a ih =>
    simp only [LLBCSharp.Val.substSym]
    obtain ⟨hn, ht⟩ := ih
    exact ⟨fun ℓ p h => by obtain ⟨q, hq, h⟩ := h; exact ⟨q, hq, hn _ _ h⟩, fun ℓs p ℓ h => ht _ _ _ h⟩
  | pair a b iha ihb =>
    simp only [LLBCSharp.Val.substSym]
    obtain ⟨hna, hta⟩ := iha
    obtain ⟨hnb, htb⟩ := ihb
    refine ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩
    · rcases h with ⟨q, hq, h⟩ | ⟨q, hq, h⟩
      · exact .inl ⟨q, hq, hna _ _ h⟩
      · exact .inr ⟨q, hq, hnb _ _ h⟩
    · rcases h with h | h
      · exact .inl (hta _ _ _ h)
      · exact .inr (htb _ _ _ h)
  | loanShr ℓ₀ a ih =>
    simp only [LLBCSharp.Val.substSym]
    obtain ⟨hn, ht⟩ := ih
    refine ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩
    · rcases h with h | h
      · exact .inl h
      · exact .inr (hn _ _ h)
    · rcases h with ⟨h1, h2⟩ | h
      · exact .inl ⟨h1, hn _ _ h2⟩
      · exact .inr (ht _ _ _ h)

/-- `substSymB` leaves `valShrNodes` and `valShrTriples` identical. -/
theorem valShrNodes_substSymB (σ_new σ_old : SymId) (v : LLBCSharp.Val) (ℓ : LLBCSharp.Loan) (p : LLBC.ValHole) :
    valShrNodes (v.substSymB σ_new σ_old) ℓ p ↔ valShrNodes v ℓ p := by
  induction v generalizing p with
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ =>
    simp [LLBCSharp.Val.substSymB, valShrNodes]
  | symB _ _ =>
    simp only [LLBCSharp.Val.substSymB]; split <;> simp [valShrNodes]
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    simp only [LLBCSharp.Val.substSymB, valShrNodes]
    exact ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, (ih q).mp h⟩, fun ⟨q, hq, h⟩ => ⟨q, hq, (ih q).mpr h⟩⟩
  | pair a b iha ihb =>
    simp only [LLBCSharp.Val.substSymB, valShrNodes]
    exact ⟨fun h => h.imp (fun ⟨q, hq, h⟩ => ⟨q, hq, (iha q).mp h⟩) (fun ⟨q, hq, h⟩ => ⟨q, hq, (ihb q).mp h⟩),
      fun h => h.imp (fun ⟨q, hq, h⟩ => ⟨q, hq, (iha q).mpr h⟩) (fun ⟨q, hq, h⟩ => ⟨q, hq, (ihb q).mpr h⟩)⟩
  | loanShr _ a ih =>
    simp only [LLBCSharp.Val.substSymB, valShrNodes]
    exact ⟨fun h => h.imp id (ih p).mp, fun h => h.imp id (ih p).mpr⟩

theorem ShrSkelLe.substSymB (σ_new σ_old : SymId) (v : LLBCSharp.Val) :
    ShrSkelLe (v.substSymB σ_new σ_old) v := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ =>
    simp only [LLBCSharp.Val.substSymB]; exact ShrSkelLe.refl _
  | symB _ _ =>
    simp only [LLBCSharp.Val.substSymB]
    split
    · exact ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩
    · exact ShrSkelLe.refl _
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    simp only [LLBCSharp.Val.substSymB]
    exact ⟨fun _ _ ⟨q, hq, h⟩ => ⟨q, hq, ih.1 _ _ h⟩, fun _ _ _ h => ih.2 _ _ _ h⟩
  | pair a b iha ihb =>
    simp only [LLBCSharp.Val.substSymB]
    refine ⟨fun _ _ h => h.imp (fun ⟨q, hq, h⟩ => ⟨q, hq, iha.1 _ _ h⟩) (fun ⟨q, hq, h⟩ => ⟨q, hq, ihb.1 _ _ h⟩),
      fun _ _ _ h => h.imp (iha.2 _ _ _) (ihb.2 _ _ _)⟩
  | loanShr _ a ih =>
    simp only [LLBCSharp.Val.substSymB]
    refine ⟨fun _ _ h => h.imp id (ih.1 _ _), fun ℓs p ℓ h => ?_⟩
    rcases h with ⟨rfl, hn⟩ | h
    · exact .inl ⟨rfl, (valShrNodes_substSymB σ_new σ_old a ℓ p).mp hn⟩
    · exact .inr (ih.2 _ _ _ h)

/-- Loan renaming `[ℓ_new/ℓ_old]` maps triples to triples with renamed loans. -/
theorem valShrNodes_substLoan {ℓ_new ℓ_old : LLBCSharp.Loan} :
    ∀ (v : LLBCSharp.Val) {ℓ : LLBCSharp.Loan} {p : LLBC.ValHole},
      valShrNodes (v.substLoan ℓ_new ℓ_old) ℓ p →
        ∃ ℓ₀, valShrNodes v ℓ₀ p ∧ ℓ = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀)
  | .lit _, _, _, h | .rawPtr _ _ _, _, _, h | .bot _, _, _, h | .sym _ _, _, _, h | .symB _ _, _, _, h | .ignored _, _, _, h
  | .loanMut _ _, _, _, h | .borrowShr _ _, _, _, h | .borrowRes _ _, _, _, h => by
    simp [LLBCSharp.Val.substLoan, valShrNodes] at h
  | .left a τ, ℓ, p, h => by
    obtain ⟨q, rfl, h⟩ := h
    obtain ⟨ℓ₀, h₀, he⟩ := valShrNodes_substLoan a h
    exact ⟨ℓ₀, ⟨q, rfl, h₀⟩, he⟩
  | .right a τ, ℓ, p, h => by
    obtain ⟨q, rfl, h⟩ := h
    obtain ⟨ℓ₀, h₀, he⟩ := valShrNodes_substLoan a h
    exact ⟨ℓ₀, ⟨q, rfl, h₀⟩, he⟩
  | .borrowMut _ a, ℓ, p, h => by
    obtain ⟨q, rfl, h⟩ := h
    obtain ⟨ℓ₀, h₀, he⟩ := valShrNodes_substLoan a h
    exact ⟨ℓ₀, ⟨q, rfl, h₀⟩, he⟩
  | .pair a b, ℓ, p, h => by
    rcases h with ⟨q, rfl, h⟩ | ⟨q, rfl, h⟩
    · obtain ⟨ℓ₀, h₀, he⟩ := valShrNodes_substLoan a h
      exact ⟨ℓ₀, .inl ⟨q, rfl, h₀⟩, he⟩
    · obtain ⟨ℓ₀, h₀, he⟩ := valShrNodes_substLoan b h
      exact ⟨ℓ₀, .inr ⟨q, rfl, h₀⟩, he⟩
  | .loanShr ℓ₁ a, ℓ, p, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨ℓ₁, .inl ⟨rfl, rfl⟩, rfl⟩
    · obtain ⟨ℓ₀, h₀, he⟩ := valShrNodes_substLoan a h
      exact ⟨ℓ₀, .inr h₀, he⟩

theorem valShrTriples_substLoan {ℓ_new ℓ_old : LLBCSharp.Loan} :
    ∀ (v : LLBCSharp.Val) {ℓs ℓ : LLBCSharp.Loan} {p : LLBC.ValHole},
      valShrTriples (v.substLoan ℓ_new ℓ_old) ℓs p ℓ →
        ∃ ℓs₀ ℓ₀, valShrTriples v ℓs₀ p ℓ₀ ∧
          ℓs = (if ℓs₀ == ℓ_old then ℓ_new else ℓs₀) ∧ ℓ = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀)
  | .lit _, _, _, _, h | .rawPtr _ _ _, _, _, _, h | .bot _, _, _, _, h | .sym _ _, _, _, _, h | .symB _ _, _, _, _, h | .ignored _, _, _, _, h
  | .loanMut _ _, _, _, _, h | .borrowShr _ _, _, _, _, h | .borrowRes _ _, _, _, _, h => by
    simp [LLBCSharp.Val.substLoan, valShrTriples] at h
  | .left a τ, _, _, _, h | .right a τ, _, _, _, h | .borrowMut _ a, _, _, _, h => by
    obtain ⟨ℓs₀, ℓ₀, h₀, he₁, he₂⟩ := valShrTriples_substLoan a h
    exact ⟨ℓs₀, ℓ₀, h₀, he₁, he₂⟩
  | .pair a b, _, _, _, h => by
    rcases h with h | h
    · obtain ⟨ℓs₀, ℓ₀, h₀, he₁, he₂⟩ := valShrTriples_substLoan a h
      exact ⟨ℓs₀, ℓ₀, .inl h₀, he₁, he₂⟩
    · obtain ⟨ℓs₀, ℓ₀, h₀, he₁, he₂⟩ := valShrTriples_substLoan b h
      exact ⟨ℓs₀, ℓ₀, .inr h₀, he₁, he₂⟩
  | .loanShr ℓ₁ a, _, _, _, h => by
    rcases h with ⟨rfl, hn⟩ | h
    · obtain ⟨ℓ₀, h₀, he⟩ := valShrNodes_substLoan a hn
      exact ⟨ℓ₁, ℓ₀, .inl ⟨rfl, h₀⟩, rfl, he⟩
    · obtain ⟨ℓs₀, ℓ₀, h₀, he₁, he₂⟩ := valShrTriples_substLoan a h
      exact ⟨ℓs₀, ℓ₀, .inr h₀, he₁, he₂⟩

/-- `ToAbs` only produces sub-values (or triple-free values) of its input. -/
theorem ToAbs.triples_sub {v : LLBCSharp.Val} {As : List RegionAbs} (h : LLBCSharp.ToAbs v As) :
    ∀ B ∈ As, ∀ z ∈ B.vals, ∀ ℓs p ℓ, valShrTriples z ℓs p ℓ → valShrTriples v ℓs p ℓ := by
  induction h with
  | empty _ => intro B hB; cases hB
  | plain absId regions _ =>
    intro B hB z hz ℓs p ℓ hT
    simp only [List.mem_singleton] at hB; subst hB
    simp only [List.mem_singleton] at hz; subst hz; exact hT
  | sumLeft _ ih | sumRight _ ih =>
    intro B hB z hz ℓs p ℓ hT; exact ih B hB z hz ℓs p ℓ hT
  | pair _ _ _ ihl ihr =>
    intro B hB z hz ℓs p ℓ hT
    rcases List.mem_append.mp hB with hB | hB
    · exact .inl (ihl B hB z hz ℓs p ℓ hT)
    · exact .inr (ihr B hB z hz ℓs p ℓ hT)
  | sharedBorrow absId regions ℓ₀ τ =>
    intro B hB z hz ℓs p ℓ hT
    simp only [List.mem_singleton] at hB; subst hB
    simp only [List.mem_singleton] at hz; subst hz; cases hT
  | sharedLoan absId regions ℓ₀ w =>
    intro B hB z hz ℓs p ℓ hT
    simp only [List.mem_singleton] at hB; subst hB
    simp only [List.mem_singleton] at hz; subst hz; exact hT
  | mutLoan absId regions ℓ₀ τ =>
    intro B hB z hz ℓs p ℓ hT
    simp only [List.mem_singleton] at hB; subst hB
    simp only [List.mem_singleton] at hz; subst hz; cases hT
  | mutBorrow absId regions _ _ _ _ _ ih =>
    intro B hB z hz ℓs p ℓ hT
    simp only [List.mem_singleton] at hB; subst hB
    rcases List.mem_cons.mp hz with rfl | hz
    · cases hT
    · obtain ⟨C, hC, hzC⟩ := List.mem_flatMap.mp hz
      exact ih C hC z hzC ℓs p ℓ hT
  | symB absId regions σ τ _ _ =>
    intro B hB z hz ℓs p ℓ hT
    simp only [List.mem_singleton] at hB; subst hB
    cases hz

/-! ### Renaming-aware skeleton order (node replacement `.loanShr ℓ₀ v ↦ .loanShr ℓ₁ v'`) -/

/-- `a'`'s skeleton is included in `a`'s after renaming loans with `r`. -/
def ShrSkelLeR (r : LLBCSharp.Loan → LLBCSharp.Loan) (a' a : LLBCSharp.Val) : Prop :=
  (∀ ℓ p, valShrNodes a' ℓ p → valShrNodes a (r ℓ) p) ∧
  (∀ ℓs p ℓ, valShrTriples a' ℓs p ℓ → valShrTriples a (r ℓs) p (r ℓ))

theorem ShrSkelLeR.self_of_fix {r : LLBCSharp.Loan → LLBCSharp.Loan} {a : LLBCSharp.Val}
    (hr : ∀ ℓ, a.containsLoanShr ℓ = Bool.true → r ℓ = ℓ) : ShrSkelLeR r a a :=
  ⟨fun ℓ p h => by rw [hr ℓ (valShrNodes_containsLoanShr h)]; exact h,
   fun ℓs p ℓ h => by
     rw [hr ℓs (valShrTriples_containsLoanShr h).1, hr ℓ (valShrTriples_containsLoanShr h).2]; exact h⟩

/-- Update monotonicity up to a renaming that fixes every shared loan of the updated value. -/
theorem ShrSkelLeR.of_update {r : LLBCSharp.Loan → LLBCSharp.Loan} {u s w u' : LLBCSharp.Val}
    {vh : LLBCSharp.ValHole}
    (hr : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → r ℓ = ℓ)
    (hlook : u.lookup vh = some s) (hupd : u.update vh w = some u') (hle : ShrSkelLeR r w s) :
    ShrSkelLeR r u' u := by
  induction vh generalizing s w u' with
  | here =>
    simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd; exact hle
  | step vh δ ih =>
    obtain ⟨hn, ht⟩ := hle
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> simp only [LLBCSharp.Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hfix := ShrSkelLeR.self_of_fix (r := r) (a := v₁) fun ℓ hc =>
        hr ℓ (absAgree_containsLoanShr_of_lookup hmatch (by simp [LLBCSharp.Val.containsLoanShr, hc]))
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩
      · rcases h with ⟨q, rfl, h⟩ | ⟨q, rfl, h⟩
        · exact .inl ⟨q, rfl, hn _ _ h⟩
        · exact .inr ⟨q, rfl, hfix.1 _ _ h⟩
      · rcases h with h | h
        · exact .inl (ht _ _ _ h)
        · exact .inr (hfix.2 _ _ _ h)
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hfix := ShrSkelLeR.self_of_fix (r := r) (a := v₀) fun ℓ hc =>
        hr ℓ (absAgree_containsLoanShr_of_lookup hmatch (by simp [LLBCSharp.Val.containsLoanShr, hc]))
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩
      · rcases h with ⟨q, rfl, h⟩ | ⟨q, rfl, h⟩
        · exact .inl ⟨q, rfl, hfix.1 _ _ h⟩
        · exact .inr ⟨q, rfl, hn _ _ h⟩
      · rcases h with h | h
        · exact .inl (hfix.2 _ _ _ h)
        · exact .inr (ht _ _ _ h)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ht _ _ _ h⟩
      obtain ⟨q, rfl, h⟩ := h; exact ⟨q, rfl, hn _ _ h⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ht _ _ _ h⟩
      obtain ⟨q, rfl, h⟩ := h; exact ⟨q, rfl, hn _ _ h⟩
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch; cases hlook; rw [hmatch] at hupd
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ht _ _ _ h⟩
      obtain ⟨q, rfl, h⟩ := h; exact ⟨q, rfl, hn _ _ h⟩
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch; cases hlook; rw [hmatch] at hupd
      have hrℓ' : r ℓ' = ℓ' :=
        hr ℓ' (absAgree_containsLoanShr_of_lookup hmatch (by simp [LLBCSharp.Val.containsLoanShr]))
      refine ih hmatch hupd ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩
      · rcases h with ⟨rfl, rfl⟩ | h
        · exact .inl ⟨hrℓ', rfl⟩
        · exact .inr (hn _ _ h)
      · rcases h with ⟨rfl, h⟩ | h
        · exact .inl ⟨hrℓ', hn _ _ h⟩
        · exact .inr (ht _ _ _ h)

/-! ### No-nested values -/

/-- No `.loanShr` strictly nested under a `.loanShr` (makes all triples of a value vanish). -/
def valNoNestedLoanShr : LLBCSharp.Val → Bool
  | .loanShr _ v => valHasNoLoanShr v
  | .left v _ | .right v _ | .borrowMut _ v => valNoNestedLoanShr v
  | .pair v₀ v₁ => valNoNestedLoanShr v₀ && valNoNestedLoanShr v₁
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.true

theorem valNoNestedLoanShr_of_valHasNoLoanShr {v : LLBCSharp.Val} (h : valHasNoLoanShr v = Bool.true) :
    valNoNestedLoanShr v = Bool.true := by
  induction v <;> simp_all [valHasNoLoanShr, valNoNestedLoanShr]

theorem valShrTriples_false_of_noNested {v : LLBCSharp.Val} (h : valNoNestedLoanShr v = Bool.true)
    {ℓs ℓ : LLBCSharp.Loan} {p : LLBC.ValHole} : ¬ valShrTriples v ℓs p ℓ := by
  induction v with
  | loanShr ℓ₀ w _ =>
    simp only [valNoNestedLoanShr] at h
    rintro (⟨_, hn⟩ | hT)
    · exact absurd (valShrNodes_containsLoanShr hn) (by rw [containsLoanShr_false_of_noLoanShr' h]; simp)
    · exact absurd (valShrTriples_containsLoanShr hT).1 (by rw [containsLoanShr_false_of_noLoanShr' h]; simp)
  | pair a b iha ihb =>
    simp only [valNoNestedLoanShr, Bool.and_eq_true] at h
    rintro (hT | hT)
    · exact iha h.1 hT
    · exact ihb h.2 hT
  | left a τ ih | right a τ ih | borrowMut _ a ih =>
    simp only [valNoNestedLoanShr] at h; exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro hT; cases hT

theorem TriplesAddrAgree.of_noNested {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {vals : List LLBCSharp.Val} (h : ∀ z ∈ vals, valNoNestedLoanShr z = Bool.true) :
    ⊢@{IProp GF} TriplesAddrAgree L S (NestedShrTriple vals) :=
  TriplesAddrAgree.of_empty fun _ _ _ ⟨z, hz, hT⟩ => valShrTriples_false_of_noNested (h z hz) hT

/-! ### Hole-address split/join and payload-level agreement (`OwnShrPayload` / `OwnValLoanFrac`) -/

/-- Split a hole-address witness at a prefix whose address is known. -/
theorem hasShrHoleAddr_split {a_root a_P : PL.Addr} {v_root u : LLBC.Val} {P : LLBC.ValHole}
    (hu : v_root.lookup P = some u) (q : LLBC.ValHole) {a : PL.Addr} :
    ⊢@{IProp GF} LLBC.Iris.HasShrHoleAddr a_root v_root P a_P -∗
      LLBC.Iris.HasShrHoleAddr a_root v_root (P.append q) a -∗ LLBC.Iris.HasShrHoleAddr a_P u q a := by
  induction q generalizing a with
  | here =>
    dsimp only [LLBC.ValHole.append]
    iintro #HP #Hq
    icases LLBC.Iris.hasShrHoleAddr_agree $$ Hq HP with %h
    dsimp only [LLBC.Iris.HasShrHoleAddr]; ipureintro; exact h
  | step q δ ih =>
    cases δ with
    | fst | loanShr | loc => exact ih
    | snd =>
      dsimp only [LLBC.ValHole.append, LLBC.Iris.HasShrHoleAddr]
      rw [llbc_lookup_append hu q]
      cases u.lookup q with
      | none => iintro _ H; iexact H
      | some w =>
        cases w with
        | pair v₀ v₁ =>
          iintro #HP ⟨%a₀, #H₀, %ha⟩
          iexists a₀; isplitl []
          · iapply ih $$ HP H₀
          · ipureintro; exact ha
        | _ => iintro _ H; iexact H
    | left | right =>
      dsimp only [LLBC.ValHole.append, LLBC.Iris.HasShrHoleAddr]
      iintro #HP ⟨%a₀, #H₀, %ha⟩
      iexists a₀; isplitl []
      · iapply ih $$ HP H₀
      · ipureintro; exact ha
    | borrowMut =>
      dsimp only [LLBC.ValHole.append, LLBC.Iris.HasShrHoleAddr]
      rw [llbc_lookup_append hu q]
      iintro _ H; iexact H

/-- Join a hole-address witness of a prefix with one relative to the prefix's sub-value. -/
theorem hasShrHoleAddr_join {a_root a_P : PL.Addr} {v_root u : LLBC.Val} {P : LLBC.ValHole}
    (hu : v_root.lookup P = some u) (q : LLBC.ValHole) {a : PL.Addr} :
    ⊢@{IProp GF} LLBC.Iris.HasShrHoleAddr a_root v_root P a_P -∗
      LLBC.Iris.HasShrHoleAddr a_P u q a -∗ LLBC.Iris.HasShrHoleAddr a_root v_root (P.append q) a := by
  induction q generalizing a with
  | here =>
    dsimp only [LLBC.ValHole.append, LLBC.Iris.HasShrHoleAddr]
    iintro #HP %h; subst h; iexact HP
  | step q δ ih =>
    cases δ with
    | fst | loanShr | loc => exact ih
    | snd =>
      dsimp only [LLBC.ValHole.append, LLBC.Iris.HasShrHoleAddr]
      rw [llbc_lookup_append hu q]
      cases u.lookup q with
      | none => iintro _ H; iexact H
      | some w =>
        cases w with
        | pair v₀ v₁ =>
          iintro #HP ⟨%a₀, #H₀, %ha⟩
          iexists a₀; isplitl []
          · iapply ih $$ HP H₀
          · ipureintro; exact ha
        | _ => iintro _ H; iexact H
    | left | right =>
      dsimp only [LLBC.ValHole.append, LLBC.Iris.HasShrHoleAddr]
      iintro #HP ⟨%a₀, #H₀, %ha⟩
      iexists a₀; isplitl []
      · iapply ih $$ HP H₀
      · ipureintro; exact ha
    | borrowMut =>
      dsimp only [LLBC.ValHole.append, LLBC.Iris.HasShrHoleAddr]
      rw [llbc_lookup_append hu q]
      iintro _ H; iexact H

/-- Address agreement for the `.loanShr` nodes `N ℓ p` of a payload rooted at physical address `a`
    whose (stripped) LLBC value is `u`. -/
def NodesAddrAgree (L : LLBCSharp.Loan → LLBC.Loan) (a : PL.Addr) (u : LLBC.Val)
    (N : LLBCSharp.Loan → LLBC.ValHole → Prop) : IProp GF :=
  iprop(□ ∀ (ℓ : LLBCSharp.Loan) (p : LLBC.ValHole) (a' : PL.Addr),
    ⌜N ℓ p⌝ -∗ LLBC.Iris.HasShrHoleAddr a u p a' -∗ (L ℓ ↦addr a'))

instance NodesAddrAgree.instPersistent {L : LLBCSharp.Loan → LLBC.Loan} {a : PL.Addr} {u : LLBC.Val}
    {N : LLBCSharp.Loan → LLBC.ValHole → Prop} : BI.Persistent (NodesAddrAgree (GF := GF) L a u N) := by
  unfold NodesAddrAgree; infer_instance

theorem NodesAddrAgree.of_empty {L : LLBCSharp.Loan → LLBC.Loan} {a : PL.Addr} {u : LLBC.Val}
    {N : LLBCSharp.Loan → LLBC.ValHole → Prop} (h : ∀ ℓ p, ¬ N ℓ p) :
    ⊢@{IProp GF} NodesAddrAgree L a u N := by
  unfold NodesAddrAgree
  imodintro
  iintro %ℓ %p %a' %hN _
  exact absurd hN (h ℓ p)

/-- Transport node agreement of a sub-value `u` (at `a_P`) to the parent value at prefix `δ`. -/
theorem NodesAddrAgree.prepend {L : LLBCSharp.Loan → LLBC.Loan} {a a_P : PL.Addr} {v_root u : LLBC.Val}
    {δ : LLBC.ValStep} {N N' : LLBCSharp.Loan → LLBC.ValHole → Prop}
    (hu : v_root.lookup (LLBC.ValHole.here.step δ) = some u)
    (hN : ∀ ℓ p, N' ℓ p → ∃ q, p = agPrepend δ q ∧ N ℓ q) :
    LLBC.Iris.HasShrHoleAddr a v_root (LLBC.ValHole.here.step δ) a_P ∗ NodesAddrAgree L a_P u N ⊢@{IProp GF}
      NodesAddrAgree L a v_root N' := by
  unfold NodesAddrAgree
  iintro ⟨#HP, #HN⟩
  imodintro
  iintro %ℓ %p %a' %hN'
  obtain ⟨q, rfl, hq⟩ := hN ℓ p hN'
  dsimp only [agPrepend]
  iintro #Hh
  ihave #Hq := hasShrHoleAddr_split hu q $$ HP Hh
  iapply HN $$ %ℓ %q %a' [] Hq
  ipureintro; exact hq

/-- The root node of a payload. -/
theorem NodesAddrAgree.here {L : LLBCSharp.Loan → LLBC.Loan} {a : PL.Addr} {u : LLBC.Val}
    {ℓ₀ : LLBCSharp.Loan} :
    (L ℓ₀ ↦addr a) ⊢@{IProp GF} NodesAddrAgree L a u (fun ℓ p => ℓ = ℓ₀ ∧ p = .here) := by
  unfold NodesAddrAgree
  iintro #Ha
  imodintro
  iintro %ℓ %p %a' %hN
  obtain ⟨rfl, rfl⟩ := hN
  dsimp only [LLBC.Iris.HasShrHoleAddr]
  iintro %h; subst h; iexact Ha

theorem NodesAddrAgree.union {L : LLBCSharp.Loan → LLBC.Loan} {a : PL.Addr} {u : LLBC.Val}
    {N₁ N₂ N : LLBCSharp.Loan → LLBC.ValHole → Prop} (h : ∀ ℓ p, N ℓ p → N₁ ℓ p ∨ N₂ ℓ p) :
    NodesAddrAgree (GF := GF) L a u N₁ ∗ NodesAddrAgree L a u N₂ ⊢ NodesAddrAgree L a u N := by
  unfold NodesAddrAgree
  iintro ⟨#H₁, #H₂⟩
  imodintro
  iintro %ℓ %p %a' %hN #Hh
  rcases h ℓ p hN with h₁ | h₂
  · iapply H₁ $$ %ℓ %p %a' [] Hh; ipureintro; exact h₁
  · iapply H₂ $$ %ℓ %p %a' [] Hh; ipureintro; exact h₂

/-- A `.loanShr ℓ₀` node rooted at `a` with shared payload `u` yields agreement for all triples
    `(ℓ₀, p, ℓ)` with `N ℓ p`. -/
theorem TriplesAddrAgree.of_node {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ℓ₀ : LLBCSharp.Loan}
    {a : PL.Addr} {u : LLBC.Val} {hv : DataVal} {N : LLBCSharp.Loan → LLBC.ValHole → Prop}
    (hS : S ℓ₀ = some (u, hv)) :
    (L ℓ₀ ↦addr a) ∗ NodesAddrAgree L a u N ⊢@{IProp GF}
      TriplesAddrAgree L S (fun ℓs p ℓ => ℓs = ℓ₀ ∧ N ℓ p) := by
  unfold TriplesAddrAgree NodesAddrAgree
  iintro ⟨#Ha, #HN⟩
  imodintro
  iintro %ℓ_s %ℓ %p %a_r %a' %u_pl %hv_s ⟨%hR, %hS'⟩ #Ha_r #Hh
  obtain ⟨rfl, hN⟩ := hR
  rw [hS] at hS'
  cases hS'
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Ha Ha_r with %heq
  subst heq
  iapply HN $$ %ℓ %p %a' [] Hh
  ipureintro; exact hN

/-- Every shared-loan payload carries address agreement for its `.loanShr` nodes (relative to its own
    root) and for its nested shared-loan triples. -/
theorem OwnShrPayload.addrAgree {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} :
    ∀ (w : LLBCSharp.Val) {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap} {w_llbc : LLBC.Val}
      {hv : DataVal},
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan w w_llbc hv S_sym ⊢
      NodesAddrAgree L a w_llbc.stripShrLoans (valShrNodes w) ∗ TriplesAddrAgree L S (valShrTriples w) := by
  intro w
  induction w with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro q_amb a f_bor f_loan w_llbc hv
    iintro _
    isplitl []
    · iapply (NodesAddrAgree.of_empty (fun _ _ h => h.elim))
    · iapply (TriplesAddrAgree.of_empty (fun _ _ _ h => h.elim))
  | pair v₀ v₁ ih₀ ih₁ =>
    intro q_amb a f_bor f_loan w_llbc hv
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, ⟨%hw, _⟩, H₀, H₁⟩
    subst hw
    icases ih₀ $$ H₀ with ⟨#HN₀, #HT₀⟩
    icases ih₁ $$ H₁ with ⟨#HN₁, #HT₁⟩
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl []
    · iapply (NodesAddrAgree.union (N := valShrNodes (.pair v₀ v₁))
        (N₁ := fun ℓ p => ∃ q, p = agPrepend .fst q ∧ valShrNodes v₀ ℓ q)
        (N₂ := fun ℓ p => ∃ q, p = agPrepend .snd q ∧ valShrNodes v₁ ℓ q) (fun _ _ h => h))
      isplitl []
      · iapply (NodesAddrAgree.prepend (a := a) (a_P := a)
          (v_root := .pair u₀.stripShrLoans u₁.stripShrLoans) (u := u₀.stripShrLoans) (δ := .fst)
          (N := valShrNodes v₀) rfl (fun _ _ h => h))
        isplitl []
        · dsimp only [LLBC.Iris.HasShrHoleAddr]; ipureintro; rfl
        · iexact HN₀
      · iapply (NodesAddrAgree.prepend (a := a) (a_P := a.shift u₀.sizeof)
          (v_root := .pair u₀.stripShrLoans u₁.stripShrLoans) (u := u₁.stripShrLoans) (δ := .snd)
          (N := valShrNodes v₁) rfl (fun _ _ h => h))
        isplitl []
        · dsimp only [LLBC.Iris.HasShrHoleAddr, LLBC.Val.lookup]
          iexists a
          isplitl []
          · ipureintro; rfl
          · ipureintro; rw [LLBC.Val.sizeof_stripShrLoans]
        · iexact HN₁
    · iapply (TriplesAddrAgree.union (R := valShrTriples (.pair v₀ v₁)) (R₁ := valShrTriples v₀)
        (R₂ := valShrTriples v₁) (fun _ _ _ h => h))
      iframe HT₀ HT₁
  | left v τ ih =>
    intro q_amb a f_bor f_loan w_llbc hv
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ_llbc, %hv₀, ⟨%hw, _⟩, _, H, _⟩
    subst hw
    icases ih $$ H with ⟨#HN, #HT⟩
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl []
    · iapply (NodesAddrAgree.prepend (a := a) (a_P := a.shift 1)
        (v_root := .left u₀.stripShrLoans τ_llbc) (u := u₀.stripShrLoans) (δ := .left)
        (N := valShrNodes v) (N' := valShrNodes (.left v τ)) rfl (fun _ _ h => h))
      isplitl []
      · dsimp only [LLBC.Iris.HasShrHoleAddr]
        iexists a
        isplitl []
        · ipureintro; rfl
        · ipureintro; rfl
      · iexact HN
    · iapply (TriplesAddrAgree.mono (R := valShrTriples v) (R' := valShrTriples (.left v τ))
        (fun _ _ _ h => h))
      iexact HT
  | right v τ ih =>
    intro q_amb a f_bor f_loan w_llbc hv
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ_llbc, %hv₀, ⟨%hw, _⟩, _, H, _⟩
    subst hw
    icases ih $$ H with ⟨#HN, #HT⟩
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl []
    · iapply (NodesAddrAgree.prepend (a := a) (a_P := a.shift 1)
        (v_root := .right u₀.stripShrLoans τ_llbc) (u := u₀.stripShrLoans) (δ := .right)
        (N := valShrNodes v) (N' := valShrNodes (.right v τ)) rfl (fun _ _ h => h))
      isplitl []
      · dsimp only [LLBC.Iris.HasShrHoleAddr]
        iexists a
        isplitl []
        · ipureintro; rfl
        · ipureintro; rfl
      · iexact HN
    · iapply (TriplesAddrAgree.mono (R := valShrTriples v) (R' := valShrTriples (.right v τ))
        (fun _ _ _ h => h))
      iexact HT
  | borrowMut ℓ₀ v ih =>
    intro q_amb a f_bor f_loan w_llbc hv
    dsimp only [OwnShrPayload]
    iintro ⟨%a', %u₀, %hw, #Haddr, _, H⟩
    subst hw
    icases ih $$ H with ⟨#HN, #HT⟩
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl []
    · iapply (NodesAddrAgree.prepend (a := a) (a_P := a')
        (v_root := .borrowMut (L ℓ₀) u₀.stripShrLoans) (u := u₀.stripShrLoans) (δ := .borrowMut)
        (N := valShrNodes v) (N' := valShrNodes (.borrowMut ℓ₀ v)) rfl (fun _ _ h => h))
      isplitl []
      · dsimp only [LLBC.Iris.HasShrHoleAddr, LLBC.Val.lookup]
        iexact Haddr
      · iexact HN
    · iapply (TriplesAddrAgree.mono (R := valShrTriples v) (R' := valShrTriples (.borrowMut ℓ₀ v))
        (fun _ _ _ h => h))
      iexact HT
  | loanShr ℓ₀ v ih =>
    intro q_amb a f_bor f_loan w_llbc hv
    dsimp only [OwnShrPayload]
    iintro ⟨%q_keep, %q_out, %u₀, %fl_in, ⟨%hq, %hw, %hS, %hfl⟩, #Haddr, H⟩
    subst hw
    icases ih $$ H with ⟨#HN, #HT⟩
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl []
    · iapply (NodesAddrAgree.union (N := valShrNodes (.loanShr ℓ₀ v))
        (N₁ := fun ℓ p => ℓ = ℓ₀ ∧ p = .here) (N₂ := valShrNodes v) (fun _ _ h => h))
      isplitl []
      · iapply NodesAddrAgree.here; iexact Haddr
      · iexact HN
    · iapply (TriplesAddrAgree.union (R := valShrTriples (.loanShr ℓ₀ v))
        (R₁ := fun ℓs p ℓ => ℓs = ℓ₀ ∧ valShrNodes v ℓ p)
        (R₂ := valShrTriples v) (fun _ _ _ h => h))
      isplitl []
      · iapply (TriplesAddrAgree.of_node hS); iframe Haddr HN
      · iexact HT

/-- Every value-level ownership carries address agreement for its nested shared-loan triples. -/
theorem OwnValLoanFrac.triplesAgree {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} :
    ∀ (v : LLBCSharp.Val) {f_bor f_loan : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢ TriplesAddrAgree L S (valShrTriples v) := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro f_bor f_loan v_llbc hv
    iintro _
    iapply (TriplesAddrAgree.of_empty (fun _ _ _ h => h.elim))
  | pair v₀ v₁ ih₀ ih₁ =>
    intro f_bor f_loan v_llbc hv
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, _, H₀, H₁⟩
    icases ih₀ $$ H₀ with #HT₀
    icases ih₁ $$ H₁ with #HT₁
    iapply (TriplesAddrAgree.union (R := valShrTriples (.pair v₀ v₁)) (R₁ := valShrTriples v₀)
      (R₂ := valShrTriples v₁) (fun _ _ _ h => h))
    iframe HT₀ HT₁
  | left v τ ih =>
    intro f_bor f_loan v_llbc hv
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ_llbc, %hv₀, _, H⟩
    iapply (TriplesAddrAgree.mono (R := valShrTriples v) (R' := valShrTriples (.left v τ))
      (fun _ _ _ h => h))
    iapply ih $$ H
  | right v τ ih =>
    intro f_bor f_loan v_llbc hv
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ_llbc, %hv₀, _, H⟩
    iapply (TriplesAddrAgree.mono (R := valShrTriples v) (R' := valShrTriples (.right v τ))
      (fun _ _ _ h => h))
    iapply ih $$ H
  | borrowMut ℓ₀ v ih =>
    intro f_bor f_loan v_llbc hv
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, _, H⟩
    iapply (TriplesAddrAgree.mono (R := valShrTriples v) (R' := valShrTriples (.borrowMut ℓ₀ v))
      (fun _ _ _ h => h))
    iapply ih $$ H
  | loanShr ℓ₀ v _ =>
    intro f_bor f_loan v_llbc hv
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q_keep, %q_out, %a, %u₀, %fl_in, ⟨%hq, %hw, %hS, %hfl⟩, #Haddr, H⟩
    icases OwnShrPayload.addrAgree v $$ H with ⟨#HN, #HT⟩
    iapply (TriplesAddrAgree.union (R := valShrTriples (.loanShr ℓ₀ v))
      (R₁ := fun ℓs p ℓ => ℓs = ℓ₀ ∧ valShrNodes v ℓ p)
      (R₂ := valShrTriples v) (fun _ _ _ h => h))
    isplitl []
    · iapply (TriplesAddrAgree.of_node hS); iframe Haddr HN
    · iexact HT

/-- Persistent duplication form used by `toAbs`. -/
theorem OwnValLoanFrac.addrAgree {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      TriplesAddrAgree L S (valShrTriples v) ∗ OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym :=
  persistent_entails_right (OwnValLoanFrac.triplesAgree v)

/-! ### Minting a nested shared loan inside an abstraction value (agreement transfer) -/

theorem llbcHole_here_append (p : LLBC.ValHole) : LLBC.ValHole.here.append p = p := by
  induction p with
  | here => rfl
  | step p _ ih => simp only [LLBC.ValHole.append, ih]

theorem llbcHole_append_assoc (p q r : LLBC.ValHole) : (p.append q).append r = p.append (q.append r) := by
  induction r with
  | here => rfl
  | step r _ ih => simp only [LLBC.ValHole.append, ih]

theorem llbcHole_step_append (X : LLBC.ValHole) (δ : LLBC.ValStep) (p : LLBC.ValHole) :
    (X.step δ).append p = X.append (agPrepend δ p) := by
  unfold agPrepend
  rw [← llbcHole_append_assoc]; rfl

theorem agHole_loanShr_prefix_cmp {vh₁ vh₂ : LLBCSharp.ValHole} :
    ∀ {r₁ r₂ : LLBCSharp.ValHole},
      (vh₁.step .loanShr).append r₁ = (vh₂.step .loanShr).append r₂ →
      (vh₁ = vh₂ ∧ r₁ = r₂) ∨
        (∃ mid, vh₁ = (vh₂.step .loanShr).append mid ∧ r₂ = (mid.step .loanShr).append r₁) ∨
        (∃ mid, vh₂ = (vh₁.step .loanShr).append mid ∧ r₁ = (mid.step .loanShr).append r₂)
  | .here, .here, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    exact .inl ⟨h.1, rfl⟩
  | .here, .step r₂ _, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact .inr (.inl ⟨r₂, rfl, rfl⟩)
  | .step r₁ _, .here, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    rcases h with ⟨h₁, rfl⟩; exact .inr (.inr ⟨r₁, h₁.symm, rfl⟩)
  | .step r₁ _, .step r₂ _, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    rcases h with ⟨h₁₂, rfl⟩
    rcases agHole_loanShr_prefix_cmp h₁₂ with ⟨rfl, rfl⟩ | ⟨mid, h₁, rfl⟩ | ⟨mid, h₂, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨mid, h₁, rfl⟩)
    · exact .inr (.inr ⟨mid, h₂, rfl⟩)

/-- Nodes of a sub-value are nodes of the value (path prefixed by the stripped lookup path). -/
theorem valShrNodes_lift {ℓ : LLBCSharp.Loan} :
    ∀ {r : LLBCSharp.ValHole} {w s : LLBCSharp.Val} {p : LLBC.ValHole}, w.lookup r = some s →
      valShrNodes s ℓ p → valShrNodes w ℓ ((stripShrValHole r).append p) := by
  intro r
  induction r with
  | here =>
    intro w s p hl hn
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl
    rw [stripShrValHole_here, llbcHole_here_append]; exact hn
  | step r δ ih =>
    intro w s p hl hn
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> split at hl <;> try contradiction
    · rename_i a b hpar; cases hl
      rw [show stripShrValHole (r.step .fst) = (stripShrValHole r).step .fst from rfl, llbcHole_step_append]
      exact ih hpar (.inl ⟨p, rfl, hn⟩)
    · rename_i a b hpar; cases hl
      rw [show stripShrValHole (r.step .snd) = (stripShrValHole r).step .snd from rfl, llbcHole_step_append]
      exact ih hpar (.inr ⟨p, rfl, hn⟩)
    · rename_i a τ hpar; cases hl
      rw [show stripShrValHole (r.step .left) = (stripShrValHole r).step .left from rfl, llbcHole_step_append]
      exact ih hpar ⟨p, rfl, hn⟩
    · rename_i a τ hpar; cases hl
      rw [show stripShrValHole (r.step .right) = (stripShrValHole r).step .right from rfl, llbcHole_step_append]
      exact ih hpar ⟨p, rfl, hn⟩
    · rename_i ℓ₀ a hpar; cases hl
      rw [show stripShrValHole (r.step .borrowMut) = (stripShrValHole r).step .borrowMut from rfl,
        llbcHole_step_append]
      exact ih hpar ⟨p, rfl, hn⟩
    · rename_i ℓ₀ a hpar; cases hl
      rw [stripShrValHole_step_loanShr]
      exact ih hpar (.inr hn)

/-- A node strictly below a `.loanShr ℓs` ancestor yields a triple of the whole value. -/
theorem valShrTriples_old_crossing {u w_a x : LLBCSharp.Val} {vh_a r : LLBCSharp.ValHole}
    {ℓs ℓ : LLBCSharp.Loan} {q : LLBC.ValHole}
    (ha : u.lookup vh_a = some (.loanShr ℓs w_a)) (hx : u.lookup ((vh_a.step .loanShr).append r) = some x)
    (hn : valShrNodes x ℓ q) : valShrTriples u ℓs ((stripShrValHole r).append q) ℓ := by
  have hwa : u.lookup (vh_a.step .loanShr) = some w_a := by simp [LLBCSharp.Val.lookup, ha]
  rw [val_lookup_append hwa] at hx
  exact valShrTriples_of_lookup ha _ _ _ (.inl ⟨rfl, valShrNodes_lift hx hn⟩)

/-- Triples after replacing the sub-value at `Q` by `w`: old triples, triples of `w`, or crossing
    triples from a `.loanShr` ancestor on the path `Q` to a node of `w`. -/
theorem valShrTriples_update :
    ∀ {Q : LLBCSharp.ValHole} {u u' s w : LLBCSharp.Val}, u.lookup Q = some s → u.update Q w = some u' →
      ∀ ℓs p ℓ, valShrTriples u' ℓs p ℓ →
        valShrTriples u ℓs p ℓ ∨ valShrTriples w ℓs p ℓ ∨
        (∃ vh_a w_a r p', u.lookup vh_a = some (.loanShr ℓs w_a) ∧ Q = (vh_a.step .loanShr).append r ∧
          valShrNodes w ℓ p' ∧ p = (stripShrValHole r).append p') := by
  intro Q
  induction Q with
  | here =>
    intro u u' s w _ hupd ℓs p ℓ hT
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; subst hupd
    exact .inr (.inl hT)
  | step Q δ ih =>
    intro u u' s w hlk hupd ℓs p ℓ hT
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> split at hlk <;> try contradiction
    · rename_i a b hpar; cases hlk
      simp only [LLBCSharp.Val.update, hpar] at hupd
      rcases ih hpar hupd ℓs p ℓ hT with h | h | ⟨vh_a, w_a, r, p', ha, hQ, hn, hp⟩
      · exact .inl h
      · rcases h with h | h
        · exact .inr (.inl h)
        · exact .inl (valShrTriples_of_lookup hpar _ _ _ (.inr h))
      · rcases hn with ⟨q, rfl, hn⟩ | ⟨q, rfl, hn⟩
        · refine .inr (.inr ⟨vh_a, w_a, r.step .fst, q, ha, by rw [hQ]; rfl, hn, ?_⟩)
          rw [hp, show stripShrValHole (r.step .fst) = (stripShrValHole r).step .fst from rfl,
            llbcHole_step_append]
        · subst hp; rw [hQ] at hpar
          exact .inl (valShrTriples_old_crossing ha hpar (.inr ⟨q, rfl, hn⟩))
    · rename_i a b hpar; cases hlk
      simp only [LLBCSharp.Val.update, hpar] at hupd
      rcases ih hpar hupd ℓs p ℓ hT with h | h | ⟨vh_a, w_a, r, p', ha, hQ, hn, hp⟩
      · exact .inl h
      · rcases h with h | h
        · exact .inl (valShrTriples_of_lookup hpar _ _ _ (.inl h))
        · exact .inr (.inl h)
      · rcases hn with ⟨q, rfl, hn⟩ | ⟨q, rfl, hn⟩
        · subst hp; rw [hQ] at hpar
          exact .inl (valShrTriples_old_crossing ha hpar (.inl ⟨q, rfl, hn⟩))
        · refine .inr (.inr ⟨vh_a, w_a, r.step .snd, q, ha, by rw [hQ]; rfl, hn, ?_⟩)
          rw [hp, show stripShrValHole (r.step .snd) = (stripShrValHole r).step .snd from rfl,
            llbcHole_step_append]
    · rename_i a τ hpar; cases hlk
      simp only [LLBCSharp.Val.update, hpar] at hupd
      rcases ih hpar hupd ℓs p ℓ hT with h | h | ⟨vh_a, w_a, r, p', ha, hQ, hn, hp⟩
      · exact .inl h
      · exact .inr (.inl h)
      · obtain ⟨q, rfl, hn⟩ := hn
        refine .inr (.inr ⟨vh_a, w_a, r.step .left, q, ha, by rw [hQ]; rfl, hn, ?_⟩)
        rw [hp, show stripShrValHole (r.step .left) = (stripShrValHole r).step .left from rfl,
          llbcHole_step_append]
    · rename_i a τ hpar; cases hlk
      simp only [LLBCSharp.Val.update, hpar] at hupd
      rcases ih hpar hupd ℓs p ℓ hT with h | h | ⟨vh_a, w_a, r, p', ha, hQ, hn, hp⟩
      · exact .inl h
      · exact .inr (.inl h)
      · obtain ⟨q, rfl, hn⟩ := hn
        refine .inr (.inr ⟨vh_a, w_a, r.step .right, q, ha, by rw [hQ]; rfl, hn, ?_⟩)
        rw [hp, show stripShrValHole (r.step .right) = (stripShrValHole r).step .right from rfl,
          llbcHole_step_append]
    · rename_i ℓ₀ a hpar; cases hlk
      simp only [LLBCSharp.Val.update, hpar] at hupd
      rcases ih hpar hupd ℓs p ℓ hT with h | h | ⟨vh_a, w_a, r, p', ha, hQ, hn, hp⟩
      · exact .inl h
      · exact .inr (.inl h)
      · obtain ⟨q, rfl, hn⟩ := hn
        refine .inr (.inr ⟨vh_a, w_a, r.step .borrowMut, q, ha, by rw [hQ]; rfl, hn, ?_⟩)
        rw [hp, show stripShrValHole (r.step .borrowMut) = (stripShrValHole r).step .borrowMut from rfl,
          llbcHole_step_append]
    · rename_i ℓ₀ a hpar; cases hlk
      simp only [LLBCSharp.Val.update, hpar] at hupd
      rcases ih hpar hupd ℓs p ℓ hT with h | h | ⟨vh_a, w_a, r, p', ha, hQ, hn, hp⟩
      · exact .inl h
      · rcases h with ⟨rfl, hn⟩ | h
        · refine .inr (.inr ⟨Q, s, .here, p, hpar, rfl, hn, ?_⟩)
          rw [stripShrValHole_here, llbcHole_here_append]
        · exact .inr (.inl h)
      · rcases hn with ⟨rfl, rfl⟩ | hn
        · subst hp; rw [hQ] at hpar
          exact .inl (valShrTriples_old_crossing ha hpar (.inl ⟨rfl, rfl⟩))
        · refine .inr (.inr ⟨vh_a, w_a, r.step .loanShr, p', ha, by rw [hQ]; rfl, hn, ?_⟩)
          rw [hp, stripShrValHole_step_loanShr]

/-- Case split of the triples after wrapping `v` (at `Q` in `vals[idx]`) into a fresh `.loanShr ℓ v`. -/
theorem mint_triples_cases {vals : List LLBCSharp.Val} {idx : Nat} {z_r z_r' v : LLBCSharp.Val}
    {Q : LLBCSharp.ValHole} {ℓ : LLBCSharp.Loan}
    (hidx : vals[idx]? = some z_r) (hlk : z_r.lookup Q = some v)
    (hvu : z_r.update Q (.loanShr ℓ v) = some z_r') :
    ∀ ℓs p ℓ', NestedShrTriple (vals.set idx z_r') ℓs p ℓ' →
      NestedShrTriple vals ℓs p ℓ' ∨ (ℓs = ℓ ∧ valShrNodes v ℓ' p) ∨
      (ℓ' = ℓ ∧ ∃ vh_a w_a r, z_r.lookup vh_a = some (.loanShr ℓs w_a) ∧
        Q = (vh_a.step .loanShr).append r ∧ p = stripShrValHole r) := by
  rintro ℓs p ℓ' ⟨y, hy, hT⟩
  have hmem : z_r ∈ vals := List.mem_of_getElem? hidx
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact .inl ⟨y, hy, hT⟩
  · rcases valShrTriples_update hlk hvu ℓs p ℓ' hT with h | h | ⟨vh_a, w_a, r, p', ha, hQ, hn, hp⟩
    · exact .inl ⟨z_r, hmem, h⟩
    · rcases h with ⟨rfl, hn⟩ | h
      · exact .inr (.inl ⟨rfl, hn⟩)
      · exact .inl ⟨z_r, hmem, valShrTriples_of_lookup hlk _ _ _ h⟩
    · rcases hn with ⟨rfl, rfl⟩ | hn
      · exact .inr (.inr ⟨rfl, vh_a, w_a, r, ha, hQ, hp⟩)
      · subst hp; rw [hQ] at hlk
        exact .inl ⟨z_r, hmem, valShrTriples_old_crossing ha hlk hn⟩

/-- Determinism of hole addresses below a prefix whose possible addresses are all equal to `a_P`. -/
theorem hasShrHoleAddr_det {a_root a_P : PL.Addr} {v_root u : LLBC.Val} {P : LLBC.ValHole}
    (hu : v_root.lookup P = some u) (q : LLBC.ValHole) {a a' : PL.Addr} :
    ⊢@{IProp GF} □ (∀ a_m, LLBC.Iris.HasShrHoleAddr a_root v_root P a_m -∗ ⌜a_m = a_P⌝) -∗
      LLBC.Iris.HasShrHoleAddr a_root v_root (P.append q) a -∗
      LLBC.Iris.HasShrHoleAddr a_P u q a' -∗ ⌜a' = a⌝ := by
  induction q generalizing a a' with
  | here =>
    dsimp only [LLBC.ValHole.append]
    iintro #Hdet #HP Hq
    icases Hdet $$ %a HP with %h
    dsimp only [LLBC.Iris.HasShrHoleAddr]
    icases Hq with %h'
    ipureintro; rw [h', h]
  | step q δ ih =>
    cases δ with
    | fst | loanShr | loc => exact ih
    | snd =>
      dsimp only [LLBC.ValHole.append, LLBC.Iris.HasShrHoleAddr]
      rw [llbc_lookup_append hu q]
      cases u.lookup q with
      | none => iintro _ H; iexfalso; iexact H
      | some w =>
        cases w with
        | pair _ _ =>
          iintro #Hdet ⟨%a₀, #H₀, %ha⟩ ⟨%a₀', #H₀', %ha'⟩
          icases ih $$ Hdet H₀ H₀' with %h
          ipureintro; rw [ha, ha', h]
        | _ => iintro _ H; iexfalso; iexact H
    | left | right =>
      dsimp only [LLBC.ValHole.append, LLBC.Iris.HasShrHoleAddr]
      iintro #Hdet ⟨%a₀, #H₀, %ha⟩ ⟨%a₀', #H₀', %ha'⟩
      icases ih $$ Hdet H₀ H₀' with %h
      ipureintro; rw [ha, ha', h]
    | borrowMut =>
      dsimp only [LLBC.ValHole.append, LLBC.Iris.HasShrHoleAddr]
      rw [llbc_lookup_append hu q]
      cases u.lookup q with
      | none => iintro _ H; iexfalso; iexact H
      | some w =>
        cases w with
        | borrowMut _ _ =>
          iintro _ #H₁ #H₂
          icases LLBC.Iris.loanAddrTok_agree_wand $$ H₂ H₁ with %h
          ipureintro; exact h
        | _ => iintro _ H; iexfalso; iexact H

/-- **Agreement transfer for minting** a fresh `.loanShr ℓ v` at
    `Q = (vh_loan.step .loanShr).append vh_sub` inside `vals[idx] = z_r` (below `.loanShr ℓ_s w_s`). -/
theorem TriplesAddrAgree.mint_transfer {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx}
    {ρ : DataEnv} {vals : List LLBCSharp.Val} {idx : Nat} {z_r z_r' w_s v : LLBCSharp.Val}
    {vh_loan vh_sub : LLBCSharp.ValHole} {ℓ_s ℓ : LLBCSharp.Loan} {a_r a : PL.Addr}
    {u_pl u_sub : LLBC.Val} {hv_s hu_v : DataVal}
    (hidx : vals[idx]? = some z_r)
    (hl_loan : z_r.lookup vh_loan = some (.loanShr ℓ_s w_s)) (hl_sub : w_s.lookup vh_sub = some v)
    (hlk : z_r.lookup ((vh_loan.step .loanShr).append vh_sub) = some v)
    (hvu : z_r.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ v) = some z_r')
    (hL_old : ∀ ℓ', (∃ z ∈ vals, z.containsLoanShr ℓ' = Bool.true) → L' ℓ' = L ℓ')
    (hS_old : ∀ ℓ', (∃ z ∈ vals, z.containsLoanShr ℓ' = Bool.true) → S' ℓ' = S ℓ')
    (hS_s : S ℓ_s = some (u_pl, hv_s)) (hmw : ValMatchesLLBCShr L S ρ w_s u_pl hv_s)
    (hul_sub : u_pl.lookup (stripShrValHole vh_sub) = some u_sub)
    (hS_ℓ : S' ℓ = some (u_sub, hu_v))
    (hanc : ∀ vh_a anc w_a, z_r.lookup vh_a = some (.loanShr anc w_a) →
      ∃ u_a hv_a, S anc = some (u_a, hv_a) ∧ ValMatchesLLBCShr L S ρ w_a u_a hv_a) :
    ⊢@{IProp GF} (L ℓ_s ↦addr a_r) -∗ LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a -∗
      (L' ℓ ↦addr a) -∗
      TriplesAddrAgree L S (NestedShrTriple vals) -∗
      TriplesAddrAgree L' S' (NestedShrTriple (vals.set idx z_r')) := by
  have hmem : z_r ∈ vals := List.mem_of_getElem? hidx
  have hold_of_trip : ∀ {ℓs₀ ℓ₀ p₀}, NestedShrTriple vals ℓs₀ p₀ ℓ₀ →
      (∃ z ∈ vals, z.containsLoanShr ℓs₀ = Bool.true) ∧ (∃ z ∈ vals, z.containsLoanShr ℓ₀ = Bool.true) := by
    rintro ℓs₀ ℓ₀ p₀ ⟨z, hz, hT⟩
    exact ⟨⟨z, hz, (valShrTriples_containsLoanShr hT).1⟩, ⟨z, hz, (valShrTriples_containsLoanShr hT).2⟩⟩
  unfold TriplesAddrAgree
  iintro #Haddr_s #Hsha #HaddrL' #Hag
  imodintro
  iintro %ℓs' %ℓ' %p %a_r' %a_x %u_pl' %hv_s' ⟨%hR, %hS'⟩ #Ha_r' #Hh
  rcases mint_triples_cases hidx hlk hvu ℓs' p ℓ' hR with
    hold | ⟨rfl, hn⟩ | ⟨rfl, vh_a, w_a, r, ha, hQ, rfl⟩
  · obtain ⟨hc_s, hc⟩ := hold_of_trip hold
    rw [hS_old ℓs' hc_s] at hS'
    rw [hL_old ℓs' hc_s, hL_old ℓ' hc]
    iapply Hag $$ %ℓs' %ℓ' %p %a_r' %a_x %u_pl' %hv_s' [] Ha_r' Hh
    ipureintro; exact ⟨hold, hS'⟩
  · rw [hS_ℓ] at hS'; cases hS'
    icases LLBC.Iris.loanAddrTok_agree_wand $$ HaddrL' Ha_r' with %heq
    subst heq
    have htrip : NestedShrTriple vals ℓ_s ((stripShrValHole vh_sub).append p) ℓ' :=
      ⟨z_r, hmem, valShrTriples_of_lookup hl_loan _ _ _ (.inl ⟨rfl, valShrNodes_lift hl_sub hn⟩)⟩
    rw [hL_old ℓ' (hold_of_trip htrip).2]
    ihave #Hj := hasShrHoleAddr_join hul_sub p $$ Hsha Hh
    iapply Hag $$ %ℓ_s %ℓ' %((stripShrValHole vh_sub).append p) %a_r %a_x %u_pl %hv_s [] Haddr_s Hj
    ipureintro; exact ⟨htrip, hS_s⟩
  · have hc_anc : ∃ z ∈ vals, z.containsLoanShr ℓs' = Bool.true :=
      ⟨z_r, hmem, absAgree_containsLoanShr_of_lookup ha (by simp [LLBCSharp.Val.containsLoanShr])⟩
    rw [hS_old ℓs' hc_anc] at hS'
    rw [hL_old ℓs' hc_anc]
    have hws : z_r.lookup (vh_loan.step .loanShr) = some w_s := by simp [LLBCSharp.Val.lookup, hl_loan]
    have hwa : z_r.lookup (vh_a.step .loanShr) = some w_a := by simp [LLBCSharp.Val.lookup, ha]
    ihave Hx : (⌜a_x = a⌝ : IProp GF) $$ []
    · rcases agHole_loanShr_prefix_cmp hQ with ⟨rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
      · rw [hl_loan] at ha; cases ha
        rw [hS_s] at hS'; cases hS'
        icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_s Ha_r' with %heq
        subst heq
        iapply LLBC.Iris.hasShrHoleAddr_agree $$ Hh Hsha
      · have hlmid : w_a.lookup mid = some (.loanShr ℓ_s w_s) := by
          rw [← val_lookup_append hwa]; exact hl_loan
        obtain ⟨u_a, hv_a, hSa, hma⟩ := hanc vh_a ℓs' w_a ha
        rw [hSa] at hS'; cases hS'
        obtain ⟨u_m, hu_m, hul_m, _, hm_m⟩ := ValMatchesLLBCShr.lookup hlmid hma
        have hSm := hm_m.1
        rw [hS_s] at hSm; cases hSm
        have htrip : NestedShrTriple vals ℓs' (stripShrValHole mid) ℓ_s :=
          ⟨z_r, hmem, valShrTriples_of_lookup ha _ _ _ (.inl ⟨rfl, valShrNodes_of_lookup hlmid⟩)⟩
        rw [show stripShrValHole ((mid.step .loanShr).append vh_sub) =
          (stripShrValHole mid).append (stripShrValHole vh_sub) by simp]
        ihave #Hdet : □ (∀ a_m, LLBC.Iris.HasShrHoleAddr a_r' u_pl' (stripShrValHole mid) a_m -∗ ⌜a_m = a_r⌝) $$ []
        · imodintro
          iintro %a_m #Hm
          ihave #Hlm := Hag $$ %ℓs' %ℓ_s %(stripShrValHole mid) %a_r' %a_m %u_pl' %hv_s' [] Ha_r' Hm
          · ipureintro; exact ⟨htrip, hSa⟩
          iapply LLBC.Iris.loanAddrTok_agree_wand $$ Hlm Haddr_s
        icases hasShrHoleAddr_det hul_m (stripShrValHole vh_sub) $$ Hdet Hh Hsha with %h
        ipureintro; exact h.symm
      · have hlmid : w_s.lookup mid = some (.loanShr ℓs' w_a) := by
          rw [← val_lookup_append hws]; exact ha
        obtain ⟨u_m, hu_m, hul_m, _, hm_m⟩ := ValMatchesLLBCShr.lookup hlmid hmw
        have hSm := hm_m.1
        rw [hSm] at hS'; cases hS'
        have htrip : NestedShrTriple vals ℓ_s (stripShrValHole mid) ℓs' :=
          ⟨z_r, hmem, valShrTriples_of_lookups hl_loan hlmid⟩
        rw [show stripShrValHole ((mid.step .loanShr).append r) =
          (stripShrValHole mid).append (stripShrValHole r) by simp]
        ihave #Hdet : □ (∀ a_m, LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole mid) a_m -∗ ⌜a_m = a_r'⌝) $$ []
        · imodintro
          iintro %a_m #Hm
          ihave #Hlm := Hag $$ %ℓ_s %ℓs' %(stripShrValHole mid) %a_r %a_m %u_pl %hv_s [] Haddr_s Hm
          · ipureintro; exact ⟨htrip, hS_s⟩
          iapply LLBC.Iris.loanAddrTok_agree_wand $$ Hlm Ha_r'
        iapply hasShrHoleAddr_det hul_m (stripShrValHole r) $$ Hdet Hsha Hh
    icases Hx with %hx
    subst hx
    iexact HaddrL'

end AbsAddrAgree

/-! ## Section 2: Abstraction Semantic Model (`InterpAbs`, `OwnAbsEntry`, `OwnAbsList`) -/

section AbsModel

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Separating conjunction of detached mutable-loan inputs `(L ℓ ↦mut[γt] v_in)`
    matching `regionAbsLoanMutTys A` and `loanHVs` with `OwnPlainValTy`. -/
def absMutLoanInputs (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) :
    List (LLBCSharp.Loan × LLBCSharp.Ty) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | (ℓ, τ) :: rest, hv :: hvs =>
      iprop((∃ (v_in_llbc : LLBC.Val),
        (L ℓ ↦mut[γt] v_in_llbc) ∗
        ⌜OwnPlainValTy τ v_in_llbc hv⌝) ∗
        absMutLoanInputs γt L rest hvs)
  | _, _ => iprop(False)

/-- Separating conjunction of detached mutable-loan outputs `(L ℓ ↦mut[γt] v_out)`
    matching `regionAbsBorrowMutTys A` and `retHVs` with `OwnPlainValTy`. -/
def absMutBorrowOutputs (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) :
    List (LLBCSharp.Loan × LLBCSharp.Ty) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | (ℓ, τ) :: rest, hv :: hvs =>
      iprop((∃ (v_out_llbc : LLBC.Val),
        (L ℓ ↦mut[γt] v_out_llbc) ∗
        ⌜OwnPlainValTy τ v_out_llbc hv⌝) ∗
        absMutBorrowOutputs γt L rest hvs)
  | _, _ => iprop(False)

/-- Concrete LLBC shared-loan token independent of the dynamic `L`/`S` maps (used for already-ended
    shared loans held inside an abstraction until `EndAbstraction`). -/
def rawShrTok (γt : LLBC.ThreadId) (ℓ_pl : LLBC.Loan) (q : ShrFrac) (u_pl : LLBC.Val) : IProp GF :=
  iprop(∃ a_pl, shrLoanTokFrac γt ℓ_pl q u_pl ∗ (ℓ_pl ↦addr a_pl))

/-- Separating conjunction of concrete LLBC shared-loan tokens. -/
def rawShrTokBag (γt : LLBC.ThreadId) : List (LLBC.Loan × ShrFrac × LLBC.Val) → IProp GF
  | [] => iprop(emp)
  | (ℓ_pl, q, u_pl) :: rest => iprop(rawShrTok γt ℓ_pl q u_pl ∗ rawShrTokBag γt rest)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem rawShrTokBag_append {γt : LLBC.ThreadId} (xs ys : List (LLBC.Loan × ShrFrac × LLBC.Val)) :
    rawShrTokBag (GF := GF) γt (xs ++ ys) ⊣⊢ rawShrTokBag γt xs ∗ rawShrTokBag γt ys := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons p xs ih =>
    dsimp only [List.cons_append, rawShrTokBag]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem symShrLeafCount_eq_of_eqUpToRegions {τ τ' : LLBCSharp.Ty}
    (h : LLBCSharp.EqUpToRegions τ τ') (v : LLBC.Val) :
    symShrLeafCount τ v = symShrLeafCount τ' v := by
  induction h generalizing v with
  | bool | int | unit | rawPtr | unsafeCell | adt => rfl
  | ref _ _ => cases v <;> rfl
  | refMut _ _ => cases v <;> rfl
  | pair _ _ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ => simp [symShrLeafCount, ih₀ v₀, ih₁ v₁]
    | _ => rfl
  | sum _ _ ih₀ ih₁ =>
    cases v with
    | left v₀ _ => exact ih₀ v₀
    | right v₁ _ => exact ih₁ v₁
    | _ => rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem symShrLeafCount_zero_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (hnb : τ.hasBorrows = Bool.false) (v : LLBC.Val) :
    symShrLeafCount τ v = 0 := by
  induction τ generalizing v with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    cases v <;> rfl
  | ref _ _ | refMut _ _ =>
    simp [LLBCSharp.Ty.hasBorrows] at hnb
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v with
    | pair v₀ v₁ => simp [symShrLeafCount, ih₀ hnb.1 v₀, ih₁ hnb.2 v₁]
    | _ => rfl
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v with
    | left v₀ _ => exact ih₀ hnb.1 v₀
    | right v₁ _ => exact ih₁ hnb.2 v₁
    | _ => rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projResShr_nil_of_hasBorrows_false {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (hnb : τ.hasBorrows = Bool.false) (hm : SymTyMatchesOwn τ v hv) :
    ProjResShr (GF := GF) γt R [] τ v ⊣⊢ emp := by
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ => exact .rfl
  | ref _ | refMut _ _ _ _ _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | @adt s s_llbc mv ownAux vs heq _ _ fnb =>
    have hreg : s.regionArgs = [] := by
      change s.hasBorrows = Bool.false at hnb
      rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff, Bool.not_eq_false',
        List.isEmpty_iff] at hnb
      exact hnb.1
    have hempty : (adtShrBackIdxs R s).isEmpty = Bool.true := by
      simp [adtShrBackIdxs, hreg]
    dsimp only [ProjResShr]; simp only [hempty, ↓reduceIte]; exact .rfl
  | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ hm₀ hm₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    dsimp only [ProjResShr]
    rw [symShrLeafCount_zero_of_hasBorrows_false hnb.1 v₀]
    exact (BI.sep_congr (ih₀ hnb.1) (ih₁ hnb.2)).trans BI.emp_sep
  | @left τ₀ τ₁ v _ _ _ _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact ih hnb.1
  | @right τ₀ τ₁ v _ _ _ _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact ih hnb.2

private theorem combinePairBackTy_eq_none :
    ∀ {a b : Option DataTy}, combinePairBackTy a b = none → a = none ∧ b = none
  | none, none, _ => ⟨rfl, rfl⟩
  | some _, none, h | none, some _, h | some _, some _, h => by cases h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projResMut_of_giveBack_none {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ : LLBCSharp.Ty} {v : LLBC.Val} {gb : DataVal}
    (hn : giveBackDataTy? R τ = none) :
    ProjResMut (GF := GF) γt R τ v gb = iprop(⌜gb = .lit .unit⌝) := by
  cases τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ => rfl
  | refMut ρ _ =>
    simp only [giveBackDataTy?] at hn
    split at hn <;> try contradiction
    rename_i hf; dsimp only [ProjResMut]; simp only [hf, Bool.false_eq_true, ↓reduceIte]
  | pair τ₀ τ₁ =>
    simp only [giveBackDataTy?, combinePairBackTy] at hn
    cases h₀ : giveBackDataTy? R τ₀ <;> cases h₁ : giveBackDataTy? R τ₁ <;>
      rw [h₀, h₁] at hn <;> try contradiction
    dsimp only [ProjResMut]; rw [h₀, h₁]
  | sum τ₀ τ₁ =>
    dsimp only [ProjResMut]; rw [hn]
  | adt s =>
    cases s with | mk name args szm1 m f rs bms =>
    have hsplit : ((rs.zip bms).foldl (fun acc (ρ, bm) =>
        match bm with
        | some m' => if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy name m')) else acc
        | none => acc) none) = none ∧ giveBackDataTyList? R args = none :=
      combinePairBackTy_eq_none hn
    have hempty : (adtMutBackIdxs R (.mk name args szm1 m f rs bms)).isEmpty = Bool.true := by
      cases heq_f : adtMutBackIdxs R (.mk name args szm1 m f rs bms) with
      | nil => rfl
      | cons idx _ =>
        exfalso
        have hmem_f : idx ∈ adtMutBackIdxs R (.mk name args szm1 m f rs bms) := heq_f ▸ .head _
        dsimp only [adtMutBackIdxs] at hmem_f
        rw [List.mem_filter, List.mem_range] at hmem_f
        obtain ⟨hlt, hc⟩ := hmem_f
        dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels] at hlt hc
        cases hbm : bms[idx]? with
        | none => simp [hbm] at hc
        | some obm =>
          cases obm with
          | none => simp [hbm] at hc
          | some mv_ty =>
            have hr : R.contains rs[idx] = Bool.true := by
              simpa [List.getElem?_eq_getElem hlt, hbm] using hc
            have hzip : (rs[idx], some mv_ty) ∈ rs.zip bms := by
              have hmem_zip : ∀ {α β : Type} (l₁ : List α) (l₂ : List β) (i : Nat) (x : α) (y : β),
                  l₁[i]? = some x → l₂[i]? = some y → (x, y) ∈ l₁.zip l₂ := by
                intro α β l₁ l₂ i x y h₁ h₂
                induction l₁ generalizing l₂ i with
                | nil => simp at h₁
                | cons _ _ ih =>
                  cases l₂ with
                  | nil => simp at h₂
                  | cons _ _ =>
                    cases i with
                    | zero => simp at h₁ h₂; subst h₁ h₂; exact .head _
                    | succ i' => exact .tail _ (ih _ i' h₁ h₂)
              exact hmem_zip rs bms idx (rs[idx]) (some mv_ty) (List.getElem?_eq_getElem hlt) hbm
            have hfold : ∀ (l : List (RegionVar × Option LLBC.ModelTy)) (acc : Option DataTy),
                (∃ r bm, (r, some bm) ∈ l ∧ R.contains r = Bool.true) →
                (l.foldl (fun acc (ρ, bm) =>
                  match bm with
                  | some m => if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
                  | none => acc) acc).isSome = Bool.true := by
              intro l acc hex
              induction l generalizing acc with
              | nil => rcases hex with ⟨_, _, hm, _⟩; cases hm
              | cons hd tl ih =>
                rcases hex with ⟨r, bm, hm, hr'⟩
                simp only [List.foldl_cons]
                rcases List.mem_cons.mp hm with rfl | htl
                · simp only [hr', ↓reduceIte]
                  have hsome : (combinePairBackTy acc (some (modelTyToBackDataTy name bm))).isSome = Bool.true := by
                    cases acc <;> rfl
                  have hmono : ∀ (l' : List (RegionVar × Option LLBC.ModelTy)) (a' : Option DataTy),
                      a'.isSome = Bool.true →
                      (l'.foldl (fun acc (ρ, bm) =>
                        match bm with
                        | some m => if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
                        | none => acc) a').isSome = Bool.true := by
                    intro l' a' ha'
                    induction l' generalizing a' with
                    | nil => exact ha'
                    | cons x xs ihx =>
                      simp only [List.foldl_cons]; apply ihx
                      cases x.2 with
                      | none => exact ha'
                      | some m' =>
                        cases hcond : R.contains x.1 with
                        | false => exact ha'
                        | true => cases a' <;> simp_all [combinePairBackTy]
                  exact hmono tl _ hsome
                · exact ih _ ⟨r, bm, htl, hr'⟩
            have hsome := hfold (rs.zip bms) none ⟨rs[idx], mv_ty, hzip, hr⟩
            rw [hsplit.1] at hsome; simp at hsome
    dsimp only [ProjResMut, LLBC.AdtSpec.typeArgs]
    simp only [hempty, hsplit.2, Option.isNone_none, Bool.and_self, ↓reduceIte]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem list_map_append_eq' {α β : Type} {l₁ l₂ r₁ r₂ : List α} {f g : α → β}
    (h : l₁.map f ++ l₂.map f = r₁.map g ++ r₂.map g) (hlen : l₁.length = r₁.length) :
    l₁.map f = r₁.map g ∧ l₂.map f = r₂.map g := by
  have h1 := congrArg (List.take l₁.length) h
  have h2 := congrArg (List.drop l₁.length) h
  rw [List.take_left' (List.length_map ..), List.take_left' (by simp [hlen])] at h1
  rw [List.drop_left' (List.length_map ..), List.drop_left' (by simp [hlen])] at h2
  exact ⟨h1, h2⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projMaskMatch_pair' {τ₀ τ₁ τ₀' τ₁' : LLBCSharp.Ty}
    {R R' : List LLBCSharp.RegionVar}
    (h : LLBCSharp.projMaskMatch (.pair τ₀ τ₁) R (.pair τ₀' τ₁') R' = Bool.true) :
    LLBCSharp.projMaskMatch τ₀ R τ₀' R' = Bool.true ∧
    LLBCSharp.projMaskMatch τ₁ R τ₁' R' = Bool.true := by
  simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    LLBCSharp.Ty.allRegions, List.map_append] at h ⊢
  cases h.1 with | pair h₀ h₁ =>
  have hlen : τ₀.allRegions.length = τ₀'.allRegions.length :=
    Ty.allRegions_length_eq_of_eqUpToRegions h₀
  have hsplit := list_map_append_eq' (l₁ := τ₀.allRegions) (r₁ := τ₀'.allRegions) h.2 hlen
  exact ⟨⟨h₀, hsplit.1⟩, ⟨h₁, hsplit.2⟩⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projMaskMatch_sum' {τ₀ τ₁ τ₀' τ₁' : LLBCSharp.Ty}
    {R R' : List LLBCSharp.RegionVar}
    (h : LLBCSharp.projMaskMatch (.sum τ₀ τ₁) R (.sum τ₀' τ₁') R' = Bool.true) :
    LLBCSharp.projMaskMatch τ₀ R τ₀' R' = Bool.true ∧
    LLBCSharp.projMaskMatch τ₁ R τ₁' R' = Bool.true := by
  simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    LLBCSharp.Ty.allRegions, List.map_append] at h ⊢
  cases h.1 with | sum h₀ h₁ =>
  have hlen : τ₀.allRegions.length = τ₀'.allRegions.length :=
    Ty.allRegions_length_eq_of_eqUpToRegions h₀
  have hsplit := list_map_append_eq' (l₁ := τ₀.allRegions) (r₁ := τ₀'.allRegions) h.2 hlen
  exact ⟨⟨h₀, hsplit.1⟩, ⟨h₁, hsplit.2⟩⟩

private theorem adtSpec_eqUpToRegions_fields {s₁ s₂ : LLBC.AdtSpec}
    (h : LLBC.AdtSpec.EqUpToRegions s₁ s₂) :
    s₁.name = s₂.name ∧ s₁.sizeof = s₂.sizeof ∧ s₁.model = s₂.model ∧
      s₁.flags = s₂.flags ∧ s₁.regionBackModels = s₂.regionBackModels ∧
      s₁.regionArgs.length = s₂.regionArgs.length := by
  cases h with
  | mk hlen _ => simp [LLBC.AdtSpec.name, LLBC.AdtSpec.sizeof, LLBC.AdtSpec.model,
      LLBC.AdtSpec.flags, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.regionArgs, hlen]

private theorem llbc_ty_allRegions_length_of_eq : ∀ {τ τ' : LLBC.Ty},
    LLBC.Ty.EqUpToRegions τ τ' → τ.allRegions.length = τ'.allRegions.length :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ →
      τs₁.allRegions.length = τs₂.allRegions.length)
    (motive_2 := fun s₁ => ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ →
      s₁.allRegions.length = s₂.allRegions.length)
    (motive_3 := fun τ₁ => ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.allRegions.length = τ₂.allRegions.length)
    (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by
      cases h with | cons h₀ h₁ =>
      simp only [LLBC.TyList.allRegions, List.length_append, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ _ _ _ iha _ h => by
      cases h with | @mk _ _ _ _ _ _ _ _ _ hlen hargs =>
      simp only [LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
        List.length_append, hlen, iha _ hargs])
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by
      cases h with | pair h₀ h₁ =>
      simp only [LLBC.Ty.allRegions, List.length_append, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ h => by
      cases h with | sum h₀ h₁ =>
      simp only [LLBC.Ty.allRegions, List.length_append, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih _ h => by
      cases h with | ref _ _ h₀ =>
      simp only [LLBC.Ty.allRegions, List.length_cons, ih _ h₀])
    (fun _ _ ih _ h => by
      cases h with | refMut _ _ h₀ =>
      simp only [LLBC.Ty.allRegions, List.length_cons, ih _ h₀])
    (fun _ _ _ h => by cases h; rfl)
    (fun _ ih _ h => by
      cases h with | unsafeCell h₀ =>
      dsimp only [LLBC.Ty.allRegions]; exact ih _ h₀)
    (fun _ ih _ h => by
      cases h with | adt ha =>
      dsimp only [LLBC.Ty.allRegions]; exact ih _ ha)

private theorem llbc_eraseTyData_eq_of_eqUpToRegions :
    ∀ τ₁ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      LLBC.eraseTyDataLLBC τ₁ = LLBC.eraseTyDataLLBC τ₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → True)
    (motive_2 := fun s₁ => ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ →
      s₁.name = s₂.name ∧ s₁.model = s₂.model)
    (motive_3 := fun τ₁ => ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      LLBC.eraseTyDataLLBC τ₁ = LLBC.eraseTyDataLLBC τ₂)
    (fun _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩)
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by cases h with | pair h₀ h₁ => simp [LLBC.eraseTyDataLLBC, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ h => by cases h with | sum h₀ h₁ => simp [LLBC.eraseTyDataLLBC, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih _ h => by cases h with | ref _ _ h₀ => simp [LLBC.eraseTyDataLLBC, ih _ h₀])
    (fun _ _ ih _ h => by cases h with | refMut _ _ h₀ => simp [LLBC.eraseTyDataLLBC, ih _ h₀])
    (fun _ _ _ h => by cases h; rfl)
    (fun _ _ _ h => by cases h; rfl)
    (fun _ ih _ h => by cases h with | adt ha => obtain ⟨hn, hm⟩ := ih _ ha; simp [LLBC.eraseTyDataLLBC, hn, hm])

private theorem llbc_foldl_adtBack_eq_of_mask {R R' : List LLBCSharp.RegionVar} {name : LLBC.AdtName} :
    ∀ (acc : Option DataTy) (rs rs' : List LLBCSharp.RegionVar) (bms : List (Option LLBC.ModelTy)),
      rs.length = rs'.length →
      rs.map (fun ρ => R.contains ρ) = rs'.map (fun ρ => R'.contains ρ) →
      (rs.zip bms).foldl (fun acc x =>
        match x.2 with
        | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | none => acc) acc =
      (rs'.zip bms).foldl (fun acc x =>
        match x.2 with
        | some m => if R'.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | none => acc) acc
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, _, h, _ | _, _ :: _, [], _, h, _ => by cases h
  | _, _ :: _, _ :: _, [], _, _ => rfl
  | acc, _ :: rs, _ :: rs', bm :: bms, hlen, hmap => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    simp only [List.zip_cons_cons, List.foldl_cons]
    cases bm with
    | none => exact llbc_foldl_adtBack_eq_of_mask acc rs rs' bms (Nat.succ.inj hlen) hmap.2
    | some m =>
      rw [hmap.1]
      exact llbc_foldl_adtBack_eq_of_mask _ rs rs' bms (Nat.succ.inj hlen) hmap.2

private theorem llbc_giveBackDataTy_eq_of_maskMatch (R R' : List LLBCSharp.RegionVar) :
    ∀ τ₁ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.allRegions.map (fun ρ => R.contains ρ) = τ₂.allRegions.map (fun ρ => R'.contains ρ) →
      giveBackDataTyLLBC? R τ₁ = giveBackDataTyLLBC? R' τ₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ →
      τs₁.allRegions.map (fun ρ => R.contains ρ) = τs₂.allRegions.map (fun ρ => R'.contains ρ) →
      giveBackDataTyList? R τs₁ = giveBackDataTyList? R' τs₂)
    (motive_2 := fun s₁ => ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ →
      s₁.allRegions.map (fun ρ => R.contains ρ) = s₂.allRegions.map (fun ρ => R'.contains ρ) →
      combineAdtBackTys R s₁ = combineAdtBackTys R' s₂)
    (motive_3 := fun τ₁ => ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.allRegions.map (fun ρ => R.contains ρ) = τ₂.allRegions.map (fun ρ => R'.contains ρ) →
      giveBackDataTyLLBC? R τ₁ = giveBackDataTyLLBC? R' τ₂)
    (fun _ h _ => by cases h; rfl)
    (fun hd₁ _ ih₀ ih₁ _ h hmap => by
      cases h with
      | @cons _ hd₂ _ _ hhd htl =>
        simp only [LLBC.TyList.allRegions, List.map_append] at hmap
        have hsp := list_map_append_eq' (l₁ := hd₁.allRegions) (r₁ := hd₂.allRegions)
          hmap (llbc_ty_allRegions_length_of_eq hhd)
        simp [giveBackDataTyList?, ih₀ _ hhd hsp.1, ih₁ _ htl hsp.2])
    (fun _ _ _ _ _ rs bms ih _ h hmap => by
      cases h with
      | mk hlen hargs =>
        simp only [LLBC.AdtSpec.allRegions, List.map_append] at hmap
        have hsp := list_map_append_eq' hmap hlen
        simp only [combineAdtBackTys]
        congr 1
        · exact llbc_foldl_adtBack_eq_of_mask none rs _ bms hlen hsp.1
        · exact ih _ hargs hsp.2)
    (fun _ h _ => by cases h; rfl)
    (fun _ h _ => by cases h; rfl)
    (fun _ h _ => by cases h; rfl)
    (fun τ₀ _ ih₀ ih₁ _ h hmap => by
      cases h with
      | pair h₀ h₁ =>
        rw [LLBC.Ty.allRegions, LLBC.Ty.allRegions, List.map_append, List.map_append] at hmap
        have hsp := list_map_append_eq' hmap (llbc_ty_allRegions_length_of_eq h₀)
        simp [giveBackDataTyLLBC?, ih₀ _ h₀ hsp.1, ih₁ _ h₁ hsp.2])
    (fun τ₀ _ ih₀ ih₁ _ h hmap => by
      cases h with
      | sum h₀ h₁ =>
        rw [LLBC.Ty.allRegions, LLBC.Ty.allRegions, List.map_append, List.map_append] at hmap
        have hsp := list_map_append_eq' hmap (llbc_ty_allRegions_length_of_eq h₀)
        simp [giveBackDataTyLLBC?, ih₀ _ h₀ hsp.1, ih₁ _ h₁ hsp.2])
    (fun _ _ _ _ h _ => by cases h; rfl)
    (fun _ _ _ _ h hmap => by
      cases h with
      | refMut _ _ h₀ =>
        simp only [LLBC.Ty.allRegions, List.map_cons, List.cons.injEq] at hmap
        simp only [giveBackDataTyLLBC?, hmap.1, llbc_eraseTyData_eq_of_eqUpToRegions _ _ h₀])
    (fun _ _ _ h _ => by cases h; rfl)
    (fun _ _ _ h _ => by cases h; rfl)
    (fun _ ih _ h hmap => by cases h with | adt hadt => exact ih _ hadt hmap)

private theorem giveBackDataTyList?_eq_of_eqUpToRegions
    {R R' : List LLBCSharp.RegionVar} :
    ∀ {args₁ args₂ : LLBC.TyList},
    LLBC.TyList.EqUpToRegions args₁ args₂ →
    args₁.allRegions.map (fun ρ => R.contains ρ) =
      args₂.allRegions.map (fun ρ => R'.contains ρ) →
    giveBackDataTyList? R args₁ = giveBackDataTyList? R' args₂
  | .nil, .nil, _, _ => rfl
  | .cons hd₁ tl₁, .cons hd₂ tl₂, hteq, hsplit => by
    cases hteq with | cons hhd htl =>
    simp only [LLBC.TyList.allRegions, List.map_append] at hsplit
    have hsp := list_map_append_eq' (l₁ := hd₁.allRegions) (r₁ := hd₂.allRegions)
      hsplit (llbc_ty_allRegions_length_of_eq hhd)
    simp only [giveBackDataTyList?,
      llbc_giveBackDataTy_eq_of_maskMatch R R' hd₁ hd₂ hhd hsp.1,
      giveBackDataTyList?_eq_of_eqUpToRegions htl hsp.2]

/-- Whether `τs : LLBC.TyList` contains no region variables anywhere (including under `.rawPtr`). -/
abbrev llbc_listHasNoRegions := LLBCSharp.llbcListHasNoRegions

/-- Whether `s : LLBC.AdtSpec` contains no region variables anywhere (including under `.rawPtr`). -/
abbrev llbc_adtHasNoRegions := LLBCSharp.llbcAdtHasNoRegions

/-- Whether `τ : LLBC.Ty` contains no region variables anywhere (including under `.rawPtr`). -/
abbrev llbc_hasNoRegions := LLBCSharp.llbcHasNoRegions

/-- Whether `τ : LLBCSharp.Ty` contains no region variables anywhere (including under `.rawPtr`). -/
abbrev sharp_hasNoRegions := LLBCSharp.Ty.hasNoRegions

/-- Whether `τs : LLBC.TyList` contains no regions in any `.rawPtr` target. -/
abbrev llbc_tyListNoRawPtrRegions := LLBCSharp.llbcTyListNoRawPtrRegions

/-- Whether `s : LLBC.AdtSpec` contains no regions in any `.rawPtr` target. -/
abbrev adtSpecNoRawPtrRegions := LLBCSharp.adtSpecNoRawPtrRegions

/-- Whether `τ : LLBC.Ty` contains no regions in any `.rawPtr` target. -/
abbrev llbc_tyNoRawPtrRegions := LLBCSharp.llbcTyNoRawPtrRegions

/-- Whether `τ : LLBCSharp.Ty` contains no regions in any `.rawPtr` target. -/
abbrev tyNoRawPtrRegions := LLBCSharp.Ty.noRawPtrRegions

private theorem llbc_eq_of_eqUpToRegions_of_hasNoRegions :
    ∀ τ₁ : LLBC.Ty, llbc_hasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => llbc_listHasNoRegions τs₁ = Bool.true →
      ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
    (motive_2 := fun s₁ => llbc_adtHasNoRegions s₁ = Bool.true →
      ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
    (motive_3 := fun τ₁ => llbc_hasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ihhd ihtl hem _ h => by
      cases h with | cons hhd htl =>
      simp only [llbc_listHasNoRegions, LLBCSharp.llbcListHasNoRegions, Bool.and_eq_true] at hem
      rw [ihhd hem.1 _ hhd, ihtl hem.2 _ htl])
    (fun n args szm1 m f rs bms iha hem _ h => by
      cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [llbc_adtHasNoRegions, LLBCSharp.llbcAdtHasNoRegions, Bool.and_eq_true, List.isEmpty_iff] at hem
      rcases hem with ⟨rfl, ha⟩
      have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hrs₂
      rw [iha ha _ hargs])
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ hem _ h => by
      cases h with | pair h₀ h₁ =>
      simp only [llbc_hasNoRegions, LLBCSharp.llbcHasNoRegions, Bool.and_eq_true] at hem
      rw [ih₀ hem.1 _ h₀, ih₁ hem.2 _ h₁])
    (fun _ _ ih₀ ih₁ hem _ h => by
      cases h with | sum h₀ h₁ =>
      simp only [llbc_hasNoRegions, LLBCSharp.llbcHasNoRegions, Bool.and_eq_true] at hem
      rw [ih₀ hem.1 _ h₀, ih₁ hem.2 _ h₁])
    (fun _ _ _ hem _ _ => by simp [llbc_hasNoRegions, LLBCSharp.llbcHasNoRegions] at hem)
    (fun _ _ _ hem _ _ => by simp [llbc_hasNoRegions, LLBCSharp.llbcHasNoRegions] at hem)
    (fun _ ih hem _ h => by
      cases h with | rawPtr h₀ =>
      simp only [llbc_hasNoRegions, LLBCSharp.llbcHasNoRegions] at hem
      rw [ih hem _ h₀])
    (fun _ ih hem _ h => by
      cases h with | unsafeCell h₀ =>
      simp only [llbc_hasNoRegions, LLBCSharp.llbcHasNoRegions] at hem
      rw [ih hem _ h₀])
    (fun _ ih hem _ h => by
      cases h with | adt ha =>
      simp only [llbc_hasNoRegions, LLBCSharp.llbcHasNoRegions] at hem
      rw [ih hem _ ha])

private theorem sharp_eq_of_eqUpToRegions_of_hasNoRegions :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, sharp_hasNoRegions τ₁ = Bool.true →
      LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _ => rfl
  | .int, .int, _, _ => rfl
  | .unit, .unit, _, _ => rfl
  | .pair τ₀ τ₁, .pair τ₀' τ₁', hem, .pair h₀ h₁ => by
    simp only [sharp_hasNoRegions, LLBCSharp.Ty.hasNoRegions, Bool.and_eq_true] at hem
    rw [sharp_eq_of_eqUpToRegions_of_hasNoRegions hem.1 h₀,
      sharp_eq_of_eqUpToRegions_of_hasNoRegions hem.2 h₁]
  | .sum τ₀ τ₁, .sum τ₀' τ₁', hem, .sum h₀ h₁ => by
    simp only [sharp_hasNoRegions, LLBCSharp.Ty.hasNoRegions, Bool.and_eq_true] at hem
    rw [sharp_eq_of_eqUpToRegions_of_hasNoRegions hem.1 h₀,
      sharp_eq_of_eqUpToRegions_of_hasNoRegions hem.2 h₁]
  | .ref _ _, _, hem, _ => by simp [sharp_hasNoRegions, LLBCSharp.Ty.hasNoRegions] at hem
  | .refMut _ _, _, hem, _ => by simp [sharp_hasNoRegions, LLBCSharp.Ty.hasNoRegions] at hem
  | .rawPtr _, .rawPtr _, hem, .rawPtr h₀ => by
    simp only [sharp_hasNoRegions, LLBCSharp.Ty.hasNoRegions] at hem
    rw [sharp_eq_of_eqUpToRegions_of_hasNoRegions hem h₀]
  | .unsafeCell _, .unsafeCell _, hem, .unsafeCell h₀ => by
    simp only [sharp_hasNoRegions, LLBCSharp.Ty.hasNoRegions] at hem
    rw [sharp_eq_of_eqUpToRegions_of_hasNoRegions hem h₀]
  | .adt _, .adt _, hem, .adt ha => by
    simp only [sharp_hasNoRegions, LLBCSharp.Ty.hasNoRegions] at hem
    have := llbc_eq_of_eqUpToRegions_of_hasNoRegions (.adt _) hem (.adt _) (.adt ha)
    cases this; rfl

private theorem llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false :
    ∀ s₁ : LLBC.AdtSpec, s₁.hasBorrows = Bool.false → adtSpecNoRawPtrRegions s₁ = Bool.true →
      ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂ := by
  have hrec : ∀ τ₁ : LLBC.Ty, τ₁.hasBorrows = Bool.false → llbc_tyNoRawPtrRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ :=
    @LLBC.Ty.rec
      (motive_1 := fun τs₁ => τs₁.hasBorrows = Bool.false → llbc_tyListNoRawPtrRegions τs₁ = Bool.true →
        ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
      (motive_2 := fun s₁ => s₁.hasBorrows = Bool.false → adtSpecNoRawPtrRegions s₁ = Bool.true →
        ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
      (motive_3 := fun τ₁ => τ₁.hasBorrows = Bool.false → llbc_tyNoRawPtrRegions τ₁ = Bool.true →
        ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
      (fun _ _ _ h => by cases h; rfl)
      (fun _ _ ihhd ihtl hnb hnr _ h => by
        cases h with | cons hhd htl =>
        simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbc_tyListNoRawPtrRegions, LLBCSharp.llbcTyListNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ihhd hnb.1 hnr.1 _ hhd, ihtl hnb.2 hnr.2 _ htl])
      (fun n args szm1 m f rs bms iha hnb hnr _ h => by
        cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
        simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
          Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
        simp only [adtSpecNoRawPtrRegions, LLBCSharp.adtSpecNoRawPtrRegions] at hnr
        rcases hnb with ⟨rfl, ha⟩
        have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
        subst hrs₂
        rw [iha ha hnr _ hargs])
      (fun _ _ _ h => by cases h; rfl)
      (fun _ _ _ h => by cases h; rfl)
      (fun _ _ _ h => by cases h; rfl)
      (fun _ _ ih₀ ih₁ hnb hnr _ h => by
        cases h with | pair h₀ h₁ =>
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbc_tyNoRawPtrRegions, LLBCSharp.llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ih₀ hnb.1 hnr.1 _ h₀, ih₁ hnb.2 hnr.2 _ h₁])
      (fun _ _ ih₀ ih₁ hnb hnr _ h => by
        cases h with | sum h₀ h₁ =>
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbc_tyNoRawPtrRegions, LLBCSharp.llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ih₀ hnb.1 hnr.1 _ h₀, ih₁ hnb.2 hnr.2 _ h₁])
      (fun _ _ _ hnb _ _ _ => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ hnb _ _ _ => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ hnr _ h => by
        cases h with | rawPtr h₀ =>
        simp only [llbc_tyNoRawPtrRegions, LLBCSharp.llbcTyNoRawPtrRegions] at hnr
        rw [llbc_eq_of_eqUpToRegions_of_hasNoRegions _ hnr _ h₀])
      (fun _ ih hnb hnr _ h => by
        cases h with | unsafeCell h₀ =>
        simp only [LLBC.Ty.hasBorrows] at hnb
        simp only [llbc_tyNoRawPtrRegions, LLBCSharp.llbcTyNoRawPtrRegions] at hnr
        rw [ih hnb hnr _ h₀])
      (fun _ ih hnb hnr _ h => by
        cases h with | adt ha =>
        simp only [LLBC.Ty.hasBorrows] at hnb
        simp only [llbc_tyNoRawPtrRegions, LLBCSharp.llbcTyNoRawPtrRegions] at hnr
        rw [ih hnb hnr _ ha])
  intro s₁ hnb hnr s₂ ha
  have := hrec (.adt s₁) hnb hnr (.adt s₂) (.adt ha)
  cases this; rfl

private theorem sharp_eq_of_eqUpToRegions_of_hasBorrows_false :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, τ₁.hasBorrows = Bool.false → tyNoRawPtrRegions τ₁ = Bool.true →
      LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _, _ => rfl
  | .int, .int, _, _, _ => rfl
  | .unit, .unit, _, _, _ => rfl
  | .pair τ₀ τ₁, .pair τ₀' τ₁', hnb, hnr, .pair h₀ h₁ => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [tyNoRawPtrRegions, LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rw [sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb.1 hnr.1 h₀,
      sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb.2 hnr.2 h₁]
  | .sum τ₀ τ₁, .sum τ₀' τ₁', hnb, hnr, .sum h₀ h₁ => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [tyNoRawPtrRegions, LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rw [sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb.1 hnr.1 h₀,
      sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb.2 hnr.2 h₁]
  | .ref _ _, _, hnb, _, _ => by simp [LLBCSharp.Ty.hasBorrows] at hnb
  | .refMut _ _, _, hnb, _, _ => by simp [LLBCSharp.Ty.hasBorrows] at hnb
  | .rawPtr _, .rawPtr _, _, hnr, .rawPtr h₀ => by
    simp only [tyNoRawPtrRegions, LLBCSharp.Ty.noRawPtrRegions] at hnr
    rw [sharp_eq_of_eqUpToRegions_of_hasNoRegions hnr h₀]
  | .unsafeCell _, .unsafeCell _, hnb, hnr, .unsafeCell h₀ => by
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    simp only [tyNoRawPtrRegions, LLBCSharp.Ty.noRawPtrRegions] at hnr
    rw [sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb hnr h₀]
  | .adt s₁, .adt s₂, hnb, hnr, .adt ha => by
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    simp only [tyNoRawPtrRegions, LLBCSharp.Ty.noRawPtrRegions] at hnr
    rw [llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false s₁ hnb hnr s₂ ha]

private theorem llbc_hasBorrows_eq_of_eqUpToRegions :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.hasBorrows = τ₂.hasBorrows :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ →
      τs₁.hasBorrows = τs₂.hasBorrows)
    (motive_2 := fun s₁ => ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ →
      s₁.hasBorrows = s₂.hasBorrows)
    (motive_3 := fun τ₁ => ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.hasBorrows = τ₂.hasBorrows)
    (fun _ h => by cases h; rfl)
    (fun _ _ ihhd ihtl _ h => by
      cases h with | cons hhd htl =>
      simp only [LLBC.TyList.hasBorrows]; rw [ihhd _ hhd, ihtl _ htl])
    (fun n args szm1 m f rs bms iha _ h => by
      cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]
      have hre : rs.isEmpty = rs'.isEmpty := Bool.eq_iff_iff.mpr (by
        simp only [List.isEmpty_iff, ← List.length_eq_zero_iff, hlen])
      rw [hre, iha _ hargs])
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by
      cases h with | pair h₀ h₁ =>
      simp only [LLBC.Ty.hasBorrows]; rw [ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ h => by
      cases h with | sum h₀ h₁ =>
      simp only [LLBC.Ty.hasBorrows]; rw [ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ h => by cases h; rfl)
    (fun _ _ _ _ h => by cases h; rfl)
    (fun _ _ _ h => by cases h; rfl)
    (fun _ ih _ h => by
      cases h with | unsafeCell h₀ =>
      simp only [LLBC.Ty.hasBorrows]; exact ih _ h₀)
    (fun _ ih _ h => by
      cases h with | adt ha =>
      simp only [LLBC.Ty.hasBorrows]; exact ih _ ha)

private theorem sharp_hasBorrows_eq_of_eqUpToRegions :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | .bool, .bool, _ => rfl
  | .int, .int, _ => rfl
  | .unit, .unit, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp only [LLBCSharp.Ty.hasBorrows]
    rw [sharp_hasBorrows_eq_of_eqUpToRegions h₀, sharp_hasBorrows_eq_of_eqUpToRegions h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp only [LLBCSharp.Ty.hasBorrows]
    rw [sharp_hasBorrows_eq_of_eqUpToRegions h₀, sharp_hasBorrows_eq_of_eqUpToRegions h₁]
  | .ref _ _, .ref _ _, _ => rfl
  | .refMut _ _, .refMut _ _, _ => rfl
  | .rawPtr _, .rawPtr _, _ => rfl
  | .unsafeCell _, .unsafeCell _, .unsafeCell h₀ => by
    simp only [LLBCSharp.Ty.hasBorrows]; exact sharp_hasBorrows_eq_of_eqUpToRegions h₀
  | .adt s₁, .adt s₂, .adt ha => by
    simp only [LLBCSharp.Ty.hasBorrows]
    exact llbc_hasBorrows_eq_of_eqUpToRegions (.adt ha)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
/-- Equivalence of `ProjResMut` across `projMaskMatch τ R τ' R' = Bool.true`
    (assuming raw-pointer targets carry no region variables, needed for `UnsafeCell`). -/
theorem ProjResMut_eq_of_projMaskMatch {γt : LLBC.ThreadId} {R R' : List LLBCSharp.RegionVar}
    {τ τ' : LLBCSharp.Ty} {v_llbc : LLBC.Val} {gb : DataVal}
    (h : LLBCSharp.projMaskMatch τ R τ' R' = Bool.true)
    (hnr : tyNoRawPtrRegions τ = Bool.true) :
    ProjResMut (GF := GF) γt R τ v_llbc gb ⊣⊢ ProjResMut γt R' τ' v_llbc gb := by
  induction τ generalizing τ' v_llbc gb with
  | bool =>
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    cases h.1; exact .rfl
  | int =>
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    cases h.1; exact .rfl
  | unit =>
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    cases h.1; exact .rfl
  | rawPtr _ =>
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    cases h.1; exact .rfl
  | unsafeCell _ =>
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    cases h.1; exact .rfl
  | ref _ _ =>
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    cases h.1; exact .rfl
  | refMut ρ τ_in =>
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    cases h.1 with | refMut _ ρ' hτ =>
    simp only [LLBCSharp.Ty.allRegions, List.map_cons, List.cons.injEq] at h
    simp only [tyNoRawPtrRegions, LLBCSharp.Ty.noRawPtrRegions] at hnr
    dsimp only [ProjResMut]
    rw [h.2.1]
    cases R'.contains ρ' with
    | false => exact .rfl
    | true =>
      simp only [↓reduceIte]
      cases v_llbc with
      | borrowMut ℓ_pl _ =>
        constructor <;> iintro ⟨%v_in, ⟨%hnb, %hp⟩, Hpt⟩
        · have heq := sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb hnr hτ
          subst heq; iexists v_in; iframe Hpt; ipureintro; exact ⟨hnb, hp⟩
        · have hnb_in : τ_in.hasBorrows = Bool.false :=
            (sharp_hasBorrows_eq_of_eqUpToRegions hτ).trans hnb
          have heq := sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb_in hnr hτ
          subst heq; iexists v_in; iframe Hpt; ipureintro; exact ⟨hnb, hp⟩
      | _ => exact .rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [tyNoRawPtrRegions, LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    cases τ' with
    | pair τ₀' τ₁' =>
      obtain ⟨h₀, h₁⟩ := projMaskMatch_pair' h
      have hg₀ := giveBackDataTy?_eq_of_projMaskMatch h₀
      have hg₁ := giveBackDataTy?_eq_of_projMaskMatch h₁
      dsimp only [ProjResMut]
      cases hgb₀ : giveBackDataTy? R τ₀ <;> cases hgb₁ : giveBackDataTy? R τ₁ <;>
        (rw [hgb₀] at hg₀; rw [hgb₁] at hg₁; rw [← hg₀, ← hg₁])
      · exact .rfl
      · cases v_llbc with
        | pair _ v₁ => exact ih₁ h₁ hnr.2
        | _ => exact .rfl
      · cases v_llbc with
        | pair v₀ _ => exact ih₀ h₀ hnr.1
        | _ => exact .rfl
      · cases v_llbc with
        | pair v₀ v₁ =>
          cases gb with
          | pair gb₀ gb₁ => exact BI.sep_congr (ih₀ h₀ hnr.1) (ih₁ h₁ hnr.2)
          | _ => exact .rfl
        | _ => exact .rfl
    | _ =>
      simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
      cases h.1
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [tyNoRawPtrRegions, LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    cases τ' with
    | sum τ₀' τ₁' =>
      obtain ⟨h₀, h₁⟩ := projMaskMatch_sum' h
      have hgs := giveBackDataTy?_eq_of_projMaskMatch h
      dsimp only [ProjResMut]
      rw [← hgs]
      cases giveBackDataTy? R (.sum τ₀ τ₁) with
      | none => exact .rfl
      | some _ =>
        cases v_llbc with
        | left v₀ _ => cases gb with | inl gb₀ => exact ih₀ h₀ hnr.1 | _ => exact .rfl
        | right v₁ _ => cases gb with | inr gb₁ => exact ih₁ h₁ hnr.2 | _ => exact .rfl
        | _ => exact .rfl
    | _ =>
      simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
      cases h.1
  | adt s =>
    cases τ' with
    | adt s' =>
      simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        LLBCSharp.Ty.allRegions] at h
      cases h.1 with | adt hadt =>
      have hidxs : adtMutBackIdxs R s = adtMutBackIdxs R' s' := by
        have hf := adtSpec_eqUpToRegions_fields hadt
        have hlen : s.regionArgs.length = s'.regionArgs.length := hf.2.2.2.2.2
        have hmap := h.2
        rw [LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.allRegions_eq, List.map_append, List.map_append] at hmap
        have hsplit := (list_map_append_eq' hmap hlen).1
        dsimp only [adtMutBackIdxs]; rw [hlen]; congr 1; funext idx
        by_cases hlt : idx < s'.regionArgs.length
        · have hlt1 : idx < s.regionArgs.length := hlen ▸ hlt
          have hget : R.contains s.regionArgs[idx] = R'.contains s'.regionArgs[idx] := by
            have hg := congrArg (fun l => l[idx]?) hsplit
            have hm1 : idx < (s.regionArgs.map (fun ρ => R.contains ρ)).length := by simpa using hlt1
            have hm2 : idx < (s'.regionArgs.map (fun ρ => R'.contains ρ)).length := by simpa using hlt
            simp only [List.getElem?_eq_getElem hm1, List.getElem?_eq_getElem hm2,
              List.getElem_map, Option.some.injEq] at hg
            exact hg
          simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt, hf.2.2.2.2.1]
          cases s'.regionBackModels[idx]? with
          | none => rfl
          | some bm => cases bm with | none => rfl | some _ => exact hget
        · have hlt1 : ¬(idx < s.regionArgs.length) := by omega
          simp [List.getElem?_eq_none (Nat.le_of_not_lt hlt1), List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      have hargs : giveBackDataTyList? R s.typeArgs = giveBackDataTyList? R' s'.typeArgs := by
        have hlen : s.regionArgs.length = s'.regionArgs.length := (adtSpec_eqUpToRegions_fields hadt).2.2.2.2.2
        have hmap := h.2
        rw [LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.allRegions_eq, List.map_append, List.map_append] at hmap
        have hsplit := (list_map_append_eq' hmap hlen).2
        have hteq : LLBC.TyList.EqUpToRegions s.typeArgs s'.typeArgs := by
          cases hadt; assumption
        exact giveBackDataTyList?_eq_of_eqUpToRegions hteq hsplit
      dsimp only [ProjResMut]
      rw [hidxs, hargs]
      split
      · exact .rfl
      · split
        · cases v_llbc with
          | adt s_llbc mv ownAux vs =>
            dsimp only [adtMutProjList]; rw [hidxs]
            constructor <;> iintro ⟨%h1, H⟩ <;> isplit <;>
              first | (ipureintro; exact h1.trans hadt) | (ipureintro; exact h1.trans hadt.symm) | iexact H
          | adtShr s_llbc mv shrAux =>
            dsimp only [adtMutProjList]; rw [hidxs]
            constructor <;> iintro ⟨%h1, H⟩ <;> isplit <;>
              first | (ipureintro; exact h1.trans hadt) | (ipureintro; exact h1.trans hadt.symm) | iexact H
          | _ => exact .rfl
        · exact .rfl
    | _ =>
      simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
      cases h.1

/-- Structural key-preservation relation between old and new concrete LLBC values at type `τ`,
    ensuring identical `ProjResShr` and `ProjResMut` residuals across `EqUpToRegions τ' τ`. -/
inductive KeyPresMatch (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) :
    LLBCSharp.Ty → LLBC.Val → ShrList → LLBC.Val → ShrList → Prop where
  | plain {τ : LLBCSharp.Ty} {v_old v_new : LLBC.Val}
      (hnb : τ.hasBorrows = Bool.false)
      (ho : ∃ hv₀, SymTyMatchesOwn τ v_old hv₀)
      (hn : ∃ hv₁, SymTyMatchesOwn τ v_new hv₁) :
      KeyPresMatch adtEnv τ v_old [] v_new []
  | adt {s s_llbc : LLBC.AdtSpec} {mv_old ownAux_old mv_new ownAux_new : LLBC.ModelVal}
      {vs_old vs_new : PL.PLVal}
      (hkey : (LLBC.Iris.evalAdtSpecSem adtEnv s_llbc).projKeyOf mv_new ownAux_new =
        (LLBC.Iris.evalAdtSpecSem adtEnv s_llbc).projKeyOf mv_old ownAux_old) :
      KeyPresMatch adtEnv (.adt s)
        (.adt s_llbc mv_old ownAux_old vs_old) []
        (.adt s_llbc mv_new ownAux_new vs_new) []
  | ref {ρ : LLBCSharp.RegionVar} {τ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {shr : ShrList} :
      KeyPresMatch adtEnv (.ref ρ τ) (.borrowShr ℓ_pl) shr (.borrowShr ℓ_pl) shr
  | refMut {ρ : LLBCSharp.RegionVar} {τ : LLBCSharp.Ty} {v_in : LLBC.Val} :
      KeyPresMatch adtEnv (.refMut ρ τ) v_in [] v_in []
  | pair {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ v₀' v₁' : LLBC.Val}
      {shr₀ shr₁ shr₀' shr₁' : ShrList}
      (h₀ : KeyPresMatch adtEnv τ₀ v₀ shr₀ v₀' shr₀')
      (h₁ : KeyPresMatch adtEnv τ₁ v₁ shr₁ v₁' shr₁')
      (hc₀ : symShrLeafCount τ₀ v₀ = shr₀.length)
      (hc₀' : symShrLeafCount τ₀ v₀' = shr₀'.length) :
      KeyPresMatch adtEnv (.pair τ₀ τ₁)
        (.pair v₀ v₁) (shr₀ ++ shr₁)
        (.pair v₀' v₁') (shr₀' ++ shr₁')
  | left {τ₀ τ₁ : LLBCSharp.Ty} {v v' : LLBC.Val} {τ₁_l τ₁_l' : LLBC.Ty} {shr shr' : ShrList}
      (h : KeyPresMatch adtEnv τ₀ v shr v' shr') :
      KeyPresMatch adtEnv (.sum τ₀ τ₁) (.left v τ₁_l) shr (.left v' τ₁_l') shr'
  | right {τ₀ τ₁ : LLBCSharp.Ty} {v v' : LLBC.Val} {τ₀_l τ₀_l' : LLBC.Ty} {shr shr' : ShrList}
      (h : KeyPresMatch adtEnv τ₁ v shr v' shr') :
      KeyPresMatch adtEnv (.sum τ₀ τ₁) (.right v τ₀_l) shr (.right v' τ₀_l') shr'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem KeyPresMatch.eqUpToRegions {adtEnv : LLBC.Iris.SemAdtEnv hlc GF}
    {τ τ' : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {shr₀ shr₁ : ShrList}
    (heq : LLBCSharp.EqUpToRegions τ' τ)
    (hnr : tyNoRawPtrRegions τ = Bool.true)
    (h : KeyPresMatch adtEnv τ v₀ shr₀ v₁ shr₁) :
    KeyPresMatch adtEnv τ' v₀ shr₀ v₁ shr₁ := by
  induction h generalizing τ' with
  | plain hnb ho hn =>
    have hteq := (sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb hnr heq.symm).symm
    subst hteq; exact .plain hnb ho hn
  | adt hkey =>
    cases heq with | adt _ => exact .adt hkey
  | ref =>
    cases heq with | ref _ => exact .ref
  | refMut =>
    cases heq with | refMut _ => exact .refMut
  | pair h₀ h₁ hc₀ hc₀' ih₀ ih₁ =>
    simp only [tyNoRawPtrRegions, LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    cases heq with | pair heq₀ heq₁ =>
    exact .pair (ih₀ heq₀ hnr.1) (ih₁ heq₁ hnr.2)
      ((symShrLeafCount_eq_of_eqUpToRegions heq₀ _).trans hc₀)
      ((symShrLeafCount_eq_of_eqUpToRegions heq₀ _).trans hc₀')
  | left h ih =>
    simp only [tyNoRawPtrRegions, LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    cases heq with | sum heq₀ _ => exact .left (ih heq₀ hnr.1)
  | right h ih =>
    simp only [tyNoRawPtrRegions, LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    cases heq with | sum _ heq₁ => exact .right (ih heq₁ hnr.2)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem KeyPresMatch.projResShr_eq {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {shr₀ shr₁ : ShrList}
    (h : KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ v₀ shr₀ v₁ shr₁) :
    ProjResShr (GF := GF) γt R shr₁ τ v₁ ⊣⊢ ProjResShr γt R shr₀ τ v₀ := by
  induction h with
  | plain hnb ho hn =>
    obtain ⟨hv₀, hm₀⟩ := ho
    obtain ⟨hv₁, hm₁⟩ := hn
    exact (projResShr_nil_of_hasBorrows_false hnb hm₁).trans (projResShr_nil_of_hasBorrows_false hnb hm₀).symm
  | adt hkey =>
    rw [ProjResShr_keyPres_adt (GF := GF) hkey]; exact .rfl
  | ref | refMut => exact .rfl
  | pair _ _ hc₀ hc₀' ih₀ ih₁ =>
    dsimp only [ProjResShr]
    rw [hc₀, hc₀', List.take_left, List.drop_left, List.take_left, List.drop_left]
    exact BI.sep_congr ih₀ ih₁
  | left _ ih => exact ih
  | right _ ih => exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem KeyPresMatch.projResMut_eq {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {shr₀ shr₁ : ShrList} {gb : DataVal}
    (h : KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ v₀ shr₀ v₁ shr₁) :
    ProjResMut (GF := GF) γt R τ v₁ gb ⊣⊢ ProjResMut γt R τ v₀ gb := by
  induction h generalizing gb with
  | plain hnb _ _ =>
    have hnone := giveBackDataTy?_eq_none_of_hasBorrows_false R hnb
    rw [projResMut_of_giveBack_none hnone, projResMut_of_giveBack_none hnone]; exact .rfl
  | adt hkey =>
    rw [ProjResMut_keyPres_adt (GF := GF) hkey]; exact .rfl
  | ref | refMut => exact .rfl
  | pair h₀ h₁ _ _ ih₀ ih₁ =>
    dsimp only [ProjResMut]
    cases giveBackDataTy? R _ <;> cases giveBackDataTy? R _
    · exact .rfl
    · exact ih₁
    · exact ih₀
    · cases gb with
      | pair gb₀ gb₁ => exact BI.sep_congr ih₀ ih₁
      | _ => exact .rfl
  | left _ ih =>
    dsimp only [ProjResMut]
    cases giveBackDataTy? R (.sum _ _) with
    | none => exact .rfl
    | some _ => cases gb with | inl gb₀ => exact ih | _ => exact .rfl
  | right _ ih =>
    dsimp only [ProjResMut]
    cases giveBackDataTy? R (.sum _ _) with
    | none => exact .rfl
    | some _ => cases gb with | inr gb₁ => exact ih | _ => exact .rfl

/-! ### Projector Inputs, Projector Outputs, Symbolic Raw Shared Bag, & Key-Preserving Borrow Outputs -/

/-- Raw symbolic shared-borrow token bag for every live symbolic identifier in `σs`,
    asserting `(S_sym σ).isSome` via `False` when `S_sym σ = none`. -/
def symRawShrBagOf (γt : LLBC.ThreadId) (S_sym : SymCtx) : List LLBCSharp.SymId → IProp GF
  | [] => iprop(emp)
  | σ :: σs =>
      iprop((match S_sym σ with
        | some r => symRawShrTokBag γt r.shrOrig
        | none => iprop(False)) ∗
        symRawShrBagOf γt S_sym σs)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem symRawShrBagOf_append {γt : LLBC.ThreadId} {S_sym : SymCtx}
    (xs ys : List LLBCSharp.SymId) :
    symRawShrBagOf (GF := GF) γt S_sym (xs ++ ys) ⊣⊢
      symRawShrBagOf γt S_sym xs ∗ symRawShrBagOf γt S_sym ys := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons σ xs ih =>
    dsimp only [List.cons_append, symRawShrBagOf]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem symRawShrBagOf_perm {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {xs ys : List LLBCSharp.SymId} (hp : xs.Perm ys) :
    symRawShrBagOf (GF := GF) γt S_sym xs ⊣⊢ symRawShrBagOf γt S_sym ys := by
  induction hp with
  | nil => exact .rfl
  | cons σ _ ih =>
    dsimp only [symRawShrBagOf]
    exact BI.sep_congr_right ih
  | swap x y l =>
    dsimp only [symRawShrBagOf]
    exact (BI.sep_assoc (PROP := IProp GF)).symm.trans
      ((BI.sep_congr_left (BI.sep_comm (PROP := IProp GF))).trans
        (BI.sep_assoc (PROP := IProp GF)))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem symRawShrBagOf_congr_symCtx {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {xs : List LLBCSharp.SymId} (h : ∀ σ ∈ xs, S₁ σ = S₀ σ) :
    symRawShrBagOf (GF := GF) γt S₀ xs ⊢ symRawShrBagOf γt S₁ xs := by
  induction xs with
  | nil => exact .rfl
  | cons σ xs ih =>
    dsimp only [symRawShrBagOf]
    rw [h σ List.mem_cons_self]
    exact BI.sep_mono .rfl (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem symRawShrBagOf_congr_symCtx_iff {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {xs : List LLBCSharp.SymId} (h : ∀ σ ∈ xs, S₀ σ = S₁ σ) :
    symRawShrBagOf (GF := GF) γt S₀ xs ⊣⊢ symRawShrBagOf γt S₁ xs :=
  ⟨symRawShrBagOf_congr_symCtx (fun s hs => (h s hs).symm),
   symRawShrBagOf_congr_symCtx h⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem symRawShrBagOf_put_ne {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : LLBCSharp.SymId} {r : SymReal} {xs : List LLBCSharp.SymId} (hnot : σ ∉ xs) :
    symRawShrBagOf (GF := GF) γt S_sym xs ⊣⊢ symRawShrBagOf γt (S_sym.put σ r) xs :=
  symRawShrBagOf_congr_symCtx_iff (fun s hs =>
    (SymCtx.put_ne S_sym (σ := σ) (σ' := s) (fun heq => hnot (heq ▸ hs)) r).symm)

/-- Atomic shared projector residual for `σ : τ` projected on regions `R` under `S_sym`. -/
def projShrAtom (γt : LLBC.ThreadId) (S_sym : SymCtx) (σ : LLBCSharp.SymId)
    (τ : LLBCSharp.Ty) (R : List LLBCSharp.RegionVar) : IProp GF :=
  match S_sym σ with
  | some r => ProjResShr (GF := GF) γt R r.shrOrig τ r.lv
  | none => iprop(False)

/-- Shared projector input resources required by `projLoans` entries in `projs`. -/
def absProjShrInputs (γt : LLBC.ThreadId) (S_sym : SymCtx) : List LLBCSharp.AbsProj → IProp GF
  | [] => iprop(emp)
  | .projLoans σ τ R :: ps => iprop(projShrAtom γt S_sym σ τ R ∗ absProjShrInputs γt S_sym ps)
  | _ :: ps => absProjShrInputs γt S_sym ps

/-- Shared projector output resources produced by `projBorrows` entries in `projs`. -/
def absProjShrOutputs (γt : LLBC.ThreadId) (S_sym : SymCtx) : List LLBCSharp.AbsProj → IProp GF
  | [] => iprop(emp)
  | .projBorrows σ τ R :: ps => iprop(projShrAtom γt S_sym σ τ R ∗ absProjShrOutputs γt S_sym ps)
  | _ :: ps => absProjShrOutputs γt S_sym ps

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projShrAtom_congr_symCtx {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty} {R : List LLBCSharp.RegionVar}
    (h : S₁ σ = S₀ σ) :
    projShrAtom (GF := GF) γt S₀ σ τ R = projShrAtom γt S₁ σ τ R := by
  simp [projShrAtom, h]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrInputs_append {γt : LLBC.ThreadId} {S_sym : SymCtx}
    (ps₀ ps₁ : List LLBCSharp.AbsProj) :
    absProjShrInputs (GF := GF) γt S_sym (ps₀ ++ ps₁) ⊣⊢
      absProjShrInputs γt S_sym ps₀ ∗ absProjShrInputs γt S_sym ps₁ := by
  induction ps₀ with
  | nil => exact BI.emp_sep.symm
  | cons p ps₀ ih =>
    cases p with
    | projLoans σ τ R =>
      dsimp only [List.cons_append, absProjShrInputs]
      exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrOutputs_append {γt : LLBC.ThreadId} {S_sym : SymCtx}
    (ps₀ ps₁ : List LLBCSharp.AbsProj) :
    absProjShrOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) ⊣⊢
      absProjShrOutputs γt S_sym ps₀ ∗ absProjShrOutputs γt S_sym ps₁ := by
  induction ps₀ with
  | nil => exact BI.emp_sep.symm
  | cons p ps₀ ih =>
    cases p with
    | projBorrows σ τ R =>
      dsimp only [List.cons_append, absProjShrOutputs]
      exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrInputs_congr_symCtx {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {ps : List LLBCSharp.AbsProj}
    (h : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps → S₁ σ = S₀ σ) :
    absProjShrInputs (GF := GF) γt S₀ ps ⊢ absProjShrInputs γt S₁ ps := by
  induction ps with
  | nil => exact .rfl
  | cons p ps ih =>
    cases p with
    | projLoans σ τ R =>
      dsimp only [absProjShrInputs]
      rw [projShrAtom_congr_symCtx (h σ τ R List.mem_cons_self)]
      exact BI.sep_mono .rfl (ih fun s t r hm => h s t r (List.mem_cons_of_mem _ hm))
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      exact ih fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrOutputs_congr_symCtx {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {ps : List LLBCSharp.AbsProj}
    (h : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps → S₁ σ = S₀ σ) :
    absProjShrOutputs (GF := GF) γt S₀ ps ⊢ absProjShrOutputs γt S₁ ps := by
  induction ps with
  | nil => exact .rfl
  | cons p ps ih =>
    cases p with
    | projBorrows σ τ R =>
      dsimp only [absProjShrOutputs]
      rw [projShrAtom_congr_symCtx (h σ τ R List.mem_cons_self)]
      exact BI.sep_mono .rfl (ih fun s t r hm => h s t r (List.mem_cons_of_mem _ hm))
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      exact ih fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrInputs_substSymB {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {σ_new σ_old : LLBCSharp.SymId} {ps : List LLBCSharp.AbsProj}
    (h : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
      S₁ (if σ == σ_old then σ_new else σ) = S₀ σ) :
    absProjShrInputs (GF := GF) γt S₀ ps ⊢
      absProjShrInputs γt S₁ (ps.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) := by
  induction ps with
  | nil => exact .rfl
  | cons p ps ih =>
    cases p with
    | projLoans σ τ R =>
      dsimp only [List.map_cons, LLBCSharp.AbsProj.substSymB, absProjShrInputs]
      have hatom : projShrAtom (GF := GF) γt S₀ σ τ R =
          projShrAtom γt S₁ (if σ == σ_old then σ_new else σ) τ R := by
        simp only [projShrAtom]; rw [h σ τ R List.mem_cons_self]
      rw [hatom]
      exact BI.sep_mono .rfl (ih fun s t r hm => h s t r (List.mem_cons_of_mem _ hm))
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      exact ih fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrOutputs_substSymB {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {σ_new σ_old : LLBCSharp.SymId} {ps : List LLBCSharp.AbsProj}
    (h : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
      S₁ (if σ == σ_old then σ_new else σ) = S₀ σ) :
    absProjShrOutputs (GF := GF) γt S₀ ps ⊢
      absProjShrOutputs γt S₁ (ps.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) := by
  induction ps with
  | nil => exact .rfl
  | cons p ps ih =>
    cases p with
    | projBorrows σ τ R =>
      dsimp only [List.map_cons, LLBCSharp.AbsProj.substSymB, absProjShrOutputs]
      have hatom : projShrAtom (GF := GF) γt S₀ σ τ R =
          projShrAtom γt S₁ (if σ == σ_old then σ_new else σ) τ R := by
        simp only [projShrAtom]; rw [h σ τ R List.mem_cons_self]
      rw [hatom]
      exact BI.sep_mono .rfl (ih fun s t r hm => h s t r (List.mem_cons_of_mem _ hm))
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      exact ih fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)

/-- Atomic mutable give-back projector residual for `σ : τ` projected on regions `R`
    with give-back `DataVal` `hv`, under `S_sym`. -/
def projMutAtom (γt : LLBC.ThreadId) (S_sym : SymCtx) (σ : LLBCSharp.SymId)
    (τ : LLBCSharp.Ty) (R : List LLBCSharp.RegionVar) (hv : DataVal) : IProp GF :=
  match S_sym σ with
  | some r => ProjResMut (GF := GF) γt R τ r.lv hv
  | none => iprop(False)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projMutAtom_congr_symCtx {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty} {R : List LLBCSharp.RegionVar} {hv : DataVal}
    (h : S₁ σ = S₀ σ) :
    projMutAtom (GF := GF) γt S₀ σ τ R hv = projMutAtom γt S₁ σ τ R hv := by
  simp [projMutAtom, h]

/-- Mutable projector input resources matching `projLoans` give-back slots in `projs`. -/
def absProjMutInputs (γt : LLBC.ThreadId) (S_sym : SymCtx) :
    List LLBCSharp.AbsProj → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | .projLoans σ τ R :: ps, hvs =>
      match giveBackDataTy? R τ with
      | some _ =>
          match hvs with
          | hv :: hvs' => iprop(projMutAtom γt S_sym σ τ R hv ∗ absProjMutInputs γt S_sym ps hvs')
          | [] => iprop(False)
      | none => absProjMutInputs γt S_sym ps hvs
  | .projBorrows _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
      absProjMutInputs γt S_sym ps hvs
  | [], _ :: _ => iprop(False)

/-- Mutable projector output resources matching `projBorrows` give-back slots in `projs`. -/
def absProjMutOutputs (γt : LLBC.ThreadId) (S_sym : SymCtx) :
    List LLBCSharp.AbsProj → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | .projBorrows σ τ R :: ps, hvs =>
      match giveBackDataTy? R τ with
      | some _ =>
          match hvs with
          | hv :: hvs' => iprop(projMutAtom γt S_sym σ τ R hv ∗ absProjMutOutputs γt S_sym ps hvs')
          | [] => iprop(False)
      | none => absProjMutOutputs γt S_sym ps hvs
  | .projLoans _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
      absProjMutOutputs γt S_sym ps hvs
  | [], _ :: _ => iprop(False)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutInputs_length {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      absProjMutInputs (GF := GF) γt S_sym ps hvs ⊢
        ⌜hvs.length = (ps.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length⌝
  | [], [] => by iintro _; ipureintro; rfl
  | [], _ :: _ => BI.false_elim
  | .projLoans σ τ R :: ps, hvs => by
    dsimp only [absProjMutInputs, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?]
    cases hgb : giveBackDataTy? R τ with
    | none =>
      simp only [Option.map_none]
      exact absProjMutInputs_length (ps := ps) (hvs := hvs)
    | some dty =>
      simp only [Option.map_some, List.length_cons]
      cases hvs with
      | nil => exact BI.false_elim
      | cons hv hvs' =>
        iintro ⟨_, Htl⟩
        ihave %hl := absProjMutInputs_length (ps := ps) (hvs := hvs') $$ Htl
        ipureintro; simp [hl]
  | .projBorrows _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs => by
    dsimp only [absProjMutInputs, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?]
    exact absProjMutInputs_length (ps := ps) (hvs := hvs)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutOutputs_length {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      absProjMutOutputs (GF := GF) γt S_sym ps hvs ⊢
        ⌜hvs.length = (ps.filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).length⌝
  | [], [] => by iintro _; ipureintro; rfl
  | [], _ :: _ => BI.false_elim
  | .projBorrows σ τ R :: ps, hvs => by
    dsimp only [absProjMutOutputs, List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?]
    cases hgb : giveBackDataTy? R τ with
    | none =>
      simp only [Option.map_none]
      exact absProjMutOutputs_length (ps := ps) (hvs := hvs)
    | some dty =>
      simp only [Option.map_some, List.length_cons]
      cases hvs with
      | nil => exact BI.false_elim
      | cons hv hvs' =>
        iintro ⟨_, Htl⟩
        ihave %hl := absProjMutOutputs_length (ps := ps) (hvs := hvs') $$ Htl
        ipureintro; simp [hl]
  | .projLoans _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs => by
    dsimp only [absProjMutOutputs, List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?]
    exact absProjMutOutputs_length (ps := ps) (hvs := hvs)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutInputs_append {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₀ ps₁ : List LLBCSharp.AbsProj} {hvs₀ hvs₁ : List DataVal},
      hvs₀.length = (ps₀.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length →
      absProjMutInputs (GF := GF) γt S_sym (ps₀ ++ ps₁) (hvs₀ ++ hvs₁) ⊣⊢
        absProjMutInputs γt S_sym ps₀ hvs₀ ∗ absProjMutInputs γt S_sym ps₁ hvs₁
  | [], _, [], _, _ => BI.emp_sep.symm
  | [], _, _ :: _, _, h => by simp at h
  | .projBorrows _ _ _ :: ps₀, ps₁, hvs₀, hvs₁, h
  | .pendingProjLoans _ _ _ :: ps₀, ps₁, hvs₀, hvs₁, h
  | .pendingProjBorrows _ _ _ :: ps₀, ps₁, hvs₀, hvs₁, h
  | .keyPres _ _ _ :: ps₀, ps₁, hvs₀, hvs₁, h =>
    absProjMutInputs_append (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := hvs₀) (hvs₁ := hvs₁) h
  | .projLoans σ τ R :: ps₀, ps₁, hvs₀, hvs₁, h => by
    dsimp only [List.cons_append, absProjMutInputs]
    simp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?] at h
    cases hgb : giveBackDataTy? R τ with
    | none =>
      simp only [hgb, Option.map_none] at h
      exact absProjMutInputs_append (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := hvs₀) (hvs₁ := hvs₁) h
    | some dty =>
      simp only [hgb, Option.map_some, List.length_cons] at h
      cases hvs₀ with
      | nil => simp at h
      | cons hv hvs₀' =>
        simp only [List.cons_append]
        have ih := absProjMutInputs_append (γt := γt) (S_sym := S_sym)
          (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := hvs₀') (hvs₁ := hvs₁) (Nat.succ.inj h)
        exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutOutputs_append {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₀ ps₁ : List LLBCSharp.AbsProj} {hvs₀ hvs₁ : List DataVal},
      hvs₀.length = (ps₀.filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).length →
      absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) (hvs₀ ++ hvs₁) ⊣⊢
        absProjMutOutputs γt S_sym ps₀ hvs₀ ∗ absProjMutOutputs γt S_sym ps₁ hvs₁
  | [], _, [], _, _ => BI.emp_sep.symm
  | [], _, _ :: _, _, h => by simp at h
  | .projLoans _ _ _ :: ps₀, ps₁, hvs₀, hvs₁, h
  | .pendingProjLoans _ _ _ :: ps₀, ps₁, hvs₀, hvs₁, h
  | .pendingProjBorrows _ _ _ :: ps₀, ps₁, hvs₀, hvs₁, h
  | .keyPres _ _ _ :: ps₀, ps₁, hvs₀, hvs₁, h =>
    absProjMutOutputs_append (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := hvs₀) (hvs₁ := hvs₁) h
  | .projBorrows σ τ R :: ps₀, ps₁, hvs₀, hvs₁, h => by
    dsimp only [List.cons_append, absProjMutOutputs]
    simp only [List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?] at h
    cases hgb : giveBackDataTy? R τ with
    | none =>
      simp only [hgb, Option.map_none] at h
      exact absProjMutOutputs_append (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := hvs₀) (hvs₁ := hvs₁) h
    | some dty =>
      simp only [hgb, Option.map_some, List.length_cons] at h
      cases hvs₀ with
      | nil => simp at h
      | cons hv hvs₀' =>
        simp only [List.cons_append]
        have ih := absProjMutOutputs_append (γt := γt) (S_sym := S_sym)
          (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := hvs₀') (hvs₁ := hvs₁) (Nat.succ.inj h)
        exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutInputs_congr_symCtx {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      (∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps → (giveBackDataTy? R τ).isSome = Bool.true →
        S₁ σ = S₀ σ) →
      absProjMutInputs (GF := GF) γt S₀ ps hvs ⊢ absProjMutInputs γt S₁ ps hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ => BI.false_elim
  | .projLoans σ τ R :: ps, hvs, h => by
    dsimp only [absProjMutInputs]
    cases hgb : giveBackDataTy? R τ with
    | none =>
      dsimp only
      exact absProjMutInputs_congr_symCtx (ps := ps) (hvs := hvs)
        fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg
    | some _ =>
      dsimp only
      cases hvs with
      | nil => exact BI.false_elim
      | cons hv hvs' =>
        dsimp only
        rw [projMutAtom_congr_symCtx (h σ τ R List.mem_cons_self (by simp [hgb]))]
        exact BI.sep_mono .rfl
          (absProjMutInputs_congr_symCtx (ps := ps) (hvs := hvs')
            fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg)
  | .projBorrows _ _ _ :: ps, hvs, h | .pendingProjLoans _ _ _ :: ps, hvs, h
  | .pendingProjBorrows _ _ _ :: ps, hvs, h | .keyPres _ _ _ :: ps, hvs, h =>
    absProjMutInputs_congr_symCtx (ps := ps) (hvs := hvs)
      fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutOutputs_congr_symCtx {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      (∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps → (giveBackDataTy? R τ).isSome = Bool.true →
        S₁ σ = S₀ σ) →
      absProjMutOutputs (GF := GF) γt S₀ ps hvs ⊢ absProjMutOutputs γt S₁ ps hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ => BI.false_elim
  | .projBorrows σ τ R :: ps, hvs, h => by
    dsimp only [absProjMutOutputs]
    cases hgb : giveBackDataTy? R τ with
    | none =>
      dsimp only
      exact absProjMutOutputs_congr_symCtx (ps := ps) (hvs := hvs)
        fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg
    | some _ =>
      dsimp only
      cases hvs with
      | nil => exact BI.false_elim
      | cons hv hvs' =>
        dsimp only
        rw [projMutAtom_congr_symCtx (h σ τ R List.mem_cons_self (by simp [hgb]))]
        exact BI.sep_mono .rfl
          (absProjMutOutputs_congr_symCtx (ps := ps) (hvs := hvs')
            fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg)
  | .projLoans _ _ _ :: ps, hvs, h | .pendingProjLoans _ _ _ :: ps, hvs, h
  | .pendingProjBorrows _ _ _ :: ps, hvs, h | .keyPres _ _ _ :: ps, hvs, h =>
    absProjMutOutputs_congr_symCtx (ps := ps) (hvs := hvs)
      fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutInputs_substSymB {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {σ_new σ_old : LLBCSharp.SymId} {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      (∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
        (giveBackDataTy? R τ).isSome = Bool.true →
        S₁ (if σ == σ_old then σ_new else σ) = S₀ σ) →
      absProjMutInputs (GF := GF) γt S₀ ps hvs ⊢
        absProjMutInputs γt S₁ (ps.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) hvs
  | _, _, [], [], _ => .rfl
  | _, _, [], _ :: _, _ => BI.false_elim
  | σ_new, σ_old, .projLoans σ τ R :: ps, hvs, h => by
    rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjMutInputs]
    cases hgb : giveBackDataTy? R τ with
    | none =>
      dsimp only
      exact absProjMutInputs_substSymB (ps := ps) (hvs := hvs)
        fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg
    | some _ =>
      dsimp only
      cases hvs with
      | nil => exact BI.false_elim
      | cons hv hvs' =>
        dsimp only
        have hatom : projMutAtom (GF := GF) γt S₀ σ τ R hv =
            projMutAtom γt S₁ (if σ == σ_old then σ_new else σ) τ R hv := by
          simp only [projMutAtom]; rw [h σ τ R List.mem_cons_self (by simp [hgb])]
        rw [hatom]
        exact BI.sep_mono .rfl
          (absProjMutInputs_substSymB (ps := ps) (hvs := hvs')
            fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg)
  | σ_new, σ_old, .projBorrows _ _ _ :: ps, hvs, h
  | σ_new, σ_old, .pendingProjLoans _ _ _ :: ps, hvs, h
  | σ_new, σ_old, .pendingProjBorrows _ _ _ :: ps, hvs, h
  | σ_new, σ_old, .keyPres _ _ _ :: ps, hvs, h => by
    rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjMutInputs]
    exact absProjMutInputs_substSymB (ps := ps) (hvs := hvs)
      fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutOutputs_substSymB {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {σ_new σ_old : LLBCSharp.SymId} {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      (∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
        (giveBackDataTy? R τ).isSome = Bool.true →
        S₁ (if σ == σ_old then σ_new else σ) = S₀ σ) →
      absProjMutOutputs (GF := GF) γt S₀ ps hvs ⊢
        absProjMutOutputs γt S₁ (ps.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) hvs
  | _, _, [], [], _ => .rfl
  | _, _, [], _ :: _, _ => BI.false_elim
  | σ_new, σ_old, .projBorrows σ τ R :: ps, hvs, h => by
    rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjMutOutputs]
    cases hgb : giveBackDataTy? R τ with
    | none =>
      dsimp only
      exact absProjMutOutputs_substSymB (ps := ps) (hvs := hvs)
        fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg
    | some _ =>
      dsimp only
      cases hvs with
      | nil => exact BI.false_elim
      | cons hv hvs' =>
        dsimp only
        have hatom : projMutAtom (GF := GF) γt S₀ σ τ R hv =
            projMutAtom γt S₁ (if σ == σ_old then σ_new else σ) τ R hv := by
          simp only [projMutAtom]; rw [h σ τ R List.mem_cons_self (by simp [hgb])]
        rw [hatom]
        exact BI.sep_mono .rfl
          (absProjMutOutputs_substSymB (ps := ps) (hvs := hvs')
            fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg)
  | σ_new, σ_old, .projLoans _ _ _ :: ps, hvs, h
  | σ_new, σ_old, .pendingProjLoans _ _ _ :: ps, hvs, h
  | σ_new, σ_old, .pendingProjBorrows _ _ _ :: ps, hvs, h
  | σ_new, σ_old, .keyPres _ _ _ :: ps, hvs, h => by
    rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjMutOutputs]
    exact absProjMutOutputs_substSymB (ps := ps) (hvs := hvs)
      fun s t r hm hg => h s t r (List.mem_cons.mpr (.inr hm)) hg

/-- Look up a `keyPres ℓ σ_old τ` projector entry in `projs`. -/
def absProjKeyPresFor? (ℓ : LLBCSharp.Loan) : List LLBCSharp.AbsProj → Option (LLBCSharp.SymId × LLBCSharp.Ty)
  | [] => none
  | .keyPres ℓ' σ_old τ :: rest =>
      if ℓ' == ℓ then some (σ_old, τ) else absProjKeyPresFor? ℓ rest
  | _ :: rest => absProjKeyPresFor? ℓ rest

theorem absProjKeyPresFor?_mem {ℓ : LLBCSharp.Loan} {σ_old : LLBCSharp.SymId} {τ : LLBCSharp.Ty} :
    ∀ {projs : List LLBCSharp.AbsProj},
      absProjKeyPresFor? ℓ projs = some (σ_old, τ) →
      LLBCSharp.AbsProj.keyPres ℓ σ_old τ ∈ projs
  | [], h => by simp [absProjKeyPresFor?] at h
  | .keyPres ℓ' σ' τ' :: rest, h => by
    dsimp only [absProjKeyPresFor?] at h
    split at h
    · rename_i heq
      have hℓ : ℓ' = ℓ := beq_iff_eq.mp heq
      cases h; subst hℓ; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (absProjKeyPresFor?_mem h)
  | .projLoans _ _ _ :: rest, h | .projBorrows _ _ _ :: rest, h
  | .pendingProjLoans _ _ _ :: rest, h | .pendingProjBorrows _ _ _ :: rest, h =>
    List.mem_cons_of_mem _ (absProjKeyPresFor?_mem h)

theorem absProjKeyPresFor?_eq_none_of_noKeyPres {ℓ : LLBCSharp.Loan}
    {projs : List LLBCSharp.AbsProj}
    (h : ∀ ℓ' σ' τ', LLBCSharp.AbsProj.keyPres ℓ' σ' τ' ∈ projs → ℓ' ≠ ℓ) :
    absProjKeyPresFor? ℓ projs = none := by
  induction projs with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | keyPres ℓ' σ' τ' =>
      dsimp only [absProjKeyPresFor?]
      have hne : (ℓ' == ℓ) = Bool.false :=
        beq_false_of_ne (h ℓ' σ' τ' List.mem_cons_self)
      rw [hne]
      exact ih fun a b c hm => h a b c (List.mem_cons_of_mem _ hm)
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact ih fun a b c hm => h a b c (List.mem_cons_of_mem _ hm)

theorem absProjKeyPresFor?_substSymB (σ_new σ_old : LLBCSharp.SymId) :
    ∀ (ℓ : LLBCSharp.Loan) (ps : List LLBCSharp.AbsProj),
      absProjKeyPresFor? ℓ (ps.map (LLBCSharp.AbsProj.substSymB σ_new σ_old)) =
        (absProjKeyPresFor? ℓ ps).map (fun p => (if p.1 == σ_old then σ_new else p.1, p.2))
  | _, [] => rfl
  | ℓ, .keyPres ℓ' σ' τ' :: rest => by
    rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjKeyPresFor?]
    by_cases hℓ : ℓ' = ℓ
    · simp [beq_iff_eq.mpr hℓ]
    · simp [beq_false_of_ne hℓ, absProjKeyPresFor?_substSymB σ_new σ_old ℓ rest]
  | ℓ, .projLoans _ _ _ :: rest | ℓ, .projBorrows _ _ _ :: rest
  | ℓ, .pendingProjLoans _ _ _ :: rest | ℓ, .pendingProjBorrows _ _ _ :: rest => by
    rw [List.map_cons]; dsimp only [LLBCSharp.AbsProj.substSymB, absProjKeyPresFor?]
    exact absProjKeyPresFor?_substSymB σ_new σ_old ℓ rest

/-- Mutable-borrow outputs matching `regionAbsBorrowMutTys A` and `retHVs.take A.numBorrowsMut`,
    upgrading slots paired with `keyPres ℓ σ_old τ_kp ∈ projs` to carry `symRawShrTokBag`
    and `KeyPresMatch` alongside `(L ℓ ↦mut[γt] v_out_llbc)`. -/
def absMutBorrowOutputsWithKP (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan)
    (S_sym : SymCtx) (projs : List LLBCSharp.AbsProj) :
    List (LLBCSharp.Loan × LLBCSharp.Ty) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | (ℓ, τ) :: rest, hv :: hvs =>
      match absProjKeyPresFor? ℓ projs with
      | some (σ_old, τ_kp) =>
          iprop((∃ (v_out_llbc : LLBC.Val) (shr_new : ShrList),
            (L ℓ ↦mut[γt] v_out_llbc) ∗
            symRawShrTokBag γt shr_new ∗
            ⌜SymTyMatchesOwn τ_kp v_out_llbc hv ∧
             SymShrTokMatch shr_new (symShrLeaves τ_kp v_out_llbc hv) ∧
             (match S_sym σ_old with
              | some r_old =>
                  KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                    τ_kp r_old.lv r_old.shrOrig v_out_llbc shr_new
              | none => False)⌝) ∗
            absMutBorrowOutputsWithKP γt L S_sym projs rest hvs)
      | none =>
          iprop((∃ (v_out_llbc : LLBC.Val),
            (L ℓ ↦mut[γt] v_out_llbc) ∗
            ⌜OwnPlainValTy τ v_out_llbc hv⌝) ∗
            absMutBorrowOutputsWithKP γt L S_sym projs rest hvs)
  | _, _ => iprop(False)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutBorrowOutputsWithKP_eq_of_noKeyPres {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S_sym : SymCtx} {projs : List LLBCSharp.AbsProj} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, absProjKeyPresFor? p.1 projs = none) →
      absMutBorrowOutputsWithKP (GF := GF) γt L S_sym projs slots hvs =
        absMutBorrowOutputs γt L slots hvs
  | [], [], _ => rfl
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsWithKP, absMutBorrowOutputs]
    rw [h (ℓ, τ) List.mem_cons_self]
    rw [absMutBorrowOutputsWithKP_eq_of_noKeyPres (slots := rest) (hvs := hvs)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutBorrowOutputsWithKP_congr_loanMap {γt : LLBC.ThreadId}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S_sym : SymCtx} {projs : List LLBCSharp.AbsProj} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, L' p.1 = L p.1) →
      absMutBorrowOutputsWithKP (GF := GF) γt L S_sym projs slots hvs ⊢
        absMutBorrowOutputsWithKP γt L' S_sym projs slots hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsWithKP]
    have hhd : L' ℓ = L ℓ := h (ℓ, τ) List.mem_cons_self
    have htl := absMutBorrowOutputsWithKP_congr_loanMap (γt := γt) (S_sym := S_sym)
      (projs := projs) (slots := rest) (hvs := hvs) (fun p hp => h p (List.mem_cons_of_mem _ hp))
    cases absProjKeyPresFor? ℓ projs with
    | none =>
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · icases Hhd with ⟨%v_out, Hpt, %Hp⟩
        iexists v_out; rw [hhd]; iframe Hpt; ipureintro; exact Hp
      · iapply htl; iexact Htl
    | some _ =>
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · icases Hhd with ⟨%v_out, %shr_new, Hpt, Hbag, %Hp⟩
        iexists v_out, shr_new; rw [hhd]; iframe Hpt Hbag; ipureintro; exact Hp
      · iapply htl; iexact Htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutBorrowOutputsWithKP_congr_symCtx {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : SymCtx} {projs : List LLBCSharp.AbsProj} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ ℓ σ_old τ_kp, LLBCSharp.AbsProj.keyPres ℓ σ_old τ_kp ∈ projs → S₁ σ_old = S₀ σ_old) →
      absMutBorrowOutputsWithKP (GF := GF) γt L S₀ projs slots hvs ⊢
        absMutBorrowOutputsWithKP γt L S₁ projs slots hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsWithKP]
    have htl := absMutBorrowOutputsWithKP_congr_symCtx (γt := γt) (L := L)
      (projs := projs) (slots := rest) (hvs := hvs) h
    cases hkp : absProjKeyPresFor? ℓ projs with
    | none => dsimp only; exact BI.sep_mono .rfl htl
    | some pair =>
      obtain ⟨σ_old, τ_kp⟩ := pair
      dsimp only
      rw [h ℓ σ_old τ_kp (absProjKeyPresFor?_mem hkp)]
      exact BI.sep_mono .rfl htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutBorrowOutputsWithKP_congr_projs {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S_sym : SymCtx} {projs₀ projs₁ : List LLBCSharp.AbsProj} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, absProjKeyPresFor? p.1 projs₁ = absProjKeyPresFor? p.1 projs₀) →
      absMutBorrowOutputsWithKP (GF := GF) γt L S_sym projs₀ slots hvs =
        absMutBorrowOutputsWithKP γt L S_sym projs₁ slots hvs
  | [], [], _ => rfl
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsWithKP]
    rw [h (ℓ, τ) List.mem_cons_self]
    rw [absMutBorrowOutputsWithKP_congr_projs (slots := rest) (hvs := hvs)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutInputs_emp_of_nil_slots {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List LLBCSharp.AbsProj},
      ps.filterMap LLBCSharp.AbsProj.projLoansSlotData? = [] →
      (emp : IProp GF) ⊢ absProjMutInputs γt S_sym ps []
  | [], _ => .rfl
  | .projBorrows _ _ _ :: ps, h | .pendingProjLoans _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h | .keyPres _ _ _ :: ps, h =>
    absProjMutInputs_emp_of_nil_slots (ps := ps) h
  | .projLoans σ τ R :: ps, h => by
    dsimp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?] at h
    cases hgb : giveBackDataTy? R τ with
    | none =>
      dsimp only [absProjMutInputs]; rw [hgb]
      exact absProjMutInputs_emp_of_nil_slots (ps := ps) (by simpa [hgb] using h)
    | some _ => simp [hgb] at h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrOutputs_emp_of_noProjBorrows {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List LLBCSharp.AbsProj},
      (∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps → False) →
      (emp : IProp GF) ⊢ absProjShrOutputs γt S_sym ps
  | [], _ => .rfl
  | .projLoans _ _ _ :: ps, h | .pendingProjLoans _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h | .keyPres _ _ _ :: ps, h =>
    absProjShrOutputs_emp_of_noProjBorrows (ps := ps) (fun a b c hm => h a b c (List.mem_cons_of_mem _ hm))
  | .projBorrows σ τ R :: _, h => False.elim (h σ τ R List.mem_cons_self)

theorem RegionAbs.numInSlots_eq (A : RegionAbs) :
    A.numInSlots = A.numLoansMut + (A.projs.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length := by
  simp only [LLBCSharp.RegionAbs.numInSlots, LLBCSharp.RegionAbs.inSlotData_length,
    LLBCSharp.RegionAbs.numLoansMut, LLBCSharp.RegionAbs.projLoansData]

theorem RegionAbs.numOutSlots_eq (A : RegionAbs) :
    A.numOutSlots = A.numBorrowsMut + (A.projs.filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).length := by
  simp only [LLBCSharp.RegionAbs.numOutSlots, LLBCSharp.RegionAbs.outSlotData_length,
    LLBCSharp.RegionAbs.numBorrowsMut, LLBCSharp.RegionAbs.projBorrowsData]

/-- Semantic interpretation of a region abstraction `A` and its ITree backward closure `v_back`,
    separating the pure-shared release specification (shared-loan inputs + `absProjShrInputs` +
    `projShrHeld` ==∗ outgoing shared-borrow tokens + `absProjShrOutputs`) from the full Iris view
    shift consuming `wpMWith M Φ_panic (v_back loanHVs) Ψ`, mutable-loan inputs (`absMutLoanInputs`),
    mutable projector inputs (`absProjMutInputs`), parked projector resources (`projShrHeld`,
    `projMutHeld`), active shared-loan tokens (`shrTokBag γt L S q_req`), frozen shared-loan tokens
    (`rawShrTokBag γt rawHeld`), and shared projector inputs (`absProjShrInputs`) to produce
    key-preserving mutable-borrow outputs (`absMutBorrowOutputsWithKP`), mutable projector outputs
    (`absProjMutOutputs`), outgoing shared-borrow tokens (`shrTokBag γt L S f_out`), and shared
    projector outputs (`absProjShrOutputs`) — completely `LLBCThread`-free (`|={M}=>`). -/
def InterpAbs (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (A : RegionAbs) (v_back : BackClosure Eff)
    (q_req : FracMap) (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (projShrHeld projMutHeld : IProp GF) (f_out : FracMap) : IProp GF :=
  iprop(
    ⌜∀ ℓ, (f_out ℓ).isSome = A.containsBorrowShrRes ℓ⌝ ∗
    ((⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S q_req ls_in -∗
        rawShrTokBag γt rawHeld -∗
        projShrHeld -∗
        absProjShrInputs γt S_sym A.projs ={M}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym A.projs) ∧
     (∀ (loanHVs : List DataVal) (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF)
        (ls_in : List LLBCSharp.Loan),
        ⌜loanHVs.length = A.numInSlots ∧
          ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        LeanDev.ITree.Iris.wpMWith (E := Eff) M Φ_panic (v_back loanHVs) Ψ -∗
        absMutLoanInputs γt L (regionAbsLoanMutTys A) (loanHVs.take A.numLoansMut) -∗
        absProjMutInputs γt S_sym A.projs (loanHVs.drop A.numLoansMut) -∗
        projMutHeld -∗
        shrTokBag γt L S q_req ls_in -∗
        rawShrTokBag γt rawHeld -∗
        projShrHeld -∗
        absProjShrInputs γt S_sym A.projs ={M}=∗
          ∃ (retHVs : List DataVal) (ls_out : List LLBCSharp.Loan),
            ⌜retHVs.length = A.numOutSlots ∧
              ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            Ψ retHVs ∗
            absMutBorrowOutputsWithKP γt L S_sym A.projs (regionAbsBorrowMutTys A)
              (retHVs.take A.numBorrowsMut) ∗
            absProjMutOutputs γt S_sym A.projs (retHVs.drop A.numBorrowsMut) ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym A.projs)))

/-- Construct `InterpAbs` from the deterministic existential shape where `v_back loanHVs`
    evaluates purely to `retHVs` without preconditions. -/
theorem InterpAbs.of_det {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    (hfout : ∀ ℓ, (f_out ℓ).isSome = A.containsBorrowShrRes ℓ)
    (hshr_rel : (A.numInSlots = 0 ∧ ((emp : IProp GF) ⊢ projMutHeld)) ∨
      (f_out = FracMap.empty ∧ ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ A.projs → False)) :
    iprop(∀ (loanHVs : List DataVal),
      ⌜loanHVs.length = A.numInSlots⌝ -∗
      ∃ (retHVs : List DataVal),
        ⌜retHVs.length = A.numOutSlots ∧
          ∀ (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF),
            LeanDev.ITree.Iris.wpMWith (E := Eff) M Φ_panic (v_back loanHVs) Ψ =
              iprop(|={M}=> Ψ retHVs)⌝ ∗
        (∀ (ls_in : List LLBCSharp.Loan),
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ -∗
          absMutLoanInputs γt L (regionAbsLoanMutTys A) (loanHVs.take A.numLoansMut) -∗
          absProjMutInputs γt S_sym A.projs (loanHVs.drop A.numLoansMut) -∗
          projMutHeld -∗
          shrTokBag γt L S q_req ls_in -∗
          rawShrTokBag γt rawHeld -∗
          projShrHeld -∗
          absProjShrInputs γt S_sym A.projs ={M}=∗
            ∃ (ls_out : List LLBCSharp.Loan),
              ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
              absMutBorrowOutputsWithKP γt L S_sym A.projs (regionAbsBorrowMutTys A)
                (retHVs.take A.numBorrowsMut) ∗
              absProjMutOutputs γt S_sym A.projs (retHVs.drop A.numBorrowsMut) ∗
              shrTokBag γt L S f_out ls_out ∗
              absProjShrOutputs γt S_sym A.projs)) ⊢@{IProp GF}
      InterpAbs γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out := by
  dsimp only [InterpAbs]
  iintro Hfun
  isplitl []; · ipureintro; exact hfout
  isplit
  · iintro _ %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw Hpsh Hpsi
    rcases hshr_rel with ⟨hni, Hpm⟩ | ⟨hf_emp, hnoPB⟩
    · have hni' := hni; rw [RegionAbs.numInSlots_eq] at hni'
      have hnl : A.numLoansMut = 0 := Nat.eq_zero_of_add_eq_zero_right hni'
      have hpl : (A.projs.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length = 0 :=
        Nat.eq_zero_of_add_eq_zero_left hni'
      have hslots : regionAbsLoanMutTys A = [] :=
        List.eq_nil_of_length_eq_zero ((regionAbsLoanMutTys_length A).trans hnl)
      have hpslots : A.projs.filterMap LLBCSharp.AbsProj.projLoansSlotData? = [] :=
        List.eq_nil_of_length_eq_zero hpl
      icases Hfun $$ %([] : List DataVal) %hni.symm with ⟨%retHVs, _, Hvs⟩
      ihave Hmut : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A) (([] : List DataVal).take A.numLoansMut) $$ []
      · rw [List.take_nil, hslots]; dsimp only [absMutLoanInputs]; ipureintro; trivial
      ihave Hpmut : absProjMutInputs (GF := GF) γt S_sym A.projs (([] : List DataVal).drop A.numLoansMut) $$ []
      · rw [List.drop_nil]; iapply (absProjMutInputs_emp_of_nil_slots hpslots); ipureintro; trivial
      ihave Hpm_tok : projMutHeld $$ []
      · iapply Hpm; ipureintro; trivial
      imod Hvs $$ %ls_in %⟨hnodup, hcov⟩ Hmut Hpmut Hpm_tok Hshr Hraw Hpsh Hpsi with
        ⟨%ls_out, %hls_out, _, _, Hshr_out, Hpso⟩
      imodintro
      iexists ls_out
      isplitl []; · ipureintro; exact hls_out
      iframe Hshr_out Hpso
    · rw [hf_emp]
      imodintro
      iexists []
      isplitl []
      · ipureintro; exact ⟨List.nodup_nil, fun ℓ hs => by simp [FracMap.empty] at hs⟩
      · isplitl []
        · iapply shrTokBag_empty
        · iapply (absProjShrOutputs_emp_of_noProjBorrows hnoPB); ipureintro; trivial
  · iintro %loanHVs %Φ_panic %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩ Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi
    icases Hfun $$ %loanHVs %hlen with ⟨%retHVs, ⟨%hlen_ret, %hwp⟩, Hvs⟩
    irevert Hwp; rw [hwp Φ_panic Ψ]; iintro Hwp
    imod Hwp with HΨ
    imod Hvs $$ %ls_in %⟨hnodup, hcov⟩ Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi with
      ⟨%ls_out, %hls_out, Hout, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact ⟨hlen_ret, hls_out⟩
    iframe HΨ Hout Hpout Hshr_out Hpso

/-- Convenience specialization of `InterpAbs.of_det` when `A.projs = []`, `projShrHeld = emp`,
    and `projMutHeld = emp` (Stage 0 compatibility shape). -/
theorem InterpAbs.of_det_noProjs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {f_out : FracMap}
    (hprojs : A.projs = [])
    (hfout : ∀ ℓ, (f_out ℓ).isSome = A.containsBorrowShrRes ℓ)
    (hshr_rel : A.numLoansMut = 0 ∨ f_out = FracMap.empty) :
    iprop(∀ (loanHVs : List DataVal),
      ⌜loanHVs.length = A.numLoansMut⌝ -∗
      ∃ (retHVs : List DataVal),
        ⌜retHVs.length = A.numBorrowsMut ∧
          ∀ (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF),
            LeanDev.ITree.Iris.wpMWith (E := Eff) M Φ_panic (v_back loanHVs) Ψ =
              iprop(|={M}=> Ψ retHVs)⌝ ∗
        (∀ (ls_in : List LLBCSharp.Loan),
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ -∗
          absMutLoanInputs γt L (regionAbsLoanMutTys A) loanHVs -∗
          shrTokBag γt L S q_req ls_in -∗
          rawShrTokBag γt rawHeld ={M}=∗
            ∃ (ls_out : List LLBCSharp.Loan),
              ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
              absMutBorrowOutputs γt L (regionAbsBorrowMutTys A) retHVs ∗
              shrTokBag γt L S f_out ls_out)) ⊢@{IProp GF}
      InterpAbs γt M L S S_sym A v_back q_req rawHeld iprop(emp) iprop(emp) f_out := by
  have hnin : A.numInSlots = A.numLoansMut := by
    simp [RegionAbs.numInSlots_eq, hprojs]
  have hnout : A.numOutSlots = A.numBorrowsMut := by
    simp [RegionAbs.numOutSlots_eq, hprojs]
  have hshr_rel' :
      (A.numInSlots = 0 ∧ ((emp : IProp GF) ⊢ iprop(emp))) ∨
      (f_out = FracMap.empty ∧ ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ A.projs → False) := by
    rcases hshr_rel with h0 | h1
    · exact .inl ⟨by rw [hnin, h0], .rfl⟩
    · exact .inr ⟨h1, fun σ τ R hm => by rw [hprojs] at hm; cases hm⟩
  refine .trans ?_ (InterpAbs.of_det (S_sym := S_sym) hfout hshr_rel')
  iintro Hfun %loanHVs %hlen
  rw [hnin] at hlen
  icases Hfun $$ %loanHVs %hlen with ⟨%retHVs, ⟨%hlen_ret, %hwp⟩, Hvs⟩
  iexists retHVs
  isplitl []; · ipureintro; exact ⟨by rw [hnout]; exact hlen_ret, hwp⟩
  iintro %ls_in %hcov Hmut Hpmut _ Hshr Hraw _ _
  have htake_in : loanHVs.take A.numLoansMut = loanHVs := List.take_of_length_le (Nat.le_of_eq hlen)
  have htake_out : retHVs.take A.numBorrowsMut = retHVs := List.take_of_length_le (Nat.le_of_eq hlen_ret)
  have hdrop_out : retHVs.drop A.numBorrowsMut = [] := List.drop_of_length_le (Nat.le_of_eq hlen_ret)
  irevert Hmut; rw [htake_in]; iintro Hmut
  imod Hvs $$ %ls_in %hcov Hmut Hshr Hraw with ⟨%ls_out, %hls_out, Hout, Hshr_out⟩
  imodintro
  iexists ls_out
  isplitl []; · ipureintro; exact hls_out
  rw [hprojs, htake_out, hdrop_out]
  rw [absMutBorrowOutputsWithKP_eq_of_noKeyPres (fun _ _ => rfl)]
  isplitl [Hout]; · iexact Hout
  isplitl []; · dsimp only [absProjMutOutputs]; ipureintro; trivial
  isplitl [Hshr_out]; · iexact Hshr_out
  · dsimp only [absProjShrOutputs]; ipureintro; trivial

/-- Ownership entry for an active region abstraction `A ∈ Ω.abs`, pairing `ρ.getBack A.absId`,
    `rawShrTokBag γt rawHeld` (already-ended shared-loan tokens), and parked projector resources
    `projShrHeld` / `projMutHeld` with `InterpAbs`, together with persistent address agreement of
    the nested shared loans of `A.vals`. -/
def OwnAbsEntry (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (ρ : SemEnv Eff)
    (q_req f_out : FracMap) (A : RegionAbs) : IProp GF :=
  iprop(TriplesAddrAgree L S (NestedShrTriple A.vals) ∗
    ∃ (v_back : BackClosure Eff) (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val))
      (projShrHeld projMutHeld : IProp GF),
    ⌜ρ.getBack A.absId = some v_back ∧
     (∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true)⌝ ∗
    rawShrTokBag γt rawHeld ∗
    projShrHeld ∗
    projMutHeld ∗
    InterpAbs γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out)

/-- Ownership over the list of active region abstractions `Ω.abs`. -/
def OwnAbsList (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (ρ : SemEnv Eff)
    (fracsReq fracsOut : AbsId → FracMap) (abs : List RegionAbs) : IProp GF :=
  [∗list] A ∈ abs, OwnAbsEntry γt M L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A

theorem valContainsBorrowShrRes_eq (ℓ : LLBCSharp.Loan) (v : LLBCSharp.Val) :
    valContainsBorrowShrRes ℓ v = v.containsBorrowShrRes ℓ := by
  induction v <;> simp [valContainsBorrowShrRes, LLBCSharp.Val.containsBorrowShrRes, BEq.beq, eq_comm, *]

theorem regionAbs_containsLoan_of_containsBorrowShrRes {A : RegionAbs} {ℓ : LLBCSharp.Loan}
    (h : A.containsBorrowShrRes ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_eq_true] at h
  obtain ⟨v, hv, hb⟩ := h
  rw [← valContainsBorrowShrRes_eq] at hb
  simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
    Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨v, hv, valContainsLoan_of_containsBorrowShrRes hb⟩

theorem activeLoanMutTys_containsLoan {v : LLBCSharp.Val} {p : LLBCSharp.Loan × LLBCSharp.Ty}
    (hp : p ∈ activeLoanMutTys v) : v.containsLoan p.1 = Bool.true := by
  induction v <;> simp_all [activeLoanMutTys, LLBCSharp.Val.containsLoan]
  all_goals exact hp.imp ‹_› ‹_›

theorem activeBorrowMutTys_containsLoan {v : LLBCSharp.Val} {p : LLBCSharp.Loan × LLBCSharp.Ty}
    (hp : p ∈ activeBorrowMutTys v) : v.containsLoan p.1 = Bool.true := by
  induction v <;> simp_all [activeBorrowMutTys, LLBCSharp.Val.containsLoan]
  all_goals exact hp.imp ‹_› ‹_›

theorem mem_regionAbsLoanMutTys_containsLoan {A : RegionAbs} {p : LLBCSharp.Loan × LLBCSharp.Ty}
    (hp : p ∈ regionAbsLoanMutTys A) : A.containsLoan p.1 = Bool.true := by
  simp only [regionAbsLoanMutTys, List.mem_flatMap] at hp
  obtain ⟨v, hv, hpv⟩ := hp
  simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
    Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨v, hv, activeLoanMutTys_containsLoan hpv⟩

theorem mem_regionAbsBorrowMutTys_containsLoan {A : RegionAbs} {p : LLBCSharp.Loan × LLBCSharp.Ty}
    (hp : p ∈ regionAbsBorrowMutTys A) : A.containsLoan p.1 = Bool.true := by
  simp only [regionAbsBorrowMutTys, List.mem_flatMap] at hp
  obtain ⟨v, hv, hpv⟩ := hp
  simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
    Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨v, hv, activeBorrowMutTys_containsLoan hpv⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutLoanInputs_congr_loanMap {γt : LLBC.ThreadId} {L L' : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, L' p.1 = L p.1) →
      absMutLoanInputs (GF := GF) γt L slots hvs ⊢ absMutLoanInputs γt L' slots hvs
  | [], [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutLoanInputs]
    have hhd : L' ℓ = L ℓ := h (ℓ, τ) List.mem_cons_self
    have htl := absMutLoanInputs_congr_loanMap (γt := γt) (slots := rest) (hvs := hvs)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · icases Hhd with ⟨%v_in, Hpt, %Hp⟩
      iexists v_in; rw [hhd]; iframe Hpt; ipureintro; exact Hp
    · iapply htl; iexact Htl
  | _ :: _, [], _ | [], _ :: _, _ => .rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutBorrowOutputs_congr_loanMap {γt : LLBC.ThreadId} {L L' : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, L' p.1 = L p.1) →
      absMutBorrowOutputs (GF := GF) γt L slots hvs ⊢ absMutBorrowOutputs γt L' slots hvs
  | [], [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputs]
    have hhd : L' ℓ = L ℓ := h (ℓ, τ) List.mem_cons_self
    have htl := absMutBorrowOutputs_congr_loanMap (γt := γt) (slots := rest) (hvs := hvs)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · icases Hhd with ⟨%v_out, Hpt, %Hp⟩
      iexists v_out; rw [hhd]; iframe Hpt; ipureintro; exact Hp
    · iapply htl; iexact Htl
  | _ :: _, [], _ | [], _ :: _, _ => .rfl

theorem InterpAbs.congr_loanMap {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    (hL : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hq : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L' S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out := by
  dsimp only [InterpAbs]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw Hpsh Hpsi
    have Hshr' : shrTokBag (GF := GF) γt L' S q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        hL ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hrel $$ %hp %ls_in %⟨hnodup, hcov⟩ Hshr0 Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        (hL ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    isplitl [Hshr_out]; · iapply Hshrout'; iexact Hshr_out
    · iexact Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩ Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi
    have Hmut' : absMutLoanInputs (GF := GF) γt L' (regionAbsLoanMutTys A) (loanHVs.take A.numLoansMut) ⊢
        absMutLoanInputs γt L (regionAbsLoanMutTys A) (loanHVs.take A.numLoansMut) :=
      absMutLoanInputs_congr_loanMap fun p hp =>
        (hL p.1 (mem_regionAbsLoanMutTys_containsLoan hp)).symm
    have Hshr' : shrTokBag (GF := GF) γt L' S q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        hL ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hmut0 := Hmut' $$ Hmut
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %⟨hlen, hnodup, hcov⟩ Hwp Hmut0 Hpmut Hpm Hshr0 Hraw Hpsh Hpsi with
      ⟨%retHVs, %ls_out, ⟨%hret, %hnodup_out, %hcov_out⟩, HΨ, Hout, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact ⟨hret, hnodup_out, hcov_out⟩
    have Hout' : absMutBorrowOutputsWithKP (GF := GF) γt L S_sym A.projs (regionAbsBorrowMutTys A)
          (retHVs.take A.numBorrowsMut) ⊢
        absMutBorrowOutputsWithKP γt L' S_sym A.projs (regionAbsBorrowMutTys A)
          (retHVs.take A.numBorrowsMut) :=
      absMutBorrowOutputsWithKP_congr_loanMap fun p hp =>
        hL p.1 (mem_regionAbsBorrowMutTys_containsLoan hp)
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        (hL ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe HΨ Hpout Hpso
    isplitl [Hout]; · iapply Hout'; iexact Hout
    · iapply Hshrout'; iexact Hshr_out

theorem InterpAbs.congr_shrCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    (hS : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hq : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S' S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out := by
  dsimp only [InterpAbs]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw Hpsh Hpsi
    have Hshr' : shrTokBag (GF := GF) γt L S' q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        hS ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hrel $$ %hp %ls_in %⟨hnodup, hcov⟩ Hshr0 Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    isplitl [Hshr_out]; · iapply Hshrout'; iexact Hshr_out
    · iexact Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩ Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi
    have Hshr' : shrTokBag (GF := GF) γt L S' q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        hS ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %⟨hlen, hnodup, hcov⟩ Hwp Hmut Hpmut Hpm Hshr0 Hraw Hpsh Hpsi with
      ⟨%retHVs, %ls_out, ⟨%hret, %hnodup_out, %hcov_out⟩, HΨ, Hout, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact ⟨hret, hnodup_out, hcov_out⟩
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe HΨ Hout Hpout Hpso
    iapply Hshrout'; iexact Hshr_out

theorem InterpAbs.congr_abs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {A A' : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hprojs : A'.projs = A.projs := by rfl) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym A' v_back q_req rawHeld projShrHeld projMutHeld f_out := by
  have hmut_len : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', hmut, regionAbsLoanMutTys_length A]
  have hbor_len : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor, regionAbsBorrowMutTys_length A]
  have hnin : A'.numInSlots = A.numInSlots := by
    simp only [RegionAbs.numInSlots_eq, hmut_len, hprojs]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, hbor_len, hprojs]
  dsimp only [InterpAbs]
  rw [hmut, hbor, hmut_len, hbor_len, hnin, hnout, hprojs]
  iintro ⟨%hfout, Hboth⟩
  isplitl []
  · ipureintro; exact fun ℓ => by rw [hfout, hbshr]
  · iexact Hboth

theorem InterpAbs.move_req_to_rawHeld {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {A A' : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    {ℓ : LLBCSharp.Loan} {q : ShrFrac} {u_pl : LLBC.Val} {hv_s : DataVal}
    (hS : S ℓ = some (u_pl, hv_s))
    (hqℓ : q_req ℓ = some q)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ')
    (hprojs : A'.projs = A.projs := by rfl) :
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then none else q_req ℓ'
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym A' v_back q_req' ((L ℓ, q, u_pl) :: rawHeld) projShrHeld projMutHeld f_out := by
  intro q_req'
  have hadd : q_req = FracMap.add (FracMap.single ℓ q) q_req' := by
    funext ℓ'; by_cases h : ℓ' = ℓ
    · subst h; simp [q_req', hqℓ, optQpAdd]
    · simp [q_req', h]
  iintro Hinterp
  ihave Hinterp' := InterpAbs.congr_abs (GF := GF) hmut hbor hbshr hprojs $$ Hinterp
  dsimp only [InterpAbs]
  icases Hinterp' with ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  have hmerge_step : ∀ (ls_in' : List LLBCSharp.Loan),
      ls_in'.Nodup → (∀ ℓ', (q_req' ℓ').isSome = Bool.true → ℓ' ∈ ls_in') →
      (shrTokBag (GF := GF) γt L S q_req' ls_in' ∗ rawShrTokBag γt ((L ℓ, q, u_pl) :: rawHeld)) ⊢
        ⌜(ℓ :: ls_in'.erase ℓ).Nodup ∧
          (∀ ℓ', (q_req ℓ').isSome = Bool.true → ℓ' ∈ ℓ :: ls_in'.erase ℓ)⌝ ∗
        shrTokBag γt L S q_req (ℓ :: ls_in'.erase ℓ) ∗ rawShrTokBag γt rawHeld := by
    intro ls_in' hnodup' hcov'
    have hnodup : (ℓ :: ls_in'.erase ℓ).Nodup := by
      by_cases hmem : ℓ ∈ ls_in'
      · exact (List.perm_cons_erase hmem).nodup_iff.mp hnodup'
      · exact List.nodup_cons.mpr ⟨fun hin => hmem (List.mem_of_mem_erase hin), hnodup'.erase ℓ⟩
    have hcov : ∀ ℓ', (q_req ℓ').isSome = Bool.true → ℓ' ∈ ℓ :: ls_in'.erase ℓ := by
      intro ℓ' hs
      by_cases h : ℓ' = ℓ
      · subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne h).mpr (hcov' ℓ' (by simpa [q_req', h] using hs)))
    have Hsngl : shrTokBag (GF := GF) γt L S (FracMap.single ℓ q) [ℓ] ⊢
        shrTokBag γt L S (FracMap.single ℓ q) (ℓ :: ls_in'.erase ℓ) :=
      (shrTokBag_relist (L := L) (S := S) (f := FracMap.single ℓ q)
        (by simp : ([ℓ] : List LLBCSharp.Loan).Nodup) hnodup
        (fun ℓ' hs => by simp only [FracMap.isSome_single, beq_iff_eq] at hs; subst hs; exact List.mem_cons_self)
        (fun ℓ' hs => by simp only [FracMap.isSome_single, beq_iff_eq] at hs; subst hs; exact List.mem_cons_self)).1
    have Hrest : shrTokBag (GF := GF) γt L S q_req' ls_in' ⊢
        shrTokBag γt L S q_req' (ℓ :: ls_in'.erase ℓ) :=
      (shrTokBag_relist (L := L) (S := S) (f := q_req') hnodup' hnodup
        hcov'
        (fun ℓ' hs => by
          have hne : ℓ' ≠ ℓ := fun h => by subst h; simp [q_req'] at hs
          exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hne).mpr (hcov' ℓ' hs)))).1
    dsimp only [rawShrTokBag, rawShrTok]
    iintro ⟨Hshr', ⟨%a_pl, Hshr_tok, #Haddr_tok⟩, Hraw⟩
    ihave Hsngl_tok : shrTokBag (GF := GF) γt L S (FracMap.single ℓ q) [ℓ] $$ [Hshr_tok Haddr_tok]
    · dsimp only [shrTokBag, optShrTok]
      isplitl [Hshr_tok Haddr_tok]
      · simp only [FracMap.single_apply, beq_self_eq_true, ↓reduceIte]
        iexists a_pl, u_pl, hv_s; iframe Hshr_tok Haddr_tok; ipureintro; exact hS
      · ipureintro; trivial
    ihave Hs1 := Hsngl $$ Hsngl_tok
    ihave Hs2 := Hrest $$ Hshr'
    have Hadd_tok := (shrTokBag_add (GF := GF) γt L S (FracMap.single ℓ q) q_req' (ℓ :: ls_in'.erase ℓ)).mpr
    ihave Hshr : shrTokBag (GF := GF) γt L S q_req (ℓ :: ls_in'.erase ℓ) $$ [Hs1 Hs2]
    · rw [hadd]; iapply Hadd_tok; isplitl [Hs1]
      · iexact Hs1
      · iexact Hs2
    isplitl []; · ipureintro; exact ⟨hnodup, hcov⟩
    iframe Hshr Hraw
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in' ⟨%hnodup', %hcov'⟩ Hshr' Hraw' Hpsh Hpsi
    icases (hmerge_step ls_in' hnodup' hcov') $$ [Hshr' Hraw'] with ⟨%hnc, Hshr, Hraw⟩
    · iframe Hshr' Hraw'
    iapply Hrel $$ %hp %(ℓ :: ls_in'.erase ℓ) %hnc Hshr Hraw Hpsh Hpsi
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in' ⟨%hlen, %hnodup', %hcov'⟩ Hwp Hmut Hpmut Hpm Hshr' Hraw' Hpsh Hpsi
    icases (hmerge_step ls_in' hnodup' hcov') $$ [Hshr' Hraw'] with ⟨%hnc, Hshr, Hraw⟩
    · iframe Hshr' Hraw'
    iapply Hfun $$ %loanHVs %Φ_panic %Ψ %(ℓ :: ls_in'.erase ℓ) %⟨hlen, hnc.1, hnc.2⟩ Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi

theorem OwnAbsEntry.congr_env {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    (hρ : ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym ρ' q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨hρ.trans hlook, hq⟩
  iframe Hraw Hpsh Hpmh Hinterp

theorem OwnAbsEntry.congr_loanMap {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    (hL : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L' S S_sym ρ q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ hT =>
      ⟨ℓ_s, ℓ, hT, hL ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1,
        hL ℓ (NestedShrTriple.regionAbs_containsLoan hT).2, rfl⟩) $$ Hag
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨hlook, hq⟩
  iframe Hraw Hpsh Hpmh
  · iapply (InterpAbs.congr_loanMap (GF := GF) hL hq); iexact Hinterp

theorem OwnAbsEntry.congr_shrCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    (hS : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S' S_sym ρ q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ hT =>
      ⟨ℓ_s, ℓ, hT, rfl, rfl, hS ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1⟩) $$ Hag
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨hlook, hq⟩
  iframe Hraw Hpsh Hpmh
  · iapply (InterpAbs.congr_shrCtx (GF := GF) hS hq); iexact Hinterp

theorem OwnAbsEntry.congr_abs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A A' : RegionAbs}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A'.containsLoanShr ℓ = Bool.true)
    (hprojs : A'.projs = A.projs := by rfl)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ → NestedShrTriple A.vals ℓ_s p ℓ := by
      intro _ _ _ h; exact h) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A' := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %_⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ Hag
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; rw [hid]; exact ⟨hlook, hlshr⟩
  iframe Hraw Hpsh Hpmh
  · iapply (InterpAbs.congr_abs (GF := GF) hmut hbor hbshr hprojs); iexact Hinterp

theorem OwnAbsEntry.extract_dom {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs} :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A ∗
      ⌜(∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
       (∀ ℓ, (f_out ℓ).isSome = A.containsBorrowShrRes ℓ)⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨_, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨_, %hq⟩, _, _, _, ⟨%hfout, _⟩⟩
  ipureintro; exact ⟨hq, hfout⟩

theorem OwnAbsEntry.move_req_to_rawHeld {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A A' : RegionAbs}
    {ℓ : LLBCSharp.Loan} {q : ShrFrac}
    (hqℓ : q_req ℓ = some q)
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ')
    (hlshr : ∀ ℓ', ℓ' ≠ ℓ → A.containsLoanShr ℓ' = Bool.true → A'.containsLoanShr ℓ' = Bool.true)
    (hprojs : A'.projs = A.projs := by rfl)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ → NestedShrTriple A.vals ℓ_s p ℓ := by
      intro _ _ _ h; exact h) :
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then none else q_req ℓ'
    optShrTok (GF := GF) γt L S ℓ (some q) -∗
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A -∗
      OwnAbsEntry γt M L S S_sym ρ q_req' f_out A' := by
  intro q_req'
  dsimp only [optShrTok, OwnAbsEntry]
  iintro ⟨%a_pl, %u_pl, %hv_s, %hS, Hshr, #Haddr⟩
    ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ Hag
  iexists v_back, ((L ℓ, q, u_pl) :: rawHeld), projShrHeld, projMutHeld
  isplitl []
  · ipureintro; refine ⟨by rw [hid]; exact hlook, fun ℓ' hs => ?_⟩
    by_cases hne : ℓ' = ℓ
    · subst hne; simp [q_req'] at hs
    · exact hlshr ℓ' hne (hq ℓ' (by simpa [q_req', hne] using hs))
  isplitl [Hshr Haddr Hraw]
  · dsimp only [rawShrTokBag, rawShrTok]
    isplitl [Hshr Haddr]
    · iexists a_pl; iframe Hshr Haddr
    · iexact Hraw
  iframe Hpsh Hpmh
  · iapply (InterpAbs.move_req_to_rawHeld (GF := GF) hS hqℓ hmut hbor hbshr hprojs); iexact Hinterp

/-- Deposits `optShrTok γt L S ℓ (q_req ℓ)` (whether `some q` or `none`) into `A`'s `rawHeld`
    and clears `q_req' ℓ := none`. -/
theorem OwnAbsEntry.deposit_req_to_rawHeld {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A A' : RegionAbs}
    (ℓ : LLBCSharp.Loan)
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ')
    (hlshr : ∀ ℓ', ℓ' ≠ ℓ → A.containsLoanShr ℓ' = Bool.true → A'.containsLoanShr ℓ' = Bool.true)
    (hprojs : A'.projs = A.projs := by rfl)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ → NestedShrTriple A.vals ℓ_s p ℓ := by
      intro _ _ _ h; exact h) :
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then none else q_req ℓ'
    optShrTok (GF := GF) γt L S ℓ (q_req ℓ) -∗
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A -∗
      OwnAbsEntry γt M L S S_sym ρ q_req' f_out A' := by
  intro q_req'
  cases hqℓ : q_req ℓ with
  | some q =>
    exact OwnAbsEntry.move_req_to_rawHeld hqℓ hid hmut hbor hbshr hlshr hprojs htrip
  | none =>
    have hfeq : q_req' = q_req := by
      funext ℓ'; by_cases h : ℓ' = ℓ <;> simp [q_req', hqℓ, h]
    rw [hfeq]
    iintro _ HA
    icases OwnAbsEntry.extract_dom $$ HA with ⟨HA, ⟨%hq, _⟩⟩
    iapply (OwnAbsEntry.congr_abs hid hmut hbor hbshr (fun ℓ' hs =>
      hlshr ℓ' (fun heq => by subst heq; simp [hqℓ] at hs) (hq ℓ' hs)) hprojs htrip) $$ HA

theorem OwnAbsList.congr_env {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    (hρ : ∀ A ∈ abs, ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsList γt M L S S_sym ρ' fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  exact OwnAbsEntry.congr_env (hρ A (List.mem_of_getElem? hget))

theorem OwnAbsList.congr_loanMap {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    (hL : ∀ A ∈ abs, ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsList γt M L' S S_sym ρ fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  exact OwnAbsEntry.congr_loanMap (hL A (List.mem_of_getElem? hget))

theorem OwnAbsList.congr_shrCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    (hS : ∀ A ∈ abs, ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsList γt M L S' S_sym ρ fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  exact OwnAbsEntry.congr_shrCtx (hS A (List.mem_of_getElem? hget))

theorem OwnAbsList.congr_fracs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsReq' fracsOut fracsOut' : AbsId → FracMap} {abs : List RegionAbs}
    (hreq : ∀ A ∈ abs, fracsReq' A.absId = fracsReq A.absId)
    (hout : ∀ A ∈ abs, fracsOut' A.absId = fracsOut A.absId) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsList γt M L S S_sym ρ fracsReq' fracsOut' abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  have hmem := List.mem_of_getElem? hget
  rw [hreq A hmem, hout A hmem]

theorem OwnAbsList.pushAbsList {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} (abs₁ abs₂ : List RegionAbs) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut (abs₁ ++ abs₂) ⊣⊢
      OwnAbsList γt M L S S_sym ρ fracsReq fracsOut abs₁ ∗
      OwnAbsList γt M L S S_sym ρ fracsReq fracsOut abs₂ :=
  BI.BigSepL.bigSepL_append

theorem OwnAbsList.pushAbs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} (abs : List RegionAbs) (A : RegionAbs) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut (abs ++ [A]) ⊣⊢
      OwnAbsList γt M L S S_sym ρ fracsReq fracsOut abs ∗
      OwnAbsEntry γt M L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A := by
  dsimp only [OwnAbsList]
  exact (BI.BigSepL.bigSepL_append).trans
    (BI.sep_congr_right (BI.BigSepL.bigSepL_cons.trans BI.sep_emp))

theorem OwnAbsList.focus_abs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs}
    (hnodup : (abs.map RegionAbs.absId).Nodup)
    (hmem : A ∈ abs) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊣⊢
      OwnAbsEntry γt M L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
      OwnAbsList γt M L S S_sym ρ fracsReq fracsOut (abs.filter (fun B => B.absId != A.absId)) := by
  induction abs with
  | nil => cases hmem
  | cons B rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, hnodup_rest⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · have hfilt : rest.filter (fun C => C.absId != A.absId) = rest :=
        List.filter_eq_self.mpr fun C hC =>
          bne_iff_ne.mpr fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
      dsimp only [OwnAbsList]
      rw [List.filter_cons, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hfilt]
      exact .rfl
    · have hne : B.absId ≠ A.absId := fun heq =>
        hnot (List.mem_map.mpr ⟨A, hmem_rest, heq.symm⟩)
      dsimp only [OwnAbsList] at ih ⊢
      rw [List.filter_cons]
      simp only [bne_iff_ne.mpr hne, ↓reduceIte]
      exact (BI.sep_congr_right (ih hnodup_rest hmem_rest)).trans BI.sep_left_comm

theorem OwnAbsList.updateAbsVals {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs} {vals' : List LLBCSharp.Val}
    (hnodup : (abs.map RegionAbs.absId).Nodup)
    (hmem : A ∈ abs) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut
        (abs.map (fun B => if B.absId == A.absId then { B with vals := vals' } else B)) ⊣⊢
      OwnAbsEntry γt M L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) { A with vals := vals' } ∗
      OwnAbsList γt M L S S_sym ρ fracsReq fracsOut (abs.filter (fun B => B.absId != A.absId)) := by
  induction abs with
  | nil => cases hmem
  | cons B rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, hnodup_rest⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · have hmap : rest.map (fun C => if C.absId == A.absId then { C with vals := vals' } else C) = rest :=
        (List.map_congr_left fun C hC => by
          have hne : C.absId ≠ A.absId := fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
          rw [beq_false_of_ne hne]; rfl).trans (List.map_id rest)
      have hfilt : rest.filter (fun C => C.absId != A.absId) = rest :=
        List.filter_eq_self.mpr fun C hC =>
          bne_iff_ne.mpr fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
      dsimp only [OwnAbsList]
      rw [List.map_cons, List.filter_cons, beq_self_eq_true, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hmap, hfilt]
      exact .rfl
    · have hne : B.absId ≠ A.absId := fun heq =>
        hnot (List.mem_map.mpr ⟨A, hmem_rest, heq.symm⟩)
      dsimp only [OwnAbsList] at ih ⊢
      rw [List.map_cons, List.filter_cons]
      simp only [beq_false_of_ne hne, bne_iff_ne.mpr hne, ↓reduceIte]
      exact (BI.sep_congr_right (ih hnodup_rest hmem_rest)).trans BI.sep_left_comm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem optShrTok_of_optQpLe (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (ℓ : LLBCSharp.Loan) {oq₁ oq₂ : Option ShrFrac} (hle : optQpLe oq₁ oq₂) :
    optShrTok (GF := GF) γt L S ℓ oq₂ ⊢ optShrTok γt L S ℓ oq₁ := by
  let f : FracMap := fun ℓ' => if ℓ' == ℓ then oq₂ else none
  let r : FracMap := fun ℓ' => if ℓ' == ℓ then oq₁ else none
  have hle_map : ∀ ℓ', optQpLe (r ℓ') (f ℓ') := fun ℓ' => by
    by_cases h : ℓ' = ℓ
    · subst h; simpa [f, r] using hle
    · simp [f, r, h, optQpLe]
  have hadd : optQpAdd oq₁ (optQpSub oq₂ oq₁) = oq₂ := by
    have h0 := congrFun (FracMap.add_sub_cancel hle_map) ℓ
    simpa [FracMap.add, FracMap.sub, f, r] using h0
  rw [← hadd]
  iintro H; icases (optShrTok_split γt L S ℓ oq₁ (optQpSub oq₂ oq₁)).mp $$ H with ⟨H₁, _⟩
  iexact H₁

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrTokBag_extract_single (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} {ℓ : LLBCSharp.Loan} {q : ShrFrac}
    (hf : f ℓ = some q) (hmem : ℓ ∈ ls) (hnodup : ls.Nodup) :
    let f' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f ℓ'
    shrTokBag (GF := GF) γt L S f ls ⊣⊢ optShrTok γt L S ℓ (some q) ∗ shrTokBag γt L S f' ls := by
  intro f'
  have hadd : f = FracMap.add (FracMap.single ℓ q) f' := by
    funext ℓ'; by_cases h : ℓ' = ℓ
    · subst h; simp [f', hf, optQpAdd]
    · simp [f', h]
  rw [hadd]
  refine (shrTokBag_add γt L S (FracMap.single ℓ q) f' ls).trans ?_
  exact BI.sep_congr_left (shrTokBag_single hmem hnodup)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrTokBag_deposit_single (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} (ℓ : LLBCSharp.Loan) (q : ShrFrac)
    (hnodup : ls.Nodup)
    (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    let ls' := if ℓ ∈ ls then ls else ℓ :: ls
    (optShrTok (GF := GF) γt L S ℓ (some q) ∗ shrTokBag γt L S f ls) ⊢
      shrTokBag γt L S (FracMap.add (FracMap.single ℓ q) f) ls' := by
  intro ls'
  have hnd' : ls'.Nodup := by
    dsimp only [ls']; split
    · exact hnodup
    · exact List.nodup_cons.mpr ⟨‹ℓ ∉ ls›, hnodup⟩
  have hmem' : ℓ ∈ ls' := by
    dsimp only [ls']; split
    · assumption
    · exact List.mem_cons_self
  have hrel : shrTokBag (GF := GF) γt L S f ls ⊢ shrTokBag γt L S f ls' :=
    (shrTokBag_relist (L := L) (S := S) (f := f) hnodup hnd' hcov fun ℓ' hs => by
      dsimp only [ls']; split
      · exact hcov ℓ' hs
      · exact List.mem_cons_of_mem _ (hcov ℓ' hs)).1
  iintro ⟨Htok, Hbag⟩
  iapply (shrTokBag_add γt L S (FracMap.single ℓ q) f ls').mpr
  isplitl [Htok]
  · iapply (shrTokBag_single hmem' hnd').mpr; iexact Htok
  · iapply hrel $$ Hbag

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrTokBag_deposit_opt (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} (ℓ : LLBCSharp.Loan)
    (hnodup : ls.Nodup) (hcov : ∀ ℓ', ℓ' ≠ ℓ → (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    let f_no : FracMap := fun ℓ' => if ℓ' == ℓ then none else f ℓ'
    let ls' := if ℓ ∈ ls then ls else ℓ :: ls
    (optShrTok (GF := GF) γt L S ℓ (f ℓ) ∗ shrTokBag γt L S f_no ls) ⊢
      ⌜ls'.Nodup ∧ ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls'⌝ ∗ shrTokBag γt L S f ls' := by
  intro f_no ls'
  have hnd' : ls'.Nodup := by
    dsimp only [ls']; split
    · exact hnodup
    · exact List.nodup_cons.mpr ⟨‹ℓ ∉ ls›, hnodup⟩
  have hcov' : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls' := by
    intro ℓ' hs
    by_cases heq : ℓ' = ℓ
    · subst heq; dsimp only [ls']
      split
      · assumption
      · exact List.mem_cons_self
    · have hm := hcov ℓ' heq hs
      dsimp only [ls']
      split
      · exact hm
      · exact List.mem_cons_of_mem _ hm
  cases hf : f ℓ with
  | none =>
    have hfeq : f_no = f := funext fun ℓ' => by by_cases h : ℓ' = ℓ <;> simp [f_no, hf, h]
    have hrel : shrTokBag (GF := GF) γt L S f_no ls ⊢ shrTokBag γt L S f ls' := by
      rw [hfeq]
      refine (shrTokBag_relist hnodup hnd' (fun ℓ' hs => hcov ℓ' (fun heq => by subst heq; simp [hf] at hs) hs) hcov').1
    iintro ⟨_, Hbag⟩
    isplitl []; · ipureintro; exact ⟨hnd', hcov'⟩
    · iapply hrel $$ Hbag
  | some q =>
    have hadd : FracMap.add (FracMap.single ℓ q) f_no = f := by
      funext ℓ'; by_cases h : ℓ' = ℓ <;> simp [f_no, hf, h, optQpAdd]
    iintro ⟨Htok, Hbag⟩
    isplitl []; · ipureintro; exact ⟨hnd', hcov'⟩
    · rw [← hadd]
      iapply shrTokBag_deposit_single γt L S ℓ q hnodup (fun ℓ' hs =>
        hcov ℓ' (fun heq => by subst heq; simp [f_no] at hs) (by
          have hne : ℓ' ≠ ℓ := fun heq => by subst heq; simp [f_no] at hs
          simpa [f_no, hne] using hs))
      iframe Htok Hbag

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrTokBag_extract_opt (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} (ℓ : LLBCSharp.Loan)
    (hnodup : ls.Nodup) (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    let f_no : FracMap := fun ℓ' => if ℓ' == ℓ then none else f ℓ'
    shrTokBag (GF := GF) γt L S f ls ⊢
      optShrTok γt L S ℓ (f ℓ) ∗ shrTokBag γt L S f_no ls := by
  intro f_no
  cases hf : f ℓ with
  | none =>
    have hfeq : f_no = f := funext fun ℓ' => by by_cases h : ℓ' = ℓ <;> simp [f_no, hf, h]
    iintro Hbag; isplitl []; · dsimp only [optShrTok]; ipureintro; trivial
    · rw [hfeq]; iexact Hbag
  | some q =>
    exact (shrTokBag_extract_single γt L S hf (hcov ℓ (by simp [hf])) hnodup).1

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrTokBag_split_half_single (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} {ℓ : LLBCSharp.Loan}
    (hsome : (f ℓ).isSome = Bool.true)
    (hnodup : ls.Nodup)
    (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    shrTokBag (GF := GF) γt L S f ls ⊢
      ∃ q : ShrFrac, ⌜f ℓ = some q⌝ ∗
        optShrTok γt L S ℓ (some q.half) ∗
        shrTokBag γt L S (fun ℓ' => if ℓ' == ℓ then some q.half else f ℓ') ls := by
  obtain ⟨q, hfp⟩ := Option.isSome_iff_exists.mp hsome
  have hmem : ℓ ∈ ls := hcov ℓ hsome
  let f_no : FracMap := fun ℓ' => if ℓ' == ℓ then none else f ℓ'
  have hq_split : optShrTok (GF := GF) γt L S ℓ (some q) ⊢
      optShrTok γt L S ℓ (some q.half) ∗ optShrTok γt L S ℓ (some q.half) := by
    have hq_eq : some q = optQpAdd (some q.half) (some q.half) := by
      simp [optQpAdd, ShrFrac.half_add_half]
    rw [hq_eq]
    exact (optShrTok_split γt L S ℓ (some q.half) (some q.half)).mp
  have hadd : (fun ℓ' => if ℓ' == ℓ then some q.half else f ℓ') =
      FracMap.add (FracMap.single ℓ q.half) f_no := by
    funext ℓ'; by_cases h : ℓ' = ℓ <;> simp [f_no, h, optQpAdd]
  iintro Hbag
  icases (shrTokBag_extract_single γt L S hfp hmem hnodup).1 $$ Hbag with ⟨Htok, Hrest⟩
  icases hq_split $$ Htok with ⟨H₁, H₂⟩
  iexists q
  isplitl []; · ipureintro; exact hfp
  isplitl [H₁]; · iexact H₁
  rw [hadd]
  iapply (shrTokBag_add γt L S (FracMap.single ℓ q.half) f_no ls).mpr
  isplitl [H₂]
  · iapply (shrTokBag_single hmem hnodup).mpr; iexact H₂
  · iexact Hrest

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrTokBag_split_half_pos (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} {ℓ : LLBCSharp.Loan}
    (hpos : optFracIsPos (f ℓ))
    (hnodup : ls.Nodup)
    (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    shrTokBag (GF := GF) γt L S f ls ⊢
      ∃ q : PosFrac, ⌜f ℓ = some q.toShrFrac⌝ ∗
        optShrTok γt L S ℓ (some q.half.toShrFrac) ∗
        shrTokBag γt L S (fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f ℓ') ls := by
  obtain ⟨q, hfp⟩ := optFracIsPos_iff.mp hpos
  iintro Hbag
  icases shrTokBag_split_half_single γt L S (by rw [hfp]; rfl) hnodup hcov $$ Hbag with
    ⟨%qs, %hqs, Htok, Hbag'⟩
  rw [hfp] at hqs; cases hqs
  iexists q
  isplitl []; · ipureintro; exact hfp
  rw [← PosFrac.half_toShrFrac]
  iframe Htok Hbag'

/-- General view-shift precomposition on `InterpAbs`: replaces input requirement `q_req` on `(L, S, A)`
    with `q_req'` on `(L', S', A')` given a linear view-shift converting `shrTokBag γt L' S' q_req'`
    into `shrTokBag γt L S q_req`. -/
theorem InterpAbs.precompose_req {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx}
    {A A' : RegionAbs} {v_back : BackClosure Eff}
    {q_req q_req' : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hprojs : A'.projs = A.projs := by rfl)
    (hL_mut : ∀ p ∈ regionAbsLoanMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_bor : ∀ p ∈ regionAbsBorrowMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ := by intros; rfl)
    (hS_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → S' ℓ = S ℓ := by intros; rfl) :
    (∀ ls_in',
      ⌜ls_in'.Nodup ∧ ∀ ℓ, (q_req' ℓ).isSome = Bool.true → ℓ ∈ ls_in'⌝ -∗
      shrTokBag (GF := GF) γt L' S' q_req' ls_in' ={M}=∗
        ∃ ls_in,
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ ∗
          shrTokBag γt L S q_req ls_in) -∗
    InterpAbs γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out -∗
    InterpAbs γt M L' S' S_sym A' v_back q_req' rawHeld projShrHeld projMutHeld f_out := by
  have hmut_len : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', hmut, regionAbsLoanMutTys_length A]
  have hbor_len : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor, regionAbsBorrowMutTys_length A]
  have hnin : A'.numInSlots = A.numInSlots := by
    simp only [RegionAbs.numInSlots_eq, hmut_len, hprojs]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, hbor_len, hprojs]
  dsimp only [InterpAbs]
  rw [hmut, hbor, hmut_len, hbor_len, hnin, hnout, hprojs]
  iintro Hpre ⟨%hfout, Hboth⟩
  isplitl []
  · ipureintro; exact fun ℓ => by rw [hfout, hbshr]
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in' ⟨%hnd', %hcov'⟩ Hshr' Hraw Hpsh Hpsi
    ihave Hpre_step := Hpre $$ %ls_in' %⟨hnd', hcov'⟩ Hshr'
    imod Hpre_step with ⟨%ls_in, ⟨%hnd, %hcov⟩, Hshr⟩
    imod Hrel $$ %hp %ls_in %⟨hnd, hcov⟩ Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    have Hshr_out_L : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome => (hL_out ℓ (by rw [← hfout]; exact hsome)).symm
    have Hshr_out_S : shrTokBag (GF := GF) γt L' S f_out ls_out ⊢ shrTokBag γt L' S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome => (hS_out ℓ (by rw [← hfout]; exact hsome)).symm
    isplitl [Hshr_out]
    · iapply Hshr_out_S; iapply Hshr_out_L $$ Hshr_out
    · iexact Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in' ⟨%hlen, %hnd', %hcov'⟩ Hwp Hmut' Hpmut Hpm Hshr' Hraw Hpsh Hpsi
    have Hmut_c : absMutLoanInputs (GF := GF) γt L' (regionAbsLoanMutTys A) (loanHVs.take A.numLoansMut) ⊢
        absMutLoanInputs γt L (regionAbsLoanMutTys A) (loanHVs.take A.numLoansMut) :=
      absMutLoanInputs_congr_loanMap fun p hp => (hL_mut p hp).symm
    ihave Hmut := Hmut_c $$ Hmut'
    ihave Hpre_step := Hpre $$ %ls_in' %⟨hnd', hcov'⟩ Hshr'
    imod Hpre_step with ⟨%ls_in, ⟨%hnd, %hcov⟩, Hshr⟩
    ihave Hvs_step := Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %⟨hlen, hnd, hcov⟩ Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi
    imod Hvs_step with
      ⟨%retHVs, %ls_out, ⟨%hret, %hnodup_out, %hcov_out⟩, HΨ, Hout, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact ⟨hret, hnodup_out, hcov_out⟩
    have Hout_c : absMutBorrowOutputsWithKP (GF := GF) γt L S_sym A.projs (regionAbsBorrowMutTys A)
          (retHVs.take A.numBorrowsMut) ⊢
        absMutBorrowOutputsWithKP γt L' S_sym A.projs (regionAbsBorrowMutTys A)
          (retHVs.take A.numBorrowsMut) :=
      absMutBorrowOutputsWithKP_congr_loanMap hL_bor
    have Hshr_out_L : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome => (hL_out ℓ (by rw [← hfout]; exact hsome)).symm
    have Hshr_out_S : shrTokBag (GF := GF) γt L' S f_out ls_out ⊢ shrTokBag γt L' S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome => (hS_out ℓ (by rw [← hfout]; exact hsome)).symm
    iframe HΨ Hpout Hpso
    isplitl [Hout]; · iapply Hout_c $$ Hout
    · iapply Hshr_out_S; iapply Hshr_out_L $$ Hshr_out

/-- General view-shift precomposition on `OwnAbsEntry` (agreement-transport form): updates
    `(L, S, q_req, A)` to `(L', S', q_req', A')` using any linear view-shift converting
    `shrTokBag γt L' S' q_req'` into `shrTokBag γt L S q_req`, and a wand transporting the nested
    shared-loan address agreement of `A.vals` to `A'.vals`. -/
theorem OwnAbsEntry.precompose_req_ag {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req q_req' f_out : FracMap} {A A' : RegionAbs}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, (q_req' ℓ).isSome = Bool.true → A'.containsLoanShr ℓ = Bool.true)
    (hprojs : A'.projs = A.projs := by rfl)
    (hL_mut : ∀ p ∈ regionAbsLoanMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_bor : ∀ p ∈ regionAbsBorrowMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ := by intros; rfl)
    (hS_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → S' ℓ = S ℓ := by intros; rfl) :
    (∀ ls_in',
      ⌜ls_in'.Nodup ∧ ∀ ℓ, (q_req' ℓ).isSome = Bool.true → ℓ ∈ ls_in'⌝ -∗
      shrTokBag (GF := GF) γt L' S' q_req' ls_in' ={M}=∗
        ∃ ls_in,
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ ∗
          shrTokBag γt L S q_req ls_in) -∗
    (TriplesAddrAgree L S (NestedShrTriple A.vals) -∗ TriplesAddrAgree L' S' (NestedShrTriple A'.vals)) -∗
    OwnAbsEntry γt M L S S_sym ρ q_req f_out A -∗
    OwnAbsEntry γt M L' S' S_sym ρ q_req' f_out A' := by
  dsimp only [OwnAbsEntry]
  iintro Hpre Hag_tr ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, _⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl [Hag_tr]; · iapply Hag_tr $$ Hag
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; rw [hid]; exact ⟨hlook, hlshr⟩
  iframe Hraw Hpsh Hpmh
  · iapply (InterpAbs.precompose_req hmut hbor hbshr hprojs hL_mut hL_bor hL_out hS_out) $$ Hpre Hinterp

/-- General view-shift precomposition on `OwnAbsEntry`: updates `(L, S, q_req, A)` to
    `(L', S', q_req', A')` using any linear view-shift converting `shrTokBag γt L' S' q_req'`
    into `shrTokBag γt L S q_req` (nested-loan triples of `A'` must be images of triples of `A`). -/
theorem OwnAbsEntry.precompose_req {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req q_req' f_out : FracMap} {A A' : RegionAbs}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, (q_req' ℓ).isSome = Bool.true → A'.containsLoanShr ℓ = Bool.true)
    (hprojs : A'.projs = A.projs := by rfl)
    (hL_mut : ∀ p ∈ regionAbsLoanMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_bor : ∀ p ∈ regionAbsBorrowMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ := by intros; rfl)
    (hS_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → S' ℓ = S ℓ := by intros; rfl)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ →
      ∃ ℓ_s₀ ℓ₀, NestedShrTriple A.vals ℓ_s₀ p ℓ₀ ∧ L' ℓ_s = L ℓ_s₀ ∧ L' ℓ = L ℓ₀ ∧ S' ℓ_s = S ℓ_s₀ := by
      intro ℓ_s p ℓ h; exact ⟨ℓ_s, ℓ, h, rfl, rfl, rfl⟩) :
    (∀ ls_in',
      ⌜ls_in'.Nodup ∧ ∀ ℓ, (q_req' ℓ).isSome = Bool.true → ℓ ∈ ls_in'⌝ -∗
      shrTokBag (GF := GF) γt L' S' q_req' ls_in' ={M}=∗
        ∃ ls_in,
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ ∗
          shrTokBag γt L S q_req ls_in) -∗
    OwnAbsEntry γt M L S S_sym ρ q_req f_out A -∗
    OwnAbsEntry γt M L' S' S_sym ρ q_req' f_out A' := by
  iintro Hpre HA
  ihave Htr : (TriplesAddrAgree (GF := GF) L S (NestedShrTriple A.vals) -∗
      TriplesAddrAgree L' S' (NestedShrTriple A'.vals)) $$ []
  · iintro #Hag; iapply (TriplesAddrAgree.transfer htrip) $$ Hag
  iapply (OwnAbsEntry.precompose_req_ag hid hmut hbor hbshr hlshr hprojs hL_mut hL_bor hL_out hS_out) $$
    Hpre Htr HA

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
/-- Carves a hole-free sub-loan token `shrLoanTokFrac γt (L' ℓ_new) (q_sub.atHole vh).toShrFrac u_sub` out of
    `shrLoanTokFrac γt (L ℓ_out) q_sub.toShrFrac u_out` along with an optional closing wand shifting
    `optFracAtHole vh q_use` at `ℓ_new` back to `q_use` at `ℓ_out`. -/
theorem shrLoanTok_carve_optQpLe
    (γt : LLBC.ThreadId) (L L' : LLBCSharp.Loan → LLBC.Loan) (S S' : ShrCtx)
    {ℓ_out ℓ_new : LLBCSharp.Loan} {a_root a_sub : PL.Addr}
    {u_out u_sub : LLBC.Val} {vh : LLBC.ValHole}
    {hv_out hu : DataVal} (q_sub : PosFrac) (q_use : Option ShrFrac)
    (hlook : u_out.lookup vh = some u_sub)
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hS_out : S ℓ_out = some (u_out, hv_out))
    (hS_new : S' ℓ_new = some (u_sub, hu))
    (hle : optQpLe q_use (some q_sub.toShrFrac)) :
    (L ℓ_out ↦addr a_root) -∗
    (L' ℓ_new ↦addr a_sub) -∗
    LLBC.Iris.HasShrHoleAddr (GF := GF) a_root u_out vh a_sub -∗
    shrLoanTokFrac γt (L ℓ_out) q_sub.toShrFrac u_out -∗
    shrLoanTokFrac γt (L' ℓ_new) (q_sub.atHole vh).toShrFrac u_sub ∗
    (optShrTok γt L' S' ℓ_new (optFracAtHole vh q_use) -∗ optShrTok γt L S ℓ_out q_use) := by
  iintro #Hroot #Hsub #Hha Hshr_out
  icases (shrLoanTokFrac_addr_equiv (a := a_root)).mp $$ [Hshr_out] with ⟨_, Hcells_out⟩
  · iframe Hroot Hshr_out
  let rem : NFrac := NFrac.sub q_sub.val (optToNFrac q_use)
  have hle_n : NFrac.le (optToNFrac q_use) q_sub.val := (optQpLe_iff_nfrac q_use (some q_sub.toShrFrac)).mp hle
  have hsum_n : q_sub.val = optToNFrac q_use + rem := (NFrac.add_sub_cancel hle_n).symm
  have hsum_at : (q_sub.atHole vh).val = (optToNFrac q_use).atHole vh + rem.atHole vh := by
    rw [PosFrac.atHole_val, hsum_n, NFrac.add_atHole]
  ihave Hcells_out' : shrValCellsN (GF := GF) γt (optToNFrac q_use + rem) a_root u_out $$ [Hcells_out]
  · rw [← hsum_n]; dsimp only [PosFrac.toShrFrac]; iexact Hcells_out
  icases (shrValCellsN_add γt (optToNFrac q_use) rem a_root u_out).mp $$ Hcells_out' with ⟨Hc₁, Hc₂⟩
  icases shrValCellsN_lookup_self_acc_at vh hlook hnotShr $$ Hha Hc₁ with ⟨Hu₁, Hclose₁⟩
  icases shrValCellsN_lookup_self_acc_at vh hlook hnotShr $$ Hha Hc₂ with ⟨Hu₂, _⟩
  ihave Hu_all : shrValCellsN (GF := GF) γt (q_sub.atHole vh).val a_sub u_sub $$ [Hu₁ Hu₂]
  · rw [hsum_at]
    iapply (shrValCellsN_add γt ((optToNFrac q_use).atHole vh) (rem.atHole vh) a_sub u_sub).mpr
    iframe Hu₁ Hu₂
  isplitl [Hu_all]
  · icases (shrLoanTokFrac_addr_equiv (f := (q_sub.atHole vh).toShrFrac) (a := a_sub)).mpr $$ [Hu_all] with ⟨_, Hshr_new⟩
    · dsimp only [PosFrac.toShrFrac]; iframe Hsub Hu_all
    · iexact Hshr_new
  · iintro Htok_new
    icases optShrTok_cells_equiv γt L' S' ℓ_new a_sub u_sub hu (optFracAtHole vh q_use) $$ Hsub %hS_new with ⟨Hmp_new, _⟩
    ihave Hu_in : shrValCellsN (GF := GF) γt ((optToNFrac q_use).atHole vh) a_sub u_sub $$ [Htok_new]
    · rw [← optToNFrac_atHole vh q_use]; iapply Hmp_new $$ Htok_new
    ihave Hcells_back := Hclose₁ $$ Hu_in
    icases optShrTok_cells_equiv γt L S ℓ_out a_root u_out hv_out q_use $$ Hroot %hS_out with ⟨_, Hmpr_out⟩
    iapply Hmpr_out $$ Hcells_back

private theorem optQpSub_isSome {x r : Option ShrFrac} (h : (optQpSub x r).isSome = Bool.true) :
    x.isSome = Bool.true := by
  cases hx : x with
  | none => simp [hx] at h
  | some _ => rfl

/-- Redirects fraction `q_use_out ≤ q_req ℓ_out` of `A`'s requirement from `ℓ_out` to a fresh nested
    shared loan `ℓ_new` at coordinate-shifted fraction `q_use_new`, pre-composing `A`'s `InterpAbs`
    with `(optShrTok γt L' S' ℓ_new q_use_new -∗ optShrTok γt L S ℓ_out q_use_out)`. -/
theorem OwnAbsEntry.carve_subloan_from_pool {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A A' : RegionAbs}
    {ℓ_out ℓ_new : LLBCSharp.Loan} (q_use_out q_use_new : Option ShrFrac)
    (hne : ℓ_new ≠ ℓ_out)
    (hq_fresh : q_req ℓ_new = none)
    (hle : optQpLe q_use_out (q_req ℓ_out))
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hlshr_other : ∀ ℓ, ℓ ≠ ℓ_new → A.containsLoanShr ℓ = Bool.true → A'.containsLoanShr ℓ = Bool.true)
    (hlshr_new : q_use_new.isSome = Bool.true → A'.containsLoanShr ℓ_new = Bool.true)
    (hL_old : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hS_old : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hprojs : A'.projs = A.projs := by rfl) :
    let q_req' : FracMap := FracMap.add
      (fun ℓ => if ℓ == ℓ_new then q_use_new else none)
      (FracMap.sub q_req (fun ℓ => if ℓ == ℓ_out then q_use_out else none))
    (optShrTok (GF := GF) γt L' S' ℓ_new q_use_new -∗ optShrTok γt L S ℓ_out q_use_out) -∗
    (TriplesAddrAgree L S (NestedShrTriple A.vals) -∗ TriplesAddrAgree L' S' (NestedShrTriple A'.vals)) -∗
    OwnAbsEntry γt M L S S_sym ρ q_req f_out A -∗
    OwnAbsEntry γt M L' S' S_sym ρ q_req' f_out A' := by
  intro q_req'
  have hq'_new : q_req' ℓ_new = q_use_new := by
    simp [q_req', hq_fresh, hne, optQpSub, optQpAdd_none_right]
  have hq'_out : q_req' ℓ_out = optQpSub (q_req ℓ_out) q_use_out := by
    simp [q_req', hne.symm]
  have hq'_other : ∀ ℓ, ℓ ≠ ℓ_new → ℓ ≠ ℓ_out → q_req' ℓ = q_req ℓ := fun ℓ h₁ h₂ => by
    simp [q_req', h₁, h₂, optQpSub]
  iintro Hwand Hag_tr HA
  icases OwnAbsEntry.extract_dom $$ HA with ⟨HA, ⟨%hq_dom, _⟩⟩
  have hlshr' : ∀ ℓ, (q_req' ℓ).isSome = Bool.true → A'.containsLoanShr ℓ = Bool.true := by
    intro ℓ hs
    by_cases h₁ : ℓ = ℓ_new
    · subst h₁; rw [hq'_new] at hs; exact hlshr_new hs
    · refine hlshr_other ℓ h₁ (hq_dom ℓ ?_)
      by_cases h₂ : ℓ = ℓ_out
      · subst h₂; rw [hq'_out] at hs; exact optQpSub_isSome hs
      · rw [hq'_other ℓ h₁ h₂] at hs; exact hs
  iapply (OwnAbsEntry.precompose_req_ag hid hmut hbor hbshr hlshr' hprojs
    (fun p hp => hL_old p.1 (mem_regionAbsLoanMutTys_containsLoan hp))
    (fun p hp => hL_old p.1 (mem_regionAbsBorrowMutTys_containsLoan hp))
    (fun ℓ hb => hL_old ℓ (regionAbs_containsLoan_of_containsBorrowShrRes hb))
    (fun ℓ hb => hS_old ℓ (regionAbs_containsLoan_of_containsBorrowShrRes hb))) $$ [Hwand] Hag_tr HA
  iintro %ls_in' ⟨%hnodup_in', %hcov_in'⟩ Hbag'
  icases shrTokBag_extract_opt γt L' S' (f := q_req') ℓ_new hnodup_in' hcov_in' $$ Hbag' with
    ⟨Htok_new, Hbag_no_new⟩
  rw [hq'_new]
  ihave Htok_out_use := Hwand $$ Htok_new
  let q_no_new : FracMap := fun ℓ => if ℓ == ℓ_new then none else q_req' ℓ
  have hno_new_imp : ∀ ℓ, (q_no_new ℓ).isSome = Bool.true → (q_req ℓ).isSome = Bool.true := by
    intro ℓ hs
    have h₁ : ℓ ≠ ℓ_new := fun heq => by subst heq; simp [q_no_new] at hs
    simp only [q_no_new, beq_false_of_ne h₁, Bool.false_eq_true, ↓reduceIte] at hs
    by_cases h₂ : ℓ = ℓ_out
    · subst h₂; rw [hq'_out] at hs; exact optQpSub_isSome hs
    · rw [hq'_other ℓ h₁ h₂] at hs; exact hs
  have hcov_no_new : ∀ ℓ, (q_no_new ℓ).isSome = Bool.true → ℓ ∈ ls_in' := fun ℓ hs => by
    have h₁ : ℓ ≠ ℓ_new := fun heq => by subst heq; simp [q_no_new] at hs
    exact hcov_in' ℓ (by simpa [q_no_new, h₁] using hs)
  have hbag_L : shrTokBag (GF := GF) γt L' S' q_no_new ls_in' ⊢ shrTokBag γt L S' q_no_new ls_in' :=
    shrTokBag_congr_loanMap fun ℓ _ hs =>
      hL_old ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq_dom ℓ (hno_new_imp ℓ hs)))
  have hbag_S : shrTokBag (GF := GF) γt L S' q_no_new ls_in' ⊢ shrTokBag γt L S q_no_new ls_in' :=
    shrTokBag_congr_shrCtx fun ℓ _ hs =>
      hS_old ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq_dom ℓ (hno_new_imp ℓ hs)))
  ihave Hbag_LS := (hbag_L.trans hbag_S) $$ Hbag_no_new
  icases shrTokBag_extract_opt γt L S (f := q_no_new) ℓ_out hnodup_in' hcov_no_new $$ Hbag_LS with
    ⟨Htok_out_rem, Hbag_rest⟩
  have hno_out : q_no_new ℓ_out = optQpSub (q_req ℓ_out) q_use_out := by
    simp [q_no_new, hne.symm, hq'_out]
  have hrest_eq : (fun ℓ => if ℓ == ℓ_out then none else q_no_new ℓ) =
      (fun ℓ => if ℓ == ℓ_out then none else q_req ℓ) := by
    funext ℓ
    by_cases h₂ : ℓ = ℓ_out
    · simp [h₂]
    · by_cases h₁ : ℓ = ℓ_new
      · subst h₁; simp [q_no_new, h₂, hq_fresh]
      · simp [q_no_new, h₁, h₂, hq'_other ℓ h₁ h₂]
  rw [hno_out, hrest_eq]
  have hmerge_out : (optShrTok (GF := GF) γt L S ℓ_out q_use_out ∗
      optShrTok γt L S ℓ_out (optQpSub (q_req ℓ_out) q_use_out)) ⊢
      optShrTok γt L S ℓ_out (q_req ℓ_out) := by
    have heq := optQpAdd_optQpSub_cancel hle
    exact (optShrTok_split γt L S ℓ_out q_use_out (optQpSub (q_req ℓ_out) q_use_out)).mpr.trans (by rw [heq])
  ihave Htok_out_full : optShrTok (GF := GF) γt L S ℓ_out (q_req ℓ_out) $$ [Htok_out_use Htok_out_rem]
  · iapply hmerge_out
    iframe Htok_out_use Htok_out_rem
  icases shrTokBag_deposit_opt γt L S (f := q_req) ℓ_out hnodup_in' (fun ℓ' hne_out hs => by
    have hne_new : ℓ' ≠ ℓ_new := fun heq => by subst heq; simp [hq_fresh] at hs
    exact hcov_in' ℓ' (by rw [hq'_other ℓ' hne_new hne_out]; exact hs)) $$
    [Htok_out_full Hbag_rest] with ⟨%hres_cov, Hbag_final⟩
  · iframe Htok_out_full Hbag_rest
  imodintro
  iexists _
  isplitl []; · ipureintro; exact hres_cov
  iexact Hbag_final

theorem OwnAbsEntry.addrAgree {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs} :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      TriplesAddrAgree L S (NestedShrTriple A.vals) ∗ OwnAbsEntry γt M L S S_sym ρ q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, H⟩
  isplitl []; · iexact Hag
  isplitl []; · iexact Hag
  iexact H

theorem OwnAbsList.addrAgree {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs} :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      TriplesAddrAgree L S (absTriples abs) ∗ OwnAbsList γt M L S S_sym ρ fracsReq fracsOut abs := by
  induction abs with
  | nil =>
    iintro H
    isplitl []
    · iapply (TriplesAddrAgree.of_empty fun _ _ _ hT => by obtain ⟨A, hA, _⟩ := hT; cases hA)
    · iexact H
  | cons A tl ih =>
    dsimp only [OwnAbsList] at ih ⊢
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨HA, Htl⟩
    icases OwnAbsEntry.addrAgree $$ HA with ⟨#HagA, HA⟩
    icases ih $$ Htl with ⟨#Hagtl, Htl⟩
    isplitl []
    · iapply (TriplesAddrAgree.union (R₁ := NestedShrTriple A.vals) (R₂ := absTriples tl)
        fun ℓ_s p ℓ hT => by
          obtain ⟨B, hB, hTB⟩ := hT
          rcases List.mem_cons.mp hB with rfl | hB
          · exact .inl hTB
          · exact .inr ⟨B, hB, hTB⟩)
      iframe HagA Hagtl
    · iapply BI.BigSepL.bigSepL_cons.mpr; iframe HA Htl


theorem InterpAbs.congr_symCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    (hsym : ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S S_sym' A v_back q_req rawHeld projShrHeld projMutHeld f_out := by
  have hmem_sym : ∀ p ∈ A.projs, p.isPending = Bool.false → S_sym' p.symId = S_sym p.symId :=
    fun p hp hnp => hsym p.symId (by
      simp only [LLBCSharp.RegionAbs.containsProjsSym, List.any_eq_true]
      refine ⟨p, hp, ?_⟩
      exact (LLBCSharp.AbsProj.containsSym_iff_symId_of_not_pending hnp).mpr rfl)
  dsimp only [InterpAbs]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi
    have Hpsi' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢ absProjShrInputs γt S_sym A.projs :=
      absProjShrInputs_congr_symCtx fun σ τ R hm => (hmem_sym (.projLoans σ τ R) hm rfl).symm
    ihave Hpsi0 := Hpsi' $$ Hpsi
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi0 with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    · iapply (absProjShrOutputs_congr_symCtx fun σ τ R hm =>
        hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi
    have Hpmut' : absProjMutInputs (GF := GF) γt S_sym' A.projs (loanHVs.drop A.numLoansMut) ⊢
        absProjMutInputs γt S_sym A.projs (loanHVs.drop A.numLoansMut) :=
      absProjMutInputs_congr_symCtx fun σ τ R hm _ => (hmem_sym (.projLoans σ τ R) hm rfl).symm
    have Hpsi' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢ absProjShrInputs γt S_sym A.projs :=
      absProjShrInputs_congr_symCtx fun σ τ R hm => (hmem_sym (.projLoans σ τ R) hm rfl).symm
    ihave Hpmut0 := Hpmut' $$ Hpmut
    ihave Hpsi0 := Hpsi' $$ Hpsi
    imod Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut0 Hpm Hshr Hraw Hpsh Hpsi0 with
      ⟨%retHVs, %ls_out, %hout, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hshr_out
    isplitl [Hkp]
    · iapply (absMutBorrowOutputsWithKP_congr_symCtx fun ℓ σ_old τ_kp hm =>
        hmem_sym (.keyPres ℓ σ_old τ_kp) hm rfl) $$ Hkp
    isplitl [Hpout]
    · iapply (absProjMutOutputs_congr_symCtx fun σ τ R hm _ =>
        hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpout
    · iapply (absProjShrOutputs_congr_symCtx fun σ τ R hm =>
        hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso

theorem OwnAbsEntry.congr_symCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    (hsym : ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym' ρ q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, %hpure, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact hpure
  iframe Hraw Hpsh Hpmh
  iapply (InterpAbs.congr_symCtx hsym) $$ Hinterp

theorem OwnAbsList.congr_symCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    (hsym : ∀ A ∈ abs, ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsList γt M L S S_sym' ρ fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  exact OwnAbsEntry.congr_symCtx (hsym A (List.mem_of_getElem? hget))


theorem OwnAbsList.updateAbs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs} {vals' : List LLBCSharp.Val} {projs' : List LLBCSharp.AbsProj}
    (hnodup : (abs.map RegionAbs.absId).Nodup)
    (hmem : A ∈ abs) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut
        (abs.map (fun B => if B.absId == A.absId then { B with vals := vals', projs := projs' } else B)) ⊣⊢
      OwnAbsEntry γt M L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId)
        { A with vals := vals', projs := projs' } ∗
      OwnAbsList γt M L S S_sym ρ fracsReq fracsOut (abs.filter (fun B => B.absId != A.absId)) := by
  induction abs with
  | nil => cases hmem
  | cons B rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, hnodup_rest⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · have hmap : rest.map (fun C => if C.absId == A.absId then { C with vals := vals', projs := projs' } else C) = rest :=
        (List.map_congr_left fun C hC => by
          have hne : C.absId ≠ A.absId := fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
          rw [beq_false_of_ne hne]; rfl).trans (List.map_id rest)
      have hfilt : rest.filter (fun C => C.absId != A.absId) = rest :=
        List.filter_eq_self.mpr fun C hC =>
          bne_iff_ne.mpr fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
      dsimp only [OwnAbsList]
      rw [List.map_cons, List.filter_cons, beq_self_eq_true, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hmap, hfilt]
      exact .rfl
    · have hne : B.absId ≠ A.absId := fun heq =>
        hnot (List.mem_map.mpr ⟨A, hmem_rest, heq.symm⟩)
      dsimp only [OwnAbsList] at ih ⊢
      rw [List.map_cons, List.filter_cons]
      simp only [beq_false_of_ne hne, bne_iff_ne.mpr hne, ↓reduceIte]
      exact (BI.sep_congr_right (ih hnodup_rest hmem_rest)).trans BI.sep_left_comm

theorem OwnAbsList.updateAbsProjs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs} {projs' : List LLBCSharp.AbsProj}
    (hnodup : (abs.map RegionAbs.absId).Nodup)
    (hmem : A ∈ abs) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut
        (abs.map (fun B => if B.absId == A.absId then { B with projs := projs' } else B)) ⊣⊢
      OwnAbsEntry γt M L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId)
        { A with projs := projs' } ∗
      OwnAbsList γt M L S S_sym ρ fracsReq fracsOut (abs.filter (fun B => B.absId != A.absId)) := by
  induction abs with
  | nil => cases hmem
  | cons B rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, hnodup_rest⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · have hmap : rest.map (fun C => if C.absId == A.absId then { C with projs := projs' } else C) = rest :=
        (List.map_congr_left fun C hC => by
          have hne : C.absId ≠ A.absId := fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
          rw [beq_false_of_ne hne]; rfl).trans (List.map_id rest)
      have hfilt : rest.filter (fun C => C.absId != A.absId) = rest :=
        List.filter_eq_self.mpr fun C hC =>
          bne_iff_ne.mpr fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
      dsimp only [OwnAbsList]
      rw [List.map_cons, List.filter_cons, beq_self_eq_true, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hmap, hfilt]
      exact .rfl
    · have hne : B.absId ≠ A.absId := fun heq =>
        hnot (List.mem_map.mpr ⟨A, hmem_rest, heq.symm⟩)
      dsimp only [OwnAbsList] at ih ⊢
      rw [List.map_cons, List.filter_cons]
      simp only [beq_false_of_ne hne, bne_iff_ne.mpr hne, ↓reduceIte]
      exact (BI.sep_congr_right (ih hnodup_rest hmem_rest)).trans BI.sep_left_comm


end AbsModel

/-! ## Section 3: Environment & Whole-State Ownership (`OwnStateWith`, `OwnStateAt`, `OwnState`) -/

section StateModel

theorem valHasNoLoanShr_of_valHasNoBorrowMutAndLoans {v : LLBCSharp.Val}
    (h : valHasNoBorrowMutAndLoans v = Bool.true) : valHasNoLoanShr v = Bool.true := by
  induction v <;> simp_all [valHasNoBorrowMutAndLoans, valHasNoLoanShr]

theorem containsLoan_of_containsBorrowShrRes_state {Ω : State} {ℓ : LLBCSharp.Loan}
    (h : Ω.containsBorrowShrRes ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩
  · rw [← valContainsBorrowShrRes_eq] at hc
    exact Or.inl ⟨id, v, hg, valContainsLoan_of_containsBorrowShrRes hc⟩
  · exact Or.inr ⟨A, hA, regionAbs_containsLoan_of_containsBorrowShrRes hc⟩

theorem containsBorrowShrRes_of_val_findSharedLoan? {v w : LLBCSharp.Val} {ℓ ℓ' : LLBCSharp.Loan}
    (hf : v.findSharedLoan? ℓ = some w) (hc : w.containsBorrowShrRes ℓ' = Bool.true) :
    v.containsBorrowShrRes ℓ' = Bool.true := by
  induction v with
  | loanShr ℓ₀ u ih =>
    simp only [LLBCSharp.Val.findSharedLoan?] at hf
    split at hf
    · cases hf; simpa [LLBCSharp.Val.containsBorrowShrRes] using hc
    · simpa [LLBCSharp.Val.containsBorrowShrRes] using ih hf
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at hf; cases hf; simp [LLBCSharp.Val.containsBorrowShrRes, ih₀ h₀]
    | none => rw [h₀] at hf; simp [LLBCSharp.Val.containsBorrowShrRes, ih₁ hf]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [LLBCSharp.Val.containsBorrowShrRes] using ih (by simpa [LLBCSharp.Val.findSharedLoan?] using hf)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [LLBCSharp.Val.findSharedLoan?] at hf

theorem containsBorrowShrRes_of_findSharedLoanVal? {Ω : State} {w : LLBCSharp.Val} {ℓ ℓ' : LLBCSharp.Loan}
    (hf : Ω.findSharedLoanVal? ℓ = some w) (hc : w.containsBorrowShrRes ℓ' = Bool.true) :
    Ω.containsBorrowShrRes ℓ' := by
  simp only [LLBCSharp.State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases h₁ : (Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    rw [h₁] at hf; cases hf
    obtain ⟨⟨id, v⟩, hmem, hfv⟩ := List.exists_of_findSome?_eq_some h₁
    have hget := (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)).mp hmem
    exact Or.inl ⟨id, v, hget, containsBorrowShrRes_of_val_findSharedLoan? hfv hc⟩
  | none =>
    rw [h₁] at hf
    obtain ⟨A, hmemA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨v, hmemv, hfv⟩ := List.exists_of_findSome?_eq_some hfA
    refine Or.inr ⟨A, hmemA, ?_⟩
    simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_eq_true]
    exact ⟨v, hmemv, containsBorrowShrRes_of_val_findSharedLoan? hfv hc⟩

theorem containsSym_of_val_findSharedLoan? {v w : LLBCSharp.Val} {ℓ : LLBCSharp.Loan} {σ : SymId}
    (hf : v.findSharedLoan? ℓ = some w) (hc : w.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction v with
  | loanShr ℓ₀ u ih =>
    simp only [LLBCSharp.Val.findSharedLoan?] at hf; split at hf
    · cases hf; simpa [LLBCSharp.Val.containsSym] using hc
    · simpa [LLBCSharp.Val.containsSym] using ih hf
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at hf; cases hf; simp [LLBCSharp.Val.containsSym, ih₀ h₀]
    | none => rw [h₀] at hf; simp [LLBCSharp.Val.containsSym, ih₁ hf]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [LLBCSharp.Val.containsSym] using ih (by simpa [LLBCSharp.Val.findSharedLoan?] using hf)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [LLBCSharp.Val.findSharedLoan?] at hf

theorem not_freshSym_of_findSharedLoanVal? {Ω : State} {w : LLBCSharp.Val} {ℓ : LLBCSharp.Loan} {σ : SymId}
    (hf : Ω.findSharedLoanVal? ℓ = some w) (hc : w.containsSym σ = Bool.true) : ¬ Ω.FreshSym σ := by
  intro hfresh
  simp only [LLBCSharp.State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases h₁ : (Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    rw [h₁] at hf; cases hf
    obtain ⟨⟨id, v⟩, hmem, hfv⟩ := List.exists_of_findSome?_eq_some h₁
    exact hfresh (Or.inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)).mp hmem,
      containsSym_of_val_findSharedLoan? hfv hc⟩)
  | none =>
    rw [h₁] at hf
    obtain ⟨A, hmemA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨v, hmemv, hfv⟩ := List.exists_of_findSome?_eq_some hfA
    exact hfresh (Or.inr ⟨A, hmemA, (Bool.or_eq_true _ _).mpr (Or.inl (List.any_eq_true.mpr ⟨v, hmemv, containsSym_of_val_findSharedLoan? hfv hc⟩))⟩)

theorem containsLoan_of_val_findSharedLoan? {v w : LLBCSharp.Val} {ℓ ℓ' : LLBCSharp.Loan}
    (hf : v.findSharedLoan? ℓ = some w) (h : ℓ' = ℓ ∨ w.containsLoan ℓ' = Bool.true) :
    v.containsLoan ℓ' = Bool.true := by
  induction v with
  | loanShr ℓ₀ u ih =>
    simp only [LLBCSharp.Val.findSharedLoan?] at hf; split at hf
    · cases hf; simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true, beq_iff_eq]
      rcases h with rfl | hc
      · rename_i hbeq; simp only [beq_iff_eq] at hbeq; exact Or.inl hbeq.symm
      · exact Or.inr hc
    · simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
      exact Or.inr (ih hf)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at hf; cases hf; simp [LLBCSharp.Val.containsLoan, ih₀ h₀]
    | none => rw [h₀] at hf; simp [LLBCSharp.Val.containsLoan, ih₁ hf]
  | left _ _ ih | right _ _ ih =>
    simpa [LLBCSharp.Val.containsLoan] using ih (by simpa [LLBCSharp.Val.findSharedLoan?] using hf)
  | borrowMut _ _ ih =>
    simp [LLBCSharp.Val.containsLoan, ih (by simpa [LLBCSharp.Val.findSharedLoan?] using hf)]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [LLBCSharp.Val.findSharedLoan?] at hf

theorem containsLoan_of_findSharedLoanVal? {Ω : State} {w : LLBCSharp.Val} {ℓ ℓ' : LLBCSharp.Loan}
    (hf : Ω.findSharedLoanVal? ℓ = some w) (h : ℓ' = ℓ ∨ w.containsLoan ℓ' = Bool.true) :
    Ω.containsLoan ℓ' := by
  simp only [LLBCSharp.State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases h₁ : (Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    rw [h₁] at hf; cases hf
    obtain ⟨⟨id, v⟩, hmem, hfv⟩ := List.exists_of_findSome?_eq_some h₁
    exact Or.inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)).mp hmem,
      containsLoan_of_val_findSharedLoan? hfv h⟩
  | none =>
    rw [h₁] at hf
    obtain ⟨A, hmemA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨v, hmemv, hfv⟩ := List.exists_of_findSome?_eq_some hfA
    exact Or.inr ⟨A, hmemA, (Bool.or_eq_true _ _).mpr (Or.inl (List.any_eq_true.mpr ⟨v, hmemv, containsLoan_of_val_findSharedLoan? hfv h⟩))⟩

theorem evalVal_congr_findSharedLoanVal? {Ω Ω' : State} {ρ : DataEnv}
    {w : LLBCSharp.Val} {hv? : Option DataVal}
    (heval : LLBCSharp.EvalValData Ω ρ w hv?)
    (hmem : ∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.true → Ω.containsBorrowShrRes ℓ')
    (hfind : ∀ ℓ', Ω.containsBorrowShrRes ℓ' → Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ') :
    LLBCSharp.EvalValData Ω' ρ w hv? := by
  induction heval with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | symB σ τ => exact .symB σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun ℓ' h => hmem ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes, h])))
      (ih₁ (fun ℓ' h => hmem ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes, h])))
  | left τ _ ih => exact .left τ (ih (fun ℓ' h => hmem ℓ' (by simpa [LLBCSharp.Val.containsBorrowShrRes] using h)))
  | right τ _ ih => exact .right τ (ih (fun ℓ' h => hmem ℓ' (by simpa [LLBCSharp.Val.containsBorrowShrRes] using h)))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih (fun ℓ' h => hmem ℓ' (by simpa [LLBCSharp.Val.containsBorrowShrRes] using h)))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih (fun ℓ' h => hmem ℓ' (by simpa [LLBCSharp.Val.containsBorrowShrRes] using h)))
  | @borrowShr ℓ' τ u hv? hf _ ih =>
    have hf' : Ω'.findSharedLoanVal? ℓ' = some u := by
      rw [hfind ℓ' (hmem ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes])), hf]
    exact .borrowShr τ hf' (ih (fun ℓ'' h => containsBorrowShrRes_of_findSharedLoanVal? hf h))
  | @borrowRes ℓ' τ u hv? hf _ ih =>
    have hf' : Ω'.findSharedLoanVal? ℓ' = some u := by
      rw [hfind ℓ' (hmem ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes])), hf]
    exact .borrowRes τ hf' (ih (fun ℓ'' h => containsBorrowShrRes_of_findSharedLoanVal? hf h))
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

/-- Local `ShrCtx` agreement with `EvalValData` outside caller-reserved target loans `qTargets`. -/
def ShrCtxLocalEvalAgree (qTargets : FracMap) (Ω : State) (ρ : DataEnv) (S : ShrCtx) : Prop :=
  ∀ ℓ u_pl hv_s, qTargets ℓ = none → S ℓ = some (u_pl, hv_s) →
    ∃ w, Ω.findSharedLoanVal? ℓ = some w ∧ LLBCSharp.EvalValData Ω ρ w (some hv_s)

theorem ShrCtxLocalEvalAgree.congr_env {qTargets : FracMap} {Ω : State} {ρ₀ ρ₁ : DataEnv} {S : ShrCtx}
    (h : ShrCtxLocalEvalAgree qTargets Ω ρ₀ S)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    ShrCtxLocalEvalAgree qTargets Ω ρ₁ S := fun ℓ u_pl hv_s hq hS => by
  obtain ⟨w, hfind, heval⟩ := h ℓ u_pl hv_s hq hS
  refine ⟨w, hfind, LLBCSharp.EvalValData.congr_sym heval ?_ hsym⟩
  exact fun σ hc => not_freshSym_of_findSharedLoanVal? hfind hc

theorem ShrCtxLocalEvalAgree.congr_state {qTargets : FracMap}
    {Ω Ω' : State} {ρ : DataEnv} {S : ShrCtx}
    (h : ShrCtxLocalEvalAgree qTargets Ω ρ S)
    (hfind_shr : ∀ ℓ, qTargets ℓ = none → (S ℓ).isSome = Bool.true →
      Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ)
    (hfind_bor : ∀ ℓ, Ω.containsBorrowShrRes ℓ →
      Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ) :
    ShrCtxLocalEvalAgree qTargets Ω' ρ S := fun ℓ u_pl hv_s hq hS => by
  obtain ⟨w, hfind, heval⟩ := h ℓ u_pl hv_s hq hS
  refine ⟨w, by rw [hfind_shr ℓ hq (by simp [hS]), hfind], ?_⟩
  exact evalVal_congr_findSharedLoanVal? heval
    (fun ℓ' hc => containsBorrowShrRes_of_findSharedLoanVal? hfind hc) hfind_bor

section Entries

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Ownership entry for a live stack variable `x ↦ v` in `Ω.env`, backed by LLBC block `bi`
    on thread `γt` and Option A `OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym`. -/
def OwnVarEntry (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (ρ : DataEnv) (bMap : LLBCSharp.Var → Option PL.BlockId) (f_bor f_loan : FracMap)
    (x : LLBCSharp.Var) (v : LLBCSharp.Val) : IProp GF :=
  iprop(∃ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv : DataVal),
    ⌜bMap x = some bi ∧
     (v.isBot = Bool.false → ρ.lookup? (.prog x) = some hv)⌝ ∗
    (bi ↦var[γt] v_llbc) ∗
    OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym)

/-- Ownership entry for a live anonymous variable `u ↦ v` in `Ω.env`.
    When `uMap u = some u_pl`, `u_pl ↦anon[γt] v_llbc` holds in LLBC; when `uMap u = none`, `v`
    contains no mutable borrows or loans (`valHasNoBorrowMutAndLoans v = true`) and only pure/shared
    borrows are tracked in `OwnValLoanFrac`. -/
def OwnAnonEntry (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (ρ : DataEnv) (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed) (f_bor f_loan : FracMap)
    (u : LLBCSharp.Unnamed) (v : LLBCSharp.Val) : IProp GF :=
  match uMap u with
  | some u_pl =>
    iprop(∃ (v_llbc : LLBC.Val) (hv : DataVal),
      ⌜v.isBot = Bool.false → ρ.lookup? (.anon u) = some hv⌝ ∗
      (u_pl ↦anon[γt] v_llbc) ∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym)
  | none =>
    iprop(∃ (v_llbc : LLBC.Val) (hv : DataVal),
      ⌜valHasNoBorrowMutAndLoans v = Bool.true ∧
       (v.isBot = Bool.false → ρ.lookup? (.anon u) = some hv)⌝ ∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym)

/-- Unified ownership entry for any `id : LLBCSharp.Ident` in `Ω.env`. -/
def OwnIdEntry (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (ρ : DataEnv) (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
    (bMap : LLBCSharp.Var → Option PL.BlockId)
    (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap) :
    LLBCSharp.Ident → LLBCSharp.Val → IProp GF
  | .var x, v => OwnVarEntry γt L S S_sym ρ bMap (fracsEnv (.var x)) (loanFracsEnv (.var x)) x v
  | .unnamed u, v => OwnAnonEntry γt L S S_sym ρ uMap (fracsEnv (.unnamed u)) (loanFracsEnv (.unnamed u)) u v

theorem OwnVarEntry.congr_env {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ₀ ρ₁ : DataEnv}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {f_bor f_loan : FracMap}
    {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hx : v.isBot = Bool.false → ρ₁.lookup? (.prog x) = ρ₀.lookup? (.prog x))
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    OwnVarEntry (GF := GF) γt L S S_sym ρ₀ bMap f_bor f_loan x v ⊢
      OwnVarEntry γt L S S_sym ρ₁ bMap f_bor f_loan x v := by
  unfold OwnVarEntry
  iintro ⟨%bi, %v_llbc, %hv, ⟨%hb, %hr⟩, Hpt, Hv⟩
  iexists bi, v_llbc, hv
  isplitl []; · ipureintro; exact ⟨hb, fun hnb => (hx hnb).trans (hr hnb)⟩
  isplitl [Hpt]; · iexact Hpt
  · iapply (OwnValLoanFrac.congr_env hsym) $$ Hv

theorem OwnAnonEntry.congr_env {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ₀ ρ₁ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {f_bor f_loan : FracMap}
    {u : LLBCSharp.Unnamed} {v : LLBCSharp.Val}
    (hu : v.isBot = Bool.false → ρ₁.lookup? (.anon u) = ρ₀.lookup? (.anon u))
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    OwnAnonEntry (GF := GF) γt L S S_sym ρ₀ uMap f_bor f_loan u v ⊢
      OwnAnonEntry γt L S S_sym ρ₁ uMap f_bor f_loan u v := by
  unfold OwnAnonEntry
  cases uMap u with
  | some u_pl =>
    iintro ⟨%v_llbc, %hv, %hr, Hpt, Hv⟩
    iexists v_llbc, hv
    isplitl []; · ipureintro; exact fun hnb => (hu hnb).trans (hr hnb)
    isplitl [Hpt]; · iexact Hpt
    · iapply (OwnValLoanFrac.congr_env hsym) $$ Hv
  | none =>
    iintro ⟨%v_llbc, %hv, ⟨%hno, %hr⟩, Hv⟩
    iexists v_llbc, hv
    isplitl []; · ipureintro; exact ⟨hno, fun hnb => (hu hnb).trans (hr hnb)⟩
    · iapply (OwnValLoanFrac.congr_env hsym) $$ Hv

theorem OwnVarEntry.congr_loanMap {γt : LLBC.ThreadId} {L L' : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {f_bor f_loan : FracMap}
    {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnVarEntry (GF := GF) γt L S S_sym ρ bMap f_bor f_loan x v ⊢
      OwnVarEntry γt L' S S_sym ρ bMap f_bor f_loan x v := by
  unfold OwnVarEntry
  iintro ⟨%bi, %v_llbc, %hv, %hp, Hpt, Hv⟩
  iexists bi, v_llbc, hv
  isplitl []; · ipureintro; exact hp
  isplitl [Hpt]; · iexact Hpt
  · iapply (OwnValLoanFrac.congr_loanMap fun ℓ hc => (hL ℓ hc).symm) $$ Hv

theorem OwnAnonEntry.congr_loanMap {γt : LLBC.ThreadId} {L L' : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {f_bor f_loan : FracMap}
    {u : LLBCSharp.Unnamed} {v : LLBCSharp.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnAnonEntry (GF := GF) γt L S S_sym ρ uMap f_bor f_loan u v ⊢
      OwnAnonEntry γt L' S S_sym ρ uMap f_bor f_loan u v := by
  unfold OwnAnonEntry
  cases uMap u with
  | some u_pl =>
    iintro ⟨%v_llbc, %hv, %hr, Hpt, Hv⟩
    iexists v_llbc, hv
    isplitl []; · ipureintro; exact hr
    isplitl [Hpt]; · iexact Hpt
    · iapply (OwnValLoanFrac.congr_loanMap fun ℓ hc => (hL ℓ hc).symm) $$ Hv
  | none =>
    iintro ⟨%v_llbc, %hv, %hp, Hv⟩
    iexists v_llbc, hv
    isplitl []; · ipureintro; exact hp
    · iapply (OwnValLoanFrac.congr_loanMap fun ℓ hc => (hL ℓ hc).symm) $$ Hv

theorem OwnVarEntry.congr_shrCtx {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S S' : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {f_bor f_loan : FracMap}
    {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnVarEntry (GF := GF) γt L S S_sym ρ bMap f_bor f_loan x v ⊢
      OwnVarEntry γt L S' S_sym ρ bMap f_bor f_loan x v := by
  unfold OwnVarEntry
  iintro ⟨%bi, %v_llbc, %hv, %hp, Hpt, Hv⟩
  iexists bi, v_llbc, hv
  isplitl []; · ipureintro; exact hp
  isplitl [Hpt]; · iexact Hpt
  · iapply (OwnValLoanFrac.congr_shrCtx fun ℓ hc =>
      (hS ℓ (hc.elim LLBCSharp.Val.containsLoan_of_containsLoanShr valContainsLoan_of_containsBorrowShrRes)).symm) $$ Hv

theorem OwnAnonEntry.congr_shrCtx {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S S' : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {f_bor f_loan : FracMap}
    {u : LLBCSharp.Unnamed} {v : LLBCSharp.Val}
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAnonEntry (GF := GF) γt L S S_sym ρ uMap f_bor f_loan u v ⊢
      OwnAnonEntry γt L S' S_sym ρ uMap f_bor f_loan u v := by
  unfold OwnAnonEntry
  cases uMap u with
  | some u_pl =>
    iintro ⟨%v_llbc, %hv, %hr, Hpt, Hv⟩
    iexists v_llbc, hv
    isplitl []; · ipureintro; exact hr
    isplitl [Hpt]; · iexact Hpt
    · iapply (OwnValLoanFrac.congr_shrCtx fun ℓ hc =>
        (hS ℓ (hc.elim LLBCSharp.Val.containsLoan_of_containsLoanShr valContainsLoan_of_containsBorrowShrRes)).symm) $$ Hv
  | none =>
    iintro ⟨%v_llbc, %hv, %hp, Hv⟩
    iexists v_llbc, hv
    isplitl []; · ipureintro; exact hp
    · iapply (OwnValLoanFrac.congr_shrCtx fun ℓ hc =>
        (hS ℓ (hc.elim LLBCSharp.Val.containsLoan_of_containsLoanShr valContainsLoan_of_containsBorrowShrRes)).symm) $$ Hv

theorem OwnVarEntry.congr_symCtx {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : DataEnv}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {f_bor f_loan : FracMap}
    {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → S_sym σ = S_sym' σ) :
    OwnVarEntry (GF := GF) γt L S S_sym ρ bMap f_bor f_loan x v ⊢
      OwnVarEntry γt L S S_sym' ρ bMap f_bor f_loan x v := by
  unfold OwnVarEntry
  iintro ⟨%bi, %v_llbc, %hv, %hp, Hpt, Hv⟩
  iexists bi, v_llbc, hv
  isplitl []; · ipureintro; exact hp
  isplitl [Hpt]; · iexact Hpt
  · iapply (OwnValLoanFrac.congr_symCtx hsym) $$ Hv

theorem OwnAnonEntry.congr_symCtx {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {f_bor f_loan : FracMap}
    {u : LLBCSharp.Unnamed} {v : LLBCSharp.Val}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → S_sym σ = S_sym' σ) :
    OwnAnonEntry (GF := GF) γt L S S_sym ρ uMap f_bor f_loan u v ⊢
      OwnAnonEntry γt L S S_sym' ρ uMap f_bor f_loan u v := by
  unfold OwnAnonEntry
  cases uMap u with
  | some u_pl =>
    iintro ⟨%v_llbc, %hv, %hr, Hpt, Hv⟩
    iexists v_llbc, hv
    isplitl []; · ipureintro; exact hr
    isplitl [Hpt]; · iexact Hpt
    · iapply (OwnValLoanFrac.congr_symCtx hsym) $$ Hv
  | none =>
    iintro ⟨%v_llbc, %hv, %hp, Hv⟩
    iexists v_llbc, hv
    isplitl []; · ipureintro; exact hp
    · iapply (OwnValLoanFrac.congr_symCtx hsym) $$ Hv

theorem OwnVarEntry.congr_bMap {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {bMap bMap' : LLBCSharp.Var → Option PL.BlockId} {f_bor f_loan : FracMap}
    {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hb : bMap' x = bMap x) :
    OwnVarEntry (GF := GF) γt L S S_sym ρ bMap f_bor f_loan x v ⊢
      OwnVarEntry γt L S S_sym ρ bMap' f_bor f_loan x v := by
  unfold OwnVarEntry; rw [hb]

theorem OwnAnonEntry.congr_uMap {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed} {f_bor f_loan : FracMap}
    {u : LLBCSharp.Unnamed} {v : LLBCSharp.Val}
    (hu : uMap' u = uMap u) :
    OwnAnonEntry (GF := GF) γt L S S_sym ρ uMap f_bor f_loan u v ⊢
      OwnAnonEntry γt L S S_sym ρ uMap' f_bor f_loan u v := by
  unfold OwnAnonEntry; rw [hu]

theorem OwnIdEntry.congr_env {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ₀ ρ₁ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hid : v.isBot = Bool.false → ρ₁.lookup? (identKey id) = ρ₀.lookup? (identKey id))
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ₀ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry γt L S S_sym ρ₁ uMap bMap fracsEnv loanFracsEnv id v := by
  cases id with
  | var x => exact OwnVarEntry.congr_env hid hsym
  | unnamed u => exact OwnAnonEntry.congr_env hid hsym

theorem OwnIdEntry.congr_loanMap {γt : LLBC.ThreadId} {L L' : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry γt L' S S_sym ρ uMap bMap fracsEnv loanFracsEnv id v := by
  cases id with
  | var x => exact OwnVarEntry.congr_loanMap hL
  | unnamed u => exact OwnAnonEntry.congr_loanMap hL

theorem OwnIdEntry.congr_shrCtx {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S S' : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry γt L S' S_sym ρ uMap bMap fracsEnv loanFracsEnv id v := by
  cases id with
  | var x => exact OwnVarEntry.congr_shrCtx hS
  | unnamed u => exact OwnAnonEntry.congr_shrCtx hS

theorem OwnIdEntry.congr_symCtx {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → S_sym σ = S_sym' σ) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry γt L S S_sym' ρ uMap bMap fracsEnv loanFracsEnv id v := by
  cases id with
  | var x => exact OwnVarEntry.congr_symCtx hsym
  | unnamed u => exact OwnAnonEntry.congr_symCtx hsym

theorem OwnIdEntry.congr_uMap {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hu : ∀ u, id = .unnamed u → uMap' u = uMap u) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry γt L S S_sym ρ uMap' bMap fracsEnv loanFracsEnv id v := by
  cases id with
  | var x => exact .rfl
  | unnamed u => exact OwnAnonEntry.congr_uMap (hu u rfl)

theorem OwnIdEntry.congr_bMap {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap bMap' : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hb : ∀ x, id = .var x → bMap' x = bMap x) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry γt L S S_sym ρ uMap bMap' fracsEnv loanFracsEnv id v := by
  cases id with
  | var x => exact OwnVarEntry.congr_bMap (hb x rfl)
  | unnamed u => exact .rfl

theorem OwnIdEntry.congr_frac {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs fracs' loanFracs loanFracs' : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hf : fracs' id = fracs id) (hfl : loanFracs' id = loanFracs id := by rfl) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
      OwnIdEntry γt L S S_sym ρ uMap bMap fracs' loanFracs' id v := by
  cases id <;> simp only [OwnIdEntry, hf, hfl] <;> exact .rfl

end Entries

section WholeState

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Parameterized thread-local whole-state ownership tying `(Ω : LLBCSharp.State, ρ : SemEnv Eff)`
    to thread `γt` (via `OwnIdEntry γt`, `OwnAbsList γt`, `shrTokBag γt`, `symRawShrBagOf γt` —
    never holding `LLBCInv` or `LLBCThread γt`), stack/anonymous location maps `(bMap, uMap)`,
    shared-loan map `(L, S)`, symbolic realization map `S_sym : SymCtx` (with `Nodup` and domain
    coherence for `stateValSymBs Ω` and `A.projs`), explicit fractional shared-borrow conservation
    across `f_pool`, `Ω.env`, and `Ω.abs`, and external loan/shared-context pins `(L_ext, S_ext)`. -/
def OwnStateWith (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
    (bMap : LLBCSharp.Var → Option PL.BlockId)
    (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
    (fracsAbsReq fracsAbsOut : AbsId → FracMap)
    (f_pool qTargets : FracMap)
    (ls_pool : List LLBCSharp.Loan)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan)
    (S_ext : ShrCtx)
    (Ω : State) (ρ : SemEnv Eff) : IProp GF :=
  let f_total := FracMap.add f_pool
    (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))
  iprop(
    ⌜(Ω.abs.map RegionAbs.absId).Nodup ∧
     (stateValSymBs Ω).Nodup ∧
     (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
     (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, (S_sym p.symId).isSome = Bool.true) ∧
     ls_pool.Nodup ∧
     (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
     (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
     (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
       f_total ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
     (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
       optQpLe (fracsAbsReq A.absId ℓ) (f_total ℓ)) ∧
     (∀ ℓ q, qTargets ℓ = some q →
       Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ f_total ℓ = some q) ∧
     (∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
     (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
       ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
         ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
     ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
     (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
       Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
     (∀ ℓ us, S_ext ℓ = some us →
       (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us)⌝ ∗
    ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
    OwnAbsList γt M L S S_sym ρ fracsAbsReq fracsAbsOut Ω.abs ∗
    shrTokBag γt L S f_pool ls_pool ∗
    symRawShrBagOf γt S_sym (stateValSymBs Ω))

/-- The persistent nested shared-loan address agreement of `Ω.abs` is derivable from
    `OwnStateWith` (discharges `StmtSound.OwnStateHasAbsAddrAgree` unconditionally). -/
theorem OwnStateWith.absAddrAgree {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      AbsNestedShrAddrAgree L S Ω ∗
      OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨%hp, Henv, Habs, Hpool, Hsb⟩
  icases OwnAbsList.addrAgree $$ Habs with ⟨#Hag, Habs⟩
  isplitl []; · iapply AbsNestedShrAddrAgree.of_triples; iexact Hag
  isplitl []; · ipureintro; exact hp
  iframe Henv Habs Hpool Hsb

theorem OwnStateWith.congr_env {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ ρ' : SemEnv Eff}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.getVar (.sym σ) = ρ.getVar (.sym σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.getVar (identKey id) = ρ.getVar (identKey id))
    (hback : ∀ A ∈ Ω.abs, ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ' := by
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_env, %hshr_abs,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  isplitl []
  · ipureintro
    refine ⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_env, hshr_abs, hqt, hS, ?_,
      hagree.congr_env (fun σ hnf => by simpa [SemEnv.getVar] using (hsym σ hnf).symm), hL_ext, hS_ext⟩
    intro ℓ v_shr hf
    obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hf
    exact ⟨u_pl, hv_s, hSℓ, hns,
      hm.congr_env (fun σ hc => by
        simpa [SemEnv.getVar] using (hsym σ (not_freshSym_of_findSharedLoanVal? hf hc)).symm)⟩
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_env (fun hnb => by simpa [SemEnv.getVar] using hid id v hget hnb) fun σ hcs => by
        simpa [SemEnv.getVar] using (hsym σ (fun hf => hf (Or.inl ⟨id, v, hget, hcs⟩))).symm) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsList.congr_env hback) $$ Habs
  · iframe Hpool Hsb

theorem OwnStateWith.congr_symCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → S_sym' σ = S_sym σ)
    (hproj_sym : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, S_sym' p.symId = S_sym p.symId := by
      intro A hA p hp
      exact hsym p.symId fun hf => hf (Or.inr ⟨A, hA,
        (Bool.or_eq_true _ _).mpr (Or.inr (List.any_eq_true.mpr ⟨p, hp, by
          cases p <;> simp [LLBCSharp.AbsProj.symId, LLBCSharp.AbsProj.containsSym]⟩))⟩)) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith γt M L S S_sym' uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_env, %hshr_abs,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  isplitl []
  · ipureintro
    refine ⟨hnd, hsb_nd,
      fun σ hmem => by
        rw [hsym σ (fun hf => hf (mem_stateValSymBs_imp_containsSym hmem))]
        exact hsb_some σ hmem,
      fun A hA p hp => by
        rw [hproj_sym A hA p hp]; exact hproj_some A hA p hp,
      hls, hcov, hpool_res, hshr_env, hshr_abs, hqt, hS, ?_, hagree, hL_ext, hS_ext⟩
    intro ℓ v_shr hf
    obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hf
    exact ⟨u_pl, hv_s, hSℓ, hns,
      hm.congr_symCtx (fun σ hc => (hsym σ (not_freshSym_of_findSharedLoanVal? hf
        (valContainsSym_of_valContainsSymB hc))).symm)⟩
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_symCtx fun σ hcs =>
        (hsym σ (fun hf => hf (Or.inl ⟨id, v, hget, hcs⟩))).symm) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsList.congr_symCtx fun A hA σ hcs =>
      hsym σ (fun hf => hf (Or.inr ⟨A, hA, (Bool.or_eq_true _ _).mpr (Or.inr hcs)⟩))) $$ Habs
  isplitl [Hpool]; · iexact Hpool
  · iapply (symRawShrBagOf_congr_symCtx fun σ hmem =>
      hsym σ (fun hf => hf (mem_stateValSymBs_imp_containsSym hmem))) $$ Hsb

end WholeState

/-! ## Section 4: Footprint Focusing, Shared-Pool, Abstraction & Block Lemmas -/

section StateLemmas

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem OwnStateWith.focus_id {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hget : Ω id = some v) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v ∗
      (OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v -∗
        OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ) := by
  unfold OwnStateWith
  iintro ⟨%hp, Henv, Habs, Hpool, Hsb⟩
  icases BI.BigSepM.bigSepM_lookup_acc (M := LLBCSharp.StateF) hget $$ Henv with ⟨Hid, Hclose⟩
  isplitl [Hid]; · iexact Hid
  · iintro Hid'
    isplitl []; · ipureintro; exact hp
    isplitl [Hclose Hid']
    · iapply Hclose $$ Hid'
    · iframe Habs Hpool Hsb

theorem OwnStateWith.focus_id_update_sym_acc {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hget : Ω id = some v) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v ∗
        symRawShrBagOf γt S_sym (valAllSymBs v) ∗
        (∀ (w : LLBCSharp.Val) (S_sym' : SymCtx) (f_w fl_w : FracMap)
           (uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed)
           (bMap' : LLBCSharp.Var → Option PL.BlockId)
           (f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan),
          ⌜(stateValSymBs (Ω.set id w)).Nodup ∧
           (∀ σ ∈ stateValSymBs (Ω.set id w), (S_sym' σ).isSome = Bool.true) ∧
           (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, (S_sym' p.symId).isSome = Bool.true) ∧
           (∀ id' u', id' ≠ id → Ω id' = some u' → ∀ σ, u'.containsSym σ = Bool.true → S_sym' σ = S_sym σ) ∧
           (∀ A ∈ Ω.abs, ∀ σ, A.containsSym σ = Bool.true → S_sym' σ = S_sym σ) ∧
           (∀ u', id ≠ .unnamed u' → Ω (.unnamed u') ≠ none → uMap' u' = uMap u') ∧
           (∀ x', id ≠ .var x' → Ω (.var x') ≠ none → bMap' x' = bMap x') ∧
           ls_pool'.Nodup ∧
           (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool') ∧
           (∀ ℓ, (Ω.set id w).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
           (∀ ℓ, (∃ id' u', (Ω.set id w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
             FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
               (fun id' => if id' == id then f_w else fracsEnv id'))
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
             foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then fl_w else loanFracsEnv id') ℓ) ∧
           (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
             optQpLe (fracsAbsReq A.absId ℓ)
               (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
                 (fun id' => if id' == id then f_w else fracsEnv id'))
                 (foldAbsFrac Ω.abs fracsAbsOut)) ℓ)) ∧
           (∀ ℓ q, qTargets ℓ = some q →
             (Ω.set id w).containsBorrowShrRes ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
             FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
               (fun id' => if id' == id then f_w else fracsEnv id'))
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q) ∧
           (∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
               (fun id' => if id' == id then f_w else fracsEnv id'))
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
             (S ℓ).isSome = Bool.true) ∧
           (∀ ℓ v_shr, (Ω.set id w).findSharedLoanVal? ℓ = some v_shr →
             ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
               ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym') ∧
           ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ.vars S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
             (Ω.set id w).containsLoan ℓ ∧ w.containsLoanShr ℓ = Bool.false ∧
               w.containsLoanMut ℓ = Bool.false)⌝ -∗
          (shrTokBag γt L S f_pool ls_pool -∗ |={M}=> shrTokBag γt L S f_pool' ls_pool') -∗
          symRawShrBagOf γt S_sym' (valAllSymBs w) -∗
          OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
          |={M}=> OwnStateWith γt M L S S_sym' uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id')
            fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ)) := by
  unfold OwnStateWith
  iintro ⟨⟨%hnd, _, _, _, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  have hsb_split' : (stateValSymBs Ω).Perm
      (valAllSymBs v ++ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs))) := by
    dsimp only [stateValSymBs]
    rw [← List.append_assoc]
    exact List.Perm.append_right _ (stateEnvSymBs_delete hget)
  icases (symRawShrBagOf_perm hsb_split' |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb with ⟨Hsb_v, Hsb_rem⟩
  isplitl [Hid]; · iexact Hid
  isplitl [Hsb_v]; · iexact Hsb_v
  iintro %w %S_sym' %f_w %fl_w %uMap' %bMap' %f_pool' %ls_pool' %hp Hpool_fupd Hsb_w Hw
  rcases hp with ⟨hsb_nd', hsb_some', hproj_some', hsym_env', hsym_abs',
    hu_eq, hb_eq, hls', hcov', hpool_res', hshr_e', hshr_a', hqt', hS', hval', hagree', hL_ext_w⟩
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.set id w).containsLoan ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      ¬ (Ω.set id w).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨_, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
    obtain ⟨hcl', hw_nshr, hw_nmut⟩ := hL_ext_w ℓ ℓ_pl hLe
    refine ⟨hcl', ?_, ?_, heqL⟩
    · rintro (⟨id', u', hg, hcs⟩ | hA)
      · rw [LLBCSharp.State.set_apply] at hg; split at hg
        · cases hg; rw [hw_nshr] at hcs; cases hcs
        · exact hnshr (Or.inl ⟨id', u', hg, hcs⟩)
      · exact hnshr (Or.inr hA)
    · rintro (⟨id', u', hg, hcm⟩ | hA)
      · rw [LLBCSharp.State.set_apply] at hg; split at hg
        · cases hg; rw [hw_nmut] at hcm; cases hcm
        · exact hnmut (Or.inl ⟨id', u', hg, hcm⟩)
      · exact hnmut (Or.inr hA)
  ihave Hp' := Hpool_fupd $$ Hpool
  imod Hp' with Hpool'
  imodintro
  isplitl []; · ipureintro; exact ⟨hnd, hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res', hshr_e', hshr_a',
      hqt', hS', hval', hagree', hL_ext', hS_ext⟩
  dsimp only [LLBCSharp.State.set]
  isplitl [Hrest Hw]
  · iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hw]; · iexact Hw
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
            (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) id' = some u' →
          OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' := by
        intro id' u' hdel
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne
          have hne' : id ≠ id' := hne
          have hget' : Ω id' = some u' := hdel
          have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym ρ.vars uMap' bMap fracsEnv loanFracsEnv id' u' :=
            OwnIdEntry.congr_uMap fun u heq => by subst heq; exact hu_eq u hne' (by simp [hget'])
          have h2 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap' bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' :=
            OwnIdEntry.congr_bMap fun x heq => by subst heq; exact hb_eq x hne' (by simp [hget'])
          have h3 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' :=
            OwnIdEntry.congr_symCtx fun σ hcs => (hsym_env' id' u' hne'.symm hget' σ hcs).symm
          have h4 : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
                (fun id' => if id' == id then f_w else fracsEnv id')
                (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' :=
            OwnIdEntry.congr_frac (by simp [hne'.symm]) (by simp [hne'.symm])
          exact ((h1.trans h2).trans h3).trans h4
      iapply (BI.BigSepM.bigSepM_mono hmono) $$ Hrest
  isplitl [Habs]
  · iapply (OwnAbsList.congr_symCtx fun A hA σ hcs =>
      hsym_abs' A hA σ (by simp only [LLBCSharp.RegionAbs.containsSym, hcs, Bool.or_true])) $$ Habs
  isplitl [Hpool']; · iexact Hpool'
  · have hsym_rem : ∀ σ ∈ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs)), S_sym' σ = S_sym σ := by
      intro σ hm
      rcases List.mem_append.mp hm with he | ha
      · obtain ⟨id', u', hdel, hcs⟩ := mem_stateEnvSymBs_iff.mp he
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne
          exact hsym_env' id' u' (Ne.symm hne) hdel σ (valContainsSym_of_valContainsSymB hcs)
      · obtain ⟨A, hA, ha'⟩ := List.mem_flatMap.mp ha
        obtain ⟨u, hu, hus⟩ := List.mem_flatMap.mp ha'
        refine hsym_abs' A hA σ ?_
        simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
          Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨u, hu, valContainsSym_of_valContainsSymB (mem_valAllSymBs_iff.mp hus)⟩
    have hsb_split_w : (stateValSymBs { Ω with env := Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env id w }).Perm
        (valAllSymBs w ++ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) ++
          Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs))) := by
      dsimp only [stateValSymBs]
      rw [← List.append_assoc]
      exact List.Perm.append_right _ (stateEnvSymBs_insert_delete)
    iapply (symRawShrBagOf_perm hsb_split_w).mpr
    iapply (symRawShrBagOf_append _ _).mpr
    isplitl [Hsb_w]; · iexact Hsb_w
    · iapply (symRawShrBagOf_congr_symCtx hsym_rem) $$ Hsb_rem

theorem OwnStateWith.focus_id_update_acc {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hget : Ω id = some v) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v ∗
        (∀ (w : LLBCSharp.Val) (f_w fl_w : FracMap)
           (uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed)
           (bMap' : LLBCSharp.Var → Option PL.BlockId)
           (f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan),
          ⌜(valAllSymBs w).Perm (valAllSymBs v) ∧
           (∀ u', id ≠ .unnamed u' → Ω (.unnamed u') ≠ none → uMap' u' = uMap u') ∧
           (∀ x', id ≠ .var x' → Ω (.var x') ≠ none → bMap' x' = bMap x') ∧
           ls_pool'.Nodup ∧
           (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool') ∧
           (∀ ℓ, (Ω.set id w).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
           (∀ ℓ, (∃ id' u', (Ω.set id w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
             FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
               (fun id' => if id' == id then f_w else fracsEnv id'))
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
             foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then fl_w else loanFracsEnv id') ℓ) ∧
           (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
             optQpLe (fracsAbsReq A.absId ℓ)
               (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
                 (fun id' => if id' == id then f_w else fracsEnv id'))
                 (foldAbsFrac Ω.abs fracsAbsOut)) ℓ)) ∧
           (∀ ℓ q, qTargets ℓ = some q →
             (Ω.set id w).containsBorrowShrRes ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
             FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
               (fun id' => if id' == id then f_w else fracsEnv id'))
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q) ∧
           (∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
               (fun id' => if id' == id then f_w else fracsEnv id'))
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
             (S ℓ).isSome = Bool.true) ∧
           (∀ ℓ v_shr, (Ω.set id w).findSharedLoanVal? ℓ = some v_shr →
             ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
               ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
           ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ.vars S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
             (Ω.set id w).containsLoan ℓ ∧ w.containsLoanShr ℓ = Bool.false ∧
               w.containsLoanMut ℓ = Bool.false)⌝ -∗
          (shrTokBag γt L S f_pool ls_pool -∗ |={M}=> shrTokBag γt L S f_pool' ls_pool') -∗
          OwnIdEntry γt L S S_sym ρ.vars uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
          |={M}=> OwnStateWith γt M L S S_sym uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id')
            fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ)) := by
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_env, %hshr_abs,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  ihave Hst0 : OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ $$ [Henv Habs Hpool Hsb]
  · unfold OwnStateWith
    isplitl []
    · ipureintro; exact ⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_env,
        hshr_abs, hqt, hS, hval, hagree, hL_ext, hS_ext⟩
    · iframe Henv Habs Hpool Hsb
  icases (OwnStateWith.focus_id_update_sym_acc hget) $$ Hst0 with ⟨Hid, Hsb_v, Hclose⟩
  isplitl [Hid]; · iexact Hid
  iintro %w %f_w %fl_w %uMap' %bMap' %f_pool' %ls_pool'
    ⟨%hperm_w, %hu_eq, %hb_eq, %hls', %hcov', %hpool_res', %hshr_e', %hshr_a', %hqt', %hS', %hval', %hagree', %hL_ext_w⟩
    Hpool_fupd Hw
  have hset_perm : (stateValSymBs (Ω.set id w)).Perm (stateValSymBs Ω) := by
    dsimp only [LLBCSharp.State.set, stateValSymBs]
    have h1 : (stateEnvSymBs (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env id w)).Perm
        (valAllSymBs w ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id)) :=
      stateEnvSymBs_insert_delete
    have h2 : (stateEnvSymBs Ω.env).Perm (valAllSymBs v ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id)) :=
      stateEnvSymBs_delete hget
    exact List.Perm.append_right _ (h1.trans ((List.Perm.append_right _ hperm_w).trans h2.symm))
  have hsb_nd' : (stateValSymBs (Ω.set id w)).Nodup := hset_perm.nodup_iff.mpr hsb_nd
  have hsb_some' : ∀ σ ∈ stateValSymBs (Ω.set id w), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_some σ (hset_perm.subset hm)
  ihave Hsb_w : symRawShrBagOf (GF := GF) γt S_sym (valAllSymBs w) $$ [Hsb_v]
  · iapply (symRawShrBagOf_perm hperm_w.symm) $$ Hsb_v
  ihave Hfin : iprop(|={M}=> OwnStateWith γt M L S S_sym uMap' bMap'
      (fun id' => if id' == id then f_w else fracsEnv id')
      (fun id' => if id' == id then fl_w else loanFracsEnv id')
      fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ) $$ [Hclose Hpool_fupd Hsb_w Hw]
  · iapply Hclose $$ %w %S_sym %f_w %fl_w %uMap' %bMap' %f_pool' %ls_pool'
      %⟨hsb_nd', hsb_some', hproj_some, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
        hu_eq, hb_eq, hls', hcov', hpool_res', hshr_e', hshr_a', hqt', hS', hval', hagree', hL_ext_w⟩
      Hpool_fupd Hsb_w Hw
  imod Hfin with Hfin'
  imodintro
  iapply (by unfold OwnStateWith; exact .rfl :
    OwnStateWith (GF := GF) γt M L S S_sym uMap' bMap'
      (fun id' => if id' == id then f_w else fracsEnv id')
      (fun id' => if id' == id then fl_w else loanFracsEnv id')
      fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ ⊢ _) $$ Hfin'

theorem OwnStateWith.insert_id_sym {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap bMap' : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' qTargets : FracMap} {ls_pool ls_pool' : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : LLBCSharp.Ident} {w : LLBCSharp.Val} {f_w fl_w : FracMap}
    (hnone : Ω id = none)
    (hsb_nd' : (stateValSymBs (Ω.set id w)).Nodup)
    (hsb_some' : ∀ σ ∈ stateValSymBs (Ω.set id w), (S_sym' σ).isSome = Bool.true)
    (hproj_some' : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, (S_sym' p.symId).isSome = Bool.true)
    (hsym_env' : ∀ id' u', Ω id' = some u' → ∀ σ, u'.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hsym_abs' : ∀ A ∈ Ω.abs, ∀ σ, A.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hu_eq : ∀ u', id ≠ .unnamed u' → Ω (.unnamed u') ≠ none → uMap' u' = uMap u')
    (hb_eq : ∀ x', id ≠ .var x' → Ω (.var x') ≠ none → bMap' x' = bMap x')
    (hls' : ls_pool'.Nodup)
    (hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool')
    (hpool_res' : ∀ ℓ, (Ω.set id w).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ))
    (hshr_e' : ∀ ℓ, (∃ id' u', (Ω.set id w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
      foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then fl_w else loanFracsEnv id') ℓ)
    (hshr_a' : ∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
          (fun id' => if id' == id then f_w else fracsEnv id'))
          (foldAbsFrac Ω.abs fracsAbsOut)) ℓ))
    (hqt' : ∀ ℓ q, qTargets ℓ = some q →
      (Ω.set id w).containsBorrowShrRes ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q)
    (hS' : ∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
      (S ℓ).isSome = Bool.true)
    (hval' : ∀ ℓ v_shr, (Ω.set id w).findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym')
    (hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ.vars S)
    (hL_ext_w : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (shrTokBag γt L S f_pool ls_pool -∗ |={M}=> shrTokBag γt L S f_pool' ls_pool') -∗
      symRawShrBagOf γt S_sym' (valAllSymBs w) -∗
      OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
      |={M}=> OwnStateWith γt M L S S_sym' uMap' bMap'
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id')
        fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%hnd, _, _, _, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
    Hpool_fupd Hsb_w Hw
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.set id w).containsLoan ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      ¬ (Ω.set id w).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
    obtain ⟨hw_nshr, hw_nmut⟩ := hL_ext_w ℓ ℓ_pl hLe
    refine ⟨?_, ?_, ?_, heqL⟩
    · rcases hcl with ⟨id', u', hg, hc⟩ | hA
      · have hne : id' ≠ id := fun heq => by subst heq; rw [hnone] at hg; cases hg
        exact Or.inl ⟨id', u', by rw [LLBCSharp.State.set_apply]; simp [hne, hg], hc⟩
      · exact Or.inr hA
    · rintro (⟨id', u', hg, hcs⟩ | hA)
      · rw [LLBCSharp.State.set_apply] at hg; split at hg
        · cases hg; rw [hw_nshr] at hcs; cases hcs
        · exact hnshr (Or.inl ⟨id', u', hg, hcs⟩)
      · exact hnshr (Or.inr hA)
    · rintro (⟨id', u', hg, hcm⟩ | hA)
      · rw [LLBCSharp.State.set_apply] at hg; split at hg
        · cases hg; rw [hw_nmut] at hcm; cases hcm
        · exact hnmut (Or.inl ⟨id', u', hg, hcm⟩)
      · exact hnmut (Or.inr hA)
  ihave Hp' := Hpool_fupd $$ Hpool
  imod Hp' with Hpool'
  imodintro
  isplitl []
  · ipureintro
    exact ⟨hnd, hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res', hshr_e', hshr_a',
      hqt', hS', hval', hagree', hL_ext', hS_ext⟩
  dsimp only [LLBCSharp.State.set]
  isplitl [Henv Hw]
  · iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hnone).2
    isplitl [Hw]; · iexact Hw
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) Ω.env id' = some u' →
          OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' := by
        intro id' u' hget'
        have hget'_s : Ω id' = some u' := hget'
        have hne' : id ≠ id' := fun heq => by rw [← heq, hnone] at hget'_s; cases hget'_s
        have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym ρ.vars uMap' bMap fracsEnv loanFracsEnv id' u' :=
          OwnIdEntry.congr_uMap fun u heq => by subst heq; exact hu_eq u hne' (by simp [hget'_s])
        have h2 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap' bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' :=
          OwnIdEntry.congr_bMap fun x heq => by subst heq; exact hb_eq x hne' (by simp [hget'_s])
        have h3 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' :=
          OwnIdEntry.congr_symCtx fun σ hcs => (hsym_env' id' u' hget'_s σ hcs).symm
        have h4 : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
              (fun id' => if id' == id then f_w else fracsEnv id')
              (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' :=
          OwnIdEntry.congr_frac (by simp [hne'.symm]) (by simp [hne'.symm])
        exact ((h1.trans h2).trans h3).trans h4
      iapply (BI.BigSepM.bigSepM_mono hmono) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsList.congr_symCtx fun A hA σ hcs =>
      hsym_abs' A hA σ (by simp only [LLBCSharp.RegionAbs.containsSym, hcs, Bool.or_true])) $$ Habs
  isplitl [Hpool']; · iexact Hpool'
  · have hsb_perm : (stateValSymBs { Ω with env := Iris.Std.PartialMap.insert Ω.env id w }).Perm
        (valAllSymBs w ++ stateValSymBs Ω) := by
      dsimp only [stateValSymBs]; rw [← List.append_assoc]
      exact List.Perm.append_right _ (stateEnvSymBs_insert hnone)
    have hsym_old : ∀ σ ∈ stateValSymBs Ω, S_sym' σ = S_sym σ := by
      intro σ hm
      rcases List.mem_append.mp hm with he | ha
      · obtain ⟨id', u', hg, hcs⟩ := mem_stateEnvSymBs_iff.mp he
        exact hsym_env' id' u' hg σ (valContainsSym_of_valContainsSymB hcs)
      · obtain ⟨A, hA, ha'⟩ := List.mem_flatMap.mp ha
        obtain ⟨u, hu, hus⟩ := List.mem_flatMap.mp ha'
        refine hsym_abs' A hA σ ?_
        simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
          Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨u, hu, valContainsSym_of_valContainsSymB (mem_valAllSymBs_iff.mp hus)⟩
    iapply (symRawShrBagOf_perm hsb_perm).mpr
    iapply (symRawShrBagOf_append _ _).mpr
    isplitl [Hsb_w]; · iexact Hsb_w
    · iapply (symRawShrBagOf_congr_symCtx hsym_old) $$ Hsb

theorem OwnStateWith.insert_id {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap bMap' : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' qTargets : FracMap} {ls_pool ls_pool' : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : LLBCSharp.Ident} {w : LLBCSharp.Val} {f_w fl_w : FracMap}
    (hnone : Ω id = none)
    (hval_sym : valAllSymBs w = [] := by rfl)
    (hu_eq : ∀ u', id ≠ .unnamed u' → Ω (.unnamed u') ≠ none → uMap' u' = uMap u')
    (hb_eq : ∀ x', id ≠ .var x' → Ω (.var x') ≠ none → bMap' x' = bMap x')
    (hls' : ls_pool'.Nodup)
    (hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool')
    (hpool_res' : ∀ ℓ, (Ω.set id w).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ))
    (hshr_e' : ∀ ℓ, (∃ id' u', (Ω.set id w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
      foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then fl_w else loanFracsEnv id') ℓ)
    (hshr_a' : ∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
          (fun id' => if id' == id then f_w else fracsEnv id'))
          (foldAbsFrac Ω.abs fracsAbsOut)) ℓ))
    (hqt' : ∀ ℓ q, qTargets ℓ = some q →
      (Ω.set id w).containsBorrowShrRes ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q)
    (hS' : ∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
      (S ℓ).isSome = Bool.true)
    (hval' : ∀ ℓ v_shr, (Ω.set id w).findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym)
    (hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ.vars S)
    (hL_ext_w : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (shrTokBag γt L S f_pool ls_pool -∗ |={M}=> shrTokBag γt L S f_pool' ls_pool') -∗
      OwnIdEntry γt L S S_sym ρ.vars uMap' bMap'
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
      |={M}=> OwnStateWith γt M L S S_sym uMap' bMap'
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id')
        fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hrest_pure⟩, Henv, Habs, Hpool, Hsb⟩
  have hperm : (stateValSymBs (Ω.set id w)).Perm (stateValSymBs Ω) := by
    dsimp only [LLBCSharp.State.set, stateValSymBs]
    have h1 := stateEnvSymBs_insert (v := w) hnone
    rw [hval_sym, List.nil_append] at h1
    exact List.Perm.append_right _ h1
  have hsb_nd' : (stateValSymBs (Ω.set id w)).Nodup := hperm.nodup_iff.mpr hsb_nd
  have hsb_some' : ∀ σ ∈ stateValSymBs (Ω.set id w), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_some σ (hperm.subset hm)
  iintro Hpool_fupd Hw
  have Hsb_w : (emp : IProp GF) ⊢ symRawShrBagOf γt S_sym (valAllSymBs w) := by
    rw [hval_sym]; exact .rfl
  ihave Hsb_w0 : symRawShrBagOf (GF := GF) γt S_sym (valAllSymBs w) $$ []
  · iapply Hsb_w; ipureintro; trivial
  ihave Hfin : iprop(|={M}=> OwnStateWith γt M L S S_sym uMap' bMap'
      (fun id' => if id' == id then f_w else fracsEnv id')
      (fun id' => if id' == id then fl_w else loanFracsEnv id')
      fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ) $$
      [Henv Habs Hpool Hsb Hpool_fupd Hsb_w0 Hw]
  · iapply (OwnStateWith.insert_id_sym hnone hsb_nd' hsb_some' hproj_some
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hu_eq hb_eq hls' hcov' hpool_res'
      hshr_e' hshr_a' hqt' hS' hval' hagree' hL_ext_w) $$
      [Henv Habs Hpool Hsb] Hpool_fupd Hsb_w0 Hw
    · unfold OwnStateWith; isplitl []; · ipureintro; exact ⟨hnd, hsb_nd, hsb_some, hproj_some, hrest_pure⟩
      iframe Henv Habs Hpool Hsb
  imod Hfin with Hfin'
  imodintro
  iapply (by unfold OwnStateWith; exact .rfl :
    OwnStateWith (GF := GF) γt M L S S_sym uMap' bMap'
      (fun id' => if id' == id then f_w else fracsEnv id')
      (fun id' => if id' == id then fl_w else loanFracsEnv id')
      fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ ⊢ _) $$ Hfin'

theorem stateLookup_hole_env {Ω : State} {h : LLBCSharp.Hole} {u : LLBCSharp.Val}
    (hnotAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) :
    ∃ id vh v, h = LLBCSharp.Hole.append (.id id) vh ∧ Ω id = some v ∧ v.lookup vh = some u := by
  obtain ⟨id, vh, rfl⟩ := holeDecompose h hnotAbs
  cases hget : Ω id with
  | none =>
    have hnone := LLBCSharp.State.lookup_append_none (Ω := Ω) (h := .id id) hget vh
    rw [hnone] at hlook; cases hlook
  | some v =>
    refine ⟨id, vh, v, rfl, hget, ?_⟩
    rw [LLBCSharp.State.lookup_append (Ω := Ω) (h := .id id) hget] at hlook
    exact hlook

theorem stateUpdate_hole_env {Ω Ω' : State} {h : LLBCSharp.Hole} {w u : LLBCSharp.Val}
    (hnotAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') :
    ∃ id vh v v', h = LLBCSharp.Hole.append (.id id) vh ∧
      Ω id = some v ∧ v.lookup vh = some u ∧ v.update vh w = some v' ∧ Ω' = Ω.set id v' := by
  obtain ⟨id, vh, v, rfl, hget, hvl⟩ := stateLookup_hole_env hnotAbs hlook
  obtain ⟨v', hvupd, hsupd⟩ := LLBCSharp.State.update_append_inv (Ω := Ω) (h := .id id) hget vh hupd
  simp only [LLBCSharp.State.update, Option.some.injEq] at hsupd
  exact ⟨id, vh, v, v', rfl, hget, hvl, hvupd, hsupd.symm⟩

/-- Runtime `LLBC.Iris.RtLoc` corresponding to an `LLBCSharp.Ident` under `(uMap, bMap)`. -/
def idRtLoc? (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
    (bMap : LLBCSharp.Var → Option PL.BlockId) : LLBCSharp.Ident → Option LLBC.Iris.RtLoc
  | .var x => (bMap x).map LLBC.Iris.RtLoc.block
  | .unnamed u => (uMap u).map LLBC.Iris.RtLoc.anon

/-- Optional LLBC points-to assertion `(loc ↦llbc[γt] v_llbc)` when `loc? = some loc`. -/
def optPointsToLoc (γt : LLBC.ThreadId) (loc? : Option LLBC.Iris.RtLoc) (v_llbc : LLBC.Val) : IProp GF :=
  match loc? with
  | some loc => iprop(loc ↦llbc[γt] v_llbc)
  | none => iprop(emp)

instance instTimelessOptPointsToLoc (γt : LLBC.ThreadId) (loc? : Option LLBC.Iris.RtLoc) (v_llbc : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (optPointsToLoc (GF := GF) γt loc? v_llbc) := by
  cases loc? <;> unfold optPointsToLoc <;> infer_instance

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
/-- Unified characterization of `OwnIdEntry` via `optPointsToLoc γt (idRtLoc? uMap bMap id)` and
    `OwnValLoanFrac γt`. -/
theorem OwnIdEntry_equiv {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    (id : LLBCSharp.Ident) (v : LLBCSharp.Val) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊣⊢
      iprop(∃ (v_llbc : LLBC.Val) (hv : DataVal),
        ⌜(match id with | .var _ => (idRtLoc? uMap bMap id).isSome = Bool.true | .unnamed _ => True) ∧
         (idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v = Bool.true) ∧
         (v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv)⌝ ∗
        optPointsToLoc γt (idRtLoc? uMap bMap id) v_llbc ∗
        OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym) := by
  cases id with
  | var x =>
    dsimp only [OwnIdEntry, OwnVarEntry, idRtLoc?, identKey]
    cases hb : bMap x with
    | none =>
      refine ⟨?_, ?_⟩
      · iintro ⟨%bi, %_, %_, ⟨%h, _⟩, _⟩; cases h
      · iintro ⟨%_, %_, ⟨%h, _⟩, _⟩; simp at h
    | some bi =>
      dsimp only [Option.map, optPointsToLoc, LLBC.Iris.pointsToVar]
      refine ⟨?_, ?_⟩
      · iintro ⟨%bi', %v_llbc, %hv, ⟨%heq, %hr⟩, Hpt, Hv⟩
        cases heq
        iexists v_llbc, hv
        isplitl []; · ipureintro; exact ⟨rfl, (fun h => nomatch h), hr⟩
        iframe Hpt Hv
      · iintro ⟨%v_llbc, %hv, ⟨_, _, %hr⟩, Hpt, Hv⟩
        iexists bi, v_llbc, hv
        isplitl []; · ipureintro; exact ⟨rfl, hr⟩
        iframe Hpt Hv
  | unnamed u =>
    dsimp only [OwnIdEntry, OwnAnonEntry, idRtLoc?, identKey]
    cases hu : uMap u with
    | some u_pl =>
      dsimp only [Option.map, optPointsToLoc, LLBC.Iris.pointsToAnon]
      refine ⟨?_, ?_⟩
      · iintro ⟨%v_llbc, %hv, %hr, Hpt, Hv⟩
        iexists v_llbc, hv
        isplitl []; · ipureintro; exact ⟨trivial, (fun h => nomatch h), hr⟩
        iframe Hpt Hv
      · iintro ⟨%v_llbc, %hv, ⟨_, _, %hr⟩, Hpt, Hv⟩
        iexists v_llbc, hv
        isplitl []; · ipureintro; exact hr
        iframe Hpt Hv
    | none =>
      dsimp only [Option.map, optPointsToLoc]
      refine ⟨?_, ?_⟩
      · iintro ⟨%v_llbc, %hv, ⟨%hno, %hr⟩, Hv⟩
        iexists v_llbc, hv
        isplitl []; · ipureintro; exact ⟨trivial, fun _ => hno, hr⟩
        isplitl []; · ipureintro; trivial
        iexact Hv
      · iintro ⟨%v_llbc, %hv, ⟨_, %hno, %hr⟩, _, Hv⟩
        iexists v_llbc, hv
        isplitl []; · ipureintro; exact ⟨hno rfl, hr⟩
        iexact Hv

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem OwnIdEntry.lookup_acc {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
      ∃ v_llbc hv u_llbc hu fb_u fb_ctx fl_u fl_ctx loc?,
        ⌜loc? = idRtLoc? uMap bMap id ∧
         (match id with | .var _ => loc?.isSome = Bool.true | .unnamed _ => True) ∧
         (v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv) ∧
         v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
         dataValLookup? hv vh = some hu ∧
         fracs id = FracMap.add fb_u fb_ctx ∧
         loanFracs id = FracMap.add fl_u fl_ctx ∧
         (loc? = none → valHasNoBorrowMutAndLoans v = Bool.true)⌝ ∗
        optPointsToLoc γt loc? v_llbc ∗
        OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym ∗
        (∀ w w_llbc hw fb_w fl_w v',
          ⌜v.update vh w = some v' ∧ (loc? = none → valHasNoBorrowMutAndLoans v' = Bool.true)⌝ -∗
          OwnValLoanFrac γt L S ρ fb_w fl_w w w_llbc hw S_sym -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
             dataValUpdate? hv vh hw = some hv'⌝ ∗
            (optPointsToLoc γt loc? v_llbc' -∗
             ⌜v'.isBot = Bool.false → ρ.lookup? (identKey id) = some hv'⌝ -∗
             OwnIdEntry γt L S S_sym ρ uMap bMap
               (fun id' => if id' == id then FracMap.add fb_w fb_ctx else fracs id')
               (fun id' => if id' == id then FracMap.add fl_w fl_ctx else loanFracs id')
               id v')) := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%hvar, %hno, %hr⟩, Hpt, Hv⟩
  icases OwnValLoanFrac.lookup_update_acc hlook hnotShr $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
  iexists v_llbc, hv, u_llbc, hu, fb_u, fb_ctx, fl_u, fl_ctx, (idRtLoc? uMap bMap id)
  isplitl []
  · ipureintro; exact ⟨rfl, hvar, hr, hvl, hhl, hfb, hfl, hno⟩
  isplitl [Hpt]; · iexact Hpt
  isplitl [Hu]; · iexact Hu
  · iintro %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hno'⟩ Hw
    icases Hclose $$ %L %S %ρ %w %w_llbc %hw %fb_w %fl_w %v'
      %⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with
      ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hv'⟩
    iexists v_llbc', hv'
    isplitl []; · ipureintro; exact ⟨hvl', hhl'⟩
    · iintro Hpt' %hr'
      iapply (OwnIdEntry_equiv id v').mpr
      iexists v_llbc', hv'
      isplitl []; · ipureintro; exact ⟨hvar, hno', hr'⟩
      isplitl [Hpt']; · iexact Hpt'
      · simp only [beq_self_eq_true, ↓reduceIte]; iexact Hv'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem OwnIdEntry.lookup_acc_sym {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
      ∃ v_llbc hv u_llbc hu fb_u fb_ctx fl_u fl_ctx loc?,
        ⌜loc? = idRtLoc? uMap bMap id ∧
         (match id with | .var _ => loc?.isSome = Bool.true | .unnamed _ => True) ∧
         (v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv) ∧
         v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
         dataValLookup? hv vh = some hu ∧
         fracs id = FracMap.add fb_u fb_ctx ∧
         loanFracs id = FracMap.add fl_u fl_ctx ∧
         (loc? = none → valHasNoBorrowMutAndLoans v = Bool.true)⌝ ∗
        optPointsToLoc γt loc? v_llbc ∗
        OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym ∗
        (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : DataEnv) (S_sym' : SymCtx)
           w w_llbc hw fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
           (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
           (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
           (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ)) ∧
           (∀ σ, v.containsSym σ = Bool.true → S_sym' σ = S_sym σ) ∧
           (loc? = none → valHasNoBorrowMutAndLoans v' = Bool.true)⌝ -∗
          OwnValLoanFrac γt L' S' ρ' fb_w fl_w w w_llbc hw S_sym' -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
             dataValUpdate? hv vh hw = some hv'⌝ ∗
            (optPointsToLoc γt loc? v_llbc' -∗
             ⌜v'.isBot = Bool.false → ρ'.lookup? (identKey id) = some hv'⌝ -∗
             OwnIdEntry γt L' S' S_sym' ρ' uMap bMap
               (fun id' => if id' == id then FracMap.add fb_w fb_ctx else fracs id')
               (fun id' => if id' == id then FracMap.add fl_w fl_ctx else loanFracs id')
               id v')) := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%hvar, %hno, %hr⟩, Hpt, Hv⟩
  icases OwnValLoanFrac.lookup_update_acc_sym hlook hnotShr $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
  iexists v_llbc, hv, u_llbc, hu, fb_u, fb_ctx, fl_u, fl_ctx, (idRtLoc? uMap bMap id)
  isplitl []
  · ipureintro; exact ⟨rfl, hvar, hr, hvl, hhl, hfb, hfl, hno⟩
  isplitl [Hpt]; · iexact Hpt
  isplitl [Hu]; · iexact Hu
  · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hρ, %hSs, %hno'⟩ Hw
    icases Hclose $$ %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v'
      %⟨hupd, hL, hS, hρ, hSs⟩ Hw with
      ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hv'⟩
    iexists v_llbc', hv'
    isplitl []; · ipureintro; exact ⟨hvl', hhl'⟩
    · iintro Hpt' %hr'
      iapply (OwnIdEntry_equiv id v').mpr
      iexists v_llbc', hv'
      isplitl []; · ipureintro; exact ⟨hvar, hno', hr'⟩
      isplitl [Hpt']; · iexact Hpt'
      · simp only [beq_self_eq_true, ↓reduceIte]; iexact Hv'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem OwnIdEntry.frac_eq_none_of_not_containsBorrowShrRes {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hnot : v.containsBorrowShrRes ℓ = Bool.false) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢ ⌜fracs id ℓ = none⌝ := by
  have hnot' : valContainsBorrowShrRes ℓ v = Bool.false := by
    rw [valContainsBorrowShrRes_eq]; exact hnot
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%_, %_, _, _, Hv⟩
  iapply (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes hnot') $$ Hv

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem OwnIdEntry.loanFrac_eq_none_of_not_containsLoanShr {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hnot : v.containsLoanShr ℓ = Bool.false) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢ ⌜loanFracs id ℓ = none⌝ := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%_, %_, _, _, Hv⟩
  iapply (OwnValLoanFrac.frac_loan_eq_none_of_not_containsLoanShr hnot) $$ Hv

theorem foldr_fracMap_eq_none {α : Type _} (f : α → FracMap) (ℓ : LLBCSharp.Loan) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ℓ = none) →
      (xs.foldr (fun x acc => FracMap.add (f x) acc) FracMap.empty) ℓ = none
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.foldr_cons, FracMap.add_apply]
    rw [h x List.mem_cons_self, foldr_fracMap_eq_none f ℓ xs
      (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

theorem foldEnvFrac_eq_none_of_forall {env : Env} {fracs : LLBCSharp.Ident → FracMap}
    {ℓ : LLBCSharp.Loan}
    (h : ∀ id v, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v →
      fracs id ℓ = none) :
    foldEnvFrac env fracs ℓ = none := by
  refine foldr_fracMap_eq_none (fun p => fracs p.1) ℓ
    (Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) env) fun p hp => ?_
  exact h p.1 p.2 ((Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)).mp hp)

theorem foldAbsFrac_eq_none_of_forall {abs : List RegionAbs} {fracs : AbsId → FracMap}
    {ℓ : LLBCSharp.Loan}
    (h : ∀ A ∈ abs, fracs A.absId ℓ = none) :
    foldAbsFrac abs fracs ℓ = none := by
  dsimp only [foldAbsFrac]
  exact foldr_fracMap_eq_none (fun A => fracs A.absId) ℓ abs h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem bigSepM_OwnIdEntry_frac_none {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {env : Env} {ℓ : LLBCSharp.Loan}
    (hnot : ∀ id v, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v →
      v.containsBorrowShrRes ℓ = Bool.false) :
    ([∗map] id ↦ v ∈ env, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v) ⊢
      ([∗map] id ↦ v ∈ env, OwnIdEntry γt L S S_sym ρ uMap bMap fracs loanFracs id v) ∗
      ⌜foldEnvFrac env fracs ℓ = none⌝ := by
  have hmono : ∀ {id v},
      Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v →
      OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
        OwnIdEntry γt L S S_sym ρ uMap bMap fracs loanFracs id v ∗ ⌜fracs id ℓ = none⌝ := fun hget =>
    (BI.and_intro .rfl (OwnIdEntry.frac_eq_none_of_not_containsBorrowShrRes
      (hnot _ _ hget))).trans BI.persistent_and_sep_mp
  refine (BI.BigSepM.bigSepM_mono hmono).trans ?_
  rw [BI.BigSepM.bigSepM_sep_eq]
  refine BI.sep_mono_right <| BI.BigSepM.bigSepM_pure_intro.trans <| BI.pure_mono fun hall => ?_
  exact foldEnvFrac_eq_none_of_forall fun id v hget => hall id v hget

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem bigSepM_OwnIdEntry_loanFrac_none {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {env : Env} {ℓ : LLBCSharp.Loan}
    (hnot : ∀ id v, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v →
      v.containsLoanShr ℓ = Bool.false) :
    ([∗map] id ↦ v ∈ env, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v) ⊢
      ([∗map] id ↦ v ∈ env, OwnIdEntry γt L S S_sym ρ uMap bMap fracs loanFracs id v) ∗
      ⌜foldEnvFrac env loanFracs ℓ = none⌝ := by
  have hmono : ∀ {id v},
      Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v →
      OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
        OwnIdEntry γt L S S_sym ρ uMap bMap fracs loanFracs id v ∗ ⌜loanFracs id ℓ = none⌝ := fun hget =>
    (BI.and_intro .rfl (OwnIdEntry.loanFrac_eq_none_of_not_containsLoanShr
      (hnot _ _ hget))).trans BI.persistent_and_sep_mp
  refine (BI.BigSepM.bigSepM_mono hmono).trans ?_
  rw [BI.BigSepM.bigSepM_sep_eq]
  refine BI.sep_mono_right <| BI.BigSepM.bigSepM_pure_intro.trans <| BI.pure_mono fun hall => ?_
  exact foldEnvFrac_eq_none_of_forall fun id v hget => hall id v hget

theorem bigSepL_OwnAbsEntry_frac_none {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs} {ℓ : LLBCSharp.Loan}
    (hnot : ∀ A ∈ abs, A.containsBorrowShrRes ℓ = Bool.false) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsList γt M L S S_sym ρ fracsReq fracsOut abs ∗
      ⌜foldAbsFrac abs fracsOut ℓ = none⌝ := by
  dsimp only [OwnAbsList]
  have hmono : ∀ {k A}, abs[k]? = some A →
      OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ⊢
        OwnAbsEntry γt M L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
        ⌜fracsOut A.absId ℓ = none⌝ := fun {k A} hget => by
    have hnone : OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ⊢
        ⌜fracsOut A.absId ℓ = none⌝ := by
      unfold OwnAbsEntry InterpAbs
      iintro ⟨_, %v_back, %rawHeld, %projShrHeld, %projMutHeld, _, _, _, _, %hfout, _⟩
      ipureintro
      have hfs := hfout ℓ
      rw [hnot A (List.mem_of_getElem? hget)] at hfs
      cases h : fracsOut A.absId ℓ <;> simp_all
    exact (BI.and_intro .rfl hnone).trans BI.persistent_and_sep_mp
  refine (BI.BigSepL.bigSepL_mono hmono).trans ?_
  refine BI.BigSepL.bigSepL_sep_eqv.1.trans ?_
  refine BI.sep_mono_right <| BI.BigSepL.bigSepL_pure_intro.trans <| BI.pure_mono fun hall => ?_
  refine foldAbsFrac_eq_none_of_forall fun A hmem => ?_
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  exact hall k A (List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩)

theorem OwnStateWith.fracs_none_of_not_containsBorrowShrRes {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {ℓ : LLBCSharp.Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜foldEnvFrac Ω.env fracsEnv ℓ = none ∧ foldAbsFrac Ω.abs fracsAbsOut ℓ = none⌝ := by
  have hno_env : ∀ id v, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) Ω.env id = some v →
      v.containsBorrowShrRes ℓ = Bool.false := fun id v hget => by
    cases h : v.containsBorrowShrRes ℓ
    · rfl
    · exact absurd (Or.inl ⟨id, v, hget, h⟩) hno
  have hno_abs : ∀ A ∈ Ω.abs, A.containsBorrowShrRes ℓ = Bool.false := fun A hA => by
    cases h : A.containsBorrowShrRes ℓ
    · rfl
    · exact absurd (Or.inr ⟨A, hA, h⟩) hno
  unfold OwnStateWith
  iintro ⟨%hp, Henv, Habs, Hpool, Hsb⟩
  icases bigSepM_OwnIdEntry_frac_none hno_env $$ Henv with ⟨Henv', %he⟩
  icases bigSepL_OwnAbsEntry_frac_none hno_abs $$ Habs with ⟨Habs', %ha⟩
  isplitr []
  · isplitl []; · ipureintro; exact hp
    iframe Henv' Habs' Hpool Hsb
  · ipureintro; exact ⟨he, ha⟩

theorem OwnStateWith.loanFracs_none_of_not_env_containsLoanShr {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {ℓ : LLBCSharp.Loan}
    (hno : ¬ ∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜foldEnvFrac Ω.env loanFracsEnv ℓ = none ∧ foldAbsFrac Ω.abs fracsAbsReq ℓ = foldAbsFrac Ω.abs fracsAbsReq ℓ⌝ := by
  have hno_env : ∀ id v, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) Ω.env id = some v →
      v.containsLoanShr ℓ = Bool.false := fun id v hget => by
    cases h : v.containsLoanShr ℓ
    · rfl
    · exact absurd ⟨id, v, hget, h⟩ hno
  unfold OwnStateWith
  iintro ⟨%hp, Henv, Habs, Hpool, Hsb⟩
  icases bigSepM_OwnIdEntry_loanFrac_none hno_env $$ Henv with ⟨Henv', %he⟩
  isplitr []
  · isplitl []; · ipureintro; exact hp
    iframe Henv' Habs Hpool Hsb
  · ipureintro; exact ⟨he, rfl⟩

theorem OwnStateWith.extract_pure {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    let f_total := FracMap.add f_pool
      (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜(Ω.abs.map RegionAbs.absId).Nodup ∧
       (stateValSymBs Ω).Nodup ∧
       (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
       (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, (S_sym p.symId).isSome = Bool.true) ∧
       ls_pool.Nodup ∧
       (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
       (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
       (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
         f_total ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
       (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
         optQpLe (fracsAbsReq A.absId ℓ) (f_total ℓ)) ∧
       (∀ ℓ q, qTargets ℓ = some q →
         Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ f_total ℓ = some q) ∧
       (∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
       (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
         ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
           ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
       ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
       (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
         Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
       (∀ ℓ us, S_ext ℓ = some us →
         (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us)⌝ ∗
      OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  intro f_total
  unfold OwnStateWith
  iintro ⟨%hp, Henv, Habs, Hpool, Hsb⟩
  isplitl []; · ipureintro; exact hp
  isplitl []; · ipureintro; exact hp
  iframe Henv Habs Hpool Hsb

theorem OwnStateWith.removeAbs_sym {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hmem : A ∈ Ω.abs) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(
        OwnAbsEntry γt M L S S_sym ρ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A ∗
        symRawShrBagOf γt S_sym (A.vals.flatMap valAllSymBs) ∗
        shrTokBag γt L S f_pool ls_pool ∗
        (∀ f_pool' ls_pool',
          ⌜let Ω' := Ω.removeAbs A.absId
           let f_total' := FracMap.add f_pool'
             (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsAbsOut))
           ls_pool'.Nodup ∧
           (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool') ∧
           (∀ ℓ, Ω'.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
           (∀ ℓ, (∃ id v, Ω' id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
             f_total' ℓ = foldEnvFrac Ω'.env loanFracsEnv ℓ) ∧
           (∀ ℓ, ∀ B ∈ Ω'.abs, B.containsLoanShr ℓ = Bool.true →
             optQpLe (fracsAbsReq B.absId ℓ) (f_total' ℓ)) ∧
           (∀ ℓ q, qTargets ℓ = some q →
             Ω'.containsBorrowShrRes ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ f_total' ℓ = some q) ∧
           (∀ ℓ, (f_total' ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
           (∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
             ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
               ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
           ShrCtxLocalEvalAgree qTargets Ω' ρ.vars S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω'.containsLoan ℓ)⌝ -∗
          shrTokBag γt L S f_pool' ls_pool' -∗
          OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool' qTargets ls_pool' L_ext S_ext (Ω.removeAbs A.absId) ρ)) := by
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases (OwnAbsList.focus_abs hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  have hsb_perm : (stateValSymBs Ω).Perm
      ((A.vals.flatMap valAllSymBs) ++ stateValSymBs (Ω.removeAbs A.absId)) := by
    dsimp only [LLBCSharp.State.removeAbs, stateValSymBs]
    exact (List.Perm.append_left _ (absValSymBs_removeAbs hmem hnd)).trans
      (List.perm_append_comm_assoc _ _ _)
  icases (symRawShrBagOf_perm hsb_perm |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb with
    ⟨Hsb_A, Hsb_rem⟩
  isplitl [HA]; · iexact HA
  isplitl [Hsb_A]; · iexact Hsb_A
  isplitl [Hpool]; · iexact Hpool
  iintro %f_pool' %ls_pool'
    ⟨%hls', %hcov', %hpool_res', %he', %ha', %hqt', %hS', %hval', %hagree', %hL_ext_rem⟩ Hpool'
  have hnd' : ((Ω.removeAbs A.absId).abs.map RegionAbs.absId).Nodup :=
    hnd.sublist ((List.filter_sublist).map _)
  have hsb_nd' : (stateValSymBs (Ω.removeAbs A.absId)).Nodup :=
    (List.nodup_append.mp (hsb_perm.nodup_iff.mp hsb_nd)).2.1
  have hsb_some' : ∀ σ ∈ stateValSymBs (Ω.removeAbs A.absId), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_some σ (hsb_perm.symm.subset (List.mem_append_right _ hm))
  have hproj_some' : ∀ B ∈ (Ω.removeAbs A.absId).abs, ∀ p ∈ B.projs, (S_sym p.symId).isSome = Bool.true :=
    fun B hB p hp => hproj_some B (List.mem_filter.mp hB).1 p hp
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.removeAbs A.absId).containsLoan ℓ ∧ ¬ (Ω.removeAbs A.absId).containsLoanShr ℓ ∧
      ¬ (Ω.removeAbs A.absId).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨_, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
    refine ⟨hL_ext_rem ℓ ℓ_pl hLe, ?_, ?_, heqL⟩
    · rintro (hE | ⟨B, hB, hc⟩)
      · exact hnshr (Or.inl hE)
      · exact hnshr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
    · rintro (hE | ⟨B, hB, hc⟩)
      · exact hnmut (Or.inl hE)
      · exact hnmut (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
  isplitl []
  · ipureintro
    exact ⟨hnd', hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res', he', ha', hqt',
      hS', hval', hagree', hL_ext', hS_ext⟩
  dsimp only [LLBCSharp.State.removeAbs]
  iframe Henv Habs_rem Hpool' Hsb_rem

theorem OwnStateWith.removeAbs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hmem : A ∈ Ω.abs) (_hnoSym : A.vals.flatMap valAllSymBs = [] := by rfl) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(
        OwnAbsEntry γt M L S S_sym ρ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A ∗
        shrTokBag γt L S f_pool ls_pool ∗
        (∀ f_pool' ls_pool',
          ⌜let Ω' := Ω.removeAbs A.absId
           let f_total' := FracMap.add f_pool'
             (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsAbsOut))
           ls_pool'.Nodup ∧
           (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool') ∧
           (∀ ℓ, Ω'.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
           (∀ ℓ, (∃ id v, Ω' id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
             f_total' ℓ = foldEnvFrac Ω'.env loanFracsEnv ℓ) ∧
           (∀ ℓ, ∀ B ∈ Ω'.abs, B.containsLoanShr ℓ = Bool.true →
             optQpLe (fracsAbsReq B.absId ℓ) (f_total' ℓ)) ∧
           (∀ ℓ q, qTargets ℓ = some q →
             Ω'.containsBorrowShrRes ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ f_total' ℓ = some q) ∧
           (∀ ℓ, (f_total' ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
           (∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
             ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
               ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
           ShrCtxLocalEvalAgree qTargets Ω' ρ.vars S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω'.containsLoan ℓ)⌝ -∗
          shrTokBag γt L S f_pool' ls_pool' -∗
          OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool' qTargets ls_pool' L_ext S_ext (Ω.removeAbs A.absId) ρ)) := by
  refine (OwnStateWith.removeAbs_sym hmem).trans ?_
  iintro ⟨HA, _, Hpool, Hclose⟩
  iframe HA Hpool Hclose

theorem OwnStateWith.updateAbs_sym {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hmem : A ∈ Ω.abs) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(
        OwnAbsEntry γt M L S S_sym ρ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A ∗
        symRawShrBagOf γt S_sym (A.vals.flatMap valAllSymBs) ∗
        shrTokBag γt L S f_pool ls_pool ∗
        (∀ (vals' : List LLBCSharp.Val) (projs' : List LLBCSharp.AbsProj)
           (S_sym' : SymCtx) (q_req' f_out' f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan),
          ⌜let fracsReq' := fun a => if a == A.absId then q_req' else fracsAbsReq a
           let fracsOut' := fun a => if a == A.absId then f_out' else fracsAbsOut a
           let Ω' := Ω.updateAbs A.absId vals' projs'
           (stateValSymBs Ω').Nodup ∧
           (∀ σ ∈ stateValSymBs Ω', (S_sym' σ).isSome = Bool.true) ∧
           (∀ B ∈ Ω'.abs, ∀ p ∈ B.projs, (S_sym' p.symId).isSome = Bool.true) ∧
           (∀ id u, Ω id = some u → ∀ σ, u.containsSym σ = Bool.true → S_sym' σ = S_sym σ) ∧
           (∀ B ∈ Ω.abs, B.absId ≠ A.absId → ∀ σ, B.containsSym σ = Bool.true → S_sym' σ = S_sym σ) ∧
           let f_total' := FracMap.add f_pool'
             (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsOut'))
           ls_pool'.Nodup ∧
           (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool') ∧
           (∀ ℓ, Ω'.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
           (∀ ℓ, (∃ id v, Ω' id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
             f_total' ℓ = foldEnvFrac Ω'.env loanFracsEnv ℓ) ∧
           (∀ ℓ, ∀ B ∈ Ω'.abs, B.containsLoanShr ℓ = Bool.true →
             optQpLe (fracsReq' B.absId ℓ) (f_total' ℓ)) ∧
           (∀ ℓ q, qTargets ℓ = some q →
             Ω'.containsBorrowShrRes ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ f_total' ℓ = some q) ∧
           (∀ ℓ, (f_total' ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
           (∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
             ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
               ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym') ∧
           ShrCtxLocalEvalAgree qTargets Ω' ρ.vars S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
             Ω'.containsLoan ℓ ∧
             ({ A with vals := vals', projs := projs' } : RegionAbs).containsLoanShr ℓ = Bool.false ∧
             ({ A with vals := vals', projs := projs' } : RegionAbs).containsLoanMut ℓ = Bool.false)⌝ -∗
          OwnAbsEntry γt M L S S_sym' ρ q_req' f_out' { A with vals := vals', projs := projs' } -∗
          symRawShrBagOf γt S_sym' (vals'.flatMap valAllSymBs) -∗
          shrTokBag γt L S f_pool' ls_pool' -∗
          OwnStateWith γt M L S S_sym' uMap bMap fracsEnv loanFracsEnv
            (fun a => if a == A.absId then q_req' else fracsAbsReq a)
            (fun a => if a == A.absId then f_out' else fracsAbsOut a)
            f_pool' qTargets ls_pool' L_ext S_ext (Ω.updateAbs A.absId vals' projs') ρ)) := by
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases (OwnAbsList.focus_abs hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  have hsb_perm : (stateValSymBs Ω).Perm
      ((A.vals.flatMap valAllSymBs) ++ stateValSymBs (Ω.removeAbs A.absId)) := by
    dsimp only [LLBCSharp.State.removeAbs, stateValSymBs]
    exact (List.Perm.append_left _ (absValSymBs_removeAbs hmem hnd)).trans
      (List.perm_append_comm_assoc _ _ _)
  icases (symRawShrBagOf_perm hsb_perm |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb with
    ⟨Hsb_A, Hsb_rem⟩
  isplitl [HA]; · iexact HA
  isplitl [Hsb_A]; · iexact Hsb_A
  isplitl [Hpool]; · iexact Hpool
  iintro %vals' %projs' %S_sym' %q_req' %f_out' %f_pool' %ls_pool'
    ⟨%hsb_nd', %hsb_some', %hproj_some', %hsym_env', %hsym_abs',
      %hls', %hcov', %hpool_res', %he', %ha', %hqt', %hS', %hval', %hagree', %hL_ext_upd⟩
    HA' Hsb_A' Hpool'
  let fracsReq' : AbsId → FracMap := fun a => if a == A.absId then q_req' else fracsAbsReq a
  let fracsOut' : AbsId → FracMap := fun a => if a == A.absId then f_out' else fracsAbsOut a
  have hall_eq : ∀ B ∈ Ω.abs, B.absId = A.absId → B = A := by
    suffices h : ∀ {abs : List RegionAbs}, (abs.map RegionAbs.absId).Nodup → A ∈ abs →
        ∀ B ∈ abs, B.absId = A.absId → B = A from h hnd hmem
    intro abs hnd₀ hm₀ B hB hBid
    induction abs with
    | nil => cases hm₀
    | cons X xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd₀ hm₀ hB
      rcases hB with rfl | hB <;> rcases hm₀ with rfl | hm₀
      · rfl
      · exact False.elim (hnd₀.1 (hBid ▸ List.mem_map_of_mem hm₀))
      · exact False.elim (hnd₀.1 (hBid.symm ▸ List.mem_map_of_mem hB))
      · exact ih hnd₀.2 hm₀ hB
  have hmap_id : (Ω.updateAbs A.absId vals' projs').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
    dsimp only [LLBCSharp.State.updateAbs]
    rw [List.map_map]
    refine List.map_congr_left fun B _ => ?_
    by_cases h : B.absId = A.absId <;> simp [h]
  have hnd' : ((Ω.updateAbs A.absId vals' projs').abs.map RegionAbs.absId).Nodup := hmap_id ▸ hnd
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.updateAbs A.absId vals' projs').containsLoan ℓ ∧
      ¬ (Ω.updateAbs A.absId vals' projs').containsLoanShr ℓ ∧
      ¬ (Ω.updateAbs A.absId vals' projs').containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨_, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
    obtain ⟨hcl', hn_ls', hn_lm'⟩ := hL_ext_upd ℓ ℓ_pl hLe
    refine ⟨hcl', ?_, ?_, heqL⟩
    · rintro (hE | ⟨B', hB', hc⟩)
      · exact hnshr (Or.inl hE)
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases hBid : B.absId = A.absId
        · rw [hall_eq B hB hBid] at hc
          simp only [beq_self_eq_true, ↓reduceIte] at hc
          rw [hn_ls'] at hc; cases hc
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
          exact hnshr (Or.inr ⟨B, hB, hc⟩)
    · rintro (hE | ⟨B', hB', hc⟩)
      · exact hnmut (Or.inl hE)
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases hBid : B.absId = A.absId
        · rw [hall_eq B hB hBid] at hc
          simp only [beq_self_eq_true, ↓reduceIte] at hc
          rw [hn_lm'] at hc; cases hc
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
          exact hnmut (Or.inr ⟨B, hB, hc⟩)
  isplitl []
  · ipureintro
    exact ⟨hnd', hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res', he', ha', hqt',
      hS', hval', hagree', hL_ext', hS_ext⟩
  dsimp only [LLBCSharp.State.updateAbs]
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_symCtx fun σ hcs => (hsym_env' id v hget σ hcs).symm) $$ Henv
  isplitl [Habs_rem HA']
  · iapply (OwnAbsList.updateAbs hnd hmem).mpr
    isplitl [HA']
    · simp only [beq_self_eq_true, ↓reduceIte]; iexact HA'
    · iapply (OwnAbsList.congr_symCtx fun B hB σ hcs => by
        have hm' := List.mem_filter.mp hB
        exact hsym_abs' B hm'.1 (bne_iff_ne.mp hm'.2) σ
          (by simp only [LLBCSharp.RegionAbs.containsSym, hcs, Bool.or_true]))
      iapply (OwnAbsList.congr_fracs
        (fun B hB => by
          have hne : B.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hB).2
          simp [hne])
        (fun B hB => by
          have hne : B.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hB).2
          simp [hne])) $$ Habs_rem
  isplitl [Hpool']; · iexact Hpool'
  · have hsb_upd_perm : (stateValSymBs { Ω with
        abs := Ω.abs.map (fun B => if B.absId == A.absId then { B with vals := vals', projs := projs' } else B) }).Perm
        ((vals'.flatMap valAllSymBs) ++ stateValSymBs (Ω.removeAbs A.absId)) := by
      dsimp only [LLBCSharp.State.removeAbs, stateValSymBs]
      exact (List.Perm.append_left _ (absValSymBs_updateAbs vals' (projs' := projs') hmem hnd)).trans
        (List.perm_append_comm_assoc _ _ _)
    have hsym_rem : ∀ σ ∈ stateValSymBs (Ω.removeAbs A.absId), S_sym' σ = S_sym σ := by
      intro σ hm
      dsimp only [LLBCSharp.State.removeAbs, stateValSymBs] at hm
      rcases List.mem_append.mp hm with he | ha
      · obtain ⟨id, u, hg, hcs⟩ := mem_stateEnvSymBs_iff.mp he
        exact hsym_env' id u hg σ (valContainsSym_of_valContainsSymB hcs)
      · obtain ⟨B, hB, ha'⟩ := List.mem_flatMap.mp ha
        obtain ⟨u, hu, hus⟩ := List.mem_flatMap.mp ha'
        have hm' := List.mem_filter.mp hB
        refine hsym_abs' B hm'.1 (bne_iff_ne.mp hm'.2) σ ?_
        simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
          Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨u, hu, valContainsSym_of_valContainsSymB (mem_valAllSymBs_iff.mp hus)⟩
    iapply (symRawShrBagOf_perm hsb_upd_perm).mpr
    iapply (symRawShrBagOf_append _ _).mpr
    isplitl [Hsb_A']; · iexact Hsb_A'
    · iapply (symRawShrBagOf_congr_symCtx hsym_rem) $$ Hsb_rem

theorem OwnStateWith.updateAbsVals {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hmem : A ∈ Ω.abs) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(
        OwnAbsEntry γt M L S S_sym ρ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A ∗
        shrTokBag γt L S f_pool ls_pool ∗
        (∀ (vals' : List LLBCSharp.Val) (q_req' f_out' f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan),
          ⌜(vals'.flatMap valAllSymBs).Perm (A.vals.flatMap valAllSymBs) ∧
           let fracsReq' := fun a => if a == A.absId then q_req' else fracsAbsReq a
           let fracsOut' := fun a => if a == A.absId then f_out' else fracsAbsOut a
           let Ω' := Ω.updateAbsVals A.absId vals'
           let f_total' := FracMap.add f_pool'
             (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsOut'))
           ls_pool'.Nodup ∧
           (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool') ∧
           (∀ ℓ, Ω'.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
           (∀ ℓ, (∃ id v, Ω' id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
             f_total' ℓ = foldEnvFrac Ω'.env loanFracsEnv ℓ) ∧
           (∀ ℓ, ∀ B ∈ Ω'.abs, B.containsLoanShr ℓ = Bool.true →
             optQpLe (fracsReq' B.absId ℓ) (f_total' ℓ)) ∧
           (∀ ℓ q, qTargets ℓ = some q →
             Ω'.containsBorrowShrRes ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ f_total' ℓ = some q) ∧
           (∀ ℓ, (f_total' ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
           (∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
             ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
               ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
           ShrCtxLocalEvalAgree qTargets Ω' ρ.vars S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
             Ω'.containsLoan ℓ ∧
             ({ A with vals := vals' } : RegionAbs).containsLoanShr ℓ = Bool.false ∧
             ({ A with vals := vals' } : RegionAbs).containsLoanMut ℓ = Bool.false)⌝ -∗
          OwnAbsEntry γt M L S S_sym ρ q_req' f_out' { A with vals := vals' } -∗
          shrTokBag γt L S f_pool' ls_pool' -∗
          OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv
            (fun a => if a == A.absId then q_req' else fracsAbsReq a)
            (fun a => if a == A.absId then f_out' else fracsAbsOut a)
            f_pool' qTargets ls_pool' L_ext S_ext (Ω.updateAbsVals A.absId vals') ρ)) := by
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_env, %hshr_abs,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  ihave Hst0 : OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ $$ [Henv Habs Hpool Hsb]
  · unfold OwnStateWith; isplitl []
    · ipureintro; exact ⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_env, hshr_abs,
        hqt, hS, hval, hagree, hL_ext, hS_ext⟩
    iframe Henv Habs Hpool Hsb
  icases (OwnStateWith.updateAbs_sym hmem) $$ Hst0 with ⟨HA, Hsb_A, Hpool, Hclose⟩
  isplitl [HA]; · iexact HA
  isplitl [Hpool]; · iexact Hpool
  iintro %vals' %q_req' %f_out' %f_pool' %ls_pool'
    ⟨%hperm_v, %hls', %hcov', %hpool_res', %he', %ha', %hqt', %hS', %hval', %hagree', %hL_ext_upd⟩
    HA' Hpool'
  have hall_eq : ∀ B ∈ Ω.abs, B.absId = A.absId → B = A := by
    suffices h : ∀ {abs : List RegionAbs}, (abs.map RegionAbs.absId).Nodup → A ∈ abs →
        ∀ B ∈ abs, B.absId = A.absId → B = A from h hnd hmem
    intro abs hnd₀ hm₀ B hB hBid
    induction abs with
    | nil => cases hm₀
    | cons X xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd₀ hm₀ hB
      rcases hB with rfl | hB <;> rcases hm₀ with rfl | hm₀
      · rfl
      · exact False.elim (hnd₀.1 (hBid ▸ List.mem_map_of_mem hm₀))
      · exact False.elim (hnd₀.1 (hBid.symm ▸ List.mem_map_of_mem hB))
      · exact ih hnd₀.2 hm₀ hB
  have hupd_eq : Ω.updateAbsVals A.absId vals' = Ω.updateAbs A.absId vals' A.projs := by
    dsimp only [LLBCSharp.State.updateAbsVals, LLBCSharp.State.updateAbs]
    congr 1; apply List.map_congr_left; intro B hB
    by_cases h : B.absId = A.absId
    · have hBA := hall_eq B hB h; subst hBA; simp
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
  have hsb_perm : (stateValSymBs (Ω.updateAbs A.absId vals' A.projs)).Perm (stateValSymBs Ω) := by
    dsimp only [LLBCSharp.State.updateAbs, stateValSymBs]
    have h1 := absValSymBs_updateAbs vals' (projs' := A.projs) hmem hnd
    have h2 := absValSymBs_removeAbs hmem hnd
    exact List.Perm.append_left _ (h1.trans ((List.Perm.append_right _ hperm_v).trans h2.symm))
  have hsb_nd' : (stateValSymBs (Ω.updateAbs A.absId vals' A.projs)).Nodup :=
    hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_some' : ∀ σ ∈ stateValSymBs (Ω.updateAbs A.absId vals' A.projs), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_some σ (hsb_perm.subset hm)
  have hproj_some' : ∀ B ∈ (Ω.updateAbs A.absId vals' A.projs).abs, ∀ p ∈ B.projs,
      (S_sym p.symId).isSome = Bool.true := by
    intro B hB p hp
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases heq : B₀.absId = A.absId
    · simp only [beq_iff_eq.mpr heq, ↓reduceIte] at hp
      exact hproj_some A hmem p hp
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hp
      exact hproj_some B₀ hB₀ p hp
  ihave Hsb_A' : symRawShrBagOf (GF := GF) γt S_sym (vals'.flatMap valAllSymBs) $$ [Hsb_A]
  · iapply (symRawShrBagOf_perm hperm_v.symm) $$ Hsb_A
  rw [hupd_eq] at hpool_res' he' ha' hqt' hS' hval' hagree' hL_ext_upd ⊢
  ihave Hfin : OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv
      (fun a => if a == A.absId then q_req' else fracsAbsReq a)
      (fun a => if a == A.absId then f_out' else fracsAbsOut a)
      f_pool' qTargets ls_pool' L_ext S_ext (Ω.updateAbs A.absId vals' A.projs) ρ $$
      [Hclose HA' Hsb_A' Hpool']
  · iapply Hclose $$ %vals' %A.projs %S_sym %q_req' %f_out' %f_pool' %ls_pool'
      %⟨hsb_nd', hsb_some', hproj_some', fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
        hls', hcov', hpool_res', he', ha', hqt', hS', hval', hagree', hL_ext_upd⟩
      [HA'] Hsb_A' Hpool'
    · iexact HA'
  iapply (by unfold OwnStateWith; exact .rfl :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv
      (fun a => if a == A.absId then q_req' else fracsAbsReq a)
      (fun a => if a == A.absId then f_out' else fracsAbsOut a)
      f_pool' qTargets ls_pool' L_ext S_ext (Ω.updateAbs A.absId vals' A.projs) ρ ⊢ _) $$ Hfin

theorem OwnStateWith.updateAbsProjs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hmem : A ∈ Ω.abs) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(
        OwnAbsEntry γt M L S S_sym ρ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A ∗
        (∀ (projs' : List LLBCSharp.AbsProj),
          ⌜(∀ p ∈ projs', (S_sym p.symId).isSome = Bool.true) ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
             ({ A with projs := projs' } : RegionAbs).containsLoan ℓ = A.containsLoan ℓ ∧
             ({ A with projs := projs' } : RegionAbs).containsKeyPresLoan ℓ = Bool.false)⌝ -∗
          OwnAbsEntry γt M L S S_sym ρ (fracsAbsReq A.absId) (fracsAbsOut A.absId)
            { A with projs := projs' } -∗
          OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool qTargets ls_pool L_ext S_ext (Ω.updateAbsProjs A.absId projs') ρ)) := by
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_env, %hshr_abs,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  icases (OwnAbsList.focus_abs hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  isplitl [HA]; · iexact HA
  iintro %projs' ⟨%hp_some, %hkp⟩ HA'
  have hmap_id : (Ω.updateAbsProjs A.absId projs').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
    dsimp only [LLBCSharp.State.updateAbsProjs]; rw [List.map_map]
    refine List.map_congr_left fun B _ => by by_cases h : B.absId = A.absId <;> simp [h]
  have hnd' : ((Ω.updateAbsProjs A.absId projs').abs.map RegionAbs.absId).Nodup := hmap_id ▸ hnd
  have hsb_eq : stateValSymBs (Ω.updateAbsProjs A.absId projs') = stateValSymBs Ω :=
    stateValSymBs_updateAbsProjs Ω A.absId projs'
  have hval_eq : ∀ B ∈ (Ω.updateAbsProjs A.absId projs').abs, ∃ B₀ ∈ Ω.abs, B.vals = B₀.vals := by
    intro B hB; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    refine ⟨B₀, hB₀, by split <;> rfl⟩
  have hcbr_eq : ∀ ℓ, (Ω.updateAbsProjs A.absId projs').containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
    intro ℓ; simp only [LLBCSharp.State.containsBorrowShrRes, LLBCSharp.State.updateAbsProjs,
      LLBCSharp.RegionAbs.containsBorrowShrRes]
    constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact .inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩
    · exact .inl h
    · exact .inr ⟨_, List.mem_map_of_mem hB, by split <;> exact hc⟩
  have hcls_eq : ∀ ℓ, (Ω.updateAbsProjs A.absId projs').containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
    intro ℓ; simp only [LLBCSharp.State.containsLoanShr, LLBCSharp.State.updateAbsProjs,
      LLBCSharp.RegionAbs.containsLoanShr]
    constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact .inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩
    · exact .inl h
    · exact .inr ⟨_, List.mem_map_of_mem hB, by split <;> exact hc⟩
  have hfind_eq' : ∀ ℓ, (Ω.updateAbsProjs A.absId projs').findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
    intro ℓ; dsimp only [LLBCSharp.State.findSharedLoanVal?, LLBCSharp.State.updateAbsProjs]
    congr 1; simp only [List.findSome?_map]
    funext _
    apply congrArg (fun fn => List.findSome? fn Ω.abs)
    funext B; dsimp only [Function.comp_apply]
    split <;> rfl
  have hfold_eq : foldAbsFrac (Ω.updateAbsProjs A.absId projs').abs fracsAbsOut = foldAbsFrac Ω.abs fracsAbsOut := by
    dsimp only [foldAbsFrac, LLBCSharp.State.updateAbsProjs]; rw [List.foldr_map]
    congr 1; funext B; split <;> simp
  have hall_eq : ∀ B ∈ Ω.abs, B.absId = A.absId → B = A := by
    suffices h : ∀ {abs : List RegionAbs}, (abs.map RegionAbs.absId).Nodup → A ∈ abs →
        ∀ B ∈ abs, B.absId = A.absId → B = A from h hnd hmem
    intro abs hnd₀ hm₀ B hB hBid
    induction abs with
    | nil => cases hm₀
    | cons X xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd₀ hm₀ hB
      rcases hB with rfl | hB <;> rcases hm₀ with rfl | hm₀
      · rfl
      · exact False.elim (hnd₀.1 (hBid ▸ List.mem_map_of_mem hm₀))
      · exact False.elim (hnd₀.1 (hBid.symm ▸ List.mem_map_of_mem hB))
      · exact ih hnd₀.2 hm₀ hB
  isplitl []
  · ipureintro
    refine ⟨hnd', hsb_eq ▸ hsb_nd, fun σ hm => hsb_some σ (hsb_eq ▸ hm),
      fun B hB p hp => ?_,
      hls, hcov, fun ℓ hc => hpool_res ℓ ((hcls_eq ℓ).mp hc),
      fun ℓ h => by rw [hfold_eq]; exact hshr_env ℓ h,
      fun ℓ B hB hc => ?_,
      fun ℓ q hq => by
        rw [hfold_eq]
        exact ⟨(hcbr_eq ℓ).mpr (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hcls_eq ℓ).mp hc), (hqt ℓ q hq).2.2⟩,
      fun ℓ hs => by rw [hfold_eq] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => hval ℓ v_shr ((hfind_eq' ℓ).symm.trans hf),
      hagree.congr_state (fun ℓ _ _ => hfind_eq' ℓ) (fun ℓ _ => hfind_eq' ℓ),
      fun ℓ ℓ_pl hLe => ?_,
      hS_ext⟩
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      split at hp
      · exact hp_some p hp
      · exact hproj_some B₀ hB₀ p hp
    · rw [hfold_eq]; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases heq : B₀.absId = A.absId
      · simp only [beq_iff_eq.mpr heq, ↓reduceIte] at hc ⊢; exact hshr_abs ℓ B₀ hB₀ hc
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hshr_abs ℓ B₀ hB₀ hc
    · obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, fun hc => hnshr ((hcls_eq ℓ).mp hc), ?_, heqL⟩
      · rcases hcl with hE | ⟨B, hB, hc⟩
        · exact .inl hE
        · refine .inr ⟨_, List.mem_map_of_mem hB, ?_⟩
          by_cases heq : B.absId = A.absId
          · simp only [beq_iff_eq.mpr heq, ↓reduceIte]
            rw [hall_eq B hB heq] at hc ⊢
            rw [(hkp ℓ ℓ_pl hLe).1]; exact hc
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
            exact hc
      · rintro (hE | ⟨B', hB', hc⟩)
        · exact hnmut (.inl hE)
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
          by_cases heq : B.absId = A.absId
          · simp only [beq_iff_eq.mpr heq, ↓reduceIte] at hc
            dsimp only [LLBCSharp.RegionAbs.containsLoanMut] at hc
            exact hnmut (.inr ⟨B, hB, hc⟩)
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc
            exact hnmut (.inr ⟨B, hB, hc⟩)
  dsimp only [LLBCSharp.State.updateAbsProjs]
  isplitl [Henv]; · iexact Henv
  isplitl [Habs_rem HA']
  · iapply (OwnAbsList.updateAbsProjs hnd hmem).mpr
    iframe HA' Habs_rem
  isplitl [Hpool]; · iexact Hpool
  · have hsb_eq' : stateValSymBs { Ω with
        abs := Ω.abs.map (fun B => if B.absId == A.absId then { B with projs := projs' } else B) } =
        stateValSymBs Ω := hsb_eq
    rw [hsb_eq']; iexact Hsb

theorem OwnStateWith.pushAbs_sym {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' qTargets : FracMap} {ls_pool ls_pool' : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ ρ' : SemEnv Eff} {A : RegionAbs} {q_req_A f_out_A : FracMap}
    (hfreshAbs : ∀ B ∈ Ω.abs, B.absId ≠ A.absId)
    (hsb_nd' : (stateValSymBs { Ω with abs := Ω.abs ++ [A] }).Nodup)
    (hsb_some' : ∀ σ ∈ stateValSymBs { Ω with abs := Ω.abs ++ [A] }, (S_sym' σ).isSome = Bool.true)
    (hproj_some' : ∀ p ∈ A.projs, (S_sym' p.symId).isSome = Bool.true)
    (hsym_env' : ∀ id u, Ω id = some u → ∀ σ, u.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hsym_abs' : ∀ B ∈ Ω.abs, ∀ σ, B.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hproj_sym' : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, S_sym' p.symId = S_sym p.symId)
    (henv_eq' : ∀ σ, ¬ Ω.FreshSym σ → ρ'.getVar (.sym σ) = ρ.getVar (.sym σ))
    (hid_eq' : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.getVar (identKey id) = ρ.getVar (identKey id))
    (hback' : ∀ B ∈ Ω.abs, ρ'.getBack B.absId = ρ.getBack B.absId)
    (hls' : ls_pool'.Nodup)
    (hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool')
    (hpool_res' : ∀ ℓ, ({ Ω with abs := Ω.abs ++ [A] } : State).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ))
    (hshr_e' : ∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω.env fracsEnv)
        (foldAbsFrac (Ω.abs ++ [A]) (fun a => if a == A.absId then f_out_A else fracsAbsOut a))) ℓ =
      foldEnvFrac Ω.env loanFracsEnv ℓ)
    (hshr_a' : ∀ ℓ, ∀ B ∈ Ω.abs ++ [A], B.containsLoanShr ℓ = Bool.true →
      optQpLe ((fun a => if a == A.absId then q_req_A else fracsAbsReq a) B.absId ℓ)
        (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω.env fracsEnv)
          (foldAbsFrac (Ω.abs ++ [A]) (fun a => if a == A.absId then f_out_A else fracsAbsOut a))) ℓ))
    (hqt' : ∀ ℓ q, qTargets ℓ = some q →
      ({ Ω with abs := Ω.abs ++ [A] } : State).containsBorrowShrRes ℓ ∧
      ¬ ({ Ω with abs := Ω.abs ++ [A] } : State).containsLoanShr ℓ ∧
      FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω.env fracsEnv)
        (foldAbsFrac (Ω.abs ++ [A]) (fun a => if a == A.absId then f_out_A else fracsAbsOut a))) ℓ = some q)
    (hS' : ∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω.env fracsEnv)
        (foldAbsFrac (Ω.abs ++ [A]) (fun a => if a == A.absId then f_out_A else fracsAbsOut a))) ℓ).isSome = Bool.true →
      (S ℓ).isSome = Bool.true)
    (hval' : ∀ ℓ v_shr, ({ Ω with abs := Ω.abs ++ [A] } : State).findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ'.vars v_shr u_pl hv_s S_sym')
    (hagree' : ShrCtxLocalEvalAgree qTargets { Ω with abs := Ω.abs ++ [A] } ρ'.vars S)
    (hL_ext_A : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      A.containsLoanShr ℓ = Bool.false ∧ A.containsLoanMut ℓ = Bool.false) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (shrTokBag γt L S f_pool ls_pool -∗ |={M}=> shrTokBag γt L S f_pool' ls_pool') -∗
      symRawShrBagOf γt S_sym' (A.vals.flatMap valAllSymBs) -∗
      OwnAbsEntry γt M L S S_sym' ρ' q_req_A f_out_A A -∗
      |={M}=> OwnStateWith γt M L S S_sym' uMap bMap fracsEnv loanFracsEnv
        (fun a => if a == A.absId then q_req_A else fracsAbsReq a)
        (fun a => if a == A.absId then f_out_A else fracsAbsOut a)
        f_pool' qTargets ls_pool' L_ext S_ext { Ω with abs := Ω.abs ++ [A] } ρ' := by
  iintro Hst Hpool_fupd Hsb_A HA
  ihave Hst1 := OwnStateWith.congr_env henv_eq' hid_eq' hback' $$ Hst
  ihave Hst2 : OwnStateWith (GF := GF) γt M L S S_sym' uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ' $$ [Hst1]
  · iapply (OwnStateWith.congr_symCtx (fun σ hnf => by
      dsimp only [LLBCSharp.State.FreshSym, LLBCSharp.State.containsSym] at hnf
      rcases Classical.not_not.mp hnf with ⟨id, u, hget, hc⟩ | ⟨B, hB, hc⟩
      · exact hsym_env' id u hget σ hc
      · exact hsym_abs' B hB σ hc) hproj_sym') $$ Hst1
  ihave Hst2' := (by unfold OwnStateWith; exact .rfl :
    OwnStateWith (GF := GF) γt M L S S_sym' uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ' ⊢ _) $$ Hst2
  unfold OwnStateWith
  icases Hst2' with ⟨⟨%hnd, _, _, %hproj_some, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  ihave Hp' := Hpool_fupd $$ Hpool
  imod Hp' with Hpool'
  imodintro
  have hnd' : ((Ω.abs ++ [A]).map RegionAbs.absId).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    rw [hb]
    exact hfreshAbs B hB
  have hsb_eq : stateValSymBs { Ω with abs := Ω.abs ++ [A] } =
      stateValSymBs Ω ++ A.vals.flatMap valAllSymBs := by
    simp only [stateValSymBs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
  isplitl []
  · ipureintro
    refine ⟨hnd', hsb_nd', hsb_some', fun B hB p hp => ?_,
      hls', hcov', hpool_res', hshr_e', hshr_a', hqt', hS', hval', hagree', fun ℓ ℓ_pl hLe => ?_, hS_ext⟩
    · simp only [List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hproj_some B hB p hp
      · exact hproj_some' p hp
    · obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, ?_, ?_, heqL⟩
      · rcases hcl with hE | ⟨B, hB, hc⟩
        · exact .inl hE
        · exact .inr ⟨B, List.mem_append_left _ hB, hc⟩
      · rintro (hE | ⟨B, hB, hc⟩)
        · exact hnshr (.inl hE)
        · simp only [List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl
          · exact hnshr (.inr ⟨B, hB, hc⟩)
          · rw [(hL_ext_A ℓ ℓ_pl hLe).1] at hc; cases hc
      · rintro (hE | ⟨B, hB, hc⟩)
        · exact hnmut (.inl hE)
        · simp only [List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl
          · exact hnmut (.inr ⟨B, hB, hc⟩)
          · rw [(hL_ext_A ℓ ℓ_pl hLe).2] at hc; cases hc
  isplitl [Henv]; · iexact Henv
  isplitl [Habs HA]
  · iapply (OwnAbsList.pushAbs Ω.abs A).mpr
    simp only [beq_self_eq_true, ↓reduceIte]
    isplitr [HA]
    · iapply (OwnAbsList.congr_fracs
        (fun B hB => by simp [hfreshAbs B hB])
        (fun B hB => by simp [hfreshAbs B hB])) $$ Habs
    · iexact HA
  isplitl [Hpool']; · iexact Hpool'
  · rw [hsb_eq]
    iapply (symRawShrBagOf_append _ _).mpr
    iframe Hsb Hsb_A

private theorem valAllSymBs_eq_nil_of_hasNoLoansOrBorrows {v : LLBCSharp.Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : valAllSymBs v = [] := by
  induction v <;> simp_all [LLBCSharp.Val.hasNoLoansOrBorrows, valAllSymBs]

private theorem containsLoanShr_false_of_valHasNoLoanShr_aux {v : LLBCSharp.Val}
    (h : valHasNoLoanShr v = Bool.true) (ℓ : LLBCSharp.Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [valHasNoLoanShr, LLBCSharp.Val.containsLoanShr]

private theorem hasNoBorrows_and_noLoanShr_of_hasNoLoansOrBorrows {v : LLBCSharp.Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) :
    v.hasNoBorrows = Bool.true ∧ valHasNoLoanShr v = Bool.true := by
  induction v <;> simp_all [LLBCSharp.Val.hasNoLoansOrBorrows, LLBCSharp.Val.hasNoBorrows, valHasNoLoanShr]

private theorem foldEnvFrac_set_of_none {Ω : State} (fracs : LLBCSharp.Ident → FracMap)
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val} (f_new : FracMap)
    (hnone : Ω id = none) :
    foldEnvFrac (Ω.set id v).env (fun id' => if id' == id then f_new else fracs id') =
      FracMap.add f_new (foldEnvFrac Ω.env fracs) := by
  have hnone' : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) Ω.env id = none := hnone
  dsimp only [LLBCSharp.State.set]
  rw [foldEnvFrac_insert _ hnone']
  simp only [beq_self_eq_true, ↓reduceIte]
  congr 1
  refine foldEnvFrac_congr fun id' u' hg => ?_
  have hne : id' ≠ id := fun heq => by rw [heq, hnone'] at hg; cases hg
  simp [hne]

theorem OwnStateWith.register_block_bot {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {x : LLBCSharp.Var} {bi : PL.BlockId} (τ : LLBCSharp.Ty)
    (hx : Ω (.var x) = none) (hu : Ω.UniqueLoanShr) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
    (bi ↦var[γt] .bot (toLLBCTy τ)) -∗
    OwnStateWith γt M L S S_sym uMap
      (fun x' => if x' == x then some bi else bMap x')
      (fun id' => if id' == .var x then FracMap.empty else fracsEnv id')
      (fun id' => if id' == .var x then FracMap.empty else loanFracsEnv id')
      fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext (Ω.set (.var x) (.bot τ)) ρ := by
  let bMap' := fun x' => if x' == x then some bi else bMap x'
  let fracsEnv' := fun id' => if id' == LLBCSharp.Ident.var x then FracMap.empty else fracsEnv id'
  let loanFracsEnv' := fun id' => if id' == LLBCSharp.Ident.var x then FracMap.empty else loanFracsEnv id'
  let Ω' := Ω.set (.var x) (.bot τ)
  have hfe : foldEnvFrac Ω'.env fracsEnv' = foldEnvFrac Ω.env fracsEnv := by
    rw [foldEnvFrac_set_of_none fracsEnv FracMap.empty hx, FracMap.empty_add]
  have hfle : foldEnvFrac Ω'.env loanFracsEnv' = foldEnvFrac Ω.env loanFracsEnv := by
    rw [foldEnvFrac_set_of_none loanFracsEnv FracMap.empty hx, FracMap.empty_add]
  have hfind : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := fun ℓ =>
    LLBCSharp.State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ)
      (fun _ hw => by rw [hx] at hw; cases hw) rfl
  have hcls : ∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := fun ℓ => by
    refine ⟨?_, ?_⟩
    · rintro (⟨id', u', hg, hc⟩ | hA)
      · rw [LLBCSharp.State.set_apply] at hg; split at hg
        · cases hg; simp [LLBCSharp.Val.containsLoanShr] at hc
        · exact Or.inl ⟨id', u', hg, hc⟩
      · exact Or.inr hA
    · rintro (⟨id', u', hg, hc⟩ | hA)
      · have hne : id' ≠ .var x := fun heq => by rw [heq, hx] at hg; cases hg
        exact Or.inl ⟨id', u', by rw [LLBCSharp.State.set_ne _ _ hne, hg], hc⟩
      · exact Or.inr hA
  have hcbr : ∀ ℓ, Ω.containsBorrowShrRes ℓ → Ω'.containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id', u', hg, hc⟩ | hA)
    · have hne : id' ≠ .var x := fun heq => by rw [heq, hx] at hg; cases hg
      exact Or.inl ⟨id', u', by rw [LLBCSharp.State.set_ne _ _ hne, hg], hc⟩
    · exact Or.inr hA
  have hsb_perm : (stateValSymBs Ω').Perm (stateValSymBs Ω) := by
    dsimp only [Ω', LLBCSharp.State.set, stateValSymBs]
    have h1 := stateEnvSymBs_insert (v := LLBCSharp.Val.bot τ) hx
    simp only [valAllSymBs, List.nil_append] at h1
    exact List.Perm.append_right _ h1
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩ Hbi
  isplitl []
  · ipureintro
    have hft : FracMap.add f_pool (FracMap.add (foldEnvFrac Ω'.env fracsEnv') (foldAbsFrac Ω'.abs fracsAbsOut)) =
        FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) := by
      rw [hfe]; rfl
    refine ⟨hnd, hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_some σ (hsb_perm.subset hm), hproj_some, hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hcls ℓ).mp hc),
      fun ℓ ⟨id', u', hg, hc⟩ => ?_,
      fun ℓ A hA hc => by rw [hft]; exact hshr_a ℓ A hA hc,
      fun ℓ q hq => ⟨hcbr ℓ (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hcls ℓ).mp hc), by rw [hft]; exact (hqt ℓ q hq).2.2⟩,
      fun ℓ hs => by rw [hft] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => hval ℓ v_shr ((hfind ℓ).symm.trans hf),
      hagree.congr_state (fun ℓ _ _ => hfind ℓ) (fun ℓ _ => hfind ℓ),
      fun ℓ ℓ_pl hLe => ?_,
      hS_ext⟩
    · rw [hft, hfle]
      rw [LLBCSharp.State.set_apply] at hg; split at hg
      · cases hg; simp [LLBCSharp.Val.containsLoanShr] at hc
      · exact hshr_e ℓ ⟨id', u', hg, hc⟩
    · obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, fun hc => hnshr ((hcls ℓ).mp hc), ?_, heqL⟩
      · rcases hcl with ⟨id', u', hg, hc⟩ | hA
        · have hne : id' ≠ .var x := fun heq => by rw [heq, hx] at hg; cases hg
          exact Or.inl ⟨id', u', by rw [LLBCSharp.State.set_ne _ _ hne, hg], hc⟩
        · exact Or.inr hA
      · rintro (⟨id', u', hg, hc⟩ | hA)
        · rw [LLBCSharp.State.set_apply] at hg; split at hg
          · cases hg; simp [LLBCSharp.Val.containsLoanMut] at hc
          · exact hnmut (Or.inl ⟨id', u', hg, hc⟩)
        · exact hnmut (Or.inr hA)
  dsimp only [Ω', LLBCSharp.State.set]
  isplitl [Henv Hbi]
  · iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hx).2
    isplitl [Hbi]
    · dsimp only [OwnIdEntry]
      unfold OwnVarEntry
      simp only [beq_self_eq_true, ↓reduceIte]
      iexists bi, (.bot (toLLBCTy τ)), (.lit .unit)
      isplitl []; · ipureintro; exact ⟨rfl, fun hb => by simp [LLBCSharp.Val.isBot] at hb⟩
      isplitl [Hbi]; · iexact Hbi
      · iapply OwnValLoanFrac.of_bot
    · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id' u'} hget' => by
        have hget'_s : Ω id' = some u' := hget'
        have hne : id' ≠ .var x := fun heq => by rw [heq, hx] at hget'_s; cases hget'_s
        exact (OwnIdEntry.congr_bMap fun x' heq => by
          subst heq; have hne_x : x' ≠ x := fun h => hne (congrArg _ h); simp [hne_x]).trans
          (OwnIdEntry.congr_frac (by simp [hne]) (by simp [hne]))) $$ Henv
  isplitl [Habs]; · iexact Habs
  isplitl [Hpool]; · iexact Hpool
  · dsimp only [Ω', LLBCSharp.State.set, LLBCSharp.State.erase] at hsb_perm; iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

theorem OwnStateWith.unregister_block {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hget : Ω (.var x) = some v)
    (hu : Ω.UniqueLoanShr)
    (hnolb : v.hasNoLoansOrBorrows = Bool.true) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnVarEntry γt L S S_sym ρ.vars bMap FracMap.empty FracMap.empty x v ∗
      OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.erase (.var x)) ρ := by
  obtain ⟨hnb, hno_ls⟩ := hasNoBorrows_and_noLoanShr_of_hasNoLoansOrBorrows hnolb
  have hv_ncl : ∀ ℓ, v.containsLoan ℓ = Bool.false :=
    LLBCSharp.Val.containsLoan_false_of_hasNoLoansOrBorrows hnolb
  have hv_nls : ∀ ℓ, v.containsLoanShr ℓ = Bool.false :=
    containsLoanShr_false_of_valHasNoLoanShr_aux hno_ls
  have hv_nbr : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false := fun ℓ => by
    cases hb : v.containsBorrowShrRes ℓ with
    | false => rfl
    | true =>
      have := LLBCSharp.Val.containsBorrowShrRes_imp_containsLoan hb
      rw [hv_ncl ℓ] at this; cases this
  let Ω' := Ω.erase (.var x)
  have hfind : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := fun ℓ =>
    LLBCSharp.State.findSharedLoanVal?_eq_of_erase_no_loanShr (hu ℓ)
      (fun w hw => by rw [hget] at hw; cases hw; exact hv_nls ℓ)
  have hcls : ∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := fun ℓ => by
    refine ⟨?_, ?_⟩
    · rintro (⟨id', u', hg, hc⟩ | hA)
      · rw [LLBCSharp.State.erase_apply] at hg; split at hg
        · cases hg
        · exact Or.inl ⟨id', u', hg, hc⟩
      · exact Or.inr hA
    · rintro (⟨id', u', hg, hc⟩ | hA)
      · by_cases heq : id' = .var x
        · subst heq; rw [hget] at hg; cases hg; rw [hv_nls ℓ] at hc; cases hc
        · exact Or.inl ⟨id', u', by rw [LLBCSharp.State.erase_apply]; simp [beq_false_of_ne heq, hg], hc⟩
      · exact Or.inr hA
  have hcbr : ∀ ℓ, Ω.containsBorrowShrRes ℓ → Ω'.containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id', u', hg, hc⟩ | hA)
    · by_cases heq : id' = .var x
      · subst heq; rw [hget] at hg; cases hg; rw [hv_nbr ℓ] at hc; cases hc
      · exact Or.inl ⟨id', u', by rw [LLBCSharp.State.erase_apply]; simp [beq_false_of_ne heq, hg], hc⟩
    · exact Or.inr hA
  have hcl : ∀ ℓ, Ω.containsLoan ℓ → Ω'.containsLoan ℓ := by
    rintro ℓ (⟨id', u', hg, hc⟩ | hA)
    · by_cases heq : id' = .var x
      · subst heq; rw [hget] at hg; cases hg; rw [hv_ncl ℓ] at hc; cases hc
      · exact Or.inl ⟨id', u', by rw [LLBCSharp.State.erase_apply]; simp [beq_false_of_ne heq, hg], hc⟩
    · exact Or.inr hA
  have hsb_perm : (stateValSymBs Ω').Perm (stateValSymBs Ω) := by
    dsimp only [Ω', LLBCSharp.State.erase, stateValSymBs]
    have h1 := stateEnvSymBs_delete hget
    rw [valAllSymBs_eq_nil_of_hasNoLoansOrBorrows hnolb, List.nil_append] at h1
    exact List.Perm.append_right _ h1.symm
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hx_id, Henv_del⟩
  irevert Hx_id; dsimp only [OwnIdEntry]; unfold OwnVarEntry; iintro ⟨%bi, %v_llbc, %hv, %hp_x, Hbi, Hv⟩
  icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hnb)).trans
    BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %hfb⟩
  icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hno_ls)).trans
    BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %hfl⟩
  have hfe : foldEnvFrac Ω.env fracsEnv = foldEnvFrac Ω'.env fracsEnv := by
    rw [foldEnvFrac_delete fracsEnv hget, hfb, FracMap.empty_add]; rfl
  have hfle : foldEnvFrac Ω.env loanFracsEnv = foldEnvFrac Ω'.env loanFracsEnv := by
    rw [foldEnvFrac_delete loanFracsEnv hget, hfl, FracMap.empty_add]; rfl
  have hft : FracMap.add f_pool (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsAbsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) := by
    rw [← hfe]; rfl
  isplitl [Hbi Hv]
  · iexists bi, v_llbc, hv
    isplitl []; · ipureintro; exact hp_x
    isplitl [Hbi]; · iexact Hbi
    · have hv_eq : OwnValLoanFrac (GF := GF) γt L S ρ.vars (fracsEnv (.var x)) (loanFracsEnv (.var x)) v v_llbc hv S_sym ⊢
          OwnValLoanFrac γt L S ρ.vars FracMap.empty FracMap.empty v v_llbc hv S_sym := by
        rw [hfb, hfl]
      iapply hv_eq $$ Hv
  isplitl []
  · ipureintro
    refine ⟨hnd, hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_some σ (hsb_perm.subset hm), hproj_some, hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hcls ℓ).mp hc),
      fun ℓ ⟨id', u', hg, hc⟩ => ?_,
      fun ℓ A hA hc => by rw [hft]; exact hshr_a ℓ A hA hc,
      fun ℓ q hq => ⟨hcbr ℓ (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hcls ℓ).mp hc), by rw [hft]; exact (hqt ℓ q hq).2.2⟩,
      fun ℓ hs => by rw [hft] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => hval ℓ v_shr ((hfind ℓ).symm.trans hf),
      hagree.congr_state (fun ℓ _ _ => hfind ℓ) (fun ℓ _ => hfind ℓ),
      fun ℓ ℓ_pl hLe => ?_,
      hS_ext⟩
    · rw [hft, ← hfle]
      rw [LLBCSharp.State.erase_apply] at hg; split at hg
      · cases hg
      · exact hshr_e ℓ ⟨id', u', hg, hc⟩
    · obtain ⟨hcl₀, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨hcl ℓ hcl₀, fun hc => hnshr ((hcls ℓ).mp hc), ?_, heqL⟩
      rintro (⟨id', u', hg, hc⟩ | hA)
      · rw [LLBCSharp.State.erase_apply] at hg; split at hg
        · cases hg
        · exact hnmut (Or.inl ⟨id', u', hg, hc⟩)
      · exact hnmut (Or.inr hA)
  dsimp only [Ω', LLBCSharp.State.erase]
  isplitl [Henv_del]; · iexact Henv_del
  isplitl [Habs]; · iexact Habs
  isplitl [Hpool]; · iexact Hpool
  · dsimp only [Ω', LLBCSharp.State.set, LLBCSharp.State.erase] at hsb_perm; iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

end StateLemmas

end StateModel

end LeanDev.LLBCSharp.IrisWP
