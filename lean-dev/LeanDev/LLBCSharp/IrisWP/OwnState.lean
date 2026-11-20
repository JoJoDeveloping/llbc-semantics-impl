import LeanDev.LLBCSharp.IrisWP.OwnVal
import LeanDev.LLBCSharp.IrisWP.HLLCReorgRefRules
import LeanDev.LLBCSharp.IrisWP.PureCallSpecFacts
import LeanDev.LLBCSharp.StateWF.Counting

/-!
# State-Level Ownership & Abstraction Semantic Model (`OwnState`)

Defines:
1. `InterpAbs`, `OwnAbsEntry`, `OwnAbsList`: semantic interpretation of region abstractions
   with active mutable loan/borrow slots, active shared-loan fractional requirements, and
   outgoing shared-borrow permissions (Option A: single outgoing `shrTokBag`, hole-free tokens).
2. `OwnVarEntry`, `OwnAnonEntry`, `OwnIdEntry`: runtime block/anonymous ownership tying
   `LLBCSharp.State` + `HLLCEnv` to `LLBC.Iris` points-to tokens and `OwnValLoanFrac`.
3. `OwnStateWith`, `OwnStateAt`, and `OwnState`: full simulation invariant combining `LLBCInv`,
   environment ownership, abstraction ownership, conserved fractional shared-borrow pool
   (`shrTokBag`), and external loan/shared-context pins (`L_ext`, `S_ext`).
4. Core focusing, update, hole, pool, abstraction, and block registration/unregistration lemmas.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Value, Region-Abstraction, Hole, & Fractional-Map Helpers -/

/-- Whether `v : LLBCSharp.Val` contains no `.loanMut`, `.borrowMut`, `.loanShr`, or `.borrowRes`
    (the exact class of values permitted when an anonymous entry has `uMap u = none`). -/
def valHasNoBorrowMutAndLoans : LLBCSharp.Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .sym _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ => valHasNoBorrowMutAndLoans v
  | .pair v₀ v₁ => valHasNoBorrowMutAndLoans v₀ && valHasNoBorrowMutAndLoans v₁
  | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowRes _ _ => Bool.false

theorem valHasNoBorrowMutAndLoans_of_isPlainVal {v : LLBCSharp.Val}
    (hp : v.isPlainVal = Bool.true) : valHasNoBorrowMutAndLoans v = Bool.true := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, valHasNoBorrowMutAndLoans]

/-- Ordered list of active `(Loan, sizeof)` pairs for mutable loans inside `v`. -/
def activeLoanMutSizes : LLBCSharp.Val → List (LLBCSharp.Loan × Nat)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => activeLoanMutSizes v
  | .pair v₀ v₁ => activeLoanMutSizes v₀ ++ activeLoanMutSizes v₁
  | .loanMut ℓ τ => [(ℓ, τ.sizeof)]

/-- Ordered list of active `(Loan, sizeof)` pairs for mutable borrows inside `v`. -/
def activeBorrowMutSizes : LLBCSharp.Val → List (LLBCSharp.Loan × Nat)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .loanShr _ v => activeBorrowMutSizes v
  | .pair v₀ v₁ => activeBorrowMutSizes v₀ ++ activeBorrowMutSizes v₁
  | .borrowMut ℓ v => [(ℓ, v.sizeof)]

/-- Ordered list of active mutable `(Loan, sizeof)` pairs in region abstraction `A`. -/
def regionAbsLoanMutSizes (A : RegionAbs) : List (LLBCSharp.Loan × Nat) :=
  A.vals.flatMap activeLoanMutSizes

/-- Ordered list of active mutable-borrow `(Loan, sizeof)` pairs in region abstraction `A`. -/
def regionAbsBorrowMutSizes (A : RegionAbs) : List (LLBCSharp.Loan × Nat) :=
  A.vals.flatMap activeBorrowMutSizes

theorem activeLoanMutSizes_map_fst (v : LLBCSharp.Val) :
    (activeLoanMutSizes v).map Prod.fst = v.activeLoansMut := by
  induction v <;> simp [activeLoanMutSizes, LLBCSharp.Val.activeLoansMut, *]

theorem activeBorrowMutSizes_map_fst (v : LLBCSharp.Val) :
    (activeBorrowMutSizes v).map Prod.fst = (v.activeBorrowsMut.map Prod.fst) := by
  induction v <;> simp [activeBorrowMutSizes, LLBCSharp.Val.activeBorrowsMut, *]

theorem regionAbsLoanMutSizes_map_fst (A : RegionAbs) :
    (regionAbsLoanMutSizes A).map Prod.fst = A.loansMut := by
  simp only [regionAbsLoanMutSizes, LLBCSharp.RegionAbs.loansMut, List.map_flatMap]
  congr 1; funext v; exact activeLoanMutSizes_map_fst v

theorem regionAbsLoanMutSizes_length (A : RegionAbs) :
    (regionAbsLoanMutSizes A).length = A.numLoansMut := by
  rw [← List.length_map (f := Prod.fst), regionAbsLoanMutSizes_map_fst]; rfl

theorem regionAbsBorrowMutSizes_length (A : RegionAbs) :
    (regionAbsBorrowMutSizes A).length = A.numBorrowsMut := by
  unfold regionAbsBorrowMutSizes LLBCSharp.RegionAbs.numBorrowsMut LLBCSharp.RegionAbs.borrowsMut
  simp only [List.length_flatMap]
  congr 1; apply List.map_congr_left; intro v _
  rw [← List.length_map (f := Prod.fst), activeBorrowMutSizes_map_fst, List.length_map]

/-- Ordered list of active `(Loan, Ty)` pairs for mutable loans inside `v`. -/
def activeLoanMutTys : LLBCSharp.Val → List (LLBCSharp.Loan × LLBCSharp.Ty)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => activeLoanMutTys v
  | .pair v₀ v₁ => activeLoanMutTys v₀ ++ activeLoanMutTys v₁
  | .loanMut ℓ τ => [(ℓ, τ)]

/-- Ordered list of active `(Loan, Ty)` pairs for mutable borrows inside `v`. -/
def activeBorrowMutTys : LLBCSharp.Val → List (LLBCSharp.Loan × LLBCSharp.Ty)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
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
  induction v <;> simp [activeLoanMutTys, LLBCSharp.Val.activeLoansMut, *]

theorem activeBorrowMutTys_map_fst (v : LLBCSharp.Val) :
    (activeBorrowMutTys v).map Prod.fst = (v.activeBorrowsMut.map Prod.fst) := by
  induction v <;> simp [activeBorrowMutTys, LLBCSharp.Val.activeBorrowsMut, *]

theorem regionAbsLoanMutTys_map_fst (A : RegionAbs) :
    (regionAbsLoanMutTys A).map Prod.fst = A.loansMut := by
  simp only [regionAbsLoanMutTys, LLBCSharp.RegionAbs.loansMut, List.map_flatMap]
  congr 1; funext v; exact activeLoanMutTys_map_fst v

theorem regionAbsLoanMutTys_length (A : RegionAbs) :
    (regionAbsLoanMutTys A).length = A.numLoansMut := by
  rw [← List.length_map (f := Prod.fst), regionAbsLoanMutTys_map_fst]; rfl

theorem regionAbsBorrowMutTys_length (A : RegionAbs) :
    (regionAbsBorrowMutTys A).length = A.numBorrowsMut := by
  unfold regionAbsBorrowMutTys LLBCSharp.RegionAbs.numBorrowsMut LLBCSharp.RegionAbs.borrowsMut
  simp only [List.length_flatMap]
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

theorem optShrTok_congr_loanMap {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ℓ : LLBCSharp.Loan} {oq : Option ShrFrac} (h : oq ≠ none → L₀ ℓ = L₁ ℓ) :
    optShrTok (GF := GF) L₀ S ℓ oq ⊢ optShrTok L₁ S ℓ oq := by
  cases oq with
  | none => exact .rfl
  | some q => dsimp only [optShrTok]; rw [h (by simp)]

theorem optShrTok_congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx}
    {ℓ : LLBCSharp.Loan} {oq : Option ShrFrac} (h : oq ≠ none → S₀ ℓ = S₁ ℓ) :
    optShrTok (GF := GF) L S₀ ℓ oq ⊢ optShrTok L S₁ ℓ oq := by
  cases oq with
  | none => exact .rfl
  | some q => dsimp only [optShrTok]; rw [h (by simp)]

theorem shrTokBag_congr_loanMap {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {f : FracMap} {ls : List LLBCSharp.Loan}
    (h : ∀ ℓ ∈ ls, (f ℓ).isSome = Bool.true → L₀ ℓ = L₁ ℓ) :
    shrTokBag (GF := GF) L₀ S f ls ⊢ shrTokBag L₁ S f ls := by
  induction ls with
  | nil => exact .rfl
  | cons ℓ ls ih =>
    dsimp only [shrTokBag]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · iapply optShrTok_congr_loanMap (fun hne => h ℓ List.mem_cons_self (Option.isSome_iff_ne_none.mpr hne)) $$ Hhd
    · iapply ih (fun ℓ' hmem => h ℓ' (List.mem_cons_of_mem _ hmem)) $$ Htl

theorem shrTokBag_congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx}
    {f : FracMap} {ls : List LLBCSharp.Loan}
    (h : ∀ ℓ ∈ ls, (f ℓ).isSome = Bool.true → S₀ ℓ = S₁ ℓ) :
    shrTokBag (GF := GF) L S₀ f ls ⊢ shrTokBag L S₁ f ls := by
  induction ls with
  | nil => exact .rfl
  | cons ℓ ls ih =>
    dsimp only [shrTokBag]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · iapply optShrTok_congr_shrCtx (fun hne => h ℓ List.mem_cons_self (Option.isSome_iff_ne_none.mpr hne)) $$ Hhd
    · iapply ih (fun ℓ' hmem => h ℓ' (List.mem_cons_of_mem _ hmem)) $$ Htl

theorem shrTokBag_perm (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (f : FracMap)
    {ls₁ ls₂ : List LLBCSharp.Loan} (hp : ls₁.Perm ls₂) :
    shrTokBag (GF := GF) L S f ls₁ ⊣⊢ shrTokBag L S f ls₂ := by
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

theorem shrTokBag_subset {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap}
    {ls₁ ls₂ : List LLBCSharp.Loan}
    (hsub : ∀ ℓ, ℓ ∈ ls₁ → ℓ ∈ ls₂) (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hnone : ∀ ℓ ∈ ls₂, ℓ ∉ ls₁ → f ℓ = none) :
    shrTokBag (GF := GF) L S f ls₁ ⊣⊢ shrTokBag L S f ls₂ := by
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
      refine (shrTokBag_perm L S f hp).trans ⟨?_, ?_⟩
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

theorem shrTokBag_relist {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap}
    {ls₁ ls₂ : List LLBCSharp.Loan} (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hcov₁ : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls₁)
    (hcov₂ : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls₂) :
    shrTokBag (GF := GF) L S f ls₁ ⊣⊢ shrTokBag L S f ls₂ := by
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

theorem llbcInv_pin_loanAddr {E : CoPset} (hsub : ↑llbcN ⊆ E) (ℓ : LLBC.Loan) :
    ⊢@{IProp GF} LLBCInv ={E}=∗ ∃ a : PL.Addr, (ℓ ↦addr a) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  unfold LLBCInv
  iintro #Hinv
  imod (inv_acc_timeless (N := llbcN) (P := LLBCInvBody) hsub) $$ Hinv with ⟨Hbody, Hclose⟩
  unfold LLBCInvBody
  icases Hbody with ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  imod ownAddrMap_pin hwf.addr_sound ℓ $$ Haddr with ⟨%m_addr', %hpin, Haddr', #Htok⟩
  imod Hclose $$ [Hloc Haddr' Hcells] with -
  · iexists Ω, m_addr', addrof; iframe Hloc Haddr' Hcells
    ipureintro; exact ⟨hwf.loc_isLLBC, hpin.1⟩
  · imodintro; iexists (addrof ℓ); iexact Htok

def llbcHoleHasAddr (loc : RtLoc) : LLBC.ValHole → Bool
  | .here => match loc with | .block _ => Bool.true | .anon _ => Bool.false
  | .step _ .borrowMut => Bool.true
  | .step vh _ => llbcHoleHasAddr loc vh

theorem llbcInv_pin_holeAddr {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc : RtLoc} {v_loc u : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v_loc.lookup vh = some u) (haddr : llbcHoleHasAddr loc vh = Bool.true) :
    ⊢@{IProp GF} LLBCInv ={E}=∗ ∃ a : PL.Addr, HasHoleAddr loc v_loc vh a := by
  induction vh generalizing u with
  | here =>
    iintro _
    cases loc with
    | anon _ => simp [llbcHoleHasAddr] at haddr
    | block bi => imodintro; iexists ⟨bi, 0⟩; iapply HasHoleAddr.block_here
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.lookup] at hlook <;>
      cases hmatch : v_loc.lookup vh <;> simp [hmatch] at hlook
    · cases ‹LLBC.Val› <;> simp at hlook; subst hlook
      iintro #Hinv; imod (ih hmatch haddr) $$ Hinv with ⟨%a, #Hha⟩
      imodintro; iexists a; iapply HasHoleAddr.step_fst $$ Hha
    · cases ‹LLBC.Val› <;> simp at hlook; subst hlook; rename_i v₀ v₁
      iintro #Hinv; imod (ih hmatch haddr) $$ Hinv with ⟨%a, #Hha⟩
      imodintro; iexists (a.shift v₀.sizeof); iapply (HasHoleAddr.step_snd hmatch) $$ Hha
    · cases ‹LLBC.Val› <;> simp at hlook; subst hlook
      iintro #Hinv; imod (ih hmatch haddr) $$ Hinv with ⟨%a, #Hha⟩
      imodintro; iexists (a.shift 1); iapply HasHoleAddr.step_left $$ Hha
    · cases ‹LLBC.Val› <;> simp at hlook; subst hlook
      iintro #Hinv; imod (ih hmatch haddr) $$ Hinv with ⟨%a, #Hha⟩
      imodintro; iexists (a.shift 1); iapply HasHoleAddr.step_right $$ Hha
    · cases ‹LLBC.Val› <;> simp at hlook; subst hlook; rename_i ℓ v₀
      iintro #Hinv; imod (llbcInv_pin_loanAddr hsub ℓ) $$ Hinv with ⟨%a, #Htok⟩
      imodintro; iexists a; iapply (HasHoleAddr.step_borrowMut hmatch) $$ Htok
    · cases ‹LLBC.Val› <;> simp at hlook; subst hlook
      iintro #Hinv; imod (ih hmatch haddr) $$ Hinv with ⟨%a, #Hha⟩
      imodintro; iexists a; iapply HasHoleAddr.step_loanShr $$ Hha
    · cases ‹LLBC.Val› <;> simp at hlook; subst hlook
      simp [llbcHoleHasAddr] at haddr
      iintro #Hinv; imod (ih hmatch haddr) $$ Hinv with ⟨%a, #Hha⟩
      dsimp only [HasHoleAddr]; imodintro; iexists a; iexact Hha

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

@[simp]
theorem foldEnvFrac_empty (fracs : LLBCSharp.Ident → FracMap) :
    foldEnvFrac (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF)) fracs = FracMap.empty := by
  unfold foldEnvFrac
  have hnil : Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF) (V := LLBCSharp.Val)) = [] :=
    Iris.Std.toList_empty (M := LLBCSharp.StateF)
  rw [hnil]; rfl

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

theorem foldAbsFrac_perm {abs₁ abs₂ : List RegionAbs} (fracs : AbsId → FracMap)
    (hp : abs₁.Perm abs₂) :
    foldAbsFrac abs₁ fracs = foldAbsFrac abs₂ fracs :=
  foldr_fracMap_perm _ hp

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
      (ℓ_s ℓ : LLBCSharp.Loan) (a_r a : PL.Addr) (u_pl : LLBC.Val) (hv_s : HLLC.Val),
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

theorem AbsNestedShrAddrAgree.of_abs_nil {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {Ω : LLBCSharp.State} (hnil : Ω.abs = []) :
    ⊢@{IProp GF} AbsNestedShrAddrAgree L S Ω := by
  unfold AbsNestedShrAddrAgree
  imodintro; iintro %A %z %w_s %w %vh_loan %vh_sub %ℓ_s %ℓ %a_r %a %u_pl %hv_s ⟨%hA, _⟩ _ _
  rw [hnil] at hA; cases hA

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
  | .sym _ _, _, _ | .ignored _, _, _ => False

/-- Nested shared-loan triples `(ℓ_s, p, ℓ)` of `v`: `ℓ` is a `.loanShr` strictly inside the payload of
    a `.loanShr ℓ_s` of `v`, at stripped path `p` relative to that payload. -/
def valShrTriples : LLBCSharp.Val → LLBCSharp.Loan → LLBC.ValHole → LLBCSharp.Loan → Prop
  | .loanShr ℓ w, ℓs, p, ℓ' => (ℓs = ℓ ∧ valShrNodes w ℓ' p) ∨ valShrTriples w ℓs p ℓ'
  | .pair a b, ℓs, p, ℓ' => valShrTriples a ℓs p ℓ' ∨ valShrTriples b ℓs p ℓ'
  | .left a _, ℓs, p, ℓ' | .right a _, ℓs, p, ℓ' | .borrowMut _ a, ℓs, p, ℓ' => valShrTriples a ℓs p ℓ'
  | .lit _, _, _, _ | .rawPtr _ _ _, _, _, _ | .bot _, _, _, _ | .loanMut _ _, _, _, _ | .borrowShr _ _, _, _, _
  | .borrowRes _ _, _, _, _ | .sym _ _, _, _, _ | .ignored _, _, _, _ => False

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
      (hv_s : HLLC.Val),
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => cases h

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => cases h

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

theorem absTriples.containsLoanShr {abs : List RegionAbs} {ℓ_s ℓ : LLBCSharp.Loan}
    {p : LLBC.ValHole} (h : absTriples abs ℓ_s p ℓ) :
    (∃ A ∈ abs, A.containsLoanShr ℓ_s = Bool.true) ∧ (∃ A ∈ abs, A.containsLoanShr ℓ = Bool.true) := by
  obtain ⟨A, hA, z, hz, hT⟩ := h
  obtain ⟨h₁, h₂⟩ := valShrTriples_containsLoanShr hT
  exact ⟨⟨A, hA, List.any_eq_true.mpr ⟨z, hz, h₁⟩⟩, ⟨A, hA, List.any_eq_true.mpr ⟨z, hz, h₂⟩⟩⟩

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

theorem NestedShrTriple.of_mem_triples {vals vals' : List LLBCSharp.Val}
    (h : ∀ z ∈ vals', ∃ y ∈ vals, ∀ ℓs p ℓ, valShrTriples z ℓs p ℓ → valShrTriples y ℓs p ℓ) :
    ∀ ℓs p ℓ, NestedShrTriple vals' ℓs p ℓ → NestedShrTriple vals ℓs p ℓ := by
  rintro ℓs p ℓ ⟨z, hz, hT⟩
  obtain ⟨y, hy, hle⟩ := h z hz
  exact ⟨y, hy, hle _ _ _ hT⟩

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

/-- Loan renaming `[ℓ_new/ℓ_old]` maps triples to triples with renamed loans. -/
theorem valShrNodes_substLoan {ℓ_new ℓ_old : LLBCSharp.Loan} :
    ∀ (v : LLBCSharp.Val) {ℓ : LLBCSharp.Loan} {p : LLBC.ValHole},
      valShrNodes (v.substLoan ℓ_new ℓ_old) ℓ p →
        ∃ ℓ₀, valShrNodes v ℓ₀ p ∧ ℓ = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀)
  | .lit _, _, _, h | .rawPtr _ _ _, _, _, h | .bot _, _, _, h | .sym _ _, _, _, h | .ignored _, _, _, h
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
  | .lit _, _, _, _, h | .rawPtr _ _ _, _, _, _, h | .bot _, _, _, _, h | .sym _ _, _, _, _, h | .ignored _, _, _, _, h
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
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => Bool.true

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
    {a : PL.Addr} {u : LLBC.Val} {hv : HLLC.Val} {N : LLBCSharp.Loan → LLBC.ValHole → Prop}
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
theorem OwnShrPayload.addrAgree {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} :
    ∀ (w : LLBCSharp.Val) {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap} {w_llbc : LLBC.Val}
      {hv : HLLC.Val},
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan w w_llbc hv ⊢
      NodesAddrAgree L a w_llbc.stripShrLoans (valShrNodes w) ∗ TriplesAddrAgree L S (valShrTriples w) := by
  intro w
  induction w with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
theorem OwnValLoanFrac.triplesAgree {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} :
    ∀ (v : LLBCSharp.Val) {f_bor f_loan : FracMap} {v_llbc : LLBC.Val} {hv : HLLC.Val},
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢ TriplesAddrAgree L S (valShrTriples v) := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
theorem OwnValLoanFrac.addrAgree {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      TriplesAddrAgree L S (valShrTriples v) ∗ OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv :=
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
    {ρ : HLLCEnv} {vals : List LLBCSharp.Val} {idx : Nat} {z_r z_r' w_s v : LLBCSharp.Val}
    {vh_loan vh_sub : LLBCSharp.ValHole} {ℓ_s ℓ : LLBCSharp.Loan} {a_r a : PL.Addr}
    {u_pl u_sub : LLBC.Val} {hv_s hu_v : HLLC.Val}
    (hidx : vals[idx]? = some z_r)
    (hl_loan : z_r.lookup vh_loan = some (.loanShr ℓ_s w_s)) (hl_sub : w_s.lookup vh_sub = some v)
    (hlk : z_r.lookup ((vh_loan.step .loanShr).append vh_sub) = some v)
    (hvu : z_r.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ v) = some z_r')
    (hL_old : ∀ ℓ', (∃ z ∈ vals, z.containsLoanShr ℓ' = Bool.true) → L' ℓ' = L ℓ')
    (hS_old : ∀ ℓ', (∃ z ∈ vals, z.containsLoanShr ℓ' = Bool.true) → S' ℓ' = S ℓ')
    (hS_s : S ℓ_s = some (u_pl, hv_s)) (hmw : ValMatchesLLBC L S ρ w_s u_pl hv_s)
    (hul_sub : u_pl.lookup (stripShrValHole vh_sub) = some u_sub)
    (hS_ℓ : S' ℓ = some (u_sub, hu_v))
    (hanc : ∀ vh_a anc w_a, z_r.lookup vh_a = some (.loanShr anc w_a) →
      ∃ u_a hv_a, S anc = some (u_a, hv_a) ∧ ValMatchesLLBC L S ρ w_a u_a hv_a) :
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
        obtain ⟨u_m, hu_m, hul_m, _, hm_m⟩ := ValMatchesLLBC.lookup hlmid hma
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
        obtain ⟨u_m, hu_m, hul_m, _, hm_m⟩ := ValMatchesLLBC.lookup hlmid hmw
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

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

/-- Separating conjunction of anonymous mutable-borrow inputs `(u_pl ↦anon .borrowMut (L ℓ) v_in)`
    matching `regionAbsLoanMutTys A` and `loanHVs` with `OwnPlainValTy`. -/
def absMutLoanInputs (L : LLBCSharp.Loan → LLBC.Loan) :
    List (LLBCSharp.Loan × LLBCSharp.Ty) → List HLLC.Val → IProp GF
  | [], [] => iprop(emp)
  | (ℓ, τ) :: rest, hv :: hvs =>
      iprop((∃ (u_pl : LLBC.Unnamed) (v_in_llbc : LLBC.Val),
        (u_pl ↦anon (.borrowMut (L ℓ) v_in_llbc)) ∗
        ⌜OwnPlainValTy τ v_in_llbc hv⌝) ∗
        absMutLoanInputs L rest hvs)
  | _, _ => iprop(False)

/-- Separating conjunction of anonymous mutable-borrow outputs `(u_pl ↦anon .borrowMut (L ℓ) v_out)`
    matching `regionAbsBorrowMutTys A` and `retHVs` with `OwnPlainValTy`. -/
def absMutBorrowOutputs (L : LLBCSharp.Loan → LLBC.Loan) :
    List (LLBCSharp.Loan × LLBCSharp.Ty) → List HLLC.Val → IProp GF
  | [], [] => iprop(emp)
  | (ℓ, τ) :: rest, hv :: hvs =>
      iprop((∃ (u_pl : LLBC.Unnamed) (v_out_llbc : LLBC.Val),
        (u_pl ↦anon (.borrowMut (L ℓ) v_out_llbc)) ∗
        ⌜OwnPlainValTy τ v_out_llbc hv⌝) ∗
        absMutBorrowOutputs L rest hvs)
  | _, _ => iprop(False)

/-- Concrete LLBC shared-loan token independent of the dynamic `L`/`S` maps (used for already-ended
    shared loans held inside an abstraction until `EndAbstraction`). -/
def rawShrTok (ℓ_pl : LLBC.Loan) (q : ShrFrac) (u_pl : LLBC.Val) : IProp GF :=
  iprop(∃ a_pl, shrLoanTokFrac ℓ_pl q u_pl ∗ (ℓ_pl ↦addr a_pl))

instance instTimelessRawShrTok (ℓ_pl : LLBC.Loan) (q : ShrFrac) (u_pl : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (rawShrTok (GF := GF) ℓ_pl q u_pl) := by
  unfold rawShrTok; infer_instance

/-- Separating conjunction of concrete LLBC shared-loan tokens. -/
def rawShrTokBag : List (LLBC.Loan × ShrFrac × LLBC.Val) → IProp GF
  | [] => iprop(emp)
  | (ℓ_pl, q, u_pl) :: rest => iprop(rawShrTok ℓ_pl q u_pl ∗ rawShrTokBag rest)

instance instTimelessRawShrTokBag (xs : List (LLBC.Loan × ShrFrac × LLBC.Val)) :
    BI.Timeless (PROP := IProp GF) (rawShrTokBag (GF := GF) xs) := by
  induction xs with
  | nil => unfold rawShrTokBag; infer_instance
  | cons x xs _ => unfold rawShrTokBag; infer_instance

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem rawShrTokBag_append (xs ys : List (LLBC.Loan × ShrFrac × LLBC.Val)) :
    rawShrTokBag (GF := GF) (xs ++ ys) ⊣⊢ rawShrTokBag xs ∗ rawShrTokBag ys := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons p xs ih =>
    dsimp only [List.cons_append, rawShrTokBag]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

/-- Semantic interpretation of a region abstraction `A` and its HLLC backward closure `v_back`,
    separating the pure equational specification of `v_back` on every well-sized `loanHVs`
    from the Iris view shift consuming mutable-loan inputs (`absMutLoanInputs`), active
    shared-loan tokens (`shrTokBag L S q_req`), and frozen shared-loan tokens (`rawShrTokBag rawHeld`)
    to produce mutable-borrow outputs (`absMutBorrowOutputs`) and outgoing shared-borrow tokens
    (`shrTokBag L S f_out`). -/
def InterpAbs (E : CoPset) (prog_hllc : HLLC.Prog)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (A : RegionAbs) (v_back : HLLC.Val)
    (q_req : FracMap) (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (f_out : FracMap) : IProp GF :=
  iprop(
    ⌜(∃ x body, v_back = .lam x body) ∧
      (∀ ℓ, (f_out ℓ).isSome = A.containsBorrowShrRes ℓ)⌝ ∗
    ((⌜HLLC.Iris.pureShrM GF = Bool.true⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag L S q_req ls_in -∗
        rawShrTokBag rawHeld ={E}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag L S f_out ls_out) ∧
     (∀ (loanHVs : List HLLC.Val) (Ψ : HLLC.Iris.Post GF) (ls_in : List LLBCSharp.Loan),
        ⌜loanHVs.length = A.numLoansMut ∧
          ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        HLLC.Iris.wpM E prog_hllc (.app (.val v_back) (.val (mkTupleVal loanHVs))) Ψ -∗
        absMutLoanInputs L (regionAbsLoanMutTys A) loanHVs -∗
        shrTokBag L S q_req ls_in -∗
        rawShrTokBag rawHeld ={E}=∗
          ∃ (retHVs : List HLLC.Val) (ls_out : List LLBCSharp.Loan),
            ⌜retHVs.length = A.numBorrowsMut ∧
              ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            Ψ (.val (mkTupleVal retHVs)) ∗
            absMutBorrowOutputs L (regionAbsBorrowMutTys A) retHVs ∗
            shrTokBag L S f_out ls_out)))

/-- Construct `InterpAbs` from the deterministic existential shape where `v_back` evaluates
    purely to `mkTupleVal retHVs` without preconditions. -/
theorem InterpAbs.of_det {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {A : RegionAbs} {v_back : HLLC.Val}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {f_out : FracMap}
    (hlam : ∃ x body, v_back = .lam x body := by exact ⟨_, _, rfl⟩)
    (hfout : ∀ ℓ, (f_out ℓ).isSome = A.containsBorrowShrRes ℓ)
    (hshr_rel : A.numLoansMut = 0 ∨ f_out = FracMap.empty) :
    iprop(∀ (loanHVs : List HLLC.Val),
      ⌜loanHVs.length = A.numLoansMut⌝ -∗
      ∃ (retHVs : List HLLC.Val),
        ⌜retHVs.length = A.numBorrowsMut ∧
          ∀ (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc (.app (.val v_back) (.val (mkTupleVal loanHVs))) Ψ =
              iprop(|={E}=> Ψ (.val (mkTupleVal retHVs)))⌝ ∗
        (∀ (ls_in : List LLBCSharp.Loan),
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ -∗
          absMutLoanInputs L (regionAbsLoanMutTys A) loanHVs -∗
          shrTokBag L S q_req ls_in -∗
          rawShrTokBag rawHeld ={E}=∗
            ∃ (ls_out : List LLBCSharp.Loan),
              ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
              absMutBorrowOutputs L (regionAbsBorrowMutTys A) retHVs ∗
              shrTokBag L S f_out ls_out)) ⊢@{IProp GF}
      InterpAbs E prog_hllc L S A v_back q_req rawHeld f_out := by
  dsimp only [InterpAbs]
  iintro Hfun
  isplitl []; · ipureintro; exact ⟨hlam, hfout⟩
  isplit
  · iintro _ %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw
    rcases hshr_rel with hnl | hf_emp
    · have hslots : regionAbsLoanMutTys A = [] :=
        List.eq_nil_of_length_eq_zero ((regionAbsLoanMutTys_length A).trans hnl)
      icases Hfun $$ %([] : List HLLC.Val) %hnl.symm with ⟨%retHVs, _, Hvs⟩
      ihave Hmut : absMutLoanInputs (GF := GF) L (regionAbsLoanMutTys A) [] $$ []
      · rw [hslots]; dsimp only [absMutLoanInputs]; ipureintro; trivial
      imod Hvs $$ %ls_in %⟨hnodup, hcov⟩ Hmut Hshr Hraw with ⟨%ls_out, %hls_out, _, Hshr_out⟩
      imodintro
      iexists ls_out
      isplitl []; · ipureintro; exact hls_out
      iexact Hshr_out
    · rw [hf_emp]
      imodintro
      iexists []
      isplitl []
      · ipureintro; exact ⟨List.nodup_nil, fun ℓ hs => by simp [FracMap.empty] at hs⟩
      · iapply shrTokBag_empty
  · iintro %loanHVs %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩ Hwp Hmut Hshr Hraw
    icases Hfun $$ %loanHVs %hlen with ⟨%retHVs, ⟨%hlen_ret, %hwp⟩, Hvs⟩
    irevert Hwp; rw [hwp Ψ]; iintro Hwp
    imod Hwp with HΨ
    imod Hvs $$ %ls_in %⟨hnodup, hcov⟩ Hmut Hshr Hraw with ⟨%ls_out, %hls_out, Hout, Hshr_out⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact ⟨hlen_ret, hls_out⟩
    iframe HΨ Hout Hshr_out

/-- Ownership entry for an active region abstraction `A ∈ Ω.abs`, pairing `ρ[backVar A.absId]`
    and `rawShrTokBag rawHeld` (for already-ended shared-loan tokens) with `InterpAbs`, together
    with the persistent address agreement of the nested shared loans of `A.vals`. -/
def OwnAbsEntry (E : CoPset) (prog_hllc : HLLC.Prog)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (q_req f_out : FracMap) (A : RegionAbs) : IProp GF :=
  iprop(TriplesAddrAgree L S (NestedShrTriple A.vals) ∗
    ∃ (v_back : HLLC.Val) (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)),
    ⌜ρ.lookup? (backVar A.absId) = some v_back ∧
     (∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true)⌝ ∗
    rawShrTokBag rawHeld ∗
    InterpAbs E prog_hllc L S A v_back q_req rawHeld f_out)

/-- Ownership over the list of active region abstractions `Ω.abs`. -/
def OwnAbsList (E : CoPset) (prog_hllc : HLLC.Prog)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (fracsReq fracsOut : AbsId → FracMap) (abs : List RegionAbs) : IProp GF :=
  [∗list] A ∈ abs, OwnAbsEntry E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A

theorem valContainsBorrowShrRes_eq (ℓ : LLBCSharp.Loan) (v : LLBCSharp.Val) :
    valContainsBorrowShrRes ℓ v = v.containsBorrowShrRes ℓ := by
  induction v <;> simp [valContainsBorrowShrRes, LLBCSharp.Val.containsBorrowShrRes, BEq.beq, eq_comm, *]

theorem activeLoanMutSizes_containsLoan {v : LLBCSharp.Val} {p : LLBCSharp.Loan × Nat}
    (hp : p ∈ activeLoanMutSizes v) : v.containsLoan p.1 = Bool.true := by
  induction v <;> simp_all [activeLoanMutSizes, LLBCSharp.Val.containsLoan]
  all_goals exact hp.imp ‹_› ‹_›

theorem activeBorrowMutSizes_containsLoan {v : LLBCSharp.Val} {p : LLBCSharp.Loan × Nat}
    (hp : p ∈ activeBorrowMutSizes v) : v.containsLoan p.1 = Bool.true := by
  induction v <;> simp_all [activeBorrowMutSizes, LLBCSharp.Val.containsLoan]
  all_goals exact hp.imp ‹_› ‹_›

theorem regionAbs_containsLoan_of_containsBorrowShrRes {A : RegionAbs} {ℓ : LLBCSharp.Loan}
    (h : A.containsBorrowShrRes ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_eq_true] at h
  obtain ⟨v, hv, hb⟩ := h
  rw [← valContainsBorrowShrRes_eq] at hb
  simp only [LLBCSharp.RegionAbs.containsLoan, List.any_eq_true]
  exact ⟨v, hv, valContainsLoan_of_containsBorrowShrRes hb⟩

theorem mem_regionAbsLoanMutSizes_containsLoan {A : RegionAbs} {p : LLBCSharp.Loan × Nat}
    (hp : p ∈ regionAbsLoanMutSizes A) : A.containsLoan p.1 = Bool.true := by
  simp only [regionAbsLoanMutSizes, List.mem_flatMap] at hp
  obtain ⟨v, hv, hpv⟩ := hp
  simp only [LLBCSharp.RegionAbs.containsLoan, List.any_eq_true]
  exact ⟨v, hv, activeLoanMutSizes_containsLoan hpv⟩

theorem mem_regionAbsBorrowMutSizes_containsLoan {A : RegionAbs} {p : LLBCSharp.Loan × Nat}
    (hp : p ∈ regionAbsBorrowMutSizes A) : A.containsLoan p.1 = Bool.true := by
  simp only [regionAbsBorrowMutSizes, List.mem_flatMap] at hp
  obtain ⟨v, hv, hpv⟩ := hp
  simp only [LLBCSharp.RegionAbs.containsLoan, List.any_eq_true]
  exact ⟨v, hv, activeBorrowMutSizes_containsLoan hpv⟩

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
  simp only [LLBCSharp.RegionAbs.containsLoan, List.any_eq_true]
  exact ⟨v, hv, activeLoanMutTys_containsLoan hpv⟩

theorem mem_regionAbsBorrowMutTys_containsLoan {A : RegionAbs} {p : LLBCSharp.Loan × LLBCSharp.Ty}
    (hp : p ∈ regionAbsBorrowMutTys A) : A.containsLoan p.1 = Bool.true := by
  simp only [regionAbsBorrowMutTys, List.mem_flatMap] at hp
  obtain ⟨v, hv, hpv⟩ := hp
  simp only [LLBCSharp.RegionAbs.containsLoan, List.any_eq_true]
  exact ⟨v, hv, activeBorrowMutTys_containsLoan hpv⟩

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem absMutLoanInputs_congr_loanMap {L L' : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List HLLC.Val},
      (∀ p ∈ slots, L' p.1 = L p.1) →
      absMutLoanInputs (GF := GF) L slots hvs ⊢ absMutLoanInputs L' slots hvs
  | [], [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutLoanInputs]
    have hhd : L' ℓ = L ℓ := h (ℓ, τ) List.mem_cons_self
    have htl := absMutLoanInputs_congr_loanMap (slots := rest) (hvs := hvs)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · icases Hhd with ⟨%u_pl, %v_in, Hpt, %Hp⟩
      iexists u_pl, v_in; rw [hhd]; iframe Hpt; ipureintro; exact Hp
    · iapply htl; iexact Htl
  | _ :: _, [], _ | [], _ :: _, _ => .rfl

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem absMutBorrowOutputs_congr_loanMap {L L' : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List HLLC.Val},
      (∀ p ∈ slots, L' p.1 = L p.1) →
      absMutBorrowOutputs (GF := GF) L slots hvs ⊢ absMutBorrowOutputs L' slots hvs
  | [], [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputs]
    have hhd : L' ℓ = L ℓ := h (ℓ, τ) List.mem_cons_self
    have htl := absMutBorrowOutputs_congr_loanMap (slots := rest) (hvs := hvs)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · icases Hhd with ⟨%u_pl, %v_out, Hpt, %Hp⟩
      iexists u_pl, v_out; rw [hhd]; iframe Hpt; ipureintro; exact Hp
    · iapply htl; iexact Htl
  | _ :: _, [], _ | [], _ :: _, _ => .rfl

theorem InterpAbs.congr_loanMap {E : CoPset} {prog_hllc : HLLC.Prog}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {A : RegionAbs} {v_back : HLLC.Val}
    {q_req f_out : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    (hL : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hq : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) :
    InterpAbs (GF := GF) E prog_hllc L S A v_back q_req rawHeld f_out ⊢
      InterpAbs E prog_hllc L' S A v_back q_req rawHeld f_out := by
  dsimp only [InterpAbs]
  iintro ⟨⟨%hlam, %hfout⟩, Hboth⟩
  isplitl []; · ipureintro; exact ⟨hlam, hfout⟩
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw
    have Hshr' : shrTokBag (GF := GF) L' S q_req ls_in ⊢ shrTokBag L S q_req ls_in :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        hL ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hrel $$ %hp %ls_in %⟨hnodup, hcov⟩ Hshr0 Hraw with ⟨%ls_out, %hls_out, Hshr_out⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    have Hshrout' : shrTokBag (GF := GF) L S f_out ls_out ⊢ shrTokBag L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        (hL ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iapply Hshrout'; iexact Hshr_out
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩ Hwp Hmut Hshr Hraw
    have Hmut' : absMutLoanInputs (GF := GF) L' (regionAbsLoanMutTys A) loanHVs ⊢
        absMutLoanInputs L (regionAbsLoanMutTys A) loanHVs :=
      absMutLoanInputs_congr_loanMap fun p hp =>
        (hL p.1 (mem_regionAbsLoanMutTys_containsLoan hp)).symm
    have Hshr' : shrTokBag (GF := GF) L' S q_req ls_in ⊢ shrTokBag L S q_req ls_in :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        hL ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hmut0 := Hmut' $$ Hmut
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hfun $$ %loanHVs %Ψ %ls_in %⟨hlen, hnodup, hcov⟩ Hwp Hmut0 Hshr0 Hraw with
      ⟨%retHVs, %ls_out, ⟨%hret, %hnodup_out, %hcov_out⟩, HΨ, Hout, Hshr_out⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact ⟨hret, hnodup_out, hcov_out⟩
    have Hout' : absMutBorrowOutputs (GF := GF) L (regionAbsBorrowMutTys A) retHVs ⊢
        absMutBorrowOutputs L' (regionAbsBorrowMutTys A) retHVs :=
      absMutBorrowOutputs_congr_loanMap fun p hp =>
        hL p.1 (mem_regionAbsBorrowMutTys_containsLoan hp)
    have Hshrout' : shrTokBag (GF := GF) L S f_out ls_out ⊢ shrTokBag L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        (hL ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe HΨ
    isplitl [Hout]; · iapply Hout'; iexact Hout
    · iapply Hshrout'; iexact Hshr_out

theorem InterpAbs.congr_shrCtx {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx}
    {A : RegionAbs} {v_back : HLLC.Val}
    {q_req f_out : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    (hS : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hq : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) :
    InterpAbs (GF := GF) E prog_hllc L S A v_back q_req rawHeld f_out ⊢
      InterpAbs E prog_hllc L S' A v_back q_req rawHeld f_out := by
  dsimp only [InterpAbs]
  iintro ⟨⟨%hlam, %hfout⟩, Hboth⟩
  isplitl []; · ipureintro; exact ⟨hlam, hfout⟩
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw
    have Hshr' : shrTokBag (GF := GF) L S' q_req ls_in ⊢ shrTokBag L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        hS ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hrel $$ %hp %ls_in %⟨hnodup, hcov⟩ Hshr0 Hraw with ⟨%ls_out, %hls_out, Hshr_out⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    have Hshrout' : shrTokBag (GF := GF) L S f_out ls_out ⊢ shrTokBag L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iapply Hshrout'; iexact Hshr_out
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩ Hwp Hmut Hshr Hraw
    have Hshr' : shrTokBag (GF := GF) L S' q_req ls_in ⊢ shrTokBag L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        hS ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hfun $$ %loanHVs %Ψ %ls_in %⟨hlen, hnodup, hcov⟩ Hwp Hmut Hshr0 Hraw with
      ⟨%retHVs, %ls_out, ⟨%hret, %hnodup_out, %hcov_out⟩, HΨ, Hout, Hshr_out⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact ⟨hret, hnodup_out, hcov_out⟩
    have Hshrout' : shrTokBag (GF := GF) L S f_out ls_out ⊢ shrTokBag L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe HΨ Hout
    iapply Hshrout'; iexact Hshr_out

theorem InterpAbs.congr_abs {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {A A' : RegionAbs} {v_back : HLLC.Val}
    {q_req f_out : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ) :
    InterpAbs (GF := GF) E prog_hllc L S A v_back q_req rawHeld f_out ⊢
      InterpAbs E prog_hllc L S A' v_back q_req rawHeld f_out := by
  have hmut_len : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', hmut, regionAbsLoanMutTys_length A]
  have hbor_len : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor, regionAbsBorrowMutTys_length A]
  dsimp only [InterpAbs]
  rw [hmut, hbor, hmut_len, hbor_len]
  iintro ⟨⟨%hlam, %hfout⟩, Hboth⟩
  isplitl []
  · ipureintro; refine ⟨hlam, fun ℓ => by rw [hfout, hbshr]⟩
  · iexact Hboth

theorem InterpAbs.move_req_to_rawHeld {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {A A' : RegionAbs} {v_back : HLLC.Val}
    {q_req f_out : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {ℓ : LLBCSharp.Loan} {q : ShrFrac} {u_pl : LLBC.Val} {hv_s : HLLC.Val}
    (hS : S ℓ = some (u_pl, hv_s))
    (hqℓ : q_req ℓ = some q)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ') :
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then none else q_req ℓ'
    InterpAbs (GF := GF) E prog_hllc L S A v_back q_req rawHeld f_out ⊢
      InterpAbs E prog_hllc L S A' v_back q_req' ((L ℓ, q, u_pl) :: rawHeld) f_out := by
  intro q_req'
  have hadd : q_req = FracMap.add (FracMap.single ℓ q) q_req' := by
    funext ℓ'; by_cases h : ℓ' = ℓ
    · subst h; simp [q_req', hqℓ, optQpAdd]
    · simp [q_req', h]
  iintro Hinterp
  ihave Hinterp' := InterpAbs.congr_abs (GF := GF) hmut hbor hbshr $$ Hinterp
  dsimp only [InterpAbs]
  icases Hinterp' with ⟨⟨%hlam, %hfout⟩, Hboth⟩
  isplitl []; · ipureintro; exact ⟨hlam, hfout⟩
  have hmerge_step : ∀ (ls_in' : List LLBCSharp.Loan),
      ls_in'.Nodup → (∀ ℓ', (q_req' ℓ').isSome = Bool.true → ℓ' ∈ ls_in') →
      (shrTokBag (GF := GF) L S q_req' ls_in' ∗ rawShrTokBag ((L ℓ, q, u_pl) :: rawHeld)) ⊢
        ⌜(ℓ :: ls_in'.erase ℓ).Nodup ∧
          (∀ ℓ', (q_req ℓ').isSome = Bool.true → ℓ' ∈ ℓ :: ls_in'.erase ℓ)⌝ ∗
        shrTokBag L S q_req (ℓ :: ls_in'.erase ℓ) ∗ rawShrTokBag rawHeld := by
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
    have Hsngl : shrTokBag (GF := GF) L S (FracMap.single ℓ q) [ℓ] ⊢
        shrTokBag L S (FracMap.single ℓ q) (ℓ :: ls_in'.erase ℓ) :=
      (shrTokBag_relist (L := L) (S := S) (f := FracMap.single ℓ q)
        (by simp : ([ℓ] : List LLBCSharp.Loan).Nodup) hnodup
        (fun ℓ' hs => by simp only [FracMap.isSome_single, beq_iff_eq] at hs; subst hs; exact List.mem_cons_self)
        (fun ℓ' hs => by simp only [FracMap.isSome_single, beq_iff_eq] at hs; subst hs; exact List.mem_cons_self)).1
    have Hrest : shrTokBag (GF := GF) L S q_req' ls_in' ⊢
        shrTokBag L S q_req' (ℓ :: ls_in'.erase ℓ) :=
      (shrTokBag_relist (L := L) (S := S) (f := q_req') hnodup' hnodup
        hcov'
        (fun ℓ' hs => by
          have hne : ℓ' ≠ ℓ := fun h => by subst h; simp [q_req'] at hs
          exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hne).mpr (hcov' ℓ' hs)))).1
    dsimp only [rawShrTokBag, rawShrTok]
    iintro ⟨Hshr', ⟨%a_pl, Hshr_tok, #Haddr_tok⟩, Hraw⟩
    ihave Hsngl_tok : shrTokBag (GF := GF) L S (FracMap.single ℓ q) [ℓ] $$ [Hshr_tok Haddr_tok]
    · dsimp only [shrTokBag, optShrTok]
      isplitl [Hshr_tok Haddr_tok]
      · simp only [FracMap.single_apply, beq_self_eq_true, ↓reduceIte]
        iexists a_pl, u_pl, hv_s; iframe Hshr_tok Haddr_tok; ipureintro; exact hS
      · ipureintro; trivial
    ihave Hs1 := Hsngl $$ Hsngl_tok
    ihave Hs2 := Hrest $$ Hshr'
    have Hadd_tok := (shrTokBag_add (GF := GF) L S (FracMap.single ℓ q) q_req' (ℓ :: ls_in'.erase ℓ)).mpr
    ihave Hshr : shrTokBag (GF := GF) L S q_req (ℓ :: ls_in'.erase ℓ) $$ [Hs1 Hs2]
    · rw [hadd]; iapply Hadd_tok; isplitl [Hs1]
      · iexact Hs1
      · iexact Hs2
    isplitl []; · ipureintro; exact ⟨hnodup, hcov⟩
    iframe Hshr Hraw
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in' ⟨%hnodup', %hcov'⟩ Hshr' Hraw'
    icases (hmerge_step ls_in' hnodup' hcov') $$ [Hshr' Hraw'] with ⟨%hnc, Hshr, Hraw⟩
    · iframe Hshr' Hraw'
    iapply Hrel $$ %hp %(ℓ :: ls_in'.erase ℓ) %hnc Hshr Hraw
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Ψ %ls_in' ⟨%hlen, %hnodup', %hcov'⟩ Hwp Hmut Hshr' Hraw'
    icases (hmerge_step ls_in' hnodup' hcov') $$ [Hshr' Hraw'] with ⟨%hnc, Hshr, Hraw⟩
    · iframe Hshr' Hraw'
    iapply Hfun $$ %loanHVs %Ψ %(ℓ :: ls_in'.erase ℓ) %⟨hlen, hnc.1, hnc.2⟩ Hwp Hmut Hshr Hraw

theorem OwnAbsEntry.congr_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ ρ' : HLLCEnv}
    {q_req f_out : FracMap} {A : RegionAbs}
    (hρ : ρ'.lookup? (backVar A.absId) = ρ.lookup? (backVar A.absId)) :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A ⊢
      OwnAbsEntry E prog_hllc L S ρ' q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, ⟨%hlook, %hq⟩, Hraw, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld
  isplitl []; · ipureintro; exact ⟨hρ.trans hlook, hq⟩
  iframe Hraw Hinterp

theorem OwnAbsEntry.congr_loanMap {E : CoPset} {prog_hllc : HLLC.Prog}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {A : RegionAbs}
    (hL : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A ⊢
      OwnAbsEntry E prog_hllc L' S ρ q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, ⟨%hlook, %hq⟩, Hraw, Hinterp⟩
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ hT =>
      ⟨ℓ_s, ℓ, hT, hL ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1,
        hL ℓ (NestedShrTriple.regionAbs_containsLoan hT).2, rfl⟩) $$ Hag
  iexists v_back, rawHeld
  isplitl []; · ipureintro; exact ⟨hlook, hq⟩
  isplitl [Hraw]; · iexact Hraw
  · iapply (InterpAbs.congr_loanMap (GF := GF) hL hq); iexact Hinterp

theorem OwnAbsEntry.congr_shrCtx {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {A : RegionAbs}
    (hS : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A ⊢
      OwnAbsEntry E prog_hllc L S' ρ q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, ⟨%hlook, %hq⟩, Hraw, Hinterp⟩
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ hT =>
      ⟨ℓ_s, ℓ, hT, rfl, rfl, hS ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1⟩) $$ Hag
  iexists v_back, rawHeld
  isplitl []; · ipureintro; exact ⟨hlook, hq⟩
  isplitl [Hraw]; · iexact Hraw
  · iapply (InterpAbs.congr_shrCtx (GF := GF) hS hq); iexact Hinterp

theorem OwnAbsEntry.congr_abs {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {A A' : RegionAbs}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A'.containsLoanShr ℓ = Bool.true)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ → NestedShrTriple A.vals ℓ_s p ℓ := by
      intro _ _ _ h; exact h) :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A ⊢
      OwnAbsEntry E prog_hllc L S ρ q_req f_out A' := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, ⟨%hlook, %_⟩, Hraw, Hinterp⟩
  isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ Hag
  iexists v_back, rawHeld
  isplitl []; · ipureintro; rw [hid]; exact ⟨hlook, hlshr⟩
  isplitl [Hraw]; · iexact Hraw
  · iapply (InterpAbs.congr_abs (GF := GF) hmut hbor hbshr); iexact Hinterp

theorem OwnAbsEntry.extract_dom {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {A : RegionAbs} :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A ⊢
      OwnAbsEntry E prog_hllc L S ρ q_req f_out A ∗
      ⌜(∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
       (∀ ℓ, (f_out ℓ).isSome = A.containsBorrowShrRes ℓ)⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨_, %v_back, %rawHeld, ⟨_, %hq⟩, _, ⟨⟨_, %hfout⟩, _⟩⟩
  ipureintro; exact ⟨hq, hfout⟩

theorem OwnAbsEntry.req_eq_none_of_not_containsLoanShr {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {A : RegionAbs} {ℓ : LLBCSharp.Loan}
    (hnot : A.containsLoanShr ℓ = Bool.false) :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A ⊢ ⌜q_req ℓ = none⌝ := by
  dsimp only [OwnAbsEntry]
  iintro ⟨_, %v_back, %rawHeld, ⟨_, %hq⟩, _, _⟩
  ipureintro
  cases h : q_req ℓ with
  | none => rfl
  | some q =>
    have hc := hq ℓ (by simp [h])
    rw [hnot] at hc; cases hc

theorem OwnAbsEntry.move_req_to_rawHeld {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {A A' : RegionAbs}
    {ℓ : LLBCSharp.Loan} {q : ShrFrac}
    (hqℓ : q_req ℓ = some q)
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ')
    (hlshr : ∀ ℓ', ℓ' ≠ ℓ → A.containsLoanShr ℓ' = Bool.true → A'.containsLoanShr ℓ' = Bool.true)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ → NestedShrTriple A.vals ℓ_s p ℓ := by
      intro _ _ _ h; exact h) :
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then none else q_req ℓ'
    optShrTok (GF := GF) L S ℓ (some q) -∗
      OwnAbsEntry E prog_hllc L S ρ q_req f_out A -∗
      OwnAbsEntry E prog_hllc L S ρ q_req' f_out A' := by
  intro q_req'
  dsimp only [optShrTok, OwnAbsEntry]
  iintro ⟨%a_pl, %u_pl, %hv_s, %hS, Hshr, #Haddr⟩ ⟨#Hag, %v_back, %rawHeld, ⟨%hlook, %hq⟩, Hraw, Hinterp⟩
  isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ Hag
  iexists v_back, ((L ℓ, q, u_pl) :: rawHeld)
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
  · iapply (InterpAbs.move_req_to_rawHeld (GF := GF) hS hqℓ hmut hbor hbshr); iexact Hinterp

/-- Deposits `optShrTok L S ℓ (q_req ℓ)` (whether `some q` or `none`) into `A`'s `rawHeld`
    and clears `q_req' ℓ := none`. -/
theorem OwnAbsEntry.deposit_req_to_rawHeld {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {A A' : RegionAbs}
    (ℓ : LLBCSharp.Loan)
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ')
    (hlshr : ∀ ℓ', ℓ' ≠ ℓ → A.containsLoanShr ℓ' = Bool.true → A'.containsLoanShr ℓ' = Bool.true)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ → NestedShrTriple A.vals ℓ_s p ℓ := by
      intro _ _ _ h; exact h) :
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then none else q_req ℓ'
    optShrTok (GF := GF) L S ℓ (q_req ℓ) -∗
      OwnAbsEntry E prog_hllc L S ρ q_req f_out A -∗
      OwnAbsEntry E prog_hllc L S ρ q_req' f_out A' := by
  intro q_req'
  cases hqℓ : q_req ℓ with
  | some q =>
    exact OwnAbsEntry.move_req_to_rawHeld hqℓ hid hmut hbor hbshr hlshr htrip
  | none =>
    have hfeq : q_req' = q_req := by
      funext ℓ'; by_cases h : ℓ' = ℓ <;> simp [q_req', hqℓ, h]
    rw [hfeq]
    iintro _ HA
    icases OwnAbsEntry.extract_dom $$ HA with ⟨HA, ⟨%hq, _⟩⟩
    iapply (OwnAbsEntry.congr_abs hid hmut hbor hbshr (fun ℓ' hs =>
      hlshr ℓ' (fun heq => by subst heq; simp [hqℓ] at hs) (hq ℓ' hs)) htrip) $$ HA

theorem OwnAbsList.congr_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ ρ' : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    (hρ : ∀ A ∈ abs, ρ'.lookup? (backVar A.absId) = ρ.lookup? (backVar A.absId)) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs ⊢
      OwnAbsList E prog_hllc L S ρ' fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  exact OwnAbsEntry.congr_env (hρ A (List.mem_of_getElem? hget))

theorem OwnAbsList.congr_loanMap {E : CoPset} {prog_hllc : HLLC.Prog}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    (hL : ∀ A ∈ abs, ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs ⊢
      OwnAbsList E prog_hllc L' S ρ fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  exact OwnAbsEntry.congr_loanMap (hL A (List.mem_of_getElem? hget))

theorem OwnAbsList.congr_shrCtx {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    (hS : ∀ A ∈ abs, ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs ⊢
      OwnAbsList E prog_hllc L S' ρ fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  exact OwnAbsEntry.congr_shrCtx (hS A (List.mem_of_getElem? hget))

theorem OwnAbsList.congr_fracs {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsReq' fracsOut fracsOut' : AbsId → FracMap} {abs : List RegionAbs}
    (hreq : ∀ A ∈ abs, fracsReq' A.absId = fracsReq A.absId)
    (hout : ∀ A ∈ abs, fracsOut' A.absId = fracsOut A.absId) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs ⊢
      OwnAbsList E prog_hllc L S ρ fracsReq' fracsOut' abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  have hmem := List.mem_of_getElem? hget
  rw [hreq A hmem, hout A hmem]

theorem OwnAbsList.pushAbsList {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} (abs₁ abs₂ : List RegionAbs) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut (abs₁ ++ abs₂) ⊣⊢
      OwnAbsList E prog_hllc L S ρ fracsReq fracsOut abs₁ ∗
      OwnAbsList E prog_hllc L S ρ fracsReq fracsOut abs₂ :=
  BI.BigSepL.bigSepL_append

theorem OwnAbsList.pushAbs {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} (abs : List RegionAbs) (A : RegionAbs) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut (abs ++ [A]) ⊣⊢
      OwnAbsList E prog_hllc L S ρ fracsReq fracsOut abs ∗
      OwnAbsEntry E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A := by
  dsimp only [OwnAbsList]
  exact (BI.BigSepL.bigSepL_append).trans
    (BI.sep_congr_right (BI.BigSepL.bigSepL_cons.trans BI.sep_emp))

theorem OwnAbsList.focus_abs {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs}
    (hnodup : (abs.map RegionAbs.absId).Nodup)
    (hmem : A ∈ abs) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs ⊣⊢
      OwnAbsEntry E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
      OwnAbsList E prog_hllc L S ρ fracsReq fracsOut (abs.filter (fun B => B.absId != A.absId)) := by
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

theorem OwnAbsList.updateAbsVals {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs} {vals' : List LLBCSharp.Val}
    (hnodup : (abs.map RegionAbs.absId).Nodup)
    (hmem : A ∈ abs) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut
        (abs.map (fun B => if B.absId == A.absId then { B with vals := vals' } else B)) ⊣⊢
      OwnAbsEntry E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) { A with vals := vals' } ∗
      OwnAbsList E prog_hllc L S ρ fracsReq fracsOut (abs.filter (fun B => B.absId != A.absId)) := by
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

theorem OwnAbsList.req_none_of_forall {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs} {ℓ : LLBCSharp.Loan}
    (hnot : ∀ A ∈ abs, A.containsLoanShr ℓ = Bool.false) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs ⊢
      OwnAbsList E prog_hllc L S ρ fracsReq fracsOut abs ∗
      ⌜∀ A ∈ abs, fracsReq A.absId ℓ = none⌝ := by
  dsimp only [OwnAbsList]
  have hmono : ∀ {k A}, abs[k]? = some A →
      OwnAbsEntry (GF := GF) E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A ⊢
        OwnAbsEntry E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
        ⌜fracsReq A.absId ℓ = none⌝ := fun {k A} hget =>
    (BI.and_intro .rfl (OwnAbsEntry.req_eq_none_of_not_containsLoanShr
      (hnot A (List.mem_of_getElem? hget)))).trans BI.persistent_and_sep_mp
  refine (BI.BigSepL.bigSepL_mono hmono).trans (BI.BigSepL.bigSepL_sep_eqv.1.trans ?_)
  refine BI.sep_mono_right <| BI.BigSepL.bigSepL_pure_intro.trans <| BI.pure_mono fun hall A hmem => ?_
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  exact hall k A (List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩)

/-- Deposits `optShrTok L S ℓ (foldAbsFrac abs fracsReq ℓ)` across `abs`, moving each entry's
    `fracsReq A.absId ℓ` into `rawHeld` and clearing `fracsReq' _ ℓ := none`. -/
theorem OwnAbsList.deposit_req_to_rawHeld {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    (ℓ : LLBCSharp.Loan) :
    let fracsReq' : AbsId → FracMap := fun absId ℓ' => if ℓ' == ℓ then none else fracsReq absId ℓ'
    optShrTok (GF := GF) L S ℓ (foldAbsFrac abs fracsReq ℓ) -∗
      OwnAbsList E prog_hllc L S ρ fracsReq fracsOut abs -∗
      OwnAbsList E prog_hllc L S ρ fracsReq' fracsOut abs := by
  intro fracsReq'
  induction abs with
  | nil =>
    dsimp only [OwnAbsList]
    iintro _ _
    iapply (BI.BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
    ipureintro; trivial
  | cons A tl ih =>
    dsimp only [OwnAbsList] at ih
    simp only [OwnAbsList, foldAbsFrac_cons, FracMap.add_apply]
    iintro Htok ⟨HA, Htl⟩
    icases (optShrTok_split L S ℓ (fracsReq A.absId ℓ) (foldAbsFrac tl fracsReq ℓ)).mp $$ Htok with
      ⟨Htok_A, Htok_tl⟩
    isplitl [Htok_A HA]
    · iapply (OwnAbsEntry.deposit_req_to_rawHeld ℓ rfl rfl rfl (fun _ => rfl) (fun _ _ h => h)) $$ Htok_A HA
    · iapply ih $$ Htok_tl Htl

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem optShrTok_of_optQpLe (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (ℓ : LLBCSharp.Loan) {oq₁ oq₂ : Option ShrFrac} (hle : optQpLe oq₁ oq₂) :
    optShrTok (GF := GF) L S ℓ oq₂ ⊢ optShrTok L S ℓ oq₁ := by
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
  iintro H; icases (optShrTok_split L S ℓ oq₁ (optQpSub oq₂ oq₁)).mp $$ H with ⟨H₁, _⟩
  iexact H₁

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem optShrTok_of_optQpSub (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (ℓ : LLBCSharp.Loan) (a b : Option ShrFrac) :
    optShrTok (GF := GF) L S ℓ a -∗ optShrTok L S ℓ (optQpSub b a) -∗ optShrTok L S ℓ b := by
  have hle : optQpLe b (optQpAdd a (optQpSub b a)) := by
    rw [optQpLe_iff_nfrac, optToNFrac_add, optToNFrac_sub]
    intro p
    change ((optToNFrac b).fn p).val ≤
      ((optToNFrac a).fn p).val + (Qnn.sub ((optToNFrac b).fn p) ((optToNFrac a).fn p)).val
    have ha := ((optToNFrac a).fn p).property
    have hb := ((optToNFrac b).fn p).property
    dsimp only [Qnn.sub]; split
    · grind
    · change ((optToNFrac b).fn p).val ≤ ((optToNFrac a).fn p).val + (0 : Rat)
      grind
  iintro Ha Hsub
  ihave Hc := (optShrTok_split L S ℓ a (optQpSub b a)).mpr $$ [Ha Hsub]
  · iframe Ha Hsub
  iapply (optShrTok_of_optQpLe L S ℓ hle) $$ Hc

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem shrTokBag_extract_single (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} {ℓ : LLBCSharp.Loan} {q : ShrFrac}
    (hf : f ℓ = some q) (hmem : ℓ ∈ ls) (hnodup : ls.Nodup) :
    let f' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f ℓ'
    shrTokBag (GF := GF) L S f ls ⊣⊢ optShrTok L S ℓ (some q) ∗ shrTokBag L S f' ls := by
  intro f'
  have hadd : f = FracMap.add (FracMap.single ℓ q) f' := by
    funext ℓ'; by_cases h : ℓ' = ℓ
    · subst h; simp [f', hf, optQpAdd]
    · simp [f', h]
  rw [hadd]
  refine (shrTokBag_add L S (FracMap.single ℓ q) f' ls).trans ?_
  exact BI.sep_congr_left (shrTokBag_single hmem hnodup)

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem shrTokBag_deposit_single (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} (ℓ : LLBCSharp.Loan) (q : ShrFrac)
    (hnodup : ls.Nodup)
    (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    let ls' := if ℓ ∈ ls then ls else ℓ :: ls
    (optShrTok (GF := GF) L S ℓ (some q) ∗ shrTokBag L S f ls) ⊢
      shrTokBag L S (FracMap.add (FracMap.single ℓ q) f) ls' := by
  intro ls'
  have hnd' : ls'.Nodup := by
    dsimp only [ls']; split
    · exact hnodup
    · exact List.nodup_cons.mpr ⟨‹ℓ ∉ ls›, hnodup⟩
  have hmem' : ℓ ∈ ls' := by
    dsimp only [ls']; split
    · assumption
    · exact List.mem_cons_self
  have hrel : shrTokBag (GF := GF) L S f ls ⊢ shrTokBag L S f ls' :=
    (shrTokBag_relist (L := L) (S := S) (f := f) hnodup hnd' hcov fun ℓ' hs => by
      dsimp only [ls']; split
      · exact hcov ℓ' hs
      · exact List.mem_cons_of_mem _ (hcov ℓ' hs)).1
  iintro ⟨Htok, Hbag⟩
  iapply (shrTokBag_add L S (FracMap.single ℓ q) f ls').mpr
  isplitl [Htok]
  · iapply (shrTokBag_single hmem' hnd').mpr; iexact Htok
  · iapply hrel $$ Hbag

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem shrTokBag_deposit_opt (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} (ℓ : LLBCSharp.Loan)
    (hnodup : ls.Nodup) (hcov : ∀ ℓ', ℓ' ≠ ℓ → (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    let f_no : FracMap := fun ℓ' => if ℓ' == ℓ then none else f ℓ'
    let ls' := if ℓ ∈ ls then ls else ℓ :: ls
    (optShrTok (GF := GF) L S ℓ (f ℓ) ∗ shrTokBag L S f_no ls) ⊢
      ⌜ls'.Nodup ∧ ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls'⌝ ∗ shrTokBag L S f ls' := by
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
    have hrel : shrTokBag (GF := GF) L S f_no ls ⊢ shrTokBag L S f ls' := by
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
      iapply shrTokBag_deposit_single L S ℓ q hnodup (fun ℓ' hs =>
        hcov ℓ' (fun heq => by subst heq; simp [f_no] at hs) (by
          have hne : ℓ' ≠ ℓ := fun heq => by subst heq; simp [f_no] at hs
          simpa [f_no, hne] using hs))
      iframe Htok Hbag

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem shrTokBag_extract_opt (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} (ℓ : LLBCSharp.Loan)
    (hnodup : ls.Nodup) (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    let f_no : FracMap := fun ℓ' => if ℓ' == ℓ then none else f ℓ'
    shrTokBag (GF := GF) L S f ls ⊢
      optShrTok L S ℓ (f ℓ) ∗ shrTokBag L S f_no ls := by
  intro f_no
  cases hf : f ℓ with
  | none =>
    have hfeq : f_no = f := funext fun ℓ' => by by_cases h : ℓ' = ℓ <;> simp [f_no, hf, h]
    iintro Hbag; isplitl []; · dsimp only [optShrTok]; ipureintro; trivial
    · rw [hfeq]; iexact Hbag
  | some q =>
    exact (shrTokBag_extract_single L S hf (hcov ℓ (by simp [hf])) hnodup).1

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem shrTokBag_split_half_single (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} {ℓ : LLBCSharp.Loan}
    (hsome : (f ℓ).isSome = Bool.true)
    (hnodup : ls.Nodup)
    (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    shrTokBag (GF := GF) L S f ls ⊢
      ∃ q : ShrFrac, ⌜f ℓ = some q⌝ ∗
        optShrTok L S ℓ (some q.half) ∗
        shrTokBag L S (fun ℓ' => if ℓ' == ℓ then some q.half else f ℓ') ls := by
  obtain ⟨q, hfp⟩ := Option.isSome_iff_exists.mp hsome
  have hmem : ℓ ∈ ls := hcov ℓ hsome
  let f_no : FracMap := fun ℓ' => if ℓ' == ℓ then none else f ℓ'
  have hq_split : optShrTok (GF := GF) L S ℓ (some q) ⊢
      optShrTok L S ℓ (some q.half) ∗ optShrTok L S ℓ (some q.half) := by
    have hq_eq : some q = optQpAdd (some q.half) (some q.half) := by
      simp [optQpAdd, ShrFrac.half_add_half]
    rw [hq_eq]
    exact (optShrTok_split L S ℓ (some q.half) (some q.half)).mp
  have hadd : (fun ℓ' => if ℓ' == ℓ then some q.half else f ℓ') =
      FracMap.add (FracMap.single ℓ q.half) f_no := by
    funext ℓ'; by_cases h : ℓ' = ℓ <;> simp [f_no, h, optQpAdd]
  iintro Hbag
  icases (shrTokBag_extract_single L S hfp hmem hnodup).1 $$ Hbag with ⟨Htok, Hrest⟩
  icases hq_split $$ Htok with ⟨H₁, H₂⟩
  iexists q
  isplitl []; · ipureintro; exact hfp
  isplitl [H₁]; · iexact H₁
  rw [hadd]
  iapply (shrTokBag_add L S (FracMap.single ℓ q.half) f_no ls).mpr
  isplitl [H₂]
  · iapply (shrTokBag_single hmem hnodup).mpr; iexact H₂
  · iexact Hrest

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem shrTokBag_split_half_pos (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f : FracMap} {ls : List LLBCSharp.Loan} {ℓ : LLBCSharp.Loan}
    (hpos : optFracIsPos (f ℓ))
    (hnodup : ls.Nodup)
    (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    shrTokBag (GF := GF) L S f ls ⊢
      ∃ q : PosFrac, ⌜f ℓ = some q.toShrFrac⌝ ∗
        optShrTok L S ℓ (some q.half.toShrFrac) ∗
        shrTokBag L S (fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f ℓ') ls := by
  obtain ⟨q, hfp⟩ := optFracIsPos_iff.mp hpos
  iintro Hbag
  icases shrTokBag_split_half_single L S (by rw [hfp]; rfl) hnodup hcov $$ Hbag with
    ⟨%qs, %hqs, Htok, Hbag'⟩
  rw [hfp] at hqs; cases hqs
  iexists q
  isplitl []; · ipureintro; exact hfp
  rw [← PosFrac.half_toShrFrac]
  iframe Htok Hbag'

/-- General view-shift precomposition on `InterpAbs`: replaces input requirement `q_req` on `(L, S, A)`
    with `q_req'` on `(L', S', A')` given a linear view-shift converting `shrTokBag L' S' q_req'`
    into `shrTokBag L S q_req`. -/
theorem InterpAbs.precompose_req {E : CoPset} {prog_hllc : HLLC.Prog}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx}
    {A A' : RegionAbs} {v_back : HLLC.Val}
    {q_req q_req' f_out : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hL_mut : ∀ p ∈ regionAbsLoanMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_bor : ∀ p ∈ regionAbsBorrowMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ := by intros; rfl)
    (hS_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → S' ℓ = S ℓ := by intros; rfl) :
    (∀ ls_in',
      ⌜ls_in'.Nodup ∧ ∀ ℓ, (q_req' ℓ).isSome = Bool.true → ℓ ∈ ls_in'⌝ -∗
      shrTokBag (GF := GF) L' S' q_req' ls_in' ={E}=∗
        ∃ ls_in,
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ ∗
          shrTokBag L S q_req ls_in) -∗
    InterpAbs E prog_hllc L S A v_back q_req rawHeld f_out -∗
    InterpAbs E prog_hllc L' S' A' v_back q_req' rawHeld f_out := by
  have hmut_len : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', hmut, regionAbsLoanMutTys_length A]
  have hbor_len : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor, regionAbsBorrowMutTys_length A]
  dsimp only [InterpAbs]
  rw [hmut, hbor, hmut_len, hbor_len]
  iintro Hpre ⟨⟨%hlam, %hfout⟩, Hboth⟩
  isplitl []
  · ipureintro; refine ⟨hlam, fun ℓ => by rw [hfout, hbshr]⟩
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in' ⟨%hnd', %hcov'⟩ Hshr' Hraw
    ihave Hpre_step := Hpre $$ %ls_in' %⟨hnd', hcov'⟩ Hshr'
    imod Hpre_step with ⟨%ls_in, ⟨%hnd, %hcov⟩, Hshr⟩
    imod Hrel $$ %hp %ls_in %⟨hnd, hcov⟩ Hshr Hraw with ⟨%ls_out, %hls_out, Hshr_out⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    have Hshr_out_L : shrTokBag (GF := GF) L S f_out ls_out ⊢ shrTokBag L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome => (hL_out ℓ (by rw [← hfout]; exact hsome)).symm
    have Hshr_out_S : shrTokBag (GF := GF) L' S f_out ls_out ⊢ shrTokBag L' S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome => (hS_out ℓ (by rw [← hfout]; exact hsome)).symm
    iapply Hshr_out_S; iapply Hshr_out_L $$ Hshr_out
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Ψ %ls_in' ⟨%hlen, %hnd', %hcov'⟩ Hwp Hmut' Hshr' Hraw
    have Hmut_c : absMutLoanInputs (GF := GF) L' (regionAbsLoanMutTys A) loanHVs ⊢
        absMutLoanInputs L (regionAbsLoanMutTys A) loanHVs :=
      absMutLoanInputs_congr_loanMap fun p hp => (hL_mut p hp).symm
    ihave Hmut := Hmut_c $$ Hmut'
    ihave Hpre_step := Hpre $$ %ls_in' %⟨hnd', hcov'⟩ Hshr'
    imod Hpre_step with ⟨%ls_in, ⟨%hnd, %hcov⟩, Hshr⟩
    ihave Hvs_step := Hfun $$ %loanHVs %Ψ %ls_in %⟨hlen, hnd, hcov⟩ Hwp Hmut Hshr Hraw
    imod Hvs_step with
      ⟨%retHVs, %ls_out, ⟨%hret, %hnodup_out, %hcov_out⟩, HΨ, Hout, Hshr_out⟩
    imodintro
    iexists retHVs, ls_out
    isplitl []; · ipureintro; exact ⟨hret, hnodup_out, hcov_out⟩
    have Hout_c : absMutBorrowOutputs (GF := GF) L (regionAbsBorrowMutTys A) retHVs ⊢
        absMutBorrowOutputs L' (regionAbsBorrowMutTys A) retHVs :=
      absMutBorrowOutputs_congr_loanMap hL_bor
    have Hshr_out_L : shrTokBag (GF := GF) L S f_out ls_out ⊢ shrTokBag L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome => (hL_out ℓ (by rw [← hfout]; exact hsome)).symm
    have Hshr_out_S : shrTokBag (GF := GF) L' S f_out ls_out ⊢ shrTokBag L' S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome => (hS_out ℓ (by rw [← hfout]; exact hsome)).symm
    iframe HΨ
    isplitl [Hout]; · iapply Hout_c $$ Hout
    · iapply Hshr_out_S; iapply Hshr_out_L $$ Hshr_out

/-- General view-shift precomposition on `OwnAbsEntry` (agreement-transport form): updates
    `(L, S, q_req, A)` to `(L', S', q_req', A')` using any linear view-shift converting
    `shrTokBag L' S' q_req'` into `shrTokBag L S q_req`, and a wand transporting the nested
    shared-loan address agreement of `A.vals` to `A'.vals`. -/
theorem OwnAbsEntry.precompose_req_ag {E : CoPset} {prog_hllc : HLLC.Prog}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : HLLCEnv}
    {q_req q_req' f_out : FracMap} {A A' : RegionAbs}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, (q_req' ℓ).isSome = Bool.true → A'.containsLoanShr ℓ = Bool.true)
    (hL_mut : ∀ p ∈ regionAbsLoanMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_bor : ∀ p ∈ regionAbsBorrowMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ := by intros; rfl)
    (hS_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → S' ℓ = S ℓ := by intros; rfl) :
    (∀ ls_in',
      ⌜ls_in'.Nodup ∧ ∀ ℓ, (q_req' ℓ).isSome = Bool.true → ℓ ∈ ls_in'⌝ -∗
      shrTokBag (GF := GF) L' S' q_req' ls_in' ={E}=∗
        ∃ ls_in,
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ ∗
          shrTokBag L S q_req ls_in) -∗
    (TriplesAddrAgree L S (NestedShrTriple A.vals) -∗ TriplesAddrAgree L' S' (NestedShrTriple A'.vals)) -∗
    OwnAbsEntry E prog_hllc L S ρ q_req f_out A -∗
    OwnAbsEntry E prog_hllc L' S' ρ q_req' f_out A' := by
  dsimp only [OwnAbsEntry]
  iintro Hpre Hag_tr ⟨#Hag, %v_back, %rawHeld, ⟨%hlook, _⟩, Hraw, Hinterp⟩
  isplitl [Hag_tr]; · iapply Hag_tr $$ Hag
  iexists v_back, rawHeld
  isplitl []; · ipureintro; rw [hid]; exact ⟨hlook, hlshr⟩
  isplitl [Hraw]; · iexact Hraw
  · iapply (InterpAbs.precompose_req hmut hbor hbshr hL_mut hL_bor hL_out hS_out) $$ Hpre Hinterp

/-- General view-shift precomposition on `OwnAbsEntry`: updates `(L, S, q_req, A)` to
    `(L', S', q_req', A')` using any linear view-shift converting `shrTokBag L' S' q_req'`
    into `shrTokBag L S q_req` (nested-loan triples of `A'` must be images of triples of `A`). -/
theorem OwnAbsEntry.precompose_req {E : CoPset} {prog_hllc : HLLC.Prog}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : HLLCEnv}
    {q_req q_req' f_out : FracMap} {A A' : RegionAbs}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, (q_req' ℓ).isSome = Bool.true → A'.containsLoanShr ℓ = Bool.true)
    (hL_mut : ∀ p ∈ regionAbsLoanMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_bor : ∀ p ∈ regionAbsBorrowMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ := by intros; rfl)
    (hS_out : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → S' ℓ = S ℓ := by intros; rfl)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ →
      ∃ ℓ_s₀ ℓ₀, NestedShrTriple A.vals ℓ_s₀ p ℓ₀ ∧ L' ℓ_s = L ℓ_s₀ ∧ L' ℓ = L ℓ₀ ∧ S' ℓ_s = S ℓ_s₀ := by
      intro ℓ_s p ℓ h; exact ⟨ℓ_s, ℓ, h, rfl, rfl, rfl⟩) :
    (∀ ls_in',
      ⌜ls_in'.Nodup ∧ ∀ ℓ, (q_req' ℓ).isSome = Bool.true → ℓ ∈ ls_in'⌝ -∗
      shrTokBag (GF := GF) L' S' q_req' ls_in' ={E}=∗
        ∃ ls_in,
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ ∗
          shrTokBag L S q_req ls_in) -∗
    OwnAbsEntry E prog_hllc L S ρ q_req f_out A -∗
    OwnAbsEntry E prog_hllc L' S' ρ q_req' f_out A' := by
  iintro Hpre HA
  ihave Htr : (TriplesAddrAgree (GF := GF) L S (NestedShrTriple A.vals) -∗
      TriplesAddrAgree L' S' (NestedShrTriple A'.vals)) $$ []
  · iintro #Hag; iapply (TriplesAddrAgree.transfer htrip) $$ Hag
  iapply (OwnAbsEntry.precompose_req_ag hid hmut hbor hbshr hlshr hL_mut hL_bor hL_out hS_out) $$ Hpre Htr HA

omit [HLLC.Iris.HasMagicSpecs GF] in
/-- Carves a hole-free sub-loan token `shrLoanTokFrac (L' ℓ_new) (q_sub.atHole vh).toShrFrac u_sub` out of
    `shrLoanTokFrac (L ℓ_out) q_sub.toShrFrac u_out` along with an optional closing wand shifting
    `optFracAtHole vh q_use` at `ℓ_new` back to `q_use` at `ℓ_out`. -/
theorem shrLoanTok_carve_optQpLe
    (L L' : LLBCSharp.Loan → LLBC.Loan) (S S' : ShrCtx)
    {ℓ_out ℓ_new : LLBCSharp.Loan} {a_root a_sub : PL.Addr}
    {u_out u_sub : LLBC.Val} {vh : LLBC.ValHole}
    {hv_out hu : HLLC.Val} (q_sub : PosFrac) (q_use : Option ShrFrac)
    (hlook : u_out.lookup vh = some u_sub)
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hS_out : S ℓ_out = some (u_out, hv_out))
    (hS_new : S' ℓ_new = some (u_sub, hu))
    (hle : optQpLe q_use (some q_sub.toShrFrac)) :
    (L ℓ_out ↦addr a_root) -∗
    (L' ℓ_new ↦addr a_sub) -∗
    LLBC.Iris.HasShrHoleAddr (GF := GF) a_root u_out vh a_sub -∗
    shrLoanTokFrac (L ℓ_out) q_sub.toShrFrac u_out -∗
    shrLoanTokFrac (L' ℓ_new) (q_sub.atHole vh).toShrFrac u_sub ∗
    (optShrTok L' S' ℓ_new (optFracAtHole vh q_use) -∗ optShrTok L S ℓ_out q_use) := by
  iintro #Hroot #Hsub #Hha Hshr_out
  icases (shrLoanTokFrac_addr_equiv (a := a_root)).mp $$ [Hshr_out] with ⟨_, Hcells_out⟩
  · iframe Hroot Hshr_out
  let rem : NFrac := NFrac.sub q_sub.val (optToNFrac q_use)
  have hle_n : NFrac.le (optToNFrac q_use) q_sub.val := (optQpLe_iff_nfrac q_use (some q_sub.toShrFrac)).mp hle
  have hsum_n : q_sub.val = optToNFrac q_use + rem := (NFrac.add_sub_cancel hle_n).symm
  have hsum_at : (q_sub.atHole vh).val = (optToNFrac q_use).atHole vh + rem.atHole vh := by
    rw [PosFrac.atHole_val, hsum_n, NFrac.add_atHole]
  ihave Hcells_out' : shrValCellsN (GF := GF) (optToNFrac q_use + rem) a_root u_out $$ [Hcells_out]
  · rw [← hsum_n]; dsimp only [PosFrac.toShrFrac]; iexact Hcells_out
  icases (shrValCellsN_add (optToNFrac q_use) rem a_root u_out).mp $$ Hcells_out' with ⟨Hc₁, Hc₂⟩
  icases shrValCellsN_lookup_self_acc_at vh hlook hnotShr $$ Hha Hc₁ with ⟨Hu₁, Hclose₁⟩
  icases shrValCellsN_lookup_self_acc_at vh hlook hnotShr $$ Hha Hc₂ with ⟨Hu₂, _⟩
  ihave Hu_all : shrValCellsN (GF := GF) (q_sub.atHole vh).val a_sub u_sub $$ [Hu₁ Hu₂]
  · rw [hsum_at]
    iapply (shrValCellsN_add ((optToNFrac q_use).atHole vh) (rem.atHole vh) a_sub u_sub).mpr
    iframe Hu₁ Hu₂
  isplitl [Hu_all]
  · icases (shrLoanTokFrac_addr_equiv (f := (q_sub.atHole vh).toShrFrac) (a := a_sub)).mpr $$ [Hu_all] with ⟨_, Hshr_new⟩
    · dsimp only [PosFrac.toShrFrac]; iframe Hsub Hu_all
    · iexact Hshr_new
  · iintro Htok_new
    icases optShrTok_cells_equiv L' S' ℓ_new a_sub u_sub hu (optFracAtHole vh q_use) $$ Hsub %hS_new with ⟨Hmp_new, _⟩
    ihave Hu_in : shrValCellsN (GF := GF) ((optToNFrac q_use).atHole vh) a_sub u_sub $$ [Htok_new]
    · rw [← optToNFrac_atHole vh q_use]; iapply Hmp_new $$ Htok_new
    ihave Hcells_back := Hclose₁ $$ Hu_in
    icases optShrTok_cells_equiv L S ℓ_out a_root u_out hv_out q_use $$ Hroot %hS_out with ⟨_, Hmpr_out⟩
    iapply Hmpr_out $$ Hcells_back

private theorem optQpSub_isSome {x r : Option ShrFrac} (h : (optQpSub x r).isSome = Bool.true) :
    x.isSome = Bool.true := by
  cases hx : x with
  | none => simp [hx] at h
  | some _ => rfl

/-- Redirects fraction `q_use_out ≤ q_req ℓ_out` of `A`'s requirement from `ℓ_out` to a fresh nested
    shared loan `ℓ_new` at coordinate-shifted fraction `q_use_new`, pre-composing `A`'s `InterpAbs`
    with `(optShrTok L' S' ℓ_new q_use_new -∗ optShrTok L S ℓ_out q_use_out)`. -/
theorem OwnAbsEntry.carve_subloan_from_pool {E : CoPset} {prog_hllc : HLLC.Prog}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : HLLCEnv}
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
    (hS_old : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    let q_req' : FracMap := FracMap.add
      (fun ℓ => if ℓ == ℓ_new then q_use_new else none)
      (FracMap.sub q_req (fun ℓ => if ℓ == ℓ_out then q_use_out else none))
    (optShrTok (GF := GF) L' S' ℓ_new q_use_new -∗ optShrTok L S ℓ_out q_use_out) -∗
    (TriplesAddrAgree L S (NestedShrTriple A.vals) -∗ TriplesAddrAgree L' S' (NestedShrTriple A'.vals)) -∗
    OwnAbsEntry E prog_hllc L S ρ q_req f_out A -∗
    OwnAbsEntry E prog_hllc L' S' ρ q_req' f_out A' := by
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
  iapply (OwnAbsEntry.precompose_req_ag hid hmut hbor hbshr hlshr'
    (fun p hp => hL_old p.1 (mem_regionAbsLoanMutTys_containsLoan hp))
    (fun p hp => hL_old p.1 (mem_regionAbsBorrowMutTys_containsLoan hp))
    (fun ℓ hb => hL_old ℓ (regionAbs_containsLoan_of_containsBorrowShrRes hb))
    (fun ℓ hb => hS_old ℓ (regionAbs_containsLoan_of_containsBorrowShrRes hb))) $$ [Hwand] Hag_tr HA
  iintro %ls_in' ⟨%hnodup_in', %hcov_in'⟩ Hbag'
  icases shrTokBag_extract_opt L' S' (f := q_req') ℓ_new hnodup_in' hcov_in' $$ Hbag' with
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
  have hbag_L : shrTokBag (GF := GF) L' S' q_no_new ls_in' ⊢ shrTokBag L S' q_no_new ls_in' :=
    shrTokBag_congr_loanMap fun ℓ _ hs =>
      hL_old ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq_dom ℓ (hno_new_imp ℓ hs)))
  have hbag_S : shrTokBag (GF := GF) L S' q_no_new ls_in' ⊢ shrTokBag L S q_no_new ls_in' :=
    shrTokBag_congr_shrCtx fun ℓ _ hs =>
      hS_old ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq_dom ℓ (hno_new_imp ℓ hs)))
  ihave Hbag_LS := (hbag_L.trans hbag_S) $$ Hbag_no_new
  icases shrTokBag_extract_opt L S (f := q_no_new) ℓ_out hnodup_in' hcov_no_new $$ Hbag_LS with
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
  have hmerge_out : (optShrTok (GF := GF) L S ℓ_out q_use_out ∗
      optShrTok L S ℓ_out (optQpSub (q_req ℓ_out) q_use_out)) ⊢
      optShrTok L S ℓ_out (q_req ℓ_out) := by
    have heq := optQpAdd_optQpSub_cancel hle
    exact (optShrTok_split L S ℓ_out q_use_out (optQpSub (q_req ℓ_out) q_use_out)).mpr.trans (by rw [heq])
  ihave Htok_out_full : optShrTok (GF := GF) L S ℓ_out (q_req ℓ_out) $$ [Htok_out_use Htok_out_rem]
  · iapply hmerge_out
    iframe Htok_out_use Htok_out_rem
  icases shrTokBag_deposit_opt L S (f := q_req) ℓ_out hnodup_in' (fun ℓ' hne_out hs => by
    have hne_new : ℓ' ≠ ℓ_new := fun heq => by subst heq; simp [hq_fresh] at hs
    exact hcov_in' ℓ' (by rw [hq'_other ℓ' hne_new hne_out]; exact hs)) $$
    [Htok_out_full Hbag_rest] with ⟨%hres_cov, Hbag_final⟩
  · iframe Htok_out_full Hbag_rest
  imodintro
  iexists _
  isplitl []; · ipureintro; exact hres_cov
  iexact Hbag_final

theorem OwnAbsEntry.unfold_eval {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {A : RegionAbs}
    (loanHVs : List HLLC.Val) (Ψ : HLLC.Iris.Post GF)
    (hlen : loanHVs.length = A.numLoansMut) :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A ⊢
      ∃ (v_back : HLLC.Val),
        ⌜ρ.lookup? (backVar A.absId) = some v_back⌝ ∗
        (∀ ls_in,
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ -∗
          HLLC.Iris.wpM E prog_hllc (.app (.val v_back) (.val (mkTupleVal loanHVs))) Ψ -∗
          absMutLoanInputs L (regionAbsLoanMutTys A) loanHVs -∗
          shrTokBag L S q_req ls_in ={E}=∗
            ∃ (retHVs : List HLLC.Val) (ls_out : List LLBCSharp.Loan),
              ⌜retHVs.length = A.numBorrowsMut ∧
                ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
              Ψ (.val (mkTupleVal retHVs)) ∗
              absMutBorrowOutputs L (regionAbsBorrowMutTys A) retHVs ∗
              shrTokBag L S f_out ls_out) := by
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨_, %v_back, %rawHeld, ⟨%hlook, _⟩, Hraw, ⟨_, Hboth⟩⟩
  icases BI.and_elim_r $$ Hboth with Hfun
  iexists v_back
  isplitl []; · ipureintro; exact hlook
  iintro %ls_in ⟨%hnd, %hcov⟩ Hwp Hmut Hshr
  iapply Hfun $$ %loanHVs %Ψ %ls_in %⟨hlen, hnd, hcov⟩ Hwp Hmut Hshr Hraw

theorem OwnAbsEntry.unfold_shr_rel {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {A : RegionAbs}
    (hp : HLLC.Iris.pureShrM GF = Bool.true) :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A ⊢
      ∀ ls_in,
        ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ -∗
        shrTokBag L S q_req ls_in ={E}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag L S f_out ls_out := by
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨_, %v_back, %rawHeld, _, Hraw, ⟨_, Hboth⟩⟩
  icases BI.and_elim_l $$ Hboth with Hrel
  iintro %ls_in ⟨%hnd, %hcov⟩ Hshr
  iapply Hrel $$ %hp %ls_in %⟨hnd, hcov⟩ Hshr Hraw

theorem OwnAbsEntry.addrAgree {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {A : RegionAbs} :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A ⊢
      TriplesAddrAgree L S (NestedShrTriple A.vals) ∗ OwnAbsEntry E prog_hllc L S ρ q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, H⟩
  isplitl []; · iexact Hag
  iframe Hag H

theorem OwnAbsList.addrAgree {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs} :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs ⊢
      TriplesAddrAgree L S (absTriples abs) ∗ OwnAbsList E prog_hllc L S ρ fracsReq fracsOut abs := by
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
    exact hfresh (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨v, hmemv, containsSym_of_val_findSharedLoan? hfv hc⟩⟩)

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
    exact Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨v, hmemv, containsLoan_of_val_findSharedLoan? hfv h⟩⟩

theorem evalVal_congr_findSharedLoanVal? {Ω Ω' : State} {ρ : HLLCEnv}
    {w : LLBCSharp.Val} {hv? : Option HLLC.Val}
    (heval : LLBCSharp.EvalVal Ω ρ w hv?)
    (hmem : ∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.true → Ω.containsBorrowShrRes ℓ')
    (hfind : ∀ ℓ', Ω.containsBorrowShrRes ℓ' → Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ') :
    LLBCSharp.EvalVal Ω' ρ w hv? := by
  induction heval with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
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

/-- Local `ShrCtx` agreement with `EvalVal` outside caller-reserved target loans `qTargets`. -/
def ShrCtxLocalEvalAgree (qTargets : FracMap) (Ω : State) (ρ : HLLCEnv) (S : ShrCtx) : Prop :=
  ∀ ℓ u_pl hv_s, qTargets ℓ = none → S ℓ = some (u_pl, hv_s) →
    ∃ w, Ω.findSharedLoanVal? ℓ = some w ∧ LLBCSharp.EvalVal Ω ρ w (some hv_s)

theorem ShrCtxLocalEvalAgree.to_shrCtxEvalAgree {Ω : State} {ρ : HLLCEnv} {S : ShrCtx}
    (h : ShrCtxLocalEvalAgree FracMap.empty Ω ρ S) : ShrCtxEvalAgree Ω ρ S :=
  fun ℓ u_pl hv_s hS => h ℓ u_pl hv_s rfl hS

theorem ShrCtxLocalEvalAgree.congr_env {qTargets : FracMap} {Ω : State} {ρ₀ ρ₁ : HLLCEnv} {S : ShrCtx}
    (h : ShrCtxLocalEvalAgree qTargets Ω ρ₀ S)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    ShrCtxLocalEvalAgree qTargets Ω ρ₁ S := fun ℓ u_pl hv_s hq hS => by
  obtain ⟨w, hfind, heval⟩ := h ℓ u_pl hv_s hq hS
  refine ⟨w, hfind, LLBCSharp.EvalVal.congr_sym heval ?_ hsym⟩
  exact fun σ hc hf => hf (LLBCSharp.EnvState.containsSym_of_findSharedLoanVal? hfind hc)

theorem ShrCtxLocalEvalAgree.congr_state {qTargets : FracMap}
    {Ω Ω' : State} {ρ : HLLCEnv} {S : ShrCtx}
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

theorem ShrCtxLocalEvalAgree.put_none {qTargets : FracMap} {Ω : State} {ρ : HLLCEnv} {S : ShrCtx}
    (h : ShrCtxLocalEvalAgree qTargets Ω ρ S) (ℓ : LLBCSharp.Loan) :
    ShrCtxLocalEvalAgree qTargets Ω ρ (S.put ℓ none) := fun ℓ' u_pl hv_s hq hS' => by
  by_cases heq : ℓ' = ℓ
  · subst heq; simp at hS'
  · rw [ShrCtx.put_ne _ _ heq] at hS'; exact h ℓ' u_pl hv_s hq hS'

theorem ShrCtxLocalEvalAgree.put_some {qTargets : FracMap} {Ω : State} {ρ : HLLCEnv} {S : ShrCtx}
    (h : ShrCtxLocalEvalAgree qTargets Ω ρ S) {ℓ : LLBCSharp.Loan}
    {u_pl : LLBC.Val} {hv_s : HLLC.Val} {w : LLBCSharp.Val}
    (hfind : Ω.findSharedLoanVal? ℓ = some w) (heval : LLBCSharp.EvalVal Ω ρ w (some hv_s)) :
    ShrCtxLocalEvalAgree qTargets Ω ρ (S.put ℓ (some (u_pl, hv_s))) := fun ℓ' u' hv' hq hS' => by
  by_cases heq : ℓ' = ℓ
  · subst heq; simp only [ShrCtx.put_self, Option.some.injEq, Prod.mk.injEq] at hS'
    rcases hS' with ⟨_, rfl⟩; exact ⟨w, hfind, heval⟩
  · simp only [ShrCtx.put_ne S (some (u_pl, hv_s)) heq] at hS'
    exact h ℓ' u' hv' hq hS'

section Entries

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Ownership entry for a live stack variable `x ↦ v` in `Ω.env`, backed by LLBC block `bi`
    and Option A `OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv`. -/
def OwnVarEntry (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (bMap : LLBCSharp.Var → Option PL.BlockId) (f_bor f_loan : FracMap)
    (x : LLBCSharp.Var) (v : LLBCSharp.Val) : IProp GF :=
  iprop(∃ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv : HLLC.Val),
    ⌜bMap x = some bi ∧
     (v.isBot = Bool.false → ρ.lookup? (progVar x) = some hv)⌝ ∗
    (bi ↦var v_llbc) ∗
    OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv)

/-- Ownership entry for a live anonymous variable `u ↦ v` in `Ω.env`.
    When `uMap u = some u_pl`, `u_pl ↦anon v_llbc` holds in LLBC; when `uMap u = none`, `v` contains
    no mutable borrows or loans (`valHasNoBorrowMutAndLoans v = true`) and only pure/shared
    borrows are tracked in `OwnValLoanFrac`. -/
def OwnAnonEntry (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed) (f_bor f_loan : FracMap)
    (u : LLBCSharp.Unnamed) (v : LLBCSharp.Val) : IProp GF :=
  match uMap u with
  | some u_pl =>
    iprop(∃ (v_llbc : LLBC.Val) (hv : HLLC.Val),
      ⌜v.isBot = Bool.false → ρ.lookup? (anonVar u) = some hv⌝ ∗
      (u_pl ↦anon v_llbc) ∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv)
  | none =>
    iprop(∃ (v_llbc : LLBC.Val) (hv : HLLC.Val),
      ⌜valHasNoBorrowMutAndLoans v = Bool.true ∧
       (v.isBot = Bool.false → ρ.lookup? (anonVar u) = some hv)⌝ ∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv)

/-- Unified ownership entry for any `id : LLBCSharp.Ident` in `Ω.env`. -/
def OwnIdEntry (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
    (bMap : LLBCSharp.Var → Option PL.BlockId)
    (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap) :
    LLBCSharp.Ident → LLBCSharp.Val → IProp GF
  | .var x, v => OwnVarEntry L S ρ bMap (fracsEnv (.var x)) (loanFracsEnv (.var x)) x v
  | .unnamed u, v => OwnAnonEntry L S ρ uMap (fracsEnv (.unnamed u)) (loanFracsEnv (.unnamed u)) u v

instance instTimelessOwnVarEntry (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (bMap : LLBCSharp.Var → Option PL.BlockId) (f_bor f_loan : FracMap)
    (x : LLBCSharp.Var) (v : LLBCSharp.Val) :
    BI.Timeless (PROP := IProp GF) (OwnVarEntry L S ρ bMap f_bor f_loan x v) := by
  unfold OwnVarEntry; infer_instance

instance instTimelessOwnAnonEntry (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed) (f_bor f_loan : FracMap)
    (u : LLBCSharp.Unnamed) (v : LLBCSharp.Val) :
    BI.Timeless (PROP := IProp GF) (OwnAnonEntry L S ρ uMap f_bor f_loan u v) := by
  unfold OwnAnonEntry; cases uMap u <;> infer_instance

instance instTimelessOwnIdEntry (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
    (bMap : LLBCSharp.Var → Option PL.BlockId)
    (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
    (id : LLBCSharp.Ident) (v : LLBCSharp.Val) :
    BI.Timeless (PROP := IProp GF) (OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv id v) := by
  cases id <;> unfold OwnIdEntry <;> infer_instance

theorem OwnVarEntry.congr_env {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : HLLCEnv}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {f_bor f_loan : FracMap}
    {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hx : v.isBot = Bool.false → ρ₁.lookup? (progVar x) = ρ₀.lookup? (progVar x))
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    OwnVarEntry (GF := GF) L S ρ₀ bMap f_bor f_loan x v ⊢
      OwnVarEntry L S ρ₁ bMap f_bor f_loan x v := by
  unfold OwnVarEntry
  iintro ⟨%bi, %v_llbc, %hv, ⟨%hb, %hr⟩, Hpt, Hv⟩
  iexists bi, v_llbc, hv
  isplitl []; · ipureintro; exact ⟨hb, fun hnb => (hx hnb).trans (hr hnb)⟩
  isplitl [Hpt]; · iexact Hpt
  · iapply (OwnValLoanFrac.congr_env hsym) $$ Hv

theorem OwnAnonEntry.congr_env {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {f_bor f_loan : FracMap}
    {u : LLBCSharp.Unnamed} {v : LLBCSharp.Val}
    (hu : v.isBot = Bool.false → ρ₁.lookup? (anonVar u) = ρ₀.lookup? (anonVar u))
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    OwnAnonEntry (GF := GF) L S ρ₀ uMap f_bor f_loan u v ⊢
      OwnAnonEntry L S ρ₁ uMap f_bor f_loan u v := by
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

theorem OwnVarEntry.congr_loanMap {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {f_bor f_loan : FracMap}
    {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnVarEntry (GF := GF) L S ρ bMap f_bor f_loan x v ⊢
      OwnVarEntry L' S ρ bMap f_bor f_loan x v := by
  unfold OwnVarEntry
  iintro ⟨%bi, %v_llbc, %hv, %hp, Hpt, Hv⟩
  iexists bi, v_llbc, hv
  isplitl []; · ipureintro; exact hp
  isplitl [Hpt]; · iexact Hpt
  · iapply (OwnValLoanFrac.congr_loanMap fun ℓ hc => (hL ℓ hc).symm) $$ Hv

theorem OwnAnonEntry.congr_loanMap {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {f_bor f_loan : FracMap}
    {u : LLBCSharp.Unnamed} {v : LLBCSharp.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnAnonEntry (GF := GF) L S ρ uMap f_bor f_loan u v ⊢
      OwnAnonEntry L' S ρ uMap f_bor f_loan u v := by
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

theorem OwnVarEntry.congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : HLLCEnv}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {f_bor f_loan : FracMap}
    {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnVarEntry (GF := GF) L S ρ bMap f_bor f_loan x v ⊢
      OwnVarEntry L S' ρ bMap f_bor f_loan x v := by
  unfold OwnVarEntry
  iintro ⟨%bi, %v_llbc, %hv, %hp, Hpt, Hv⟩
  iexists bi, v_llbc, hv
  isplitl []; · ipureintro; exact hp
  isplitl [Hpt]; · iexact Hpt
  · iapply (OwnValLoanFrac.congr_shrCtx fun ℓ hc =>
      (hS ℓ (hc.elim LLBCSharp.Val.containsLoan_of_containsLoanShr valContainsLoan_of_containsBorrowShrRes)).symm) $$ Hv

theorem OwnAnonEntry.congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {f_bor f_loan : FracMap}
    {u : LLBCSharp.Unnamed} {v : LLBCSharp.Val}
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAnonEntry (GF := GF) L S ρ uMap f_bor f_loan u v ⊢
      OwnAnonEntry L S' ρ uMap f_bor f_loan u v := by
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

theorem OwnVarEntry.congr_bMap {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {bMap bMap' : LLBCSharp.Var → Option PL.BlockId} {f_bor f_loan : FracMap}
    {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hb : bMap' x = bMap x) :
    OwnVarEntry (GF := GF) L S ρ bMap f_bor f_loan x v ⊢
      OwnVarEntry L S ρ bMap' f_bor f_loan x v := by
  unfold OwnVarEntry; rw [hb]

theorem OwnAnonEntry.congr_uMap {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed} {f_bor f_loan : FracMap}
    {u : LLBCSharp.Unnamed} {v : LLBCSharp.Val}
    (hu : uMap' u = uMap u) :
    OwnAnonEntry (GF := GF) L S ρ uMap f_bor f_loan u v ⊢
      OwnAnonEntry L S ρ uMap' f_bor f_loan u v := by
  unfold OwnAnonEntry; rw [hu]

theorem OwnIdEntry.congr_env {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hid : v.isBot = Bool.false → ρ₁.lookup? (identToHLLC id) = ρ₀.lookup? (identToHLLC id))
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    OwnIdEntry (GF := GF) L S ρ₀ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry L S ρ₁ uMap bMap fracsEnv loanFracsEnv id v := by
  cases id with
  | var x => exact OwnVarEntry.congr_env hid hsym
  | unnamed u => exact OwnAnonEntry.congr_env hid hsym

theorem OwnIdEntry.congr_loanMap {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry L' S ρ uMap bMap fracsEnv loanFracsEnv id v := by
  cases id with
  | var x => exact OwnVarEntry.congr_loanMap hL
  | unnamed u => exact OwnAnonEntry.congr_loanMap hL

theorem OwnIdEntry.congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry L S' ρ uMap bMap fracsEnv loanFracsEnv id v := by
  cases id with
  | var x => exact OwnVarEntry.congr_shrCtx hS
  | unnamed u => exact OwnAnonEntry.congr_shrCtx hS

theorem OwnIdEntry.congr_uMap {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hu : ∀ u, id = .unnamed u → uMap' u = uMap u) :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry L S ρ uMap' bMap fracsEnv loanFracsEnv id v := by
  cases id with
  | var x => exact .rfl
  | unnamed u => exact OwnAnonEntry.congr_uMap (hu u rfl)

theorem OwnIdEntry.congr_bMap {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap bMap' : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hb : ∀ x, id = .var x → bMap' x = bMap x) :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry L S ρ uMap bMap' fracsEnv loanFracsEnv id v := by
  cases id with
  | var x => exact OwnVarEntry.congr_bMap (hb x rfl)
  | unnamed u => exact .rfl

theorem OwnIdEntry.congr_frac {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs fracs' loanFracs loanFracs' : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hf : fracs' id = fracs id) (hfl : loanFracs' id = loanFracs id := by rfl) :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
      OwnIdEntry L S ρ uMap bMap fracs' loanFracs' id v := by
  cases id <;> simp only [OwnIdEntry, hf, hfl] <;> exact .rfl

end Entries

section WholeState

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

/-- Parameterized whole-state ownership tying `(Ω : LLBCSharp.State, ρ : HLLCEnv)` to
    `LLBC.Iris.LLBCInv`, stack/anonymous location maps `(bMap, uMap)`, shared-loan map `(L, S)`,
    explicit fractional shared-borrow conservation across `f_pool`, `Ω.env`, and `Ω.abs`,
    and external loan/shared-context pins `(L_ext, S_ext)`. -/
def OwnStateWith (E : CoPset) (prog_hllc : HLLC.Prog)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
    (bMap : LLBCSharp.Var → Option PL.BlockId)
    (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
    (fracsAbsReq fracsAbsOut : AbsId → FracMap)
    (f_pool qTargets : FracMap)
    (ls_pool : List LLBCSharp.Loan)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan)
    (S_ext : ShrCtx)
    (Ω : State) (ρ : HLLCEnv) : IProp GF :=
  let f_total := FracMap.add f_pool
    (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))
  iprop(
    ⌜ρ.NoTmpVars ∧
     (Ω.abs.map RegionAbs.absId).Nodup ∧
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
         ValMatchesLLBC L S ρ v_shr u_pl hv_s) ∧
     ShrCtxLocalEvalAgree qTargets Ω ρ S ∧
     (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
       Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
     (∀ ℓ us, S_ext ℓ = some us →
       (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us)⌝ ∗
    LLBC.Iris.LLBCInv ∗
    ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv id v) ∗
    OwnAbsList E prog_hllc L S ρ fracsAbsReq fracsAbsOut Ω.abs ∗
    shrTokBag L S f_pool ls_pool)

/-- Existential whole-state ownership parameterized by `(qTargets, L_ext, S_ext)`. -/
def OwnStateAt (E : CoPset) (prog_hllc : HLLC.Prog)
    (qTargets : FracMap)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan)
    (S_ext : ShrCtx)
    (Ω : State) (ρ : HLLCEnv) : IProp GF :=
  iprop(∃ (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
      (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
      (bMap : LLBCSharp.Var → Option PL.BlockId)
      (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
      (fracsAbsReq fracsAbsOut : AbsId → FracMap)
      (f_pool : FracMap) (ls_pool : List LLBCSharp.Loan),
    OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ)

/-- Existential whole-state ownership `OwnState E prog_hllc Ω ρ` for closed executions. -/
def OwnState (E : CoPset) (prog_hllc : HLLC.Prog) (Ω : State) (ρ : HLLCEnv) : IProp GF :=
  OwnStateAt E prog_hllc FracMap.empty (fun _ => none) ShrCtx.empty Ω ρ

theorem OwnStateWith.llbcInv {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢ LLBC.Iris.LLBCInv := by
  unfold OwnStateWith
  iintro ⟨_, #Hinv, _, _, _⟩; iexact Hinv

/-- The persistent nested shared-loan address agreement of `Ω.abs` is derivable from
    `OwnStateWith` (discharges `StmtSound.OwnStateHasAbsAddrAgree` unconditionally). -/
theorem OwnStateWith.absAddrAgree {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      AbsNestedShrAddrAgree L S Ω ∗
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨%hp, #Hinv, Henv, Habs, Hpool⟩
  icases OwnAbsList.addrAgree $$ Habs with ⟨#Hag, Habs⟩
  isplitl []; · iapply AbsNestedShrAddrAgree.of_triples; iexact Hag
  isplitl []; · ipureintro; exact hp
  isplitl []; · iexact Hinv
  iframe Henv Habs Hpool

theorem OwnStateAt.llbcInv {E : CoPset} {prog_hllc : HLLC.Prog}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} :
    OwnStateAt (GF := GF) E prog_hllc qTargets L_ext S_ext Ω ρ ⊢ LLBC.Iris.LLBCInv := by
  unfold OwnStateAt
  iintro ⟨%L, %S, %uMap, %bMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, H⟩
  iapply OwnStateWith.llbcInv $$ H

theorem OwnState.llbcInv {E : CoPset} {prog_hllc : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} :
    OwnState (GF := GF) E prog_hllc Ω ρ ⊢ LLBC.Iris.LLBCInv :=
  OwnStateAt.llbcInv

theorem OwnStateWith.congr_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ ρ' : HLLCEnv}
    (hnoTmp : ρ'.NoTmpVars)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id))
    (hback : ∀ A ∈ Ω.abs, ρ'.lookup? (backVar A.absId) = ρ.lookup? (backVar A.absId)) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ' := by
  unfold OwnStateWith
  iintro ⟨⟨%_, %hnd, %hls, %hcov, %hpool_res, %hshr_env, %hshr_abs, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  isplitl []
  · ipureintro
    refine ⟨hnoTmp, hnd, hls, hcov, hpool_res, hshr_env, hshr_abs, hqt, hS, ?_,
      hagree.congr_env (fun σ hnf => (hsym σ hnf).symm), hL_ext, hS_ext⟩
    intro ℓ v_shr hf
    obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hf
    exact ⟨u_pl, hv_s, hSℓ, hns,
      hm.congr_env (fun σ hc => (hsym σ (not_freshSym_of_findSharedLoanVal? hf hc)).symm)⟩
  isplitl []; · iexact Hinv
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_env (hid id v hget) fun σ hcs =>
        (hsym σ (fun hf => hf (Or.inl ⟨id, v, hget, hcs⟩))).symm) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsList.congr_env hback) $$ Habs
  · iexact Hpool

theorem OwnStateAt.congr_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ ρ' : HLLCEnv}
    (hnoTmp : ρ'.NoTmpVars)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id))
    (hback : ∀ A ∈ Ω.abs, ρ'.lookup? (backVar A.absId) = ρ.lookup? (backVar A.absId)) :
    OwnStateAt (GF := GF) E prog_hllc qTargets L_ext S_ext Ω ρ ⊢
      OwnStateAt E prog_hllc qTargets L_ext S_ext Ω ρ' := by
  unfold OwnStateAt
  iintro ⟨%L, %S, %uMap, %bMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, H⟩
  iexists L, S, uMap, bMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  iapply (OwnStateWith.congr_env hnoTmp hsym hid hback) $$ H

theorem OwnState.congr_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {Ω : State} {ρ ρ' : HLLCEnv}
    (hnoTmp : ρ'.NoTmpVars)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id))
    (hback : ∀ A ∈ Ω.abs, ρ'.lookup? (backVar A.absId) = ρ.lookup? (backVar A.absId)) :
    OwnState (GF := GF) E prog_hllc Ω ρ ⊢ OwnState E prog_hllc Ω ρ' :=
  OwnStateAt.congr_env hnoTmp hsym hid hback

theorem OwnStateWith.congr_loanMap {E : CoPset} {prog_hllc : HLLC.Prog}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv}
    (hL_state : ∀ ℓ, Ω.containsLoan ℓ → L' ℓ = L ℓ)
    (hL_pool : ∀ ℓ ∈ ls_pool, (f_pool ℓ).isSome = Bool.true → L' ℓ = L ℓ) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L' S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%hno, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  isplitl []
  · ipureintro
    refine ⟨hno, hnd, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS, ?_, hagree, ?_, hS_ext⟩
    · intro ℓ v_shr hf
      obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hf
      exact ⟨u_pl, hv_s, hSℓ, hns,
        hm.congr_loanMap fun ℓ' hc => (hL_state ℓ' (containsLoan_of_findSharedLoanVal? hf (Or.inr hc))).symm⟩
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      exact ⟨hcl, hnshr, hnmut, (hL_state ℓ hcl).trans heqL⟩
  isplitl []; · iexact Hinv
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_loanMap fun ℓ hc => hL_state ℓ (Or.inl ⟨id, v, hget, hc⟩)) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsList.congr_loanMap fun A hA ℓ hc => hL_state ℓ (Or.inr ⟨A, hA, hc⟩)) $$ Habs
  · iapply (shrTokBag_congr_loanMap fun ℓ hmem hs => (hL_pool ℓ hmem hs).symm) $$ Hpool

theorem OwnStateWith.congr_shrCtx {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv}
    (hS_state : ∀ ℓ, Ω.containsLoan ℓ → S' ℓ = S ℓ)
    (hS_pool : ∀ ℓ ∈ ls_pool, (f_pool ℓ).isSome = Bool.true → S' ℓ = S ℓ)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ S')
    (hS_dom : ∀ ℓ, (FracMap.add f_pool
        (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
        (S' ℓ).isSome = Bool.true) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S' uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%hno, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, _, %hval, _, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  isplitl []
  · ipureintro
    refine ⟨hno, hnd, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS_dom, ?_, hagree, hL_ext, ?_⟩
    · intro ℓ v_shr hf
      obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hf
      refine ⟨u_pl, hv_s, by rw [hS_state ℓ (containsLoan_of_findSharedLoanVal? hf (Or.inl rfl)), hSℓ], hns,
        hm.congr_shrCtx fun ℓ' hc => (hS_state ℓ' (containsLoan_of_findSharedLoanVal? hf (Or.inr hc))).symm⟩
    · intro ℓ us hSe
      obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ us hSe
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hq_some
      have hcl := containsLoan_of_containsBorrowShrRes_state (hqt ℓ q hq).1
      exact ⟨hq_some, (hS_state ℓ hcl).trans hSℓ⟩
  isplitl []; · iexact Hinv
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_shrCtx fun ℓ hc => hS_state ℓ (Or.inl ⟨id, v, hget, hc⟩)) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsList.congr_shrCtx fun A hA ℓ hc => hS_state ℓ (Or.inr ⟨A, hA, hc⟩)) $$ Habs
  · iapply (shrTokBag_congr_shrCtx fun ℓ hmem hs => (hS_pool ℓ hmem hs).symm) $$ Hpool

theorem OwnStateWith.congr_uMap {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv}
    (hu : ∀ u v, Ω (.unnamed u) = some v → uMap' u = uMap u) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap' bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨%hp, #Hinv, Henv, Habs, Hpool⟩
  isplitl []; · ipureintro; exact hp
  isplitl []; · iexact Hinv
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_uMap fun u heq => hu u v (by subst heq; exact hget)) $$ Henv
  iframe Habs Hpool

theorem OwnStateWith.congr_bMap {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap bMap' : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv}
    (hb : ∀ x v, Ω (.var x) = some v → bMap' x = bMap x) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap' fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨%hp, #Hinv, Henv, Habs, Hpool⟩
  isplitl []; · ipureintro; exact hp
  isplitl []; · iexact Hinv
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_bMap fun x heq => hb x v (by subst heq; exact hget)) $$ Henv
  iframe Habs Hpool

end WholeState

/-! ## Section 4: Footprint Focusing, Shared-Pool, Abstraction & Block Lemmas -/

section StateLemmas

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

theorem OwnStateWith.focus_id {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hget : Ω id = some v) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv id v ∗
      (OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv id v -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ) := by
  unfold OwnStateWith
  iintro ⟨%hp, #Hinv, Henv, Habs, Hpool⟩
  icases BI.BigSepM.bigSepM_lookup_acc (M := LLBCSharp.StateF) hget $$ Henv with ⟨Hid, Hclose⟩
  isplitl [Hid]; · iexact Hid
  · iintro Hid'
    isplitl []; · ipureintro; exact hp
    isplitl []; · iexact Hinv
    isplitl [Hclose Hid']
    · iapply Hclose $$ Hid'
    · iframe Habs Hpool

theorem OwnStateWith.focus_var {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hget : Ω (.var x) = some v) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnVarEntry L S ρ bMap (fracsEnv (.var x)) (loanFracsEnv (.var x)) x v ∗
      (OwnVarEntry L S ρ bMap (fracsEnv (.var x)) (loanFracsEnv (.var x)) x v -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ) :=
  OwnStateWith.focus_id hget

theorem OwnStateWith.focus_anon {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {u : LLBCSharp.Unnamed} {v : LLBCSharp.Val}
    (hget : Ω (.unnamed u) = some v) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnAnonEntry L S ρ uMap (fracsEnv (.unnamed u)) (loanFracsEnv (.unnamed u)) u v ∗
      (OwnAnonEntry L S ρ uMap (fracsEnv (.unnamed u)) (loanFracsEnv (.unnamed u)) u v -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ) :=
  OwnStateWith.focus_id hget

theorem OwnStateWith.focus_id_update_acc {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hget : Ω id = some v) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv id v ∗
        (∀ (w : LLBCSharp.Val) (f_w fl_w : FracMap)
           (uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed)
           (bMap' : LLBCSharp.Var → Option PL.BlockId)
           (f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan),
          ⌜(∀ u', id ≠ .unnamed u' → Ω (.unnamed u') ≠ none → uMap' u' = uMap u') ∧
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
               ValMatchesLLBC L S ρ v_shr u_pl hv_s) ∧
           ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
             (Ω.set id w).containsLoan ℓ ∧ w.containsLoanShr ℓ = Bool.false ∧
               w.containsLoanMut ℓ = Bool.false)⌝ -∗
          (shrTokBag L S f_pool ls_pool -∗ |={E}=> shrTokBag L S f_pool' ls_pool') -∗
          OwnIdEntry L S ρ uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
          |={E}=> OwnStateWith E prog_hllc L S uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id')
            fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ)) := by
  unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  isplitl [Hid]; · iexact Hid
  iintro %w %f_w %fl_w %uMap' %bMap' %f_pool' %ls_pool' %hp Hpool_fupd Hw
  rcases hp with ⟨hu_eq, hb_eq, hls', hcov', hpool_res', hshr_e', hshr_a', hqt', hS', hval', hagree', hL_ext_w⟩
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
  isplitl []; · ipureintro; exact ⟨hnoTmp, hnd, hls', hcov', hpool_res', hshr_e', hshr_a', hqt', hS', hval', hagree', hL_ext', hS_ext⟩
  isplitl []; · iexact Hinv
  dsimp only [LLBCSharp.State.set]
  isplitl [Hrest Hw]
  · iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hw]; · iexact Hw
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
            (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) id' = some u' →
          OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry L S ρ uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' := by
        intro id' u' hdel
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne
          have hne' : id ≠ id' := hne
          have hget' : Ω id' = some u' := hdel
          have h1 : OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry L S ρ uMap' bMap fracsEnv loanFracsEnv id' u' :=
            OwnIdEntry.congr_uMap fun u heq => by subst heq; exact hu_eq u hne' (by simp [hget'])
          have h2 : OwnIdEntry (GF := GF) L S ρ uMap' bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry L S ρ uMap' bMap' fracsEnv loanFracsEnv id' u' :=
            OwnIdEntry.congr_bMap fun x heq => by subst heq; exact hb_eq x hne' (by simp [hget'])
          have h3 : OwnIdEntry (GF := GF) L S ρ uMap' bMap' fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry L S ρ uMap' bMap'
                (fun id' => if id' == id then f_w else fracsEnv id')
                (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' :=
            OwnIdEntry.congr_frac (by simp [hne'.symm]) (by simp [hne'.symm])
          exact (h1.trans h2).trans h3
      iapply (BI.BigSepM.bigSepM_mono hmono) $$ Hrest
  · iframe Habs Hpool'

theorem OwnStateWith.insert_id {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap bMap' : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' qTargets : FracMap} {ls_pool ls_pool' : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {id : LLBCSharp.Ident} {w : LLBCSharp.Val} {f_w fl_w : FracMap}
    (hnone : Ω id = none)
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
        ValMatchesLLBC L S ρ v_shr u_pl hv_s)
    (hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ S)
    (hL_ext_w : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (shrTokBag L S f_pool ls_pool -∗ |={E}=> shrTokBag L S f_pool' ls_pool') -∗
      OwnIdEntry L S ρ uMap' bMap'
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
      |={E}=> OwnStateWith E prog_hllc L S uMap' bMap'
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id')
        fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩ Hpool_fupd Hw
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
  isplitl []; · ipureintro; exact ⟨hnoTmp, hnd, hls', hcov', hpool_res', hshr_e', hshr_a', hqt', hS', hval', hagree', hL_ext', hS_ext⟩
  isplitl []; · iexact Hinv
  dsimp only [LLBCSharp.State.set]
  isplitl [Henv Hw]
  · iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hnone).2
    isplitl [Hw]; · iexact Hw
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) Ω.env id' = some u' →
          OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry L S ρ uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' := by
        intro id' u' hget'
        have hget'_s : Ω id' = some u' := hget'
        have hne' : id ≠ id' := fun heq => by rw [← heq, hnone] at hget'_s; cases hget'_s
        have h1 : OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry L S ρ uMap' bMap fracsEnv loanFracsEnv id' u' :=
          OwnIdEntry.congr_uMap fun u heq => by subst heq; exact hu_eq u hne' (by simp [hget'_s])
        have h2 : OwnIdEntry (GF := GF) L S ρ uMap' bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry L S ρ uMap' bMap' fracsEnv loanFracsEnv id' u' :=
          OwnIdEntry.congr_bMap fun x heq => by subst heq; exact hb_eq x hne' (by simp [hget'_s])
        have h3 : OwnIdEntry (GF := GF) L S ρ uMap' bMap' fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry L S ρ uMap' bMap'
              (fun id' => if id' == id then f_w else fracsEnv id')
              (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' :=
          OwnIdEntry.congr_frac (by simp [hne'.symm]) (by simp [hne'.symm])
        exact (h1.trans h2).trans h3
      iapply (BI.BigSepM.bigSepM_mono hmono) $$ Henv
  · iframe Habs Hpool'

theorem OwnStateWith.erase_id {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' qTargets : FracMap} {ls_pool ls_pool' : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hget : Ω id = some v)
    (hls' : ls_pool'.Nodup)
    (hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool')
    (hpool_res' : ∀ ℓ, (Ω.erase id).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ))
    (hshr_e' : ∀ ℓ, (∃ id' u', (Ω.erase id) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.erase id).env fracsEnv)
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
      foldEnvFrac (Ω.erase id).env loanFracsEnv ℓ)
    (hshr_a' : ∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.erase id).env fracsEnv)
          (foldAbsFrac Ω.abs fracsAbsOut)) ℓ))
    (hqt' : ∀ ℓ q, qTargets ℓ = some q →
      (Ω.erase id).containsBorrowShrRes ℓ ∧ ¬ (Ω.erase id).containsLoanShr ℓ ∧
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.erase id).env fracsEnv)
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q)
    (hS' : ∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.erase id).env fracsEnv)
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
      (S ℓ).isSome = Bool.true)
    (hval' : ∀ ℓ v_shr, (Ω.erase id).findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBC L S ρ v_shr u_pl hv_s)
    (hagree' : ShrCtxLocalEvalAgree qTargets (Ω.erase id) ρ S)
    (hL_ext_e : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → (Ω.erase id).containsLoan ℓ) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (shrTokBag L S f_pool ls_pool -∗ |={E}=> shrTokBag L S f_pool' ls_pool') -∗
      |={E}=>
        OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv id v ∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool' L_ext S_ext (Ω.erase id) ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩ Hpool_fupd
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.erase id).containsLoan ℓ ∧ ¬ (Ω.erase id).containsLoanShr ℓ ∧
      ¬ (Ω.erase id).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨_, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
    refine ⟨hL_ext_e ℓ ℓ_pl hLe, ?_, ?_, heqL⟩
    · rintro (⟨id', u', hg, hcs⟩ | hA)
      · dsimp only [LLBCSharp.State.erase] at hg
        change Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
          (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) id' = some u' at hg
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
        split at hg
        · cases hg
        · exact hnshr (Or.inl ⟨id', u', hg, hcs⟩)
      · exact hnshr (Or.inr hA)
    · rintro (⟨id', u', hg, hcm⟩ | hA)
      · dsimp only [LLBCSharp.State.erase] at hg
        change Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
          (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) id' = some u' at hg
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
        split at hg
        · cases hg
        · exact hnmut (Or.inl ⟨id', u', hg, hcm⟩)
      · exact hnmut (Or.inr hA)
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  ihave Hp' := Hpool_fupd $$ Hpool
  imod Hp' with Hpool'
  imodintro
  isplitl [Hid]; · iexact Hid
  isplitl []; · ipureintro; exact ⟨hnoTmp, hnd, hls', hcov', hpool_res', hshr_e', hshr_a', hqt', hS', hval', hagree', hL_ext', hS_ext⟩
  isplitl []; · iexact Hinv
  dsimp only [LLBCSharp.State.erase]
  iframe Hrest Habs Hpool'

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

/-- Optional LLBC points-to assertion `(loc ↦llbc v_llbc)` when `loc? = some loc`. -/
def optPointsToLoc (loc? : Option LLBC.Iris.RtLoc) (v_llbc : LLBC.Val) : IProp GF :=
  match loc? with
  | some loc => iprop(loc ↦llbc v_llbc)
  | none => iprop(emp)

instance instTimelessOptPointsToLoc (loc? : Option LLBC.Iris.RtLoc) (v_llbc : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (optPointsToLoc (GF := GF) loc? v_llbc) := by
  cases loc? <;> unfold optPointsToLoc <;> infer_instance

omit [HLLC.Iris.HasMagicSpecs GF] in
/-- Unified characterization of `OwnIdEntry` via `optPointsToLoc (idRtLoc? uMap bMap id)` and
    `OwnValLoanFrac`. -/
theorem OwnIdEntry_equiv {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    (id : LLBCSharp.Ident) (v : LLBCSharp.Val) :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊣⊢
      iprop(∃ (v_llbc : LLBC.Val) (hv : HLLC.Val),
        ⌜(match id with | .var _ => (idRtLoc? uMap bMap id).isSome = Bool.true | .unnamed _ => True) ∧
         (idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v = Bool.true) ∧
         (v.isBot = Bool.false → ρ.lookup? (identToHLLC id) = some hv)⌝ ∗
        optPointsToLoc (idRtLoc? uMap bMap id) v_llbc ∗
        OwnValLoanFrac L S ρ (fracs id) (loanFracs id) v v_llbc hv) := by
  cases id with
  | var x =>
    dsimp only [OwnIdEntry, OwnVarEntry, idRtLoc?, identToHLLC]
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
    dsimp only [OwnIdEntry, OwnAnonEntry, idRtLoc?, identToHLLC]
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

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem OwnIdEntry.lookup_acc {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
      ∃ v_llbc hv u_llbc hu fb_u fb_ctx fl_u fl_ctx loc?,
        ⌜loc? = idRtLoc? uMap bMap id ∧
         (match id with | .var _ => loc?.isSome = Bool.true | .unnamed _ => True) ∧
         (v.isBot = Bool.false → ρ.lookup? (identToHLLC id) = some hv) ∧
         v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
         hllcValLookup? hv vh = some hu ∧
         fracs id = FracMap.add fb_u fb_ctx ∧
         loanFracs id = FracMap.add fl_u fl_ctx ∧
         (loc? = none → valHasNoBorrowMutAndLoans v = Bool.true)⌝ ∗
        optPointsToLoc loc? v_llbc ∗
        OwnValLoanFrac L S ρ fb_u fl_u u u_llbc hu ∗
        (∀ w w_llbc hw fb_w fl_w v',
          ⌜v.update vh w = some v' ∧ (loc? = none → valHasNoBorrowMutAndLoans v' = Bool.true)⌝ -∗
          OwnValLoanFrac L S ρ fb_w fl_w w w_llbc hw -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
             hllcValUpdate? hv vh hw = some hv'⌝ ∗
            (optPointsToLoc loc? v_llbc' -∗
             ⌜v'.isBot = Bool.false → ρ.lookup? (identToHLLC id) = some hv'⌝ -∗
             OwnIdEntry L S ρ uMap bMap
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

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem OwnIdEntry.frac_eq_none_of_not_containsBorrowShrRes
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hnot : v.containsBorrowShrRes ℓ = Bool.false) :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢ ⌜fracs id ℓ = none⌝ := by
  have hnot' : valContainsBorrowShrRes ℓ v = Bool.false := by
    rw [valContainsBorrowShrRes_eq]; exact hnot
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%_, %_, _, _, Hv⟩
  iapply (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes hnot') $$ Hv

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem OwnIdEntry.loanFrac_eq_none_of_not_containsLoanShr
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hnot : v.containsLoanShr ℓ = Bool.false) :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢ ⌜loanFracs id ℓ = none⌝ := by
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

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem bigSepM_OwnIdEntry_frac_none
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {env : Env} {ℓ : LLBCSharp.Loan}
    (hnot : ∀ id v, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v →
      v.containsBorrowShrRes ℓ = Bool.false) :
    ([∗map] id ↦ v ∈ env, OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v) ⊢
      ([∗map] id ↦ v ∈ env, OwnIdEntry L S ρ uMap bMap fracs loanFracs id v) ∗
      ⌜foldEnvFrac env fracs ℓ = none⌝ := by
  have hmono : ∀ {id v},
      Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v →
      OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
        OwnIdEntry L S ρ uMap bMap fracs loanFracs id v ∗ ⌜fracs id ℓ = none⌝ := fun hget =>
    (BI.and_intro .rfl (OwnIdEntry.frac_eq_none_of_not_containsBorrowShrRes
      (hnot _ _ hget))).trans BI.persistent_and_sep_mp
  refine (BI.BigSepM.bigSepM_mono hmono).trans ?_
  rw [BI.BigSepM.bigSepM_sep_eq]
  refine BI.sep_mono_right <| BI.BigSepM.bigSepM_pure_intro.trans <| BI.pure_mono fun hall => ?_
  exact foldEnvFrac_eq_none_of_forall fun id v hget => hall id v hget

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem bigSepM_OwnIdEntry_loanFrac_none
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {env : Env} {ℓ : LLBCSharp.Loan}
    (hnot : ∀ id v, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v →
      v.containsLoanShr ℓ = Bool.false) :
    ([∗map] id ↦ v ∈ env, OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v) ⊢
      ([∗map] id ↦ v ∈ env, OwnIdEntry L S ρ uMap bMap fracs loanFracs id v) ∗
      ⌜foldEnvFrac env loanFracs ℓ = none⌝ := by
  have hmono : ∀ {id v},
      Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v →
      OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
        OwnIdEntry L S ρ uMap bMap fracs loanFracs id v ∗ ⌜loanFracs id ℓ = none⌝ := fun hget =>
    (BI.and_intro .rfl (OwnIdEntry.loanFrac_eq_none_of_not_containsLoanShr
      (hnot _ _ hget))).trans BI.persistent_and_sep_mp
  refine (BI.BigSepM.bigSepM_mono hmono).trans ?_
  rw [BI.BigSepM.bigSepM_sep_eq]
  refine BI.sep_mono_right <| BI.BigSepM.bigSepM_pure_intro.trans <| BI.pure_mono fun hall => ?_
  exact foldEnvFrac_eq_none_of_forall fun id v hget => hall id v hget

theorem bigSepL_OwnAbsEntry_frac_none {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs} {ℓ : LLBCSharp.Loan}
    (hnot : ∀ A ∈ abs, A.containsBorrowShrRes ℓ = Bool.false) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs ⊢
      OwnAbsList E prog_hllc L S ρ fracsReq fracsOut abs ∗
      ⌜foldAbsFrac abs fracsOut ℓ = none⌝ := by
  dsimp only [OwnAbsList]
  have hmono : ∀ {k A}, abs[k]? = some A →
      OwnAbsEntry (GF := GF) E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A ⊢
        OwnAbsEntry E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
        ⌜fracsOut A.absId ℓ = none⌝ := fun {k A} hget => by
    have hnone : OwnAbsEntry (GF := GF) E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A ⊢
        ⌜fracsOut A.absId ℓ = none⌝ := by
      unfold OwnAbsEntry InterpAbs
      iintro ⟨_, %v_back, %rawHeld, _, _, ⟨_, %hfout⟩, _⟩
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

theorem OwnStateWith.fracs_none_of_not_containsBorrowShrRes {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {ℓ : LLBCSharp.Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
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
  iintro ⟨%hp, #Hinv, Henv, Habs, Hpool⟩
  icases bigSepM_OwnIdEntry_frac_none hno_env $$ Henv with ⟨Henv', %he⟩
  icases bigSepL_OwnAbsEntry_frac_none hno_abs $$ Habs with ⟨Habs', %ha⟩
  isplitr []
  · isplitl []; · ipureintro; exact hp
    isplitl []; · iexact Hinv
    iframe Henv' Habs' Hpool
  · ipureintro; exact ⟨he, ha⟩

theorem OwnStateWith.loanFracs_none_of_not_env_containsLoanShr {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {ℓ : LLBCSharp.Loan}
    (hno : ¬ ∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜foldEnvFrac Ω.env loanFracsEnv ℓ = none ∧ foldAbsFrac Ω.abs fracsAbsReq ℓ = foldAbsFrac Ω.abs fracsAbsReq ℓ⌝ := by
  have hno_env : ∀ id v, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) Ω.env id = some v →
      v.containsLoanShr ℓ = Bool.false := fun id v hget => by
    cases h : v.containsLoanShr ℓ
    · rfl
    · exact absurd ⟨id, v, hget, h⟩ hno
  unfold OwnStateWith
  iintro ⟨%hp, #Hinv, Henv, Habs, Hpool⟩
  icases bigSepM_OwnIdEntry_loanFrac_none hno_env $$ Henv with ⟨Henv', %he⟩
  isplitr []
  · isplitl []; · ipureintro; exact hp
    isplitl []; · iexact Hinv
    iframe Henv' Habs Hpool
  · ipureintro; exact ⟨he, rfl⟩

theorem OwnStateWith.focus_pool {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(shrTokBag L S f_pool ls_pool ∗
        (∀ f_pool' ls_pool',
          ⌜ls_pool'.Nodup ∧
           (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool') ∧
           (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
           (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
             FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω.env fracsEnv)
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
             foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
           (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
             optQpLe (fracsAbsReq A.absId ℓ)
               (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω.env fracsEnv)
                 (foldAbsFrac Ω.abs fracsAbsOut)) ℓ)) ∧
           (∀ ℓ q, qTargets ℓ = some q →
             Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧
             FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω.env fracsEnv)
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q) ∧
           (∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω.env fracsEnv)
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
             (S ℓ).isSome = Bool.true)⌝ -∗
          shrTokBag L S f_pool' ls_pool' -∗
          OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool' qTargets ls_pool' L_ext S_ext Ω ρ)) := by
  unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, _, _, _, _, _, _, _, %hval, %hagree, %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
  isplitl [Hpool]; · iexact Hpool
  · iintro %f_pool' %ls_pool' ⟨%hls', %hcov', %hpool_res', %he', %ha', %hqt', %hS'⟩ Hpool'
    isplitl []; · ipureintro; exact ⟨hnoTmp, hnd, hls', hcov', hpool_res', he', ha', hqt', hS', hval, hagree, hL_ext, hS_ext⟩
    isplitl []; · iexact Hinv
    iframe Henv Habs Hpool'

theorem OwnStateWith.llbcInv_keep {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      LLBC.Iris.LLBCInv ∗
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨%hp, #Hinv, Henv, Habs, Hpool⟩
  isplitl []; · iexact Hinv
  isplitl []; · ipureintro; exact hp
  isplitl []; · iexact Hinv
  iframe Henv Habs Hpool

theorem OwnStateWith.extract_pure {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} :
    let f_total := FracMap.add f_pool
      (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜ρ.NoTmpVars ∧
       (Ω.abs.map RegionAbs.absId).Nodup ∧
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
           ValMatchesLLBC L S ρ v_shr u_pl hv_s) ∧
       ShrCtxLocalEvalAgree qTargets Ω ρ S ∧
       (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
         Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
       (∀ ℓ us, S_ext ℓ = some us →
         (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us)⌝ ∗
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  intro f_total
  unfold OwnStateWith
  iintro ⟨%hp, #Hinv, Henv, Habs, Hpool⟩
  isplitl []; · ipureintro; exact hp
  isplitl []; · ipureintro; exact hp
  isplitl []; · iexact Hinv
  iframe Henv Habs Hpool

theorem OwnStateWith.pushAbs {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {A_new : RegionAbs}
    (hfresh : ∀ B ∈ Ω.abs, B.absId ≠ A_new.absId)
    (hL_ext_A : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      A_new.containsLoanShr ℓ = Bool.false ∧ A_new.containsLoanMut ℓ = Bool.false) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(shrTokBag L S f_pool ls_pool ∗
        (∀ (q_req f_out f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan),
          ⌜let fracsReq' := fun a => if a == A_new.absId then q_req else fracsAbsReq a
           let fracsOut' := fun a => if a == A_new.absId then f_out else fracsAbsOut a
           let Ω' := Ω.pushAbs A_new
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
               ValMatchesLLBC L S ρ v_shr u_pl hv_s) ∧
           ShrCtxLocalEvalAgree qTargets Ω' ρ S⌝ -∗
          OwnAbsEntry E prog_hllc L S ρ q_req f_out A_new -∗
          shrTokBag L S f_pool' ls_pool' -∗
          OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv
            (fun a => if a == A_new.absId then q_req else fracsAbsReq a)
            (fun a => if a == A_new.absId then f_out else fracsAbsOut a)
            f_pool' qTargets ls_pool' L_ext S_ext (Ω.pushAbs A_new) ρ)) := by
  unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
  isplitl [Hpool]; · iexact Hpool
  iintro %q_req %f_out %f_pool' %ls_pool'
    ⟨%hls', %hcov', %hpool_res', %he', %ha', %hqt', %hS', %hval', %hagree'⟩ HA_new Hpool'
  let fracsReq' : AbsId → FracMap := fun a => if a == A_new.absId then q_req else fracsAbsReq a
  let fracsOut' : AbsId → FracMap := fun a => if a == A_new.absId then f_out else fracsAbsOut a
  have hnd' : ((Ω.pushAbs A_new).abs.map RegionAbs.absId).Nodup := by
    dsimp only [LLBCSharp.State.pushAbs]
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb heq => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
    exact hfresh B hB heq
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.pushAbs A_new).containsLoan ℓ ∧ ¬ (Ω.pushAbs A_new).containsLoanShr ℓ ∧
      ¬ (Ω.pushAbs A_new).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
    obtain ⟨hn_ls, hn_lm⟩ := hL_ext_A ℓ ℓ_pl hLe
    refine ⟨?_, ?_, ?_, heqL⟩
    · rcases hcl with hE | ⟨B, hB, hc⟩
      · exact Or.inl hE
      · exact Or.inr ⟨B, List.mem_append_left _ hB, hc⟩
    · rintro (hE | ⟨B, hB, hc⟩)
      · exact hnshr (Or.inl hE)
      · rcases List.mem_append.mp hB with hB₀ | hB₁
        · exact hnshr (Or.inr ⟨B, hB₀, hc⟩)
        · rw [List.mem_singleton] at hB₁; subst hB₁; rw [hn_ls] at hc; cases hc
    · rintro (hE | ⟨B, hB, hc⟩)
      · exact hnmut (Or.inl hE)
      · rcases List.mem_append.mp hB with hB₀ | hB₁
        · exact hnmut (Or.inr ⟨B, hB₀, hc⟩)
        · rw [List.mem_singleton] at hB₁; subst hB₁; rw [hn_lm] at hc; cases hc
  isplitl []
  · ipureintro
    exact ⟨hnoTmp, hnd', hls', hcov', hpool_res', he', ha', hqt', hS', hval', hagree', hL_ext', hS_ext⟩
  isplitl []; · iexact Hinv
  dsimp only [LLBCSharp.State.pushAbs]
  isplitl [Henv]; · iexact Henv
  isplitl [Habs HA_new]
  · iapply (OwnAbsList.pushAbs Ω.abs A_new).mpr
    isplitl [Habs]
    · iapply (OwnAbsList.congr_fracs
        (fun B hB => by simp [hfresh B hB])
        (fun B hB => by simp [hfresh B hB])) $$ Habs
    · simp only [beq_self_eq_true, ↓reduceIte]
      iexact HA_new
  · iexact Hpool'

theorem OwnStateWith.removeAbs {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {A : RegionAbs}
    (hmem : A ∈ Ω.abs) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(
        OwnAbsEntry E prog_hllc L S ρ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A ∗
        shrTokBag L S f_pool ls_pool ∗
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
               ValMatchesLLBC L S ρ v_shr u_pl hv_s) ∧
           ShrCtxLocalEvalAgree qTargets Ω' ρ S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω'.containsLoan ℓ)⌝ -∗
          shrTokBag L S f_pool' ls_pool' -∗
          OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool' qTargets ls_pool' L_ext S_ext (Ω.removeAbs A.absId) ρ)) := by
  unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
  icases (OwnAbsList.focus_abs hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  isplitl [HA]; · iexact HA
  isplitl [Hpool]; · iexact Hpool
  iintro %f_pool' %ls_pool'
    ⟨%hls', %hcov', %hpool_res', %he', %ha', %hqt', %hS', %hval', %hagree', %hL_ext_rem⟩ Hpool'
  have hnd' : ((Ω.removeAbs A.absId).abs.map RegionAbs.absId).Nodup :=
    hnd.sublist ((List.filter_sublist).map _)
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
    exact ⟨hnoTmp, hnd', hls', hcov', hpool_res', he', ha', hqt', hS', hval', hagree', hL_ext', hS_ext⟩
  isplitl []; · iexact Hinv
  dsimp only [LLBCSharp.State.removeAbs]
  iframe Henv Habs_rem Hpool'

theorem OwnStateWith.updateAbsVals {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {A : RegionAbs}
    (hmem : A ∈ Ω.abs) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(
        OwnAbsEntry E prog_hllc L S ρ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A ∗
        shrTokBag L S f_pool ls_pool ∗
        (∀ (vals' : List LLBCSharp.Val) (q_req' f_out' f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan),
          ⌜let fracsReq' := fun a => if a == A.absId then q_req' else fracsAbsReq a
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
               ValMatchesLLBC L S ρ v_shr u_pl hv_s) ∧
           ShrCtxLocalEvalAgree qTargets Ω' ρ S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
             Ω'.containsLoan ℓ ∧
             ({ A with vals := vals' } : RegionAbs).containsLoanShr ℓ = Bool.false ∧
             ({ A with vals := vals' } : RegionAbs).containsLoanMut ℓ = Bool.false)⌝ -∗
          OwnAbsEntry E prog_hllc L S ρ q_req' f_out' { A with vals := vals' } -∗
          shrTokBag L S f_pool' ls_pool' -∗
          OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv
            (fun a => if a == A.absId then q_req' else fracsAbsReq a)
            (fun a => if a == A.absId then f_out' else fracsAbsOut a)
            f_pool' qTargets ls_pool' L_ext S_ext (Ω.updateAbsVals A.absId vals') ρ)) := by
  unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
  icases (OwnAbsList.focus_abs hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  isplitl [HA]; · iexact HA
  isplitl [Hpool]; · iexact Hpool
  iintro %vals' %q_req' %f_out' %f_pool' %ls_pool'
    ⟨%hls', %hcov', %hpool_res', %he', %ha', %hqt', %hS', %hval', %hagree', %hL_ext_upd⟩ HA' Hpool'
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
  have hmap_id : (Ω.updateAbsVals A.absId vals').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
    dsimp only [LLBCSharp.State.updateAbsVals]
    rw [List.map_map]
    refine List.map_congr_left fun B _ => ?_
    by_cases h : B.absId = A.absId <;> simp [h]
  have hnd' : ((Ω.updateAbsVals A.absId vals').abs.map RegionAbs.absId).Nodup := hmap_id ▸ hnd
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.updateAbsVals A.absId vals').containsLoan ℓ ∧
      ¬ (Ω.updateAbsVals A.absId vals').containsLoanShr ℓ ∧
      ¬ (Ω.updateAbsVals A.absId vals').containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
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
    exact ⟨hnoTmp, hnd', hls', hcov', hpool_res', he', ha', hqt', hS', hval', hagree', hL_ext', hS_ext⟩
  isplitl []; · iexact Hinv
  dsimp only [LLBCSharp.State.updateAbsVals]
  isplitl [Henv]; · iexact Henv
  isplitl [Habs_rem HA']
  · iapply (OwnAbsList.updateAbsVals hnd hmem).mpr
    isplitl [HA']
    · simp only [beq_self_eq_true, ↓reduceIte]; iexact HA'
    · iapply (OwnAbsList.congr_fracs
        (fun B hB => by
          have hne : B.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hB).2
          simp [hne])
        (fun B hB => by
          have hne : B.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hB).2
          simp [hne])) $$ Habs_rem
  · iexact Hpool'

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

theorem OwnStateWith.register_block_bot {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {x : LLBCSharp.Var} {bi : PL.BlockId} (τ : LLBCSharp.Ty)
    (hx : Ω (.var x) = none) (hu : Ω.UniqueLoanShr) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
    (bi ↦var .bot (toLLBCTy τ)) -∗
    OwnStateWith E prog_hllc L S uMap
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
  unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩ Hbi
  isplitl []
  · ipureintro
    have hft : FracMap.add f_pool (FracMap.add (foldEnvFrac Ω'.env fracsEnv') (foldAbsFrac Ω'.abs fracsAbsOut)) =
        FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) := by
      rw [hfe]; rfl
    refine ⟨hnoTmp, hnd, hls, hcov,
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
  isplitl []; · iexact Hinv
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
  · iframe Habs Hpool

theorem OwnStateWith.register_block_copy {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' f_v qTargets : FracMap} {ls_pool ls_pool' : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {x : LLBCSharp.Var} {bi : PL.BlockId}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hx : Ω (.var x) = none) (hu : Ω.UniqueLoanShr)
    (hno_ls : valHasNoLoanShr v = Bool.true)
    (hρ : v.isBot = Bool.false → ρ.lookup? (progVar x) = some hv)
    (hf_split : FracMap.add f_pool' f_v = f_pool)
    (hls' : ls_pool'.Nodup)
    (hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool')
    (hpool_res' : ∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ))
    (hL_ext_v : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
    (shrTokBag L S f_pool ls_pool -∗ shrTokBag L S f_pool' ls_pool') -∗
    (bi ↦var v_llbc) -∗
    OwnValFrac L S ρ f_v v v_llbc hv -∗
    OwnStateWith E prog_hllc L S uMap
      (fun x' => if x' == x then some bi else bMap x')
      (fun id' => if id' == .var x then f_v else fracsEnv id')
      (fun id' => if id' == .var x then FracMap.empty else loanFracsEnv id')
      fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set (.var x) v) ρ := by
  let bMap' := fun x' => if x' == x then some bi else bMap x'
  let fracsEnv' := fun id' => if id' == LLBCSharp.Ident.var x then f_v else fracsEnv id'
  let loanFracsEnv' := fun id' => if id' == LLBCSharp.Ident.var x then FracMap.empty else loanFracsEnv id'
  let Ω' := Ω.set (.var x) v
  have hv_nls : ∀ ℓ, v.containsLoanShr ℓ = Bool.false := containsLoanShr_false_of_valHasNoLoanShr_aux hno_ls
  have hfe : foldEnvFrac Ω'.env fracsEnv' = FracMap.add f_v (foldEnvFrac Ω.env fracsEnv) :=
    foldEnvFrac_set_of_none fracsEnv f_v hx
  have hfle : foldEnvFrac Ω'.env loanFracsEnv' = foldEnvFrac Ω.env loanFracsEnv := by
    rw [foldEnvFrac_set_of_none loanFracsEnv FracMap.empty hx, FracMap.empty_add]
  have hft : FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω'.env fracsEnv') (foldAbsFrac Ω'.abs fracsAbsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) := by
    rw [hfe]
    dsimp only [Ω', LLBCSharp.State.set]
    rw [FracMap.add_assoc f_v, ← FracMap.add_assoc f_pool' f_v, hf_split]
  have hfind : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := fun ℓ =>
    LLBCSharp.State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ)
      (fun _ hw => by rw [hx] at hw; cases hw) (hv_nls ℓ)
  have hcls : ∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := fun ℓ => by
    refine ⟨?_, ?_⟩
    · rintro (⟨id', u', hg, hc⟩ | hA)
      · rw [LLBCSharp.State.set_apply] at hg; split at hg
        · cases hg; rw [hv_nls ℓ] at hc; cases hc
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
  unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, _, _, _, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩ Hpool_upd Hbi Hv
  ihave Hv_lf := (OwnValFrac_eq_ownValLoanFrac_empty hno_ls).mp $$ Hv
  ihave Hpool' := Hpool_upd $$ Hpool
  isplitl []
  · ipureintro
    refine ⟨hnoTmp, hnd, hls', hcov',
      fun ℓ hc => hpool_res' ℓ ((hcls ℓ).mp hc),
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
      · cases hg; rw [hv_nls ℓ] at hc; cases hc
      · exact hshr_e ℓ ⟨id', u', hg, hc⟩
    · obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      obtain ⟨_, hn_lm⟩ := hL_ext_v ℓ ℓ_pl hLe
      refine ⟨?_, fun hc => hnshr ((hcls ℓ).mp hc), ?_, heqL⟩
      · rcases hcl with ⟨id', u', hg, hc⟩ | hA
        · have hne : id' ≠ .var x := fun heq => by rw [heq, hx] at hg; cases hg
          exact Or.inl ⟨id', u', by rw [LLBCSharp.State.set_ne _ _ hne, hg], hc⟩
        · exact Or.inr hA
      · rintro (⟨id', u', hg, hc⟩ | hA)
        · rw [LLBCSharp.State.set_apply] at hg; split at hg
          · cases hg; rw [hn_lm] at hc; cases hc
          · exact hnmut (Or.inl ⟨id', u', hg, hc⟩)
        · exact hnmut (Or.inr hA)
  isplitl []; · iexact Hinv
  dsimp only [Ω', LLBCSharp.State.set]
  isplitl [Henv Hbi Hv_lf]
  · iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hx).2
    isplitl [Hbi Hv_lf]
    · dsimp only [OwnIdEntry]
      unfold OwnVarEntry
      simp only [beq_self_eq_true, ↓reduceIte]
      iexists bi, v_llbc, hv
      isplitl []; · ipureintro; exact ⟨rfl, hρ⟩
      iframe Hbi Hv_lf
    · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id' u'} hget' => by
        have hget'_s : Ω id' = some u' := hget'
        have hne : id' ≠ .var x := fun heq => by rw [heq, hx] at hget'_s; cases hget'_s
        exact (OwnIdEntry.congr_bMap fun x' heq => by
          subst heq; have hne_x : x' ≠ x := fun h => hne (congrArg _ h); simp [hne_x]).trans
          (OwnIdEntry.congr_frac (by simp [hne]) (by simp [hne]))) $$ Henv
  · iframe Habs Hpool'

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem ownAnonEntry_loanFrac_empty_of_valHasNoLoanShr
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {f_bor f_loan : FracMap} {u_src : LLBCSharp.Unnamed} {v : LLBCSharp.Val}
    (hno_ls : valHasNoLoanShr v = Bool.true) :
    OwnAnonEntry (GF := GF) L S ρ uMap f_bor f_loan u_src v ⊢
      OwnAnonEntry L S ρ uMap f_bor FracMap.empty u_src v ∗ ⌜f_loan = FracMap.empty⌝ := by
  unfold OwnAnonEntry
  cases uMap u_src with
  | some u_pl =>
    iintro ⟨%v_llbc, %hv, %hρ, Hanon, Hv⟩
    icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hno_ls)).trans
      BI.persistent_and_sep_mp) $$ Hv with ⟨Hv', %heq⟩
    isplitl [Hanon Hv']
    · iexists v_llbc, hv
      isplitl []; · ipureintro; exact hρ
      isplitl [Hanon]; · iexact Hanon
      · rw [← heq]; iexact Hv'
    · ipureintro; exact heq
  | none =>
    iintro ⟨%v_llbc, %hv, %hp, Hv⟩
    icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hno_ls)).trans
      BI.persistent_and_sep_mp) $$ Hv with ⟨Hv', %heq⟩
    isplitl [Hv']
    · iexists v_llbc, hv
      isplitl []; · ipureintro; exact hp
      · rw [← heq]; iexact Hv'
    · ipureintro; exact heq

theorem OwnStateWith.register_block_from_anon {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {u_src : LLBCSharp.Unnamed} {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hget : Ω (.unnamed u_src) = some v)
    (hx : Ω (.var x) = none)
    (hu : Ω.UniqueLoanShr)
    (hno_ls : valHasNoLoanShr v = Bool.true) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(
        OwnAnonEntry L S ρ uMap (fracsEnv (.unnamed u_src)) FracMap.empty u_src v ∗
        (∀ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv : HLLC.Val),
          ⌜v.isBot = Bool.false → ρ.lookup? (progVar x) = some hv⌝ -∗
          (bi ↦var v_llbc) -∗
          OwnValLoanFrac L S ρ (fracsEnv (.unnamed u_src)) FracMap.empty v v_llbc hv -∗
          OwnStateWith E prog_hllc L S
            (fun u' => if u' == u_src then none else uMap u')
            (fun x' => if x' == x then some bi else bMap x')
            (fun id' => if id' == .var x then fracsEnv (.unnamed u_src)
              else if id' == .unnamed u_src then FracMap.empty else fracsEnv id')
            (fun id' => if id' == .var x then FracMap.empty
              else if id' == .unnamed u_src then FracMap.empty else loanFracsEnv id')
            fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
            ((Ω.erase (.unnamed u_src)).set (.var x) v) ρ)) := by
  let Ω₁ := Ω.erase (.unnamed u_src)
  let Ω₂ := Ω₁.set (.var x) v
  have hv_nls : ∀ ℓ, v.containsLoanShr ℓ = Bool.false := containsLoanShr_false_of_valHasNoLoanShr_aux hno_ls
  have hx₁ : Ω₁ (.var x) = none := by
    rw [LLBCSharp.State.erase_apply]; simp [hx]
  have hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := fun ℓ => by
    have h₁ : Ω₁.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
      LLBCSharp.State.findSharedLoanVal?_eq_of_erase_no_loanShr (hu ℓ)
        (fun w hw => by rw [hget] at hw; cases hw; exact hv_nls ℓ)
    have hu₁ : AtMostOneOf (LLBCSharp.Val.countLoanShr ℓ) Ω₁ := (hu ℓ).of_erase (.unnamed u_src)
    have h₂ : Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ :=
      LLBCSharp.State.findSharedLoanVal?_eq_of_set_no_loanShr hu₁
        (fun _ hw => by rw [hx₁] at hw; cases hw) (hv_nls ℓ)
    exact h₂.trans h₁
  have henv_iff : ∀ P : LLBCSharp.Val → Prop,
      (∃ id' u', Ω₂ id' = some u' ∧ P u') ↔ (∃ id' u', Ω id' = some u' ∧ P u') := fun P => by
    refine ⟨?_, ?_⟩
    · rintro ⟨id', u', hg, hp⟩
      rw [LLBCSharp.State.set_apply] at hg; split at hg
      · cases hg; exact ⟨.unnamed u_src, v, hget, hp⟩
      · dsimp only [Ω₁] at hg; rw [LLBCSharp.State.erase_apply] at hg; split at hg
        · cases hg
        · exact ⟨id', u', hg, hp⟩
    · rintro ⟨id', u', hg, hp⟩
      by_cases h_u : id' = .unnamed u_src
      · subst h_u; rw [hget] at hg; cases hg
        exact ⟨.var x, v, LLBCSharp.State.set_self _ _ _, hp⟩
      · have hne_x : id' ≠ .var x := fun heq => by rw [heq, hx] at hg; cases hg
        refine ⟨id', u', ?_, hp⟩
        rw [LLBCSharp.State.set_ne _ _ hne_x]
        dsimp only [Ω₁]; rw [LLBCSharp.State.erase_apply]
        simp [beq_false_of_ne h_u, hg]
  have hcls : ∀ ℓ, Ω₂.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := fun ℓ =>
    or_congr (henv_iff _) .rfl
  have hcbr : ∀ ℓ, Ω₂.containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := fun ℓ =>
    or_congr (henv_iff _) .rfl
  have hcl : ∀ ℓ, Ω₂.containsLoan ℓ ↔ Ω.containsLoan ℓ := fun ℓ =>
    or_congr (henv_iff _) .rfl
  have hclm : ∀ ℓ, Ω₂.containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := fun ℓ =>
    or_congr (henv_iff _) .rfl
  unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hu_id, Henv_del⟩
  irevert Hu_id; dsimp only [OwnIdEntry]; iintro Hu_id
  icases ownAnonEntry_loanFrac_empty_of_valHasNoLoanShr hno_ls $$ Hu_id with ⟨Hu_anon, %hfl_u⟩
  isplitl [Hu_anon]; · iexact Hu_anon
  iintro %bi %v_llbc %hv %hρ_x Hbi Hv_lf
  let uMap' := fun u' => if u' == u_src then none else uMap u'
  let bMap' := fun x' => if x' == x then some bi else bMap x'
  let fracsEnv' : LLBCSharp.Ident → FracMap := fun id' =>
    if id' == .var x then fracsEnv (.unnamed u_src)
    else if id' == .unnamed u_src then FracMap.empty else fracsEnv id'
  let loanFracsEnv' : LLBCSharp.Ident → FracMap := fun id' =>
    if id' == .var x then FracMap.empty
    else if id' == .unnamed u_src then FracMap.empty else loanFracsEnv id'
  have hfe : foldEnvFrac Ω₂.env fracsEnv' = foldEnvFrac Ω.env fracsEnv := by
    rw [foldEnvFrac_set_of_none _ (fracsEnv (.unnamed u_src)) hx₁]
    have hcongr : foldEnvFrac Ω₁.env (fun id' => if id' == .unnamed u_src then FracMap.empty else fracsEnv id') =
        foldEnvFrac Ω₁.env fracsEnv := by
      refine foldEnvFrac_congr fun id' w' hg' => ?_
      have hg'_s : Ω₁ id' = some w' := hg'
      have hne : id' ≠ .unnamed u_src := fun heq => by
        subst heq; simp [Ω₁, LLBCSharp.State.erase_apply] at hg'_s
      simp [hne]
    rw [hcongr]
    dsimp only [Ω₁, LLBCSharp.State.erase]
    rw [← foldEnvFrac_delete fracsEnv hget]
  have hfle : foldEnvFrac Ω₂.env loanFracsEnv' = foldEnvFrac Ω.env loanFracsEnv := by
    rw [foldEnvFrac_set_of_none _ FracMap.empty hx₁]
    have hcongr : foldEnvFrac Ω₁.env (fun id' => if id' == .unnamed u_src then FracMap.empty else loanFracsEnv id') =
        foldEnvFrac Ω₁.env loanFracsEnv := by
      refine foldEnvFrac_congr fun id' w' hg' => ?_
      have hg'_s : Ω₁ id' = some w' := hg'
      have hne : id' ≠ .unnamed u_src := fun heq => by
        subst heq; simp [Ω₁, LLBCSharp.State.erase_apply] at hg'_s
      simp [hne]
    rw [hcongr, ← hfl_u]
    dsimp only [Ω₁, LLBCSharp.State.erase]
    rw [← foldEnvFrac_delete loanFracsEnv hget]
  have hft : FracMap.add f_pool (FracMap.add (foldEnvFrac Ω₂.env fracsEnv') (foldAbsFrac Ω₂.abs fracsAbsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) := by
    rw [hfe]; rfl
  isplitl []
  · ipureintro
    refine ⟨hnoTmp, hnd, hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hcls ℓ).mp hc),
      fun ℓ hex => by rw [hft, hfle]; exact hshr_e ℓ ((henv_iff _).mp hex),
      fun ℓ A hA hc => by rw [hft]; exact hshr_a ℓ A hA hc,
      fun ℓ q hq => ⟨(hcbr ℓ).mpr (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hcls ℓ).mp hc), by rw [hft]; exact (hqt ℓ q hq).2.2⟩,
      fun ℓ hs => by rw [hft] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => hval ℓ v_shr ((hfind ℓ).symm.trans hf),
      hagree.congr_state (fun ℓ _ _ => hfind ℓ) (fun ℓ _ => hfind ℓ),
      fun ℓ ℓ_pl hLe => ⟨(hcl ℓ).mpr (hL_ext ℓ ℓ_pl hLe).1,
        fun hc => (hL_ext ℓ ℓ_pl hLe).2.1 ((hcls ℓ).mp hc),
        fun hc => (hL_ext ℓ ℓ_pl hLe).2.2.1 ((hclm ℓ).mp hc),
        (hL_ext ℓ ℓ_pl hLe).2.2.2⟩,
      hS_ext⟩
  isplitl []; · iexact Hinv
  have h_env_eq : ((Ω.erase (.unnamed u_src)).set (.var x) v).env =
      Iris.Std.PartialMap.insert (M := LLBCSharp.StateF)
        (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.unnamed u_src)) (.var x) v := rfl
  have h_abs_eq : ((Ω.erase (.unnamed u_src)).set (.var x) v).abs = Ω.abs := rfl
  have hx_del : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.unnamed u_src)) (.var x) = none := hx₁
  rw [h_env_eq, h_abs_eq]
  isplitl [Henv_del Hbi Hv_lf]
  · iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hx_del).2
    isplitl [Hbi Hv_lf]
    · dsimp only [OwnIdEntry]
      unfold OwnVarEntry
      simp only [beq_self_eq_true, ↓reduceIte]
      iexists bi, v_llbc, hv
      isplitl []; · ipureintro; exact ⟨rfl, hρ_x⟩
      iframe Hbi Hv_lf
    · iapply (BI.BigSepM.bigSepM_mono
        (m := Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.unnamed u_src))
        fun {id' w'} hg' => by
        have hg'_s : Ω₁ id' = some w' := hg'
        have hne_u : id' ≠ .unnamed u_src := fun heq => by
          subst heq; simp [Ω₁, LLBCSharp.State.erase_apply] at hg'_s
        have hne_x : id' ≠ .var x := fun heq => by rw [heq, hx₁] at hg'_s; cases hg'_s
        have h1 : OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' w' ⊢
            OwnIdEntry L S ρ uMap' bMap fracsEnv loanFracsEnv id' w' :=
          OwnIdEntry.congr_uMap fun u' heq => by
            subst heq; have hnu : u' ≠ u_src := fun h => hne_u (congrArg _ h)
            dsimp only [uMap']; simp [hnu]
        have h2 : OwnIdEntry (GF := GF) L S ρ uMap' bMap fracsEnv loanFracsEnv id' w' ⊢
            OwnIdEntry L S ρ uMap' bMap' fracsEnv loanFracsEnv id' w' :=
          OwnIdEntry.congr_bMap fun x' heq => by
            subst heq; have hnx : x' ≠ x := fun h => hne_x (congrArg _ h)
            dsimp only [bMap']; simp [hnx]
        have h3 : OwnIdEntry (GF := GF) L S ρ uMap' bMap' fracsEnv loanFracsEnv id' w' ⊢
            OwnIdEntry L S ρ uMap' bMap' fracsEnv' loanFracsEnv' id' w' :=
          OwnIdEntry.congr_frac
            (by dsimp only [fracsEnv']; simp [hne_x, hne_u])
            (by dsimp only [loanFracsEnv']; simp [hne_x, hne_u])
        exact (h1.trans h2).trans h3) $$ Henv_del
  · iframe Habs Hpool

theorem OwnStateWith.unregister_block {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hget : Ω (.var x) = some v)
    (hu : Ω.UniqueLoanShr)
    (hnolb : v.hasNoLoansOrBorrows = Bool.true) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnVarEntry L S ρ bMap FracMap.empty FracMap.empty x v ∗
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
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
  unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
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
    · have hv_eq : OwnValLoanFrac (GF := GF) L S ρ (fracsEnv (.var x)) (loanFracsEnv (.var x)) v v_llbc hv ⊢
          OwnValLoanFrac L S ρ FracMap.empty FracMap.empty v v_llbc hv := by
        rw [hfb, hfl]
      iapply hv_eq $$ Hv
  isplitl []
  · ipureintro
    refine ⟨hnoTmp, hnd, hls, hcov,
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
  isplitl []; · iexact Hinv
  dsimp only [Ω', LLBCSharp.State.erase]
  iframe Henv_del Habs Hpool

theorem OwnStateWith.qTargets_none_of_not_containsBorrowShrRes {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {ℓ : LLBCSharp.Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢ ⌜qTargets ℓ = none⌝ := by
  unfold OwnStateWith
  iintro ⟨⟨_, _, _, _, _, _, _, %hqt, _, _, _, _, _⟩, _, _, _, _⟩
  ipureintro
  cases h : qTargets ℓ with
  | none => rfl
  | some q => exact False.elim (hno (hqt ℓ q h).1)

theorem OwnStateWith.qTargets_none_of_freshLoan {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {ℓ : LLBCSharp.Loan}
    (hfresh : Ω.FreshLoan ℓ) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢ ⌜qTargets ℓ = none⌝ :=
  OwnStateWith.qTargets_none_of_not_containsBorrowShrRes fun hc =>
    hfresh (containsLoan_of_containsBorrowShrRes_state hc)

theorem OwnStateWith.pool_isPos_of_containsLoanShr {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {ℓ : LLBCSharp.Loan}
    (hcs : Ω.containsLoanShr ℓ) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢ ⌜optFracIsPos (f_pool ℓ)⌝ := by
  unfold OwnStateWith
  iintro ⟨⟨_, _, _, _, %hpool_res, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  ipureintro; exact hpool_res ℓ hcs

theorem OwnStateWith.pool_isSome_of_containsLoanShr {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {ℓ : LLBCSharp.Loan}
    (hcs : Ω.containsLoanShr ℓ) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢ ⌜(f_pool ℓ).isSome = Bool.true⌝ := by
  unfold OwnStateWith
  iintro ⟨⟨_, _, _, _, %hpool_res, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  ipureintro; exact (hpool_res ℓ hcs).isSome

theorem OwnStateWith.valMatchesLLBC_of_findSharedLoanVal? {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {ℓ : LLBCSharp.Loan} {v_shr : LLBCSharp.Val}
    (hf : Ω.findSharedLoanVal? ℓ = some v_shr) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBC L S ρ v_shr u_pl hv_s⌝ := by
  unfold OwnStateWith
  iintro ⟨⟨_, _, _, _, _, _, _, _, _, %hval, _, _, _⟩, _, _, _, _⟩
  ipureintro; exact hval ℓ v_shr hf

end StateLemmas

end StateModel

end LeanDev.LLBCSharp.IrisWP
