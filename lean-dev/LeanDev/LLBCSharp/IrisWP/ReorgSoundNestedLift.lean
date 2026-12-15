import LeanDev.LLBCSharp.IrisWP.OwnStateNested
import LeanDev.LLBCSharp.IrisWP.StaticRegionsWFExt
import LeanDev.LLBCSharp.IrisWP.OwnStateProj
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts
import LeanDev.LLBCSharp.IrisWP.ITreeSemRules
import LeanDev.LLBCSharp.IrisWP.ReorgSoundProj
import LeanDev.LLBCSharp.IrisWP.ReorgSoundExpand
import LeanDev.LLBCSharp.IrisWP.ReorgSound
import LeanDev.LLBCSharp.StateWF.NestedWF
import LeanDev.LLBCSharp.StateWF.SemanticsLoanShr

/-!
# Stage 1b Nested Lifting of Shared-Rebalancing & Non-Nested `ReorgITreeM` Rules (`ReorgSoundNestedLift`)

Companion module to `OwnStateNested` providing:
1. Shared-rebalancing and symbol-transport lemmas directly on `OwnAbsEntryNested` / `OwnAbsListNested`:
   - `OwnAbsEntryNested.deposit_req_to_rawHeld`
   - `OwnAbsEntryNested.precompose_req_ag` / `OwnAbsEntryNested.precompose_req`
   - `OwnAbsEntryNested.carve_subloan_from_pool`
   - `OwnAbsEntryNested.of_shareSymRel` / `OwnAbsListNested.of_shareSymRel`
   - `OwnAbsEntryNested.of_unshareSymRel` / `OwnAbsListNested.of_unshareSymRel`
   plus `OwnAbsListNested` list-focus/update helpers (`focus_abs`, `updateAbsVals`, `congr_fracs`, `pushAbs`).
2. Soundness of the 7 non-nested `ReorgITreeM` constructors directly over `OwnStateNested`:
   - `reorg_expandPair_nested_sound`
   - `reorg_endMutBorrow_env_nested_sound`
   - `reorg_endMutBorrow_abs_nested_sound`
   - `reorg_expandSymPair_nested_sound`
   - `reorg_expandSymRefMut_nested_sound`
   - `reorg_expandSymRef_nested_sound`
   - `reorg_endAbstraction_nested_base_sound`
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: `OwnAbsEntryNested` / `OwnAbsListNested` Rebalancing & Symbol Transport -/

section NestedAbsTransport

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem loansMutData_eq_map (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  rw [List.map_flatMap]; congr 1; funext v
  induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, *]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem borrowsMutData_eq_map (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  rw [List.map_flatMap]; congr 1; funext v
  induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, *]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absSlotMeta_eq_of_meta {edgeChildTys : AbsId → AbsId → List DataTy}
    {A A' : RegionAbs}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hprojs : A'.projs = A.projs)
    (hwaits : A'.waitsOn = A.waitsOn) :
    A'.numLoansMut = A.numLoansMut ∧
    A'.numBorrowsMut = A.numBorrowsMut ∧
    A'.numInSlots = A.numInSlots ∧
    A'.numOutSlots = A.numOutSlots ∧
    A'.projLoansData = A.projLoansData ∧
    A'.pendingProjLoansData = A.pendingProjLoansData ∧
    A'.allInSlotData edgeChildTys = A.allInSlotData edgeChildTys ∧
    A'.allOutSlotData = A.allOutSlotData := by
  have hnlm : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', hmut, regionAbsLoanMutTys_length A]
  have hnbm : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor, regionAbsBorrowMutTys_length A]
  have hnin : A'.numInSlots = A.numInSlots := by
    simp [RegionAbs.numInSlots_eq, hnlm, hprojs]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp [RegionAbs.numOutSlots_eq, hnbm, hprojs]
  have hpjl : A'.projLoansData = A.projLoansData := by
    simp [RegionAbs.projLoansData, hprojs]
  have hppl : A'.pendingProjLoansData = A.pendingProjLoansData := by
    simp [RegionAbs.pendingProjLoansData, hprojs]
  have hin : A'.allInSlotData edgeChildTys = A.allInSlotData edgeChildTys := by
    have hlm_d : A'.loansMutData = A.loansMutData := by
      rw [loansMutData_eq_map A', loansMutData_eq_map A, hmut]
    simp [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.projLoansData,
      RegionAbs.pendingProjLoansData, RegionAbs.childOutSlotData, hid, hlm_d, hprojs, hwaits]
  have hout : A'.allOutSlotData = A.allOutSlotData := by
    have hbm_d : A'.borrowsMutData = A.borrowsMutData := by
      rw [borrowsMutData_eq_map A', borrowsMutData_eq_map A, hbor]
    simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.projBorrowsData,
      RegionAbs.pendingProjBorrowsData, hbm_d, hprojs]
  exact ⟨hnlm, hnbm, hnin, hnout, hpjl, hppl, hin, hout⟩

theorem InterpAbsNested.congr_abs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ctx : NestedResCtx GF}
    {A A' : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ)
    (hprojs : A'.projs = A.projs := by rfl)
    (hwaits : A'.waitsOn = A.waitsOn := by rfl)
    (hnoPure : A'.noPureShr = A.noPureShr := by rfl) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S S_sym ctx A' v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn := by
  obtain ⟨hnlm, hnbm, hnin, hnout, hpjl, hppl, hin, hout⟩ :=
    absSlotMeta_eq_of_meta (edgeChildTys := ctx.edgeChildTys) hid hmut hbor hprojs hwaits
  dsimp only [InterpAbsNested]
  rw [hid, hmut, hbor, hprojs, hwaits, hnoPure, hnlm, hnbm, hnin, hnout, hpjl, hppl, hin, hout]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; intro ℓ; rw [hbshr, hfout]
  iexact Hboth

theorem OwnAbsEntryNested.congr_abs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A A' : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A'.containsLoanShr ℓ = Bool.true)
    (hprojs : A'.projs = A.projs := by rfl)
    (hwaits : A'.waitsOn = A.waitsOn := by rfl)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ → NestedShrTriple A.vals ℓ_s p ℓ := by
      intro _ _ _ h; exact h)
    (hnoPure : A'.noPureShr = A.noPureShr := by rfl)
    (hregions : A'.regions = A.regions := by rfl)
    (hstaticWF : A.isStatic = Bool.true → RegionAbs.staticWFExt A = Bool.true →
      RegionAbs.staticWFExt A' = Bool.true := by
      intro hs hwf; first | (have : A' = A := by rfl; rwa [this]) | exact Bool.noConfusion hs | assumption) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  have hisStatic : A'.isStatic = A.isStatic := by simp [LLBCSharp.RegionAbs.isStatic, hregions]
  dsimp only [OwnAbsEntryNested]
  rw [hisStatic]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hlook, _, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinter⟩
    isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []
    · ipureintro; rw [hid, hwaits]; exact ⟨hlook, hlshr, hdisj, hex⟩
    iframe Hraw Hpsh Hpmh Hres
    iapply (InterpAbsNested.congr_abs hid hmut hbor hbshr hprojs hwaits hnoPure) $$ Hinter
  · iintro ⟨#Hag, %v_back, %hlook, %hq, %hf, %hwf, %heo, %hei, %heso, %hesi⟩
    isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ Hag
    iexists v_back
    ipureintro
    exact ⟨hid ▸ hlook, hq, hf, hstaticWF hs hwf, heo, hei, heso, hesi⟩

theorem OwnAbsEntryNested.extract_dom {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ∗
      ⌜(∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
       (∀ ℓ, (f_out ℓ).isSome = A.containsTopBorrowShrRes ℓ)⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨_, %hq, _, _⟩, _, _, _, _, ⟨%hfout, _⟩⟩
    ipureintro; exact ⟨hq, hfout⟩
  · iintro ⟨_, %v_back, _, %hq, %hf, %hwf, _⟩
    ipureintro
    refine ⟨fun ℓ hsome => by simp [hq ℓ] at hsome, fun ℓ => ?_⟩
    rw [hf ℓ]
    have hv_ok := ((RegionAbs.staticWFExt_iff A).mp hwf).2.2.2.2
    have hfalse : A.containsTopBorrowShrRes ℓ = Bool.false := by
      simp only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, List.any_eq_false]
      intro v hv
      have hst := hv_ok v hv
      cases v <;> simp [LLBCSharp.Val.isStaticAbsVal] at hst <;> simp [LLBCSharp.Val.containsTopBorrowShrRes]
    rw [hfalse]; rfl

theorem OwnAbsListNested.congr_fracs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsReq' fracsOut fracsOut' : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hreq : ∀ A ∈ abs, fracsReq' A.absId = fracsReq A.absId)
    (hout : ∀ A ∈ abs, fracsOut' A.absId = fracsOut A.absId) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq' fracsOut' abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  have hmem := List.mem_of_getElem? hget
  rw [hreq A hmem, hout A hmem]

theorem OwnAbsListNested.pushAbs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    (abs : List RegionAbs) (A : RegionAbs)
    (extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF)) := fun _ => [])
    (extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF) := fun _ => []) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut (abs ++ [A])
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊣⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
        (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) := by
  dsimp only [OwnAbsListNested]
  exact (BI.BigSepL.bigSepL_append).trans
    (BI.sep_congr_right (BI.BigSepL.bigSepL_cons.trans BI.sep_emp))

theorem OwnAbsListNested.focus_abs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hnodup : (abs.map RegionAbs.absId).Nodup)
    (hmem : A ∈ abs) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊣⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
        (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut
        (abs.filter (fun B => B.absId != A.absId)) extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  induction abs with
  | nil => cases hmem
  | cons B rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, hnodup_rest⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · have hfilt : rest.filter (fun C => C.absId != A.absId) = rest :=
        List.filter_eq_self.mpr fun C hC =>
          bne_iff_ne.mpr fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
      dsimp only [OwnAbsListNested]
      rw [List.filter_cons, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hfilt]
      exact .rfl
    · have hne : B.absId ≠ A.absId := fun heq =>
        hnot (List.mem_map.mpr ⟨A, hmem_rest, heq.symm⟩)
      dsimp only [OwnAbsListNested] at ih ⊢
      rw [List.filter_cons]
      simp only [bne_iff_ne.mpr hne, ↓reduceIte]
      exact (BI.sep_congr_right (ih hnodup_rest hmem_rest)).trans BI.sep_left_comm

theorem OwnAbsListNested.updateAbsVals {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs} {vals' : List Val}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hnodup : (abs.map RegionAbs.absId).Nodup)
    (hmem : A ∈ abs) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut
        (abs.map (fun B => if B.absId == A.absId then { B with vals := vals' } else B))
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊣⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId)
        { A with vals := vals' }
        (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut
        (abs.filter (fun B => B.absId != A.absId)) extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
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
      dsimp only [OwnAbsListNested]
      rw [List.map_cons, List.filter_cons, beq_self_eq_true, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hmap, hfilt]
      exact .rfl
    · have hne : B.absId ≠ A.absId := fun heq =>
        hnot (List.mem_map.mpr ⟨A, hmem_rest, heq.symm⟩)
      dsimp only [OwnAbsListNested] at ih ⊢
      rw [List.map_cons, List.filter_cons]
      simp only [beq_false_of_ne hne, bne_iff_ne.mpr hne, ↓reduceIte]
      exact (BI.sep_congr_right (ih hnodup_rest hmem_rest)).trans BI.sep_left_comm

theorem InterpAbsNested.move_req_to_rawHeld {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ctx : NestedResCtx GF}
    {A A' : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    {ℓ : Loan} {q : ShrFrac} {u_pl : LLBC.Val} {hv_s : DataVal}
    (hS : S ℓ = some (u_pl, hv_s))
    (hqℓ : q_req ℓ = some q)
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ', A'.containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ')
    (hprojs : A'.projs = A.projs := by rfl)
    (hwaits : A'.waitsOn = A.waitsOn := by rfl)
    (hnoPure : A'.noPureShr = A.noPureShr := by rfl) :
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then none else q_req ℓ'
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S S_sym ctx A' v_back q_req' ((L ℓ, q, u_pl) :: rawHeld) appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn := by
  intro q_req'
  have hadd : q_req = FracMap.add (FracMap.single ℓ q) q_req' := by
    funext ℓ'; by_cases h : ℓ' = ℓ
    · subst h; simp [q_req', hqℓ, optQpAdd]
    · simp [q_req', h]
  iintro Hinterp
  ihave Hinterp' := InterpAbsNested.congr_abs (GF := GF) hid hmut hbor hbshr hprojs hwaits hnoPure $$ Hinterp
  dsimp only [InterpAbsNested]
  icases Hinterp' with ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  have hmerge_step : ∀ (ls_in' : List Loan),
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
        (by simp : ([ℓ] : List Loan).Nodup) hnodup
        (fun ℓ' hs => by simp only [FracMap.isSome_single, beq_iff_eq] at hs; subst hs; exact List.mem_cons_self)
        (fun ℓ' hs => by simp only [FracMap.isSome_single, beq_iff_eq] at hs; subst hs; exact List.mem_cons_self)).1
    have Hrest : shrTokBag (GF := GF) γt L S q_req' ls_in' ⊢
        shrTokBag γt L S q_req' (ℓ :: ls_in'.erase ℓ) :=
      (shrTokBag_relist (L := L) (S := S) (f := q_req') hnodup' hnodup hcov'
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
    · rw [hadd]; iapply Hadd_tok; isplitl [Hs1]; · iexact Hs1
      · iexact Hs2
    isplitl []; · ipureintro; exact ⟨hnodup, hcov⟩
    iframe Hshr Hraw
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in' ⟨%hnodup', %hcov'⟩ Hshr' Hraw' Hpsh Hpsi Hpend_s Hch_s HexShr_in
    icases (hmerge_step ls_in' hnodup' hcov') $$ [Hshr' Hraw'] with ⟨%hnc, Hshr, Hraw⟩
    · iframe Hshr' Hraw'
    iapply Hrel $$ %hp %(ℓ :: ls_in'.erase ℓ) %hnc Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShr_in
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in' ⟨%hlen, %hnodup', %hcov'⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShr_in Hshr' Hraw' Hpsh Hpsi
    icases (hmerge_step ls_in' hnodup' hcov') $$ [Hshr' Hraw'] with ⟨%hnc, Hshr, Hraw⟩
    · iframe Hshr' Hraw'
    iapply Hfun $$ %allIns %nestedIns %Φ_fail %Ψ %(ℓ :: ls_in'.erase ℓ) %⟨hlen, hnc.1, hnc.2⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShr_in Hshr Hraw Hpsh Hpsi

theorem OwnAbsEntryNested.move_req_to_rawHeld {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A A' : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    {ℓ : Loan} {q : ShrFrac}
    (hqℓ : q_req ℓ = some q)
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ', A'.containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ')
    (hlshr : ∀ ℓ', ℓ' ≠ ℓ → A.containsLoanShr ℓ' = Bool.true → A'.containsLoanShr ℓ' = Bool.true)
    (hprojs : A'.projs = A.projs := by rfl)
    (hwaits : A'.waitsOn = A.waitsOn := by rfl)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ → NestedShrTriple A.vals ℓ_s p ℓ := by
      intro _ _ _ h; exact h)
    (hnoPure : A'.noPureShr = A.noPureShr := by rfl)
    (hregions : A'.regions = A.regions := by rfl) :
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then none else q_req ℓ'
    optShrTok (GF := GF) γt L S ℓ (some q) -∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn -∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req' f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  intro q_req'
  have hisStatic : A'.isStatic = A.isStatic := by simp [LLBCSharp.RegionAbs.isStatic, hregions]
  dsimp only [optShrTok, OwnAbsEntryNested]
  rw [hisStatic]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨%a_pl, %u_pl, %hv_s, %hS, Hshr, #Haddr⟩
      ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
        ⟨%hlook, %hq, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
    isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ Hag
    iexists v_back, ((L ℓ, q, u_pl) :: rawHeld), appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []
    · ipureintro; refine ⟨by rw [hid]; exact hlook, fun ℓ' hs => ?_, by rw [hid, hwaits]; exact hdisj, by rw [hwaits]; exact hex⟩
      by_cases hne : ℓ' = ℓ
      · subst hne; simp [q_req'] at hs
      · exact hlshr ℓ' hne (hq ℓ' (by simpa [q_req', hne] using hs))
    isplitl [Hshr Haddr Hraw]
    · dsimp only [rawShrTokBag, rawShrTok]
      isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
      · iexact Hraw
    iframe Hpsh Hpmh Hres
    iapply (InterpAbsNested.move_req_to_rawHeld (GF := GF) hS hqℓ hid hmut hbor hbshr hprojs hwaits hnoPure) $$ Hinterp
  · iintro _ ⟨_, %v_back, _, %hq, _⟩
    exfalso; rw [hq ℓ] at hqℓ; cases hqℓ

theorem OwnAbsEntryNested.deposit_req_to_rawHeld {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A A' : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (ℓ : Loan)
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ', A'.containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ')
    (hlshr : ∀ ℓ', ℓ' ≠ ℓ → A.containsLoanShr ℓ' = Bool.true → A'.containsLoanShr ℓ' = Bool.true)
    (hprojs : A'.projs = A.projs := by rfl)
    (hwaits : A'.waitsOn = A.waitsOn := by rfl)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ → NestedShrTriple A.vals ℓ_s p ℓ := by
      intro _ _ _ h; exact h)
    (hnoPure : A'.noPureShr = A.noPureShr := by rfl)
    (hregions : A'.regions = A.regions := by rfl)
    (hstaticWF : A.isStatic = Bool.true → RegionAbs.staticWFExt A = Bool.true →
      RegionAbs.staticWFExt A' = Bool.true := by
      intro hs hwf; first | (have : A' = A := by rfl; rwa [this]) | exact Bool.noConfusion hs | assumption) :
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then none else q_req ℓ'
    optShrTok (GF := GF) γt L S ℓ (q_req ℓ) -∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn -∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req' f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  intro q_req'
  cases hqℓ : q_req ℓ with
  | some q =>
    exact OwnAbsEntryNested.move_req_to_rawHeld hqℓ hid hmut hbor hbshr hlshr hprojs hwaits htrip hnoPure hregions
  | none =>
    have hfeq : q_req' = q_req := by
      funext ℓ'; by_cases h : ℓ' = ℓ <;> simp [q_req', hqℓ, h]
    rw [hfeq]
    iintro _ HA
    icases OwnAbsEntryNested.extract_dom $$ HA with ⟨HA, ⟨%hq, _⟩⟩
    iapply (OwnAbsEntryNested.congr_abs hid hmut hbor hbshr (fun ℓ' hs =>
      hlshr ℓ' (fun heq => by subst heq; simp [hqℓ] at hs) (hq ℓ' hs)) hprojs hwaits htrip hnoPure
      hregions hstaticWF) $$ HA

theorem InterpAbsNested.precompose_req {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ctx : NestedResCtx GF}
    {A A' : RegionAbs} {v_back : BackClosure Eff}
    {q_req q_req' : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ)
    (hprojs : A'.projs = A.projs := by rfl)
    (hwaits : A'.waitsOn = A.waitsOn := by rfl)
    (hL_mut : ∀ p ∈ regionAbsLoanMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_bor : ∀ p ∈ regionAbsBorrowMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_out : ∀ ℓ, A.containsTopBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ := by intros; rfl)
    (hS_out : ∀ ℓ, A.containsTopBorrowShrRes ℓ = Bool.true → S' ℓ = S ℓ := by intros; rfl)
    (hnoPure : A'.noPureShr = A.noPureShr := by rfl) :
    (∀ ls_in',
      ⌜ls_in'.Nodup ∧ ∀ ℓ, (q_req' ℓ).isSome = Bool.true → ℓ ∈ ls_in'⌝ -∗
      shrTokBag (GF := GF) γt L' S' q_req' ls_in' ={M}=∗
        ∃ ls_in,
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ ∗
          shrTokBag γt L S q_req ls_in) -∗
    InterpAbsNested γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
      projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn -∗
    InterpAbsNested γt M L' S' S_sym ctx A' v_back q_req' rawHeld appliedTable
      projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn := by
  obtain ⟨hnlm, hnbm, hnin, hnout, hpjl, hppl, hin, hout⟩ :=
    absSlotMeta_eq_of_meta (edgeChildTys := ctx.edgeChildTys) hid hmut hbor hprojs hwaits
  dsimp only [InterpAbsNested]
  rw [hid, hmut, hbor, hprojs, hwaits, hnoPure, hnlm, hnbm, hnin, hnout, hpjl, hppl, hin, hout]
  iintro Hpre ⟨%hfout, Hboth⟩
  isplitl []
  · ipureintro; exact fun ℓ => by rw [hfout, hbshr]
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in' ⟨%hnd', %hcov'⟩ Hshr' Hraw Hpsh Hpsi Hpend_s Hch_s HexShr_in
    ihave Hpre_step := Hpre $$ %ls_in' %⟨hnd', hcov'⟩ Hshr'
    imod Hpre_step with ⟨%ls_in, ⟨%hnd, %hcov⟩, Hshr⟩
    imod Hrel $$ %hp %ls_in %⟨hnd, hcov⟩ Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShr_in with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShr_out⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    have Hshr_out_L : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome => (hL_out ℓ (by rw [← hfout]; exact hsome)).symm
    have Hshr_out_S : shrTokBag (GF := GF) γt L' S f_out ls_out ⊢ shrTokBag γt L' S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome => (hS_out ℓ (by rw [← hfout]; exact hsome)).symm
    iframe Hpso Hpend_so Hch_so HexShr_out
    iapply Hshr_out_S; iapply Hshr_out_L $$ Hshr_out
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in' ⟨%hlen, %hnd', %hcov'⟩
      Hwp Hmut' Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShr_in Hshr' Hraw Hpsh Hpsi
    have Hmut_c :
        absMutLoanInputsNested (GF := GF) γt L' (regionAbsLoanMutTys A)
          (allIns.take A.numLoansMut) nestedIns ⊢
        absMutLoanInputsNested γt L (regionAbsLoanMutTys A)
          (allIns.take A.numLoansMut) nestedIns :=
      absMutLoanInputsNested_congr_loanMap fun p hp => (hL_mut p hp).symm
    ihave Hmut := Hmut_c $$ Hmut'
    ihave Hpre_step := Hpre $$ %ls_in' %⟨hnd', hcov'⟩ Hshr'
    imod Hpre_step with ⟨%ls_in, ⟨%hnd, %hcov⟩, Hshr⟩
    ihave Hvs_step := Hfun $$ %allIns %nestedIns %Φ_fail %Ψ %ls_in %⟨hlen, hnd, hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShr_in Hshr Hraw Hpsh Hpsi
    imod Hvs_step with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hout, Hpout, Hpend_out, HresLoan, Hrem, Hch_so, Hshr_out, Hpso, Hextra, HexShr_out⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    have Hout_c :
        absMutBorrowOutputsNested (GF := GF) γt L ctx (regionAbsBorrowMutTys A)
          ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) ⊢
        absMutBorrowOutputsNested γt L' ctx (regionAbsBorrowMutTys A)
          ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) :=
      absMutBorrowOutputsNested_congr_loanMap hL_bor
    have Hshr_out_L : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome => (hL_out ℓ (by rw [← hfout]; exact hsome)).symm
    have Hshr_out_S : shrTokBag (GF := GF) γt L' S f_out ls_out ⊢ shrTokBag γt L' S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome => (hS_out ℓ (by rw [← hfout]; exact hsome)).symm
    iframe HΨ Hpout Hpend_out HresLoan Hrem Hch_so Hpso Hextra HexShr_out
    isplitl [Hout]; · iapply Hout_c $$ Hout
    · iapply Hshr_out_S; iapply Hshr_out_L $$ Hshr_out

theorem OwnAbsEntryNested.precompose_req_ag {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req q_req' f_out : FracMap} {A A' : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, (q_req' ℓ).isSome = Bool.true → A'.containsLoanShr ℓ = Bool.true)
    (hprojs : A'.projs = A.projs := by rfl)
    (hwaits : A'.waitsOn = A.waitsOn := by rfl)
    (hL_mut : ∀ p ∈ regionAbsLoanMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_bor : ∀ p ∈ regionAbsBorrowMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_out : ∀ ℓ, A.containsTopBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ := by intros; rfl)
    (hS_out : ∀ ℓ, A.containsTopBorrowShrRes ℓ = Bool.true → S' ℓ = S ℓ := by intros; rfl)
    (hnoPure : A'.noPureShr = A.noPureShr := by rfl)
    (hregions : A'.regions = A.regions := by rfl)
    (hstatic : A.isStatic = Bool.true →
      RegionAbs.staticWFExt A' = Bool.true ∧ ((∀ ℓ, q_req ℓ = none) → ∀ ℓ, q_req' ℓ = none) := by
      intro hs; exfalso; first | exact Bool.noConfusion hs | simp_all) :
    (∀ ls_in',
      ⌜ls_in'.Nodup ∧ ∀ ℓ, (q_req' ℓ).isSome = Bool.true → ℓ ∈ ls_in'⌝ -∗
      shrTokBag (GF := GF) γt L' S' q_req' ls_in' ={M}=∗
        ∃ ls_in,
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ ∗
          shrTokBag γt L S q_req ls_in) -∗
    (TriplesAddrAgree L S (NestedShrTriple A.vals) -∗ TriplesAddrAgree L' S' (NestedShrTriple A'.vals)) -∗
    OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn -∗
    OwnAbsEntryNested γt M L' S' S_sym ρ ctx q_req' f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  have hisStatic : A'.isStatic = A.isStatic := by simp [LLBCSharp.RegionAbs.isStatic, hregions]
  dsimp only [OwnAbsEntryNested]
  rw [hisStatic]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro Hpre Hag_tr ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hlook, _, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
    isplitl [Hag_tr]; · iapply Hag_tr $$ Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []
    · ipureintro; rw [hid, hwaits]; exact ⟨hlook, hlshr, hdisj, hex⟩
    iframe Hraw Hpsh Hpmh Hres
    iapply (InterpAbsNested.precompose_req hid hmut hbor hbshr hprojs hwaits hL_mut hL_bor hL_out hS_out hnoPure) $$
      Hpre Hinterp
  · iintro _Hpre Hag_tr ⟨#Hag, %v_back, %hlook, %hq, %hf, _hwf, %heo, %hei, %heso, %hesi⟩
    obtain ⟨hwf', hq'⟩ := hstatic hs
    isplitl [Hag_tr]; · iapply Hag_tr $$ Hag
    iexists v_back
    ipureintro
    exact ⟨hid ▸ hlook, hq' hq, hf, hwf', heo, hei, heso, hesi⟩

theorem OwnAbsEntryNested.precompose_req {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req q_req' f_out : FracMap} {A A' : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, (q_req' ℓ).isSome = Bool.true → A'.containsLoanShr ℓ = Bool.true)
    (hprojs : A'.projs = A.projs := by rfl)
    (hwaits : A'.waitsOn = A.waitsOn := by rfl)
    (hL_mut : ∀ p ∈ regionAbsLoanMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_bor : ∀ p ∈ regionAbsBorrowMutTys A, L' p.1 = L p.1 := by intros; rfl)
    (hL_out : ∀ ℓ, A.containsTopBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ := by intros; rfl)
    (hS_out : ∀ ℓ, A.containsTopBorrowShrRes ℓ = Bool.true → S' ℓ = S ℓ := by intros; rfl)
    (htrip : ∀ ℓ_s p ℓ, NestedShrTriple A'.vals ℓ_s p ℓ →
      ∃ ℓ_s₀ ℓ₀, NestedShrTriple A.vals ℓ_s₀ p ℓ₀ ∧ L' ℓ_s = L ℓ_s₀ ∧ L' ℓ = L ℓ₀ ∧ S' ℓ_s = S ℓ_s₀ := by
      intro ℓ_s p ℓ h; exact ⟨ℓ_s, ℓ, h, rfl, rfl, rfl⟩)
    (hnoPure : A'.noPureShr = A.noPureShr := by rfl)
    (hregions : A'.regions = A.regions := by rfl)
    (hstatic : A.isStatic = Bool.true →
      RegionAbs.staticWFExt A' = Bool.true ∧ ((∀ ℓ, q_req ℓ = none) → ∀ ℓ, q_req' ℓ = none) := by
      intro hs; exfalso; first | exact Bool.noConfusion hs | simp_all) :
    (∀ ls_in',
      ⌜ls_in'.Nodup ∧ ∀ ℓ, (q_req' ℓ).isSome = Bool.true → ℓ ∈ ls_in'⌝ -∗
      shrTokBag (GF := GF) γt L' S' q_req' ls_in' ={M}=∗
        ∃ ls_in,
          ⌜ls_in.Nodup ∧ ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ ∗
          shrTokBag γt L S q_req ls_in) -∗
    OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn -∗
    OwnAbsEntryNested γt M L' S' S_sym ρ ctx q_req' f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  iintro Hpre HA
  ihave Htr : (TriplesAddrAgree (GF := GF) L S (NestedShrTriple A.vals) -∗
      TriplesAddrAgree L' S' (NestedShrTriple A'.vals)) $$ []
  · iintro #Hag; iapply (TriplesAddrAgree.transfer htrip) $$ Hag
  iapply (OwnAbsEntryNested.precompose_req_ag hid hmut hbor hbshr hlshr hprojs hwaits
    hL_mut hL_bor hL_out hS_out hnoPure hregions hstatic) $$ Hpre Htr HA

theorem OwnAbsEntryNested.carve_subloan_from_pool {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A A' : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    {ℓ_out ℓ_new : Loan} (q_use_out q_use_new : Option ShrFrac)
    (hne : ℓ_new ≠ ℓ_out)
    (hq_fresh : q_req ℓ_new = none)
    (hle : optQpLe q_use_out (q_req ℓ_out))
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ)
    (hlshr_other : ∀ ℓ, ℓ ≠ ℓ_new → A.containsLoanShr ℓ = Bool.true → A'.containsLoanShr ℓ = Bool.true)
    (hlshr_new : q_use_new.isSome = Bool.true → A'.containsLoanShr ℓ_new = Bool.true)
    (hL_old : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hS_old : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hprojs : A'.projs = A.projs := by rfl)
    (hwaits : A'.waitsOn = A.waitsOn := by rfl)
    (hnoPure : A'.noPureShr = A.noPureShr := by rfl)
    (hregions : A'.regions = A.regions := by rfl)
    (hstatic : A.isStatic = Bool.true → RegionAbs.staticWFExt A' = Bool.true ∧ q_use_new = none := by
      intro hs; exfalso; first | exact Bool.noConfusion hs | simp_all) :
    let q_req' : FracMap := FracMap.add
      (fun ℓ => if ℓ == ℓ_new then q_use_new else none)
      (FracMap.sub q_req (fun ℓ => if ℓ == ℓ_out then q_use_out else none))
    (optShrTok (GF := GF) γt L' S' ℓ_new q_use_new -∗ optShrTok γt L S ℓ_out q_use_out) -∗
    (TriplesAddrAgree L S (NestedShrTriple A.vals) -∗ TriplesAddrAgree L' S' (NestedShrTriple A'.vals)) -∗
    OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn -∗
    OwnAbsEntryNested γt M L' S' S_sym ρ ctx q_req' f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  intro q_req'
  have hq'_new : q_req' ℓ_new = q_use_new := by
    simp [q_req', hq_fresh, hne, optQpSub, optQpAdd_none_right]
  have hq'_out : q_req' ℓ_out = optQpSub (q_req ℓ_out) q_use_out := by
    simp [q_req', hne.symm]
  have hq'_other : ∀ ℓ, ℓ ≠ ℓ_new → ℓ ≠ ℓ_out → q_req' ℓ = q_req ℓ := fun ℓ h₁ h₂ => by
    simp [q_req', h₁, h₂, optQpSub]
  iintro Hwand Hag_tr HA
  icases OwnAbsEntryNested.extract_dom $$ HA with ⟨HA, ⟨%hq_dom, _⟩⟩
  have hlshr' : ∀ ℓ, (q_req' ℓ).isSome = Bool.true → A'.containsLoanShr ℓ = Bool.true := by
    intro ℓ hs
    by_cases h₁ : ℓ = ℓ_new
    · subst h₁; rw [hq'_new] at hs; exact hlshr_new hs
    · refine hlshr_other ℓ h₁ (hq_dom ℓ ?_)
      by_cases h₂ : ℓ = ℓ_out
      · subst h₂; rw [hq'_out] at hs
        cases hqℓ : q_req ℓ with
        | none => simp [hqℓ] at hs
        | some _ => rfl
      · rw [hq'_other ℓ h₁ h₂] at hs; exact hs
  have hstatic_req : A.isStatic = Bool.true →
      RegionAbs.staticWFExt A' = Bool.true ∧ ((∀ ℓ, q_req ℓ = none) → ∀ ℓ, q_req' ℓ = none) := by
    intro hs
    obtain ⟨hwf', hnew_none⟩ := hstatic hs
    refine ⟨hwf', fun hq ℓ => ?_⟩
    by_cases h₁ : ℓ = ℓ_new
    · subst h₁; rw [hq'_new, hnew_none]
    · by_cases h₂ : ℓ = ℓ_out
      · subst h₂; rw [hq'_out, hq ℓ]; simp [optQpSub]
      · rw [hq'_other ℓ h₁ h₂, hq ℓ]
  iapply (OwnAbsEntryNested.precompose_req_ag hid hmut hbor hbshr hlshr' hprojs hwaits
    (fun p hp => hL_old p.1 (mem_regionAbsLoanMutTys_containsLoan hp))
    (fun p hp => hL_old p.1 (mem_regionAbsBorrowMutTys_containsLoan hp))
    (fun ℓ hb => hL_old ℓ (regionAbs_containsLoan_of_containsTopBorrowShrRes hb))
    (fun ℓ hb => hS_old ℓ (regionAbs_containsLoan_of_containsTopBorrowShrRes hb))
    hnoPure hregions hstatic_req) $$ [Hwand] Hag_tr HA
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
    · subst h₂; rw [hq'_out] at hs
      cases hqℓ : q_req ℓ with
      | none => simp [hqℓ] at hs
      | some _ => rfl
    · rw [hq'_other ℓ h₁ h₂] at hs; exact hs
  have hcov_no_new : ∀ ℓ, (q_no_new ℓ).isSome = Bool.true → ℓ ∈ ls_in' := fun ℓ hs => by
    have h₁ : ℓ ≠ ℓ_new := fun heq => by subst heq; simp [q_no_new] at hs
    exact hcov_in' ℓ (by simpa [q_no_new, h₁] using hs)
  have hbag_L : shrTokBag (GF := GF) γt L' S' q_no_new ls_in' ⊢ shrTokBag γt L S q_no_new ls_in' := by
    refine (shrTokBag_congr_loanMap fun ℓ _ hs => ?_).trans (shrTokBag_congr_shrCtx fun ℓ _ hs => ?_)
    · exact hL_old ℓ (RegionAbs.containsLoan_of_containsLoanShr (hq_dom ℓ (hno_new_imp ℓ hs)))
    · exact hS_old ℓ (RegionAbs.containsLoan_of_containsLoanShr (hq_dom ℓ (hno_new_imp ℓ hs)))
  ihave Hbag_LS := hbag_L $$ Hbag_no_new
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
  · iapply hmerge_out; iframe Htok_out_use Htok_out_rem
  icases shrTokBag_deposit_opt γt L S (f := q_req) ℓ_out hnodup_in' (fun ℓ' hne_out hs => by
    have hne_new : ℓ' ≠ ℓ_new := fun heq => by subst heq; simp [hq_fresh] at hs
    exact hcov_in' ℓ' (by rw [hq'_other ℓ' hne_new hne_out]; exact hs)) $$
    [Htok_out_full Hbag_rest] with ⟨%hres_cov, Hbag_final⟩
  · iframe Htok_out_full Hbag_rest
  imodintro
  iexists _
  isplitl []; · ipureintro; exact hres_cov
  · iexact Hbag_final

section SymRelTransport

private theorem InterpAbsNested.of_symRel_core {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ctx : NestedResCtx GF}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hpsi : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢ absProjShrInputs γt S_sym A.projs)
    (hpso : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊢ absProjShrOutputs γt S_sym' A.projs)
    (hpmi : ∀ hvs, absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢
      absProjMutInputs γt S_sym A.projs hvs)
    (hpmo : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A.projs hvs ⊢
      absProjMutOutputs γt S_sym' A.projs hvs) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S S_sym' ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi' Hpend_s Hch_s HexShr_in
    ihave Hpsi0 := hpsi $$ Hpsi'
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi0 Hpend_s Hch_s HexShr_in with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShr_out⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out Hpend_so Hch_so HexShr_out
    iapply hpso $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in %hpre
      Hwp Hmut Hpmut' Hpend Hch Hch_s Hpm Hres HexIn HexShr_in Hshr Hraw Hpsh Hpsi'
    ihave Hpmut0 := hpmi ((allIns.drop A.numLoansMut).take A.projLoansData.length) $$ Hpmut'
    ihave Hpsi0 := hpsi $$ Hpsi'
    imod Hfun $$ %allIns %nestedIns %Φ_fail %Ψ %ls_in %hpre
      Hwp Hmut Hpmut0 Hpend Hch Hch_s Hpm Hres HexIn HexShr_in Hshr Hraw Hpsh Hpsi0 with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hch_so, Hshr_out, Hpso, Hextra, HexShr_out⟩
    imodintro; iexists allOuts, ls_out; isplitl []; · ipureintro; exact hout
    iframe HΨ Hpend_out HresLoan Hrem Hch_so Hshr_out Hextra HexShr_out
    isplitl [Hbm]
    · iexact Hbm
    isplitl [Hpout]
    · iapply (hpmo (((allOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut)) $$ Hpout
    · iapply hpso $$ Hpso

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProj_shareSymRel_lemmas {γt : LLBC.ThreadId} {v : Val}
    {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    (∀ ps, absProjShrInputs (GF := GF) γt S_sym ps ⊣⊢ absProjShrInputs γt S_sym' ps) ∧
    (∀ ps, absProjShrOutputs (GF := GF) γt S_sym ps ⊣⊢ absProjShrOutputs γt S_sym' ps) ∧
    (∀ ps hvs, absProjMutInputs (GF := GF) γt S_sym ps hvs ⊣⊢ absProjMutInputs γt S_sym' ps hvs) ∧
    (∀ ps hvs, absProjMutOutputs (GF := GF) γt S_sym ps hvs ⊣⊢ absProjMutOutputs γt S_sym' ps hvs) := by
  have hnone : ∀ σ, S_sym σ = none → S_sym' σ = none := fun σ h => by
    by_cases hc : valContainsOwnedSymB σ v = Bool.true
    · obtain ⟨_, _, _, h1, _⟩ := hrel.1 σ hc; rw [h1] at h; cases h
    · exact (hrel.2 σ (Bool.eq_false_iff.mpr hc)).trans h
  have hshr : ∀ σ τ R sr, S_sym σ = some sr →
      projShrAtom (GF := GF) γt S_sym σ τ R ⊣⊢ projShrAtom γt S_sym' σ τ R := by
    intro σ τ R sr hσ
    dsimp only [projShrAtom]
    obtain ⟨sr', hσ', _, heq⟩ := hrel.projResShr_equiv σ τ sr hσ
    rw [hσ, hσ']; exact heq
  have hmut : ∀ σ τ R hv sr, S_sym σ = some sr →
      projMutAtom (GF := GF) γt S_sym σ τ R hv ⊣⊢ projMutAtom γt S_sym' σ τ R hv := by
    intro σ τ R hv sr hσ
    dsimp only [projMutAtom]
    obtain ⟨sr', hσ', _, heq⟩ := hrel.projResMut_equiv σ τ sr hv hσ
    rw [hσ, hσ']; exact heq
  have hshr_a : ∀ σ τ R, projShrAtom (GF := GF) γt S_sym σ τ R ⊣⊢ projShrAtom γt S_sym' σ τ R := by
    intro σ τ R
    cases hσ : S_sym σ with
    | none => dsimp only [projShrAtom]; rw [hσ, hnone σ hσ]; exact .rfl
    | some sr => exact hshr σ τ R sr hσ
  have hmut_a : ∀ σ τ R hv, projMutAtom (GF := GF) γt S_sym σ τ R hv ⊣⊢ projMutAtom γt S_sym' σ τ R hv := by
    intro σ τ R hv
    cases hσ : S_sym σ with
    | none => dsimp only [projMutAtom]; rw [hσ, hnone σ hσ]; exact .rfl
    | some sr => exact hmut σ τ R hv sr hσ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ps; induction ps with
    | nil => exact .rfl
    | cons p ps ih => cases p <;> simp only [absProjShrInputs] <;> first | exact BI.sep_congr (hshr_a _ _ _) ih | exact ih
  · intro ps; induction ps with
    | nil => exact .rfl
    | cons p ps ih => cases p <;> simp only [absProjShrOutputs] <;> first | exact BI.sep_congr (hshr_a _ _ _) ih | exact ih
  · intro ps hvs; induction ps generalizing hvs with
    | nil => cases hvs <;> exact .rfl
    | cons p ps ih =>
      cases p with
      | projLoans σ τ R =>
        dsimp only [absProjMutInputs]
        cases giveBackDataTy? R τ with
        | none => exact ih hvs
        | some _ => cases hvs with
          | nil => exact .rfl
          | cons hv hvs' => exact BI.sep_congr (hmut_a σ τ R hv) (ih hvs')
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        exact ih hvs
  · intro ps hvs; induction ps generalizing hvs with
    | nil => cases hvs <;> exact .rfl
    | cons p ps ih =>
      cases p with
      | projBorrows σ τ R =>
        dsimp only [absProjMutOutputs]
        cases giveBackDataTy? R τ with
        | none => exact ih hvs
        | some _ => cases hvs with
          | nil => exact .rfl
          | cons hv hvs' => exact BI.sep_congr (hmut_a σ τ R hv) (ih hvs')
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        exact ih hvs

theorem OwnAbsEntryNested.of_shareSymRel {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ : SemEnv Eff} {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} {v : Val}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym' ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  obtain ⟨hsi, hso, hmi, hmo⟩ := absProj_shareSymRel_lemmas (γt := γt) hrel
  dsimp only [OwnAbsEntryNested]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      %hpure, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
    isplitl []; · iexact Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact hpure
    iframe Hraw Hpsh Hpmh Hres
    iapply (InterpAbsNested.of_symRel_core (hsi A.projs).2 (hso A.projs).1
      (fun hvs => (hmi A.projs hvs).2) (fun hvs => (hmo A.projs hvs).1)) $$ Hinterp
  · exact .rfl

theorem OwnAbsListNested.of_shareSymRel {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ : SemEnv Eff} {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)} {v : Val}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym' ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  refine BI.BigSepL.bigSepL_mono fun {_ A} _ => ?_
  exact OwnAbsEntryNested.of_shareSymRel hrel

theorem OwnAbsEntryNested.of_unshareSymRel {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ : SemEnv Eff} {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} {v : Val}
    (hrel : UnshareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym' ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      %hpure, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
    isplitl []; · iexact Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact hpure
    iframe Hraw Hpsh Hpmh Hres
    iapply (InterpAbsNested.of_symRel_core
      (absProjShrInputs_of_unshareSymRel hrel A.projs).2
      (absProjShrOutputs_of_unshareSymRel hrel A.projs).1
      (fun hvs => (absProjMutInputs_of_unshareSymRel hrel A.projs hvs).2)
      (fun hvs => (absProjMutOutputs_of_unshareSymRel hrel A.projs hvs).1)) $$ Hinterp
  · exact .rfl

theorem OwnAbsListNested.of_unshareSymRel {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ : SemEnv Eff} {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)} {v : Val}
    (hrel : UnshareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym' ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  refine BI.BigSepL.bigSepL_mono fun {_ A} _ => ?_
  exact OwnAbsEntryNested.of_unshareSymRel hrel

end SymRelTransport

end NestedAbsTransport

/-! ## Section 2: `NestedReorgBaseWF`, `OwnStateNestedFrameAt`, & Non-Nested `ReorgITreeM` Rules -/

section NestedReorgWF

/-- Combined pure reorganization invariant for Stage 1b nested states:
    all 7 Stage-1a-shared invariants plus `State.WaitsOnWF`, `State.PendingProjWF`,
    `State.PendingProjSlotWF`, and `absValNoNestedRef` on abstraction values
    (dropping env `valSymHasNoBorrows`, `noPendingProjs`, and `noWaitsOn`). -/
structure NestedReorgBaseWF {Eff : LeanDev.ITree.Effect} (Ω : State) (ρ : SemEnv Eff) : Prop where
  wf : PartialStateWF Ω
  uniqueLoanShr : Ω.UniqueLoanShr
  loanShrClean : Ω.LoanShrClean
  envBorrowsHaveLoan : Ω.EnvBorrowsHaveLoan
  sharedLoansBorrowsHaveLoan : Ω.SharedLoansBorrowsHaveLoan
  symWT : StateSymWT Ω ρ
  projWF : StateProjWF Ω
  waitsOnWF : Ω.WaitsOnWF
  pendingProjWF : Ω.PendingProjWF
  pendingProjSlotWF : Ω.PendingProjSlotWF
  absNoNestedRef : ∀ A ∈ Ω.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true
  staticRegionsWF : Ω.StaticRegionsWF

theorem absNoNestedRef_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hall : Ω.AllUniqueAbs) (hupd : Ω.update h w = some Ω')
    (habs : ∀ A ∈ Ω.abs, ∀ v ∈ A.vals, absValNoNestedRef v = Bool.true)
    (hw_abs : h.insideAbs = Bool.true → absValNoNestedRef w = Bool.true ∧
      ∀ u, Ω.lookup h = some u → absBorrowMutPayloadOK u = Bool.true → absBorrowMutPayloadOK w = Bool.true) :
    ∀ A ∈ Ω'.abs, ∀ v ∈ A.vals, absValNoNestedRef v = Bool.true := by
  rcases State.update_eq_root_cases hupd with
    ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · simpa [State.set] using habs
  · cases hr : h.root with
    | id id =>
      simp only [Hole.ofRoot, hr, State.update, Option.some.injEq] at hrupd
      subst hrupd; simpa [State.set] using habs
    | abs absId idx =>
      simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hlook_r; cases hlook_r
      | some A =>
        rw [hfind] at hlook_r hrupd; dsimp only at hlook_r
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          intro A' hA' w' hw'
          simp only [State.updateAbsVals, List.mem_map] at hA'
          obtain ⟨B, hB, rfl⟩ := hA'
          by_cases hBeq : B.absId == absId
          · have hAeq : B = A := abs_eq_of_nodup_absId hall hB (List.mem_of_find?_eq_some hfind)
              ((eq_of_beq hBeq).trans (eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfind)).symm)
            subst hAeq
            simp only [hBeq, ↓reduceIte] at hw'
            rcases List.mem_or_eq_of_mem_set hw' with hw_old | rfl
            · exact habs B hB w' hw_old
            · obtain ⟨hwa, hwbor⟩ := hw_abs (insideAbs_true_of_root_abs hr)
              exact absValNoNestedRef_of_update (habs B hB v_r (List.mem_of_getElem? hlook_r)) hwa
                (fun u hl => hwbor u (by
                  rw [State.lookup_eq_root_valLookup]; simp [Hole.ofRoot, hr, State.lookup, hfind, hlook_r, hl])) hv_upd
          · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hw'
            exact habs B hB w' hw'
        · simp [hlt] at hrupd

theorem absNoNestedRef_of_releaseAbsValsI {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (habs : ∀ A ∈ Ω.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) :
    ∀ A ∈ Ω'.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true := by
  induction hrel with
  | nil _ => exact habs
  | plain _ _ ih => exact ih habs
  | @sharedBorrow _ _ _ _ _ _ _ _ _ _ ih => exact ih (by simpa [State.set] using habs)
  | @mutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih (by simpa [State.set] using habs)

theorem absNoNestedRef_of_releaseAbsProjsI {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (habs : ∀ A ∈ Ω.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) :
    ∀ A' ∈ Ω'.abs, ∀ w ∈ A'.vals, absValNoNestedRef w = Bool.true := by
  intro A' hA' w hw
  obtain ⟨A, hA, _, _, hvals⟩ := (ReleaseAbsProjsI.abs_vals_mem hrel).1 A' hA'
  exact habs A hA w (hvals ▸ hw)

theorem NestedReorgBaseWF.to_step_loanShr {Eff : LeanDev.ITree.Effect} {R : Type} {m : SymMode}
    {Ω Ω' : State} {ρ : SemEnv Eff} {k e : ContITree Eff R}
    (hwf : NestedReorgBaseWF Ω ρ) {hreorg : ReorgITreeM m Ω Ω' k e} (hnn : hreorg.IsNonNested) :
    PartialStateWF Ω' ∧ Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean ∧
      Ω'.EnvBorrowsHaveLoan ∧ Ω'.SharedLoansBorrowsHaveLoan := by
  have h1 := ReorgITreeM.preserves_partialWF hwf.wf hnn
  obtain ⟨_, h2, h3⟩ := hreorg.preserves_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨h4, h5⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem lookup_borrowMut_ignored_contra {ℓ : Loan} {τ : Ty} {vh : ValHole} {u : Val}
    (hlook : (Val.borrowMut ℓ (.ignored τ)).lookup vh = some u)
    (hne₁ : u ≠ .borrowMut ℓ (.ignored τ)) (hne₂ : u ≠ .ignored τ) : False := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [Val.lookup] at hlook; exact hne₁ hlook.symm
  · rw [Val.lookup_prepend] at hlook
    cases δ₀ <;> simp [Val.lookup] at hlook
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₁, _, rfl⟩
    · simp [Val.lookup] at hlook; exact hne₂ hlook.symm
    · rw [Val.lookup_prepend] at hlook; cases δ₁ <;> cases hlook

private theorem State.update_preserves_borrowMut_ignored' {Ω Ω' : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hne₁ : ∀ ℓ τ, u ≠ .borrowMut ℓ (.ignored τ)) (hne₂ : ∀ τ, u ≠ .ignored τ) :
    ∀ B ∈ Ω.abs, ∀ ℓ τ, Val.borrowMut ℓ (.ignored τ) ∈ B.vals →
      ∃ B' ∈ Ω'.abs, B'.absId = B.absId ∧ B'.waitsOn = B.waitsOn ∧ B'.projs = B.projs ∧
        Val.borrowMut ℓ (.ignored τ) ∈ B'.vals := by
  intro B hB ℓ τ hmem
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, _, v_r', _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    exact ⟨B, by simpa [State.set] using hB, rfl, rfl, rfl, hmem⟩
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, _, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA := List.mem_of_find?_eq_some hfind
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    refine ⟨if B.absId == absId then { B with vals := A.vals.set idx v_r' } else B,
      List.mem_map_of_mem hB, by split <;> rfl, by split <;> rfl, by split <;> rfl, ?_⟩
    by_cases hBid : B.absId = absId
    · have hBA : B = A := abs_eq_of_nodup_absId hall hB hA (hBid.trans hAid.symm)
      subst B; simp only [hAid, beq_self_eq_true, ↓reduceIte]
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      have hj_ne : j ≠ idx := fun heq => by
        subst heq
        have hzr : v_r = .borrowMut ℓ (.ignored τ) := by
          have h1 : A.vals[j]? = some (.borrowMut ℓ (.ignored τ)) := by
            rw [getElem?_pos A.vals j hj_lt, hj_eq]
          rw [hidx] at h1; exact Option.some.inj h1
        rw [hzr] at hvl
        exact lookup_borrowMut_ignored_contra hvl (hne₁ ℓ τ) (hne₂ τ)
      exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt,
        by simp [List.getElem_set_ne (Ne.symm hj_ne), hj_eq]⟩
    · simp [beq_false_of_ne hBid, hmem]

private theorem PendingProjWF.of_update_nonIgnored {Ω Ω' : State} {h : Hole} {u w : Val}
    (hwf : Ω.PendingProjWF) (hall : Ω.AllUniqueAbs)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hne₁ : ∀ ℓ τ, u ≠ .borrowMut ℓ (.ignored τ)) (hne₂ : ∀ τ, u ≠ .ignored τ)
    (hlm : ∀ ℓ, Ω.containsLoanMut ℓ → Ω'.containsLoanMut ℓ) :
    Ω'.PendingProjWF := by
  have hfwd : ∀ C' ∈ Ω'.abs, ∃ C ∈ Ω.abs, C.waitsOn = C'.waitsOn ∧ C.projs = C'.projs := by
    intro C' hC'
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      exact ⟨C', by simpa [State.set] using hC', rfl, rfl⟩
    | true =>
      obtain ⟨absId, idx, A, _, v_r', _, _, _, _, _, _, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      dsimp only [State.updateAbsVals] at hC'
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      exact ⟨C, hC, by split <;> rfl, by split <;> rfl⟩
  exact {
    loan_ty := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'
      exact hwf.loan_ty C hC ℓ τ R (hpr ▸ hp)
    loan_borrow := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, hw, hpr⟩ := hfwd C' hC'
      obtain ⟨B, hB, hbm, hBwaits⟩ := hwf.loan_borrow C hC ℓ τ R (hpr ▸ hp)
      obtain ⟨B', hB', hid, _, _, hbm'⟩ :=
        State.update_preserves_borrowMut_ignored' hall hlook hupd hne₁ hne₂ B hB ℓ τ hbm
      exact ⟨B', hB', hbm', hw ▸ hid ▸ hBwaits⟩
    borrow_ty := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'
      exact hwf.borrow_ty C hC ℓ τ R (hpr ▸ hp)
    borrow_loan := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'
      exact hlm ℓ (hwf.borrow_loan C hC ℓ τ R (hpr ▸ hp))
  }

private theorem State.update_preserves_containsLoanMut_of_noLoanMut {Ω Ω' : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hu_lm : ∀ ℓ, u.containsLoanMut ℓ = Bool.false) :
    ∀ ℓ, Ω.containsLoanMut ℓ → Ω'.containsLoanMut ℓ := by
  intro ℓ hcm
  have hval_upd : ∀ {v v' : Val} {vh : ValHole},
      v.lookup vh = some u → v.update vh w = some v' →
      v.containsLoanMut ℓ = Bool.true → v'.containsLoanMut ℓ = Bool.true := by
    intro v v' vh hvl hvu hc
    induction v generalizing vh v' with
    | pair a b iha ihb =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hvl; subst hvl; rw [hu_lm] at hc; cases hc
      · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
        cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
          Option.map_eq_some_iff] at hvl hvu <;> try contradiction
        · obtain ⟨a', ha', rfl⟩ := hvu
          simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
          rcases hc with ha | hb
          · exact .inl (iha hvl ha' ha)
          · exact .inr hb
        · obtain ⟨b', hb', rfl⟩ := hvu
          simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
          rcases hc with ha | hb
          · exact .inl ha
          · exact .inr (ihb hvl hb' hb)
    | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hvl; subst hvl; rw [hu_lm] at hc; cases hc
      · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
        cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
          Option.map_eq_some_iff] at hvl hvu <;> try contradiction
        obtain ⟨a', ha', rfl⟩ := hvu
        simpa [Val.containsLoanMut] using ih hvl ha' (by simpa [Val.containsLoanMut] using hc)
    | _ =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
      · simp [Val.lookup] at hvl; subst hvl; rw [hu_lm] at hc; cases hc
      · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    rcases hcm with ⟨id', z, hg, hcz⟩ | ⟨B, hB, hcz⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [hget] at hg; cases hg
        exact .inl ⟨id', v_r', State.set_self .., hval_upd hvl hvu hcz⟩
      · exact .inl ⟨id', z, by rwa [State.set_ne _ _ hid'], hcz⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcz⟩
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA := List.mem_of_find?_eq_some hfind
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    rcases hcm with ⟨id', z, hg, hcz⟩ | ⟨B, hB, hcz⟩
    · exact .inl ⟨id', z, hg, hcz⟩
    · refine .inr ⟨if B.absId == absId then { B with vals := A.vals.set idx v_r' } else B,
        List.mem_map_of_mem hB, ?_⟩
      by_cases hBid : B.absId = absId
      · have hBA : B = A := abs_eq_of_nodup_absId hall hB hA (hBid.trans hAid.symm)
        subst B; simp only [hAid, beq_self_eq_true, ↓reduceIte]
        simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
        obtain ⟨z, hz, hcz'⟩ := hcz
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
        by_cases hj : j = idx
        · subst hj
          have hzr : z = v_r := by
            have h1 : A.vals[j]? = some z := by rw [getElem?_pos A.vals j hj_lt, hj_eq]
            rw [hidx] at h1; exact (Option.some.inj h1).symm
          subst hzr
          exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩,
            hval_upd hvl hvu hcz'⟩
        · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt,
            by simp [List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz'⟩
      · simp [beq_false_of_ne hBid, hcz]

theorem NestedReorgBaseWF.preserves_expandPair {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω' : State} {ρ : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hwt₀ : DataValHasTy hv₀ (eraseTyData τ₀))
    (hwt₁ : DataValHasTy hv₁ (eraseTyData τ₁)) :
    NestedReorgBaseWF Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁) := by
  let k : ContITree Eff Unit := fun _ => LeanDev.ITree.ITree.ret ()
  have hreorg : ReorgITreeM (E := Eff) m Ω Ω' k (applyReorgExpandPairITree Ω h σ₀ σ₁ k) :=
    .expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.to_step_loanShr (hreorg := hreorg)
    (.expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq)
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_,
    hwf.projWF.preserves_expandPair hwf.wf.allUniqueAbs hlook hfresh₀ hfresh₁ hupd,
    hreorg.preserves_waitsOnWF hwf.waitsOnWF, ?_,
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF,
    absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd hwf.absNoNestedRef
      (fun _ => ⟨rfl, fun _ _ _ => rfl⟩),
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hnew
    · have hcs : Ω.containsSym σ' := by
        rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
        · exact Or.inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
        · exact Or.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact Or.inl ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
      have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (he ▸ hcs)
      have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (he ▸ hcs)
      simp only [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set]
      have hk₁ : VarKey.sym σ' ≠ VarKey.sym σ₁ := fun he => hne₁ (VarKey.sym.inj he)
      have hk₀ : VarKey.sym σ' ≠ VarKey.sym σ₀ := fun he => hne₀ (VarKey.sym.inj he)
      simp [hk₁, hk₀]
      exact hwf.symWT σ' τ' hold
    · simp only [valContainsSymWithTy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hnew
      rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hk₀₁ : VarKey.sym σ₀ ≠ VarKey.sym σ₁ := fun he => hne (VarKey.sym.inj he)
        exact ⟨hv₀, by simp [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hk₀₁], hwt₀⟩
      · exact ⟨hv₁, by simp [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set], hwt₁⟩
  · exact PendingProjWF.of_update_nonIgnored hwf.pendingProjWF hwf.wf.allUniqueAbs hlook hupd
      (fun _ _ h => by cases h) (fun _ h => by cases h)
      (State.update_preserves_containsLoanMut_of_noLoanMut hwf.wf.allUniqueAbs hlook hupd
        (fun _ => rfl))

theorem NestedReorgBaseWF.preserves_endMutBorrow {Eff : LeanDev.ITree.Effect}
    {Ω Ω₁ Ω' : State} {ρ ρ' : SemEnv Eff}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn Ω)
    (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs,
      ¬ (p.isPendingProjBorrows = Bool.true ∧ p.containsLoan ℓ = Bool.true))
    (hnonNestedSlot : h_loan.insideAbs = Bool.true → (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false)
    (hnotStatic : h_loan.insideStaticAbs Ω = Bool.false)
    (hρ : ∀ σ, ρ'.getVar (.sym σ) = ρ.getVar (.sym σ)) :
    NestedReorgBaseWF Ω' ρ' := by
  let k : ContITree Eff Unit := fun _ => LeanDev.ITree.ITree.ret ()
  have hreorg : ReorgITreeM (E := Eff) .llbcSharp Ω Ω' k (applyReorgEndMutITree Ω h_loan h_borrow k) :=
    .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPending
      hnonNestedSlot hnotStatic
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.to_step_loanShr (hreorg := hreorg)
    (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPending
      hnonNestedSlot hnotStatic)
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hwf.wf.allUniqueAbs
  refine ⟨h1, h2, h3, h4, h5, StateSymWT.congr_env_nonSym (fun σ τ' hc => ?_) hρ,
    hwf.projWF.preserves_endMutBorrow hwf.wf.allUniqueAbs hloan hbor hnotInAbs hvalid hupd₁ hupd₂ hplain_abs,
    hreorg.preserves_waitsOnWF hwf.waitsOnWF,
    ReorgITreeM.endMutBorrow_preserves_pendingProjWF hloan hbor hnotInAbs hvalid hupd₁ hupd₂ huniq hnoPending hwf.pendingProjWF,
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF, ?_,
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩
  · rcases stateContainsSymWithTy_of_update hall₁ hupd₂ hc with hc₁ | hv'
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd₁ hc₁ with h₀ | hbot
      · exact hwf.symWT σ τ' h₀
      · simp [valContainsSymWithTy] at hbot
    · exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hbor (by simpa [valContainsSymWithTy] using hv'))
  · have han₁ := absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd₁ hwf.absNoNestedRef
      (fun hia => by rw [hnotInAbs] at hia; cases hia)
    refine absNoNestedRef_of_update hall₁ hupd₂ han₁ (fun hia => ?_)
    obtain ⟨hv_pl, _⟩ := Val.hasPlainTy_iff.mp (hplain_abs hia)
    exact ⟨absValNoNestedRef_of_isPlainVal hv_pl, fun _ _ _ => absBorrowMutPayloadOK_of_isPlainVal hv_pl⟩

private theorem releaseAbsValsI_stateContainsSymWithTy_imp {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) {σ' : SymId} {τ' : Ty}
    (hc : stateContainsSymWithTy Ω' σ' τ') :
    stateContainsSymWithTy Ω σ' τ' ∨ ∃ u, (u, σ', τ') ∈ pairs := by
  induction hrel with
  | nil _ => exact .inl hc
  | plain _ _ ih => exact ih hc
  | @sharedBorrow Ω₀ _ ℓ τ _ u₀ _ _ _ _ ih =>
    rcases ih hc with (⟨id, w, hg, hw⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; rw [State.set_self] at hg; cases hg; simp [valContainsSymWithTy] at hw
      · rw [State.set_ne _ _ heq] at hg; exact .inl (.inl ⟨id, w, hg, hw⟩)
    · exact .inl (.inr ⟨B, by simpa using hB, v, hv, hcv⟩)
    · exact .inr ⟨u, hm⟩
  | @mutBorrow Ω₀ _ ℓ _ _ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hc with (⟨id, w, hg, hw⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; rw [State.set_self] at hg; cases hg
        simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
        rcases hw with ⟨rfl, rfl⟩; exact .inr ⟨u₀, .head _⟩
      · rw [State.set_ne _ _ heq] at hg; exact .inl (.inl ⟨id, w, hg, hw⟩)
    · exact .inl (.inr ⟨B, by simpa using hB, v, hv, hcv⟩)
    · exact .inr ⟨u, .tail _ hm⟩

theorem NestedReorgBaseWF.preserves_endAbstraction {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω_mid Ω' : State} {ρ ρ_out : SemEnv Eff} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink}
    {k k_shr : ContITree Eff Unit}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hA : Ω.findAbs? A.absId = some A) (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hwaits : A.waitsOn = []) (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links)
    (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hnotStatic : A.isStatic = Bool.false)
    (hsym_pairs : ∀ p ∈ pairs, ∃ hv, ρ_out.getVar (.sym p.2.1) = some hv ∧
      DataValHasTy hv (eraseTyData p.2.2))
    (hsym_old : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
      ρ_out.getVar (.sym σ) = ρ.getVar (.sym σ)) :
    NestedReorgBaseWF Ω' ρ_out := by
  have hreorg : ReorgITreeM (E := Eff) m Ω Ω' k (applyReorgEndAbsITree A links pairs k_shr) :=
    .endAbstraction hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs hshr huniq hnotStatic
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.to_step_loanShr (hreorg := hreorg)
    (.endAbstraction hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs hshr huniq hnotStatic)
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_,
    hwf.projWF.preserves_endAbstraction hwf.wf.allUniqueAbs hA hnoLoans hrel hrelProjs,
    hreorg.preserves_waitsOnWF hwf.waitsOnWF,
    ReorgITreeM.endAbstraction_preserves_pendingProjWF hA hnoLoans hnoWaiter hrel hrelProjs hshr huniq hwf.pendingProjWF,
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF,
    absNoNestedRef_of_releaseAbsProjsI
      (absNoNestedRef_of_releaseAbsValsI
        (fun B hB w hw => hwf.absNoNestedRef B (List.mem_filter.mp hB).1 w hw) hrel)
      hrelProjs,
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩
  · have hc_mid : stateContainsSymWithTy Ω_mid σ' τ' := by
      rcases hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, v, hv, hcv⟩
      · exact .inl ⟨id, w, (ReleaseAbsProjsI.env_eq hrelProjs id) ▸ hg, hw⟩
      · obtain ⟨B_mid, hB_mid, _, _, hvals⟩ := (ReleaseAbsProjsI.abs_vals_mem hrelProjs).1 B hB
        exact .inr ⟨B_mid, hB_mid, v, hvals ▸ hv, hcv⟩
    rcases releaseAbsValsI_stateContainsSymWithTy_imp hrel hc_mid with hold | ⟨u, hmem⟩
    · rcases hold with ⟨id, w, hrem, hw⟩ | ⟨B, hB, v, hv, hcs⟩
      · have hnf : ¬ (Ω.removeAbs A.absId).FreshSym σ' := fun hf =>
          hf (Or.inl ⟨id, w, hrem, containsSym_of_valContainsSymWithTy hw⟩)
        obtain ⟨hv, hρ, hty⟩ := hwf.symWT σ' τ' (Or.inl ⟨id, w, hrem, hw⟩)
        exact ⟨hv, (hsym_old σ' hnf).trans hρ, hty⟩
      · have hnf : ¬ (Ω.removeAbs A.absId).FreshSym σ' := fun hf =>
          hf (Or.inr ⟨B, hB, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact Or.inl ⟨v, hv, containsSym_of_valContainsSymWithTy hcs⟩⟩)
        obtain ⟨hv, hρ, hty⟩ := hwf.symWT σ' τ'
          (Or.inr ⟨B, (List.mem_filter.mp hB).1, v, hv, hcs⟩)
        exact ⟨hv, (hsym_old σ' hnf).trans hρ, hty⟩
    · exact hsym_pairs (u, σ', τ') hmem

private theorem HandoffEdgesWF.of_abs_id_waits {GF : BundledGFunctors.{0}} {Ω Ω' : State}
    {edges : List (HandoffEdge GF)}
    (hwf : HandoffEdgesWF Ω edges)
    (hfwd : ∀ C ∈ Ω.abs, ∃ C' ∈ Ω'.abs, C'.absId = C.absId ∧ ∀ w ∈ C.waitsOn, w ∈ C'.waitsOn) :
    HandoffEdgesWF Ω' edges := by
  intro e he
  obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hmem⟩⟩ := hwf e he
  obtain ⟨P', hP', hPid', _⟩ := hfwd P hP
  obtain ⟨C', hC', hCid', hwaits'⟩ := hfwd C hC
  exact ⟨⟨P', hP', hPid'.trans hPid⟩, ⟨C', hC', hCid'.trans hCid, hwaits' _ hmem⟩⟩

private theorem HandoffEdgesWF.removeAbs_noWaiter {GF : BundledGFunctors.{0}} {Ω : State}
    {edges : List (HandoffEdge GF)}
    {A : RegionAbs} (hwf : HandoffEdgesWF Ω edges) (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (hA : A ∈ Ω.abs) (hwaits : A.waitsOn = []) (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn) :
    HandoffEdgesWF (Ω.removeAbs A.absId) edges ∧
      edgesExtraOuts edges A.absId = [] ∧ edgesExtraIns edges A.absId = [] := by
  have hexIn : edgesExtraIns edges A.absId = [] :=
    edgesExtraIns_nil_of_waitsOn_nil hwf hnd hA hwaits
  have hno_prod : ∀ e ∈ edges, e.prodId ≠ A.absId := by
    intro e he heq
    obtain ⟨_, ⟨C, hC, _, hmem⟩⟩ := hwf e he
    exact hnoWaiter C hC (heq ▸ hmem)
  have hno_cons : ∀ e ∈ edges, e.consId ≠ A.absId := by
    intro e he heq
    obtain ⟨_, ⟨C, hC, hCid, hmem⟩⟩ := hwf e he
    have hCA := abs_eq_of_nodup_absId hnd hC hA (hCid.trans heq)
    subst hCA; rw [hwaits] at hmem; cases hmem
  have hexOut : edgesExtraOuts edges A.absId = [] := by
    dsimp only [edgesExtraOuts]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hc
    exact hno_prod e he (beq_iff_eq.mp hc)
  refine ⟨fun e he => ?_, hexOut, hexIn⟩
  obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hmem⟩⟩ := hwf e he
  exact ⟨⟨P, List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr (hPid ▸ hno_prod e he)⟩, hPid⟩,
    ⟨C, List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr (hCid ▸ hno_cons e he)⟩, hCid, hmem⟩⟩

theorem NestedReorgBaseWF.preserves_expandSymPair {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω₁ : State} {ρ ρ_out : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true)
    (hρ_old : ∀ σ', Ω.containsSym σ' → ρ_out.getVar (.sym σ') = ρ.getVar (.sym σ'))
    (hρ₀ : ∃ hv₀, ρ_out.getVar (.sym σ₀) = some hv₀ ∧ DataValHasTy hv₀ (eraseTyData τ₀))
    (hρ₁ : ∃ hv₁, ρ_out.getVar (.sym σ₁) = some hv₁ ∧ DataValHasTy hv₁ (eraseTyData τ₁)) :
    NestedReorgBaseWF (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) ρ_out := by
  let Ω' := Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁
  have hreorg : ReorgITreeM (E := Eff) m Ω Ω' (fun _ => LeanDev.ITree.ITree.ret ())
      (applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ (fun _ => LeanDev.ITree.ITree.ret ())) :=
    .expandSymPair hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.to_step_loanShr (hreorg := hreorg)
    (.expandSymPair hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr)
  have hpp₁ : Ω₁.PendingProjWF := PendingProjWF.of_update_nonIgnored hwf.pendingProjWF hwf.wf.allUniqueAbs
    hlook hupd (fun _ _ he => by cases he) (fun _ he => by cases he)
    (State.update_preserves_containsLoanMut_of_noLoanMut hwf.wf.allUniqueAbs hlook hupd
      (fun _ => by simp [Val.containsLoanMut]))
  have hpp' : Ω'.PendingProjWF := by
    have hmap : ∀ {A : RegionAbs} {p : AbsProj}, p.isPending = Bool.true →
        p ∈ (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).projs → p ∈ A.projs := fun {A p} hp hmem => by
      simp only [RegionAbs.expandSymPair, List.mem_flatMap] at hmem
      rcases hmem with ⟨q, hq, hpq⟩
      cases q with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp only [AbsProj.expandSymPair, List.mem_singleton] at hpq; exact hpq ▸ hq
      | projBorrows _ _ _ =>
        simp only [AbsProj.expandSymPair, List.mem_singleton] at hpq; rw [hpq] at hp; cases hp
      | projLoans s t R =>
        cases t <;> simp only [AbsProj.expandSymPair] at hpq
        case pair =>
          split at hpq
          · rcases List.mem_append.mp hpq with h0 | h1
            · split at h0 <;> simp only [List.mem_singleton, List.not_mem_nil] at h0; rw [h0] at hp; cases hp
            · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1; rw [h1] at hp; cases hp
          · simp only [List.mem_singleton] at hpq; rw [hpq] at hp; cases hp
        all_goals (simp only [List.mem_singleton] at hpq; rw [hpq] at hp; cases hp)
    exact {
      loan_ty := fun C' hC' ℓ τ R hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        exact hpp₁.loan_ty C hC ℓ τ R (hmap rfl hp)
      loan_borrow := fun C' hC' ℓ τ R hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        obtain ⟨B, hB, hbm, hbw⟩ := hpp₁.loan_borrow C hC ℓ τ R (hmap rfl hp)
        exact ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, List.mem_map_of_mem hB, hbm, hbw⟩
      borrow_ty := fun C' hC' ℓ τ R hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        exact hpp₁.borrow_ty C hC ℓ τ R (hmap rfl hp)
      borrow_loan := fun C' hC' ℓ τ R hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        obtain ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩ := hpp₁.borrow_loan C hC ℓ τ R (hmap rfl hp)
        · exact .inl ⟨id, v, hg, hc⟩
        · exact .inr ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, List.mem_map_of_mem hB, hc⟩
    }
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_,
    hwf.projWF.preserves_expandSymPair hwf.wf.allUniqueAbs hwf.wf.uniqueSym hlook hfresh₀ hfresh₁ hne hupd huniq,
    hreorg.preserves_waitsOnWF hwf.waitsOnWF, hpp',
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF, ?_,
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩
  · have hc₁ : stateContainsSymWithTy Ω₁ σ' τ' := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        exact .inr ⟨B, hB, v, hv, hcv⟩
    rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc₁ with hold | hnew
    · have hcs : Ω.containsSym σ' := by
        rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
        · exact .inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
        · exact .inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
      obtain ⟨hv, hget, hty⟩ := hwf.symWT σ' τ' hold
      exact ⟨hv, (hρ_old σ' hcs).trans hget, hty⟩
    · simp only [valContainsSymWithTy] at hnew
      have hmk : ∀ s t, valContainsSymWithTy (Val.mkSym s t) σ' τ' = Bool.true → σ' = s ∧ τ' = t := by
        intro s t h; cases hb : t.hasBorrows <;> simp [Val.mkSym, hb, valContainsSymWithTy] at h <;>
          exact ⟨h.1.symm, h.2.symm⟩
      rcases Bool.or_eq_true _ _ |>.mp hnew with h0 | h1'
      · obtain ⟨rfl, rfl⟩ := hmk σ₀ τ₀ h0; exact hρ₀
      · obtain ⟨rfl, rfl⟩ := hmk σ₁ τ₁ h1'; exact hρ₁
  · have han₁ := absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd hwf.absNoNestedRef (fun _ => ⟨?_, ?_⟩)
    · exact fun A' hA' w hw => by
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
        exact han₁ A hA w hw
    · have hmk_nn : ∀ s₀ t₀, absValNoNestedRef (Val.mkSym s₀ t₀) = Bool.true := fun s₀ t₀ => by
        cases hb : t₀.hasBorrows <;> simp [Val.mkSym, hb, absValNoNestedRef]
      simp [absValNoNestedRef, hmk_nn]
    · intro u hu hok; rw [hlook] at hu; cases hu; simp [absBorrowMutPayloadOK] at hok

theorem NestedReorgBaseWF.preserves_expandSymRefMut {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω₁ : State} {ρ ρ_out : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {R_reg : List RegionVar} {A_owner : RegionAbs} {pre suf : List AbsProj}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hnoBor : τ₀.hasBorrows = Bool.false) (hfreshLoan : Ω.FreshLoan ℓ) (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) (howner : Ω₁.findAbs? ownerId = some A_owner)
    (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
    (hmemReg : r ∈ R_reg)
    (hnoOther : ∀ B ∈ Ω₁.abs, ∀ p ∈ (if B.absId == ownerId then pre ++ suf else B.projs),
      ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
    (hnotAbs : h.insideAbs = Bool.false)
    (hρ_old : ∀ σ', Ω.containsSym σ' → ρ_out.getVar (.sym σ') = ρ.getVar (.sym σ'))
    (hρ₀ : ∃ hv₀, ρ_out.getVar (.sym σ₀) = some hv₀ ∧ DataValHasTy hv₀ (eraseTyData τ₀)) :
    NestedReorgBaseWF (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) ρ_out := by
  let Ω' := Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)
  have hreorg : ReorgITreeM (E := Eff) m Ω Ω' (fun _ => LeanDev.ITree.ITree.ret ())
      (applyReorgExpandSymRefMutITree Ω h ownerId ℓ σ σ₀ R_reg τ₀ (fun _ => LeanDev.ITree.ITree.ret ())) :=
    .expandSymRefMut hm hlook hnoBor hfreshLoan hfresh₀ hupd huniq howner huniqOwner hprojs hmemReg hnoOther hnotAbs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.to_step_loanShr (hreorg := hreorg)
    (.expandSymRefMut hm hlook hnoBor hfreshLoan hfresh₀ hupd huniq howner huniqOwner hprojs hmemReg hnoOther hnotAbs)
  have hpp₁ : Ω₁.PendingProjWF := PendingProjWF.of_update_nonIgnored hwf.pendingProjWF hwf.wf.allUniqueAbs
    hlook hupd (fun _ _ he => by cases he) (fun _ he => by cases he)
    (State.update_preserves_containsLoanMut_of_noLoanMut hwf.wf.allUniqueAbs hlook hupd
      (fun _ => by simp [Val.containsLoanMut]))
  have hall₁ : Ω₁.AllUniqueAbs := by unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hwf.wf.allUniqueAbs
  have hA_own : A_owner ∈ Ω₁.abs := List.mem_of_find?_eq_some howner
  have hAid_own : A_owner.absId = ownerId := by simpa [State.findAbs?] using List.find?_some howner
  have hpp' : Ω'.PendingProjWF := by
    have hp_sub : ∀ {B : RegionAbs} {p : AbsProj}, B ∈ Ω₁.abs → p.isPending = Bool.true →
        p ∈ (if B.absId == ownerId then { B with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } else B).projs →
        p ∈ B.projs := by
      intro B p hB hp hmem
      by_cases hBeq : B.absId = ownerId
      · have hBA := abs_eq_of_nodup_absId hall₁ hB hA_own (hBeq.trans hAid_own.symm)
        subst B; simp only [hAid_own, beq_self_eq_true, ↓reduceIte] at hmem
        rw [hprojs]; rcases List.mem_append.mp hmem with hpre | hsuf
        · exact List.mem_append_left _ (List.mem_append_left _ hpre)
        · exact List.mem_append_right _ hsuf
      · simpa [beq_false_of_ne hBeq] using hmem
    exact {
      loan_ty := fun C' hC' ℓ' τ' R' hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        exact hpp₁.loan_ty C hC ℓ' τ' R' (hp_sub hC rfl hp)
      loan_borrow := fun C' hC' ℓ' τ' R' hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        obtain ⟨B, hB, hbm, hbw⟩ := hpp₁.loan_borrow C hC ℓ' τ' R' (hp_sub hC rfl hp)
        refine ⟨if B.absId == ownerId then { B with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } else B,
          List.mem_map_of_mem hB, ?_, ?_⟩
        · by_cases hBeq : B.absId = ownerId
          · have hBA := abs_eq_of_nodup_absId hall₁ hB hA_own (hBeq.trans hAid_own.symm)
            subst B; simp [hAid_own, hbm]
          · simp [beq_false_of_ne hBeq, hbm]
        · by_cases hBeq : C.absId = ownerId <;> by_cases hBeqB : B.absId = ownerId <;>
            simp [hBeq, hBeqB, hbw]
          all_goals exact hBeqB ▸ hbw
      borrow_ty := fun C' hC' ℓ' τ' R' hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        exact hpp₁.borrow_ty C hC ℓ' τ' R' (hp_sub hC rfl hp)
      borrow_loan := fun C' hC' ℓ' τ' R' hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        obtain ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩ := hpp₁.borrow_loan C hC ℓ' τ' R' (hp_sub hC rfl hp)
        · exact .inl ⟨id, v, hg, hc⟩
        · refine .inr ⟨if B.absId == ownerId then { B with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } else B,
            List.mem_map_of_mem hB, ?_⟩
          by_cases hBeq : B.absId = ownerId
          · have hBA := abs_eq_of_nodup_absId hall₁ hB hA_own (hBeq.trans hAid_own.symm)
            subst B; simp only [hAid_own, beq_self_eq_true, ↓reduceIte, RegionAbs.containsLoanMut,
              List.any_append, Bool.or_eq_true]; exact .inl hc
          · simpa [beq_false_of_ne hBeq] using hc
    }
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_,
    hwf.projWF.preserves_expandSymRefMut hwf.wf.allUniqueAbs hwf.wf.uniqueSym hlook hnoBor
      hfreshLoan hfresh₀ hupd huniq howner hprojs,
    hreorg.preserves_waitsOnWF hwf.waitsOnWF, hpp',
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF, ?_,
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩
  · have hc₁ : stateContainsSymWithTy Ω₁ σ' τ' := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases hBeq : B.absId = ownerId
        · have hBA := abs_eq_of_nodup_absId hall₁ hB hA_own (hBeq.trans hAid_own.symm)
          subst B; simp only [hAid_own, beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
          rcases hv with hvb | rfl
          · exact .inr ⟨A_owner, hA_own, v, hvb, hcv⟩
          · cases hcv
        · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inr ⟨B, hB, v, hv, hcv⟩
    rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc₁ with hold | hnew
    · have hcs : Ω.containsSym σ' := by
        rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
        · exact .inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
        · exact .inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
      obtain ⟨hv, hget, hty⟩ := hwf.symWT σ' τ' hold
      exact ⟨hv, (hρ_old σ' hcs).trans hget, hty⟩
    · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hnew
      obtain ⟨rfl, rfl⟩ := hnew; exact hρ₀
  · have han₁ := absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd hwf.absNoNestedRef
      (fun hia => by rw [hnotAbs] at hia; cases hia)
    intro A' hA' w hw
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
    by_cases heq : B.absId == ownerId
    · have hB_eq : B = A_owner := abs_eq_of_nodup_absId hall₁ hB hA_own
        ((beq_iff_eq.mp heq).trans hAid_own.symm)
      subst B; simp only [heq, ↓reduceIte, List.mem_append, List.mem_singleton] at hw
      rcases hw with hwb | rfl
      · exact han₁ A_owner hB w hwb
      · rfl
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hw
      exact han₁ B hB w hw

theorem NestedReorgBaseWF.preserves_expandSymRef {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω₁ : State} {ρ ρ_out : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {A_owner : RegionAbs}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hflat : τ₀.flatMut = Bool.true) (hnoMut : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false)
    (hfreshLoan : Ω.FreshLoan ℓ) (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) (howner : Ω₁.findAbs? ownerId = some A_owner)
    (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hhasOwn : (A_owner.projs.any fun p => p.isProjLoans && (p.symId == σ) && (r ∈ p.regions)) = Bool.true)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true)
    (hρ_old : ∀ σ', Ω.containsSym σ' → ρ_out.getVar (.sym σ') = ρ.getVar (.sym σ'))
    (hρ₀ : ∃ hv₀, ρ_out.getVar (.sym σ₀) = some hv₀ ∧ DataValHasTy hv₀ (eraseTyData τ₀)) :
    NestedReorgBaseWF (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) ρ_out := by
  let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
  have hreorg : ReorgITreeM (E := Eff) m Ω Ω' (fun _ => LeanDev.ITree.ITree.ret ())
      (applyReorgExpandSymRefITree Ω h σ σ₀ r τ₀ (fun _ => LeanDev.ITree.ITree.ret ())) :=
    .expandSymRef hm hlook hflat hnoMut hfreshLoan hfresh₀ hupd huniq howner huniqOwner hhasOwn habsShr
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.to_step_loanShr (hreorg := hreorg)
    (.expandSymRef hm hlook hflat hnoMut hfreshLoan hfresh₀ hupd huniq howner huniqOwner hhasOwn habsShr)
  have hpp₁ : Ω₁.PendingProjWF := PendingProjWF.of_update_nonIgnored hwf.pendingProjWF hwf.wf.allUniqueAbs
    hlook hupd (fun _ _ he => by cases he) (fun _ he => by cases he)
    (State.update_preserves_containsLoanMut_of_noLoanMut hwf.wf.allUniqueAbs hlook hupd
      (fun _ => by simp [Val.containsLoanMut]))
  have hpp' : Ω'.PendingProjWF := by
    have hmap : ∀ {A : RegionAbs} {p : AbsProj}, p.isPending = Bool.true →
        p ∈ (A.expandSymRef σ σ₀ r τ₀).projs → p ∈ A.projs := fun {A p} hp hmem => by
      simp only [RegionAbs.expandSymRef, List.mem_flatMap] at hmem
      rcases hmem with ⟨q, hq, hpq⟩
      cases q with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp only [AbsProj.expandSymRef, List.mem_singleton] at hpq; exact hpq ▸ hq
      | projBorrows _ _ _ =>
        simp only [AbsProj.expandSymRef, List.mem_singleton] at hpq; rw [hpq] at hp; cases hp
      | projLoans s t R =>
        cases t <;> simp only [AbsProj.expandSymRef] at hpq
        case ref =>
          split at hpq
          · split at hpq <;> simp only [List.mem_singleton, List.not_mem_nil] at hpq; rw [hpq] at hp; cases hp
          · simp only [List.mem_singleton] at hpq; rw [hpq] at hp; cases hp
        all_goals (simp only [List.mem_singleton] at hpq; rw [hpq] at hp; cases hp)
    have hpr_mem : ∀ {B : RegionAbs} {p : AbsProj}, p.isPending = Bool.true →
        p ∈ (if B.absId == ownerId then { B.expandSymRef σ σ₀ r τ₀ with vals := (B.expandSymRef σ σ₀ r τ₀).vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else B.expandSymRef σ σ₀ r τ₀).projs →
        p ∈ B.projs := fun {B p} hp hmem => by
      by_cases hBeq : B.absId == ownerId
      · simp only [hBeq, ↓reduceIte] at hmem; exact hmap hp hmem
      · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hmem; exact hmap hp hmem
    exact {
      loan_ty := fun C' hC' ℓ' τ' R' hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        exact hpp₁.loan_ty C hC ℓ' τ' R' (hpr_mem rfl hp)
      loan_borrow := fun C' hC' ℓ' τ' R' hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        obtain ⟨B, hB, hbm, hbw⟩ := hpp₁.loan_borrow C hC ℓ' τ' R' (hpr_mem rfl hp)
        refine ⟨if B.absId == ownerId then { B.expandSymRef σ σ₀ r τ₀ with vals := (B.expandSymRef σ σ₀ r τ₀).vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else B.expandSymRef σ σ₀ r τ₀,
          List.mem_map_of_mem hB, ?_, ?_⟩
        · by_cases hBeq : B.absId == ownerId
          · simp [hBeq, RegionAbs.expandSymRef, hbm]
          · simp [hBeq, RegionAbs.expandSymRef, hbm]
        · by_cases hBeq : C.absId = ownerId <;> by_cases hBeqB : B.absId = ownerId <;>
            simp [hBeq, hBeqB, RegionAbs.expandSymRef, hbw]
          all_goals exact hBeqB ▸ hbw
      borrow_ty := fun C' hC' ℓ' τ' R' hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        exact hpp₁.borrow_ty C hC ℓ' τ' R' (hpr_mem rfl hp)
      borrow_loan := fun C' hC' ℓ' τ' R' hp => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        obtain ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩ :=
          hpp₁.borrow_loan C hC ℓ' τ' R' (hpr_mem rfl hp)
        · exact .inl ⟨id, v, hg, hc⟩
        · refine .inr ⟨if B.absId == ownerId then { B.expandSymRef σ σ₀ r τ₀ with vals := (B.expandSymRef σ σ₀ r τ₀).vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else B.expandSymRef σ σ₀ r τ₀,
            List.mem_map_of_mem hB, ?_⟩
          by_cases hBeq : B.absId == ownerId
          · simp only [hBeq, ↓reduceIte, RegionAbs.containsLoanMut, RegionAbs.expandSymRef,
              List.any_append, Bool.or_eq_true]; exact .inl hc
          · simpa [hBeq, RegionAbs.expandSymRef, RegionAbs.containsLoanMut] using hc
    }
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_,
    hwf.projWF.preserves_expandSymRef hwf.wf.allUniqueAbs hwf.wf.uniqueSym hlook hflat hnoMut
      hfreshLoan hfresh₀ hupd huniq howner,
    hreorg.preserves_waitsOnWF hwf.waitsOnWF, hpp',
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF, ?_,
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩
  · have hc_cases : stateContainsSymWithTy Ω₁ σ' τ' ∨ (σ' = σ₀ ∧ τ' = τ₀) := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩
      · exact .inl (.inl ⟨id, v, hg, hv⟩)
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases heq : B.absId == ownerId
        · simp only [heq, ↓reduceIte, RegionAbs.expandSymRef, List.mem_append, List.mem_singleton] at hv
          rcases hv with hvb | rfl
          · exact .inl (.inr ⟨B, hB, v, hvb, hcv⟩)
          · cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, valContainsSymWithTy] at hcv <;>
              exact .inr ⟨hcv.1.symm, hcv.2.symm⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
    rcases hc_cases with hc₁ | ⟨rfl, rfl⟩
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc₁ with hold | hnew
      · have hcs : Ω.containsSym σ' := by
          rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
          · exact .inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
          · exact .inr ⟨A, hA, by
              simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inl ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
        obtain ⟨hv, hget, hty⟩ := hwf.symWT σ' τ' hold
        exact ⟨hv, (hρ_old σ' hcs).trans hget, hty⟩
      · simp [valContainsSymWithTy] at hnew
    · exact hρ₀
  · have han₁ := absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd hwf.absNoNestedRef
      (fun _ => ⟨rfl, fun u hu hok => by rw [hlook] at hu; cases hu; simp [absBorrowMutPayloadOK] at hok⟩)
    intro A' hA' w hw
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
    by_cases heq : B.absId == ownerId
    · simp only [heq, ↓reduceIte, RegionAbs.expandSymRef, List.mem_append, List.mem_singleton] at hw
      rcases hw with hwb | rfl
      · exact han₁ B hB w hwb
      · cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, absValNoNestedRef]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hw
      exact han₁ B hB w hw

end NestedReorgWF

section NestedBaseState

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Thread-local simulation frame over `OwnStateNested`, mirroring `OwnStateFrameAt`
    while reusing `ExtSymCtxPin` from `ReorgSound`. -/
def OwnStateNestedBaseFrameAt (γt : LLBC.ThreadId) (M : CoPset)
    (bMap : LLBCSharp.Var → Option PL.BlockId) (qTargets : FracMap)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (ctx : NestedResCtx GF) (Ω : State) (ρ : SemEnv Eff)
    (S_sym_ext : SymCtx := SymCtx.empty) : IProp GF :=
  iprop(∃ (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
      (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
      (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
      (fracsAbsReq fracsAbsOut : AbsId → FracMap)
      (f_pool : FracMap) (ls_pool : List LLBCSharp.Loan),
    ⌜ExtSymCtxPin S_sym_ext S_sym Ω⌝ ∗
    OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ)

private theorem OwnAbsEntryNested.getBack_isSome {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIns : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIns : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIns extraShrOuts extraShrIns ⊢
      ⌜(ρ.getBack A.absId).isSome = Bool.true⌝ ∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIns extraShrOuts extraShrIns := by
  dsimp only [OwnAbsEntryNested]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨Haddr, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hback, %hq⟩, Hraw, Hpsh, Hpmut, Hres, Hboth⟩
    isplitl []; · ipureintro; simp [hback]
    iframe Haddr
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact ⟨hback, hq⟩
    iframe Hraw Hpsh Hpmut Hres Hboth
  · iintro ⟨Haddr, %v_back, %hback, %hrest⟩
    isplitl []; · ipureintro; simp [hback]
    iframe Haddr
    iexists v_back
    ipureintro; exact ⟨hback, hrest⟩

private theorem OwnAbsListNested.getBack_isSome {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsFn extraInsFn : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsFn extraShrInsFn : AbsId → List (AbsId × IProp GF)} :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsFn extraInsFn extraShrOutsFn extraShrInsFn ⊢
      ⌜∀ B ∈ abs, (ρ.getBack B.absId).isSome = Bool.true⌝ ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsFn extraInsFn extraShrOutsFn extraShrInsFn := by
  dsimp only [OwnAbsListNested]
  refine (BI.BigSepL.bigSepL_mono fun {_ B} _ => OwnAbsEntryNested.getBack_isSome).trans ?_
  refine BI.BigSepL.bigSepL_sep_eqv.1.trans (BI.sep_mono_left ?_)
  refine BI.BigSepL.bigSepL_pure_intro.trans (BI.pure_mono fun h B hB => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB
  exact h i abs[i] (List.getElem?_eq_getElem hi)

theorem OwnStateNested.congr_env {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ ρ' : SemEnv Eff}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.getVar (.sym σ) = ρ.getVar (.sym σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.getVar (identKey id) = ρ.getVar (identKey id))
    (hback : ∀ A ∈ Ω.abs,
      if A.isStatic then (ρ'.getBack A.absId).isSome = (ρ.getBack A.absId).isSome
      else ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ' := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS,
      fun ℓ v_shr hf => ?_,
      hagree.congr_env (fun σ hnf => by simpa [SemEnv.getVar] using (hsym σ hnf).symm),
      hL_ext, hS_ext, hdag⟩, hedges⟩
    obtain ⟨u_pl, hv_s, hSℓ, hno, hvm⟩ := hval ℓ v_shr hf
    exact ⟨u_pl, hv_s, hSℓ, hno, hvm.congr_env
      (fun σ hcs => by simpa [SemEnv.getVar] using (hsym σ (not_freshSym_of_findSharedLoanVal? hf hcs)).symm)⟩
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_env (fun hnb => by simpa [SemEnv.getVar] using hid id v hget hnb) fun σ hcs => by
        simpa [SemEnv.getVar] using (hsym σ (fun hf => hf (Or.inl ⟨id, v, hget, hcs⟩))).symm) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsListNested.congr_env_back hback) $$ Habs
  · iframe Hpool Hsb

theorem OwnStateNested.extract_backs {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜∀ B ∈ Ω.abs, (ρ.getBack B.absId).isSome = Bool.true⌝ ∗
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  icases OwnAbsListNested.getBack_isSome $$ Habs with ⟨%hb, Habs⟩
  isplitl []; · ipureintro; exact hb
  iexists edges
  isplitl []; · ipureintro; exact ⟨hp, hedges⟩
  iframe Henv Habs Hpool Hsb

theorem OwnStateNestedBaseFrameAt.destr {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {ctx : NestedResCtx GF} {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      iprop(∃ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
          (uMap : Unnamed → Option LLBC.Unnamed)
          (fracsEnv loanFracsEnv : Ident → FracMap)
          (fracsAbsReq fracsAbsOut : AbsId → FracMap)
          (f_pool : FracMap) (ls_pool : List Loan) (edges : List (HandoffEdge GF)),
        ⌜ExtSymCtxPin S_sym_ext S_sym Ω⌝ ∗
        ⌜((Ω.abs.map RegionAbs.absId).Nodup ∧
          (stateValSymBs Ω).Nodup ∧
          (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
          (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
            ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
          ls_pool.Nodup ∧
          (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
          (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
          (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
            FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
              foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
          (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
            optQpLe (fracsAbsReq A.absId ℓ)
              (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ)) ∧
          (∀ ℓ q, qTargets ℓ = some q →
            Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧
            FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q) ∧
          (∀ ℓ, (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
            (S ℓ).isSome = Bool.true) ∧
          (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
            ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
              ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
          ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
          (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
            Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
          (∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
          (∀ P ∈ Ω.abs,
            (ctx.consumers P.absId).Nodup ∧
            (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
            (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
            ctx.consumers P.absId = P.consumers)) ∧
          HandoffEdgesWF Ω edges⌝ ∗
        ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
        OwnAbsListNested γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω.abs
          (edgesExtraOuts edges) (edgesExtraIns edges)
          (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
        shrTokBag γt L S f_pool ls_pool ∗
        symRawShrBagOf γt S_sym (stateValSymBs Ω)) := by
  dsimp only [OwnStateNestedBaseFrameAt, OwnStateNested]
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut,
    %f_pool, %ls_pool, %hExt, %edges, %hp, Henv, Habs, Hpool, Hsb⟩
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool, edges
  isplitl []; · ipureintro; exact hExt
  isplitl []; · ipureintro; exact hp
  iframe Henv Habs Hpool Hsb

theorem OwnStateNested.focus_id_update_acc {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : Ident} {v : Val}
    (hget : Ω id = some v) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v ∗
        (∀ (w : Val) (f_w fl_w : FracMap)
           (uMap' : Unnamed → Option LLBC.Unnamed) (bMap' : Var → Option PL.BlockId)
           (f_pool' : FracMap) (ls_pool' : List Loan),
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
          |={M}=> OwnStateNested γt M L S S_sym uMap' bMap' ctx
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id')
            fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ)) := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext,
      %hdag⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  isplitl [Hid]; · iexact Hid
  iintro %w %f_w %fl_w %uMap' %bMap' %f_pool' %ls_pool' %hp Hpool_fupd Hw
  rcases hp with ⟨hperm_w, hu_eq, hb_eq, hls', hcov', hpool_res', hshr_e', hshr_a',
    hqt', hS', hval', hagree', hL_ext_w⟩
  have hsb_perm : (stateValSymBs (Ω.set id w)).Perm (stateValSymBs Ω) := by
    dsimp only [stateValSymBs, State.set]
    exact ((stateEnvSymBs_insert_delete.trans (List.Perm.append_right _ hperm_w)).trans
      (stateEnvSymBs_delete hget).symm).append_right _
  have hedges' : HandoffEdgesWF (Ω.set id w) edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hmem⟩⟩ := hedges e he
    exact ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hmem⟩⟩
  ihave Hpool' : |={M}=> shrTokBag (GF := GF) γt L S f_pool' ls_pool' $$ [Hpool Hpool_fupd]
  · iapply Hpool_fupd $$ Hpool
  imod Hpool' with Hpool'
  imodintro
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_perm.nodup_iff.mpr hsb_nd, fun σ hm => hsb_some σ (hsb_perm.subset hm),
      hproj_some, hls', hcov', hpool_res', hshr_e', hshr_a', hqt', hS', hval', hagree',
      fun ℓ ℓ_pl hLe => ?_, hS_ext, hdag⟩, hedges'⟩
    obtain ⟨_, hnls, hnlm, hLℓ⟩ := hL_ext ℓ ℓ_pl hLe
    obtain ⟨hcl', hwnls, hwnlm⟩ := hL_ext_w ℓ ℓ_pl hLe
    refine ⟨hcl', fun hc => ?_, fun hc => ?_, hLℓ⟩
    · rcases hc with ⟨id', u', hg', hcs⟩ | ⟨B, hB, hcs⟩
      · by_cases hid' : id' = id
        · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hwnls] at hcs; cases hcs
        · rw [State.set_ne _ _ hid'] at hg'; exact hnls (.inl ⟨id', u', hg', hcs⟩)
      · exact hnls (.inr ⟨B, hB, hcs⟩)
    · rcases hc with ⟨id', u', hg', hcm⟩ | ⟨B, hB, hcm⟩
      · by_cases hid' : id' = id
        · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hwnlm] at hcm; cases hcm
        · rw [State.set_ne _ _ hid'] at hg'; exact hnlm (.inl ⟨id', u', hg', hcm⟩)
      · exact hnlm (.inr ⟨B, hB, hcm⟩)
  dsimp only [LLBCSharp.State.set]
  isplitl [Hw Hrest]
  · iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hw]; · iexact Hw
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
            (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) id' = some u' →
          OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry γt L S S_sym ρ.vars uMap' bMap'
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
              OwnIdEntry γt L S S_sym ρ.vars uMap' bMap'
                (fun id' => if id' == id then f_w else fracsEnv id')
                (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' :=
            OwnIdEntry.congr_frac (by simp [hne'.symm]) (by simp [hne'.symm])
          exact (h1.trans h2).trans h3
      iapply (BI.BigSepM.bigSepM_mono hmono) $$ Hrest
  isplitl [Habs]; · iexact Habs
  isplitl [Hpool']; · iexact Hpool'
  · have hsb_perm' : (stateValSymBs { Ω with
        env := Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env id w }).Perm (stateValSymBs Ω) := hsb_perm
    iapply (symRawShrBagOf_perm hsb_perm'.symm) $$ Hsb

theorem OwnStateNested.updateAbsVals {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hmem : A ∈ Ω.abs) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(∃ (edges : List (HandoffEdge GF)),
        ⌜((Ω.abs.map RegionAbs.absId).Nodup ∧
          (stateValSymBs Ω).Nodup ∧
          (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
          (∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
            ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
          ls_pool.Nodup ∧
          (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
          (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
          (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
            FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
              foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
          (∀ ℓ, ∀ B ∈ Ω.abs, B.containsLoanShr ℓ = Bool.true →
            optQpLe (fracsAbsReq B.absId ℓ)
              (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ)) ∧
          (∀ ℓ q, qTargets ℓ = some q →
            Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧
            FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q) ∧
          (∀ ℓ, (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
            (S ℓ).isSome = Bool.true) ∧
          (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
            ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
              ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
          ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
          (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
            Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
          (∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
          (∀ P ∈ Ω.abs,
            (ctx.consumers P.absId).Nodup ∧
            (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
            (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
            ctx.consumers P.absId = P.consumers)) ∧
          HandoffEdgesWF Ω edges⌝ ∗
        OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsAbsReq A.absId) (fracsAbsOut A.absId)
          A (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
            (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) ∗
        shrTokBag γt L S f_pool ls_pool ∗
        (∀ (vals' : List Val) (q_req' f_out' f_pool' : FracMap) (ls_pool' : List Loan),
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
          OwnAbsEntryNested γt M L S S_sym ρ ctx q_req' f_out'
            { A with vals := vals' } (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
            (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) -∗
          shrTokBag γt L S f_pool' ls_pool' -∗
          OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
            (fun a => if a == A.absId then q_req' else fracsAbsReq a)
            (fun a => if a == A.absId then f_out' else fracsAbsOut a)
            f_pool' qTargets ls_pool' L_ext S_ext (Ω.updateAbsVals A.absId vals') ρ)) := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  icases (OwnAbsListNested.focus_abs hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  iexists edges
  isplitl []; · ipureintro; exact ⟨⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res, hshr_e,
    hshr_a, hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩, hedges⟩
  isplitl [HA]; · iexact HA
  isplitl [Hpool]; · iexact Hpool
  iintro %vals' %q_req' %f_out' %f_pool' %ls_pool'
    ⟨%hperm_v, %hls', %hcov', %hpool_res', %he', %ha', %hqt', %hS', %hval', %hagree', %hL_ext_upd⟩
    HA' Hpool'
  have hnd' : ((Ω.updateAbsVals A.absId vals').abs.map RegionAbs.absId).Nodup := by
    dsimp only [LLBCSharp.State.updateAbsVals]; rw [List.map_map]
    refine (List.map_congr_left fun B _ => ?_) ▸ hnd
    by_cases h : B.absId = A.absId <;> simp [h]
  have hsb_perm : (stateValSymBs (Ω.updateAbsVals A.absId vals')).Perm (stateValSymBs Ω) := by
    dsimp only [LLBCSharp.State.updateAbsVals, stateValSymBs]
    have h1 := absValSymBs_updateAbsVals vals' hmem hnd
    have h2 := absValSymBs_removeAbs hmem hnd
    exact List.Perm.append_left _ (h1.trans ((List.Perm.append_right _ hperm_v).trans h2.symm))
  have hproj_some' : ∀ B ∈ (Ω.updateAbsVals A.absId vals').abs, ∀ p ∈ B.projs,
      p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro B hB p hp hnp
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases heq : B₀.absId = A.absId
    · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem heq; subst B₀
      simp only [beq_self_eq_true, ↓reduceIte] at hp; exact hproj_dom A hmem p hp hnp
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hp; exact hproj_dom B₀ hB₀ p hp hnp
  have hedges' : HandoffEdgesWF (Ω.updateAbsVals A.absId vals') edges :=
    HandoffEdgesWF.of_abs_id_waits hedges fun C hC =>
      ⟨if C.absId == A.absId then { C with vals := vals' } else C,
        List.mem_map_of_mem hC, by split <;> rfl, fun w hw => by split <;> exact hw⟩
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.updateAbsVals A.absId vals').containsLoan ℓ ∧
      ¬ (Ω.updateAbsVals A.absId vals').containsLoanShr ℓ ∧
      ¬ (Ω.updateAbsVals A.absId vals').containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨_, hnls, hnlm, hLℓ⟩ := hL_ext ℓ ℓ_pl hLe
    obtain ⟨hcl', hAnls, hAnlm⟩ := hL_ext_upd ℓ ℓ_pl hLe
    refine ⟨hcl', fun hc => ?_, fun hc => ?_, hLℓ⟩
    · rcases hc with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact hnls (.inl ⟨id, v, hg, hc⟩)
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases heq : B₀.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem heq; subst B₀
          simp only [beq_self_eq_true, ↓reduceIte] at hc; rw [hAnls] at hc; cases hc
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc
          exact hnls (.inr ⟨B₀, hB₀, hc⟩)
    · rcases hc with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact hnlm (.inl ⟨id, v, hg, hc⟩)
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases heq : B₀.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem heq; subst B₀
          simp only [beq_self_eq_true, ↓reduceIte] at hc; rw [hAnlm] at hc; cases hc
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc
          exact hnlm (.inr ⟨B₀, hB₀, hc⟩)
  have hdag' : ∀ P ∈ (Ω.updateAbsVals A.absId vals').abs,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔
        ∃ C ∈ (Ω.updateAbsVals A.absId vals').abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers := by
    intro P hP
    obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
    have hP_id : (if P₀.absId == A.absId then { P₀ with vals := vals' } else P₀).absId = P₀.absId := by
      split <;> rfl
    have hP_eo : (if P₀.absId == A.absId then { P₀ with vals := vals' } else P₀).edgeOutTys = P₀.edgeOutTys := by
      split <;> rfl
    have hP_eof : ∀ cid, (if P₀.absId == A.absId then { P₀ with vals := vals' } else P₀).edgeOutTysFor cid =
        P₀.edgeOutTysFor cid := fun cid => by
      dsimp only [RegionAbs.edgeOutTysFor]; rw [hP_eo]
    have hP_cons : (if P₀.absId == A.absId then { P₀ with vals := vals' } else P₀).consumers = P₀.consumers := by
      dsimp only [RegionAbs.consumers]; rw [hP_eo]
    obtain ⟨hnd_p, hiff_p, hct_p, hc_p⟩ := hdag P₀ hP₀
    refine ⟨by rwa [hP_id], fun cid => ?_, fun cid => by rw [hP_id, hP_eof]; exact hct_p cid,
      by rw [hP_id, hP_cons]; exact hc_p⟩
    rw [hP_id, hiff_p cid]
    constructor
    · rintro ⟨C₀, hC₀, rfl, hw₀⟩
      refine ⟨if C₀.absId == A.absId then { C₀ with vals := vals' } else C₀, List.mem_map_of_mem hC₀, ?_, ?_⟩
      · split <;> rfl
      · split <;> exact hw₀
    · rintro ⟨C, hC, rfl, hw⟩
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      refine ⟨C₀, hC₀, ?_, ?_⟩
      · split <;> rfl
      · split at hw <;> exact hw
  iexists edges
  isplitl []
  · ipureintro
    exact ⟨⟨hnd', hsb_perm.nodup_iff.mpr hsb_nd, fun σ hm => hsb_dom σ (hsb_perm.subset hm),
      hproj_some', hls', hcov', hpool_res', he', ha', hqt', hS', hval', hagree', hL_ext', hS_ext,
      hdag'⟩, hedges'⟩
  isplitl [Henv]; · exact .rfl
  dsimp only [LLBCSharp.State.updateAbsVals]
  isplitl [Habs_rem HA']
  · iapply (OwnAbsListNested.updateAbsVals hnd hmem).mpr
    isplitl [HA']; · simp only [beq_self_eq_true, ↓reduceIte]; iexact HA'
    · iapply (OwnAbsListNested.congr_fracs (fun B hB => by
        have hne : B.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hB).2
        simp [beq_false_of_ne hne]) (fun B hB => by
        have hne : B.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hB).2
        simp [beq_false_of_ne hne])) $$ Habs_rem
  isplitl [Hpool']; · iexact Hpool'
  · have hsb_perm' : (stateValSymBs { Ω with
        abs := Ω.abs.map fun A_1 => if (A_1.absId == A.absId) = true then { A_1 with vals := vals' } else A_1 }).Perm
          (stateValSymBs Ω) := hsb_perm
    iapply (symRawShrBagOf_perm hsb_perm'.symm) $$ Hsb

end NestedBaseState

section NestedExpandPair

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem State.abs_map_projs_update' {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem ExtSymCtxPin.of_update' {S_sym_ext S_sym S_sym' : SymCtx} {Ω Ω' : State}
    {h : Hole} {w : Val} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hupd : Ω.update h w = some Ω')
    (hw : ∀ σ, (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → w.containsSym σ = Bool.false)
    (hS : ∀ σ sr, S_sym_ext σ = some sr →
      (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → S_sym' σ = S_sym σ) :
    ExtSymCtxPin S_sym_ext S_sym' Ω' := by
  intro σ sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  have hprojs := State.abs_map_projs_update' hupd
  refine ⟨?_, ?_, ?_, (hS σ sr hs ⟨A, hA, τ, R, hp⟩ hnv).trans hss⟩
  · obtain ⟨A', hA', hp'⟩ := List.mem_map.mp (hprojs ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA)
    exact ⟨A', hA', τ, R, hp' ▸ hp⟩
  · intro A' hA' p hp' hpl hpid
    obtain ⟨B, hB, hpB⟩ := List.mem_map.mp (hprojs.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA')
    exact hnl B hB p (hpB ▸ hp') hpl hpid
  · intro hc
    rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
    · have hwf := hw σ ⟨A, hA, τ, R, hp⟩ hnv
      rw [hwf] at hwc; cases hwc
    · exact hnv hΩc

private theorem Val.countLoanShr_expandPair {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {z z' : Val} {vh : ValHole} (ℓ : Loan)
    (hlook : z.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : z.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some z') :
    z'.countLoanShr ℓ = z.countLoanShr ℓ := by
  induction z generalizing vh z' with
  | sym _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; rfl
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      · obtain ⟨_, h₀, rfl⟩ := hupd; simp [Val.countLoanShr, ih₀ hlook h₀]
      · obtain ⟨_, h₁, rfl⟩ := hupd; simp [Val.countLoanShr, ih₁ hlook h₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨_, h₀, rfl⟩ := hupd; simp [Val.countLoanShr, ih hlook h₀]
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

private theorem Val.findSharedLoan?_expandPair {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {z z' w : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : z.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : z.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some z')
    (hcnt : z.countLoanShr ℓ ≤ 1) (hf : z.findSharedLoan? ℓ = some w) :
    ∃ w', z'.findSharedLoan? ℓ = some w' ∧
      (w' = w ∨ ∃ vh_w, w.lookup vh_w = some (.sym σ (.pair τ₀ τ₁)) ∧
        w.update vh_w (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w') := by
  induction z generalizing vh z' with
  | loanShr ℓ₀ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hupd
      simp only [Val.findSharedLoan?] at hf ⊢
      by_cases h : ℓ₀ == ℓ
      · simp only [h, ↓reduceIte, Option.some.injEq] at hf ⊢; subst hf
        exact ⟨z₀', rfl, Or.inr ⟨vh', hlook, hz₀⟩⟩
      · simp only [h] at hf ⊢
        simp only [Val.countLoanShr] at hcnt
        exact ih hlook hz₀ (Nat.le_trans (Nat.le_add_left _ _) hcnt) hf
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      simp only [Val.countLoanShr] at hcnt
      simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      · obtain ⟨z₀', hz₀, rfl⟩ := hupd
        simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse]
        cases hf₀ : z₀.findSharedLoan? ℓ with
        | some w₀ =>
          rw [hf₀] at hf; cases hf
          obtain ⟨w', hfw', hrel⟩ := ih₀ hlook hz₀ (by omega) hf₀
          rw [hfw']; exact ⟨w', rfl, hrel⟩
        | none =>
          rw [hf₀] at hf
          have hc₀ : z₀'.countLoanShr ℓ = 0 := by
            rw [Val.countLoanShr_expandPair ℓ hlook hz₀]; exact Val.findSharedLoan?_eq_none_iff.mp hf₀
          rw [Val.findSharedLoan?_eq_none_iff.mpr hc₀]; exact ⟨w, hf, Or.inl rfl⟩
      · obtain ⟨z₁', hz₁, rfl⟩ := hupd
        simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse]
        cases hf₀ : z₀.findSharedLoan? ℓ with
        | some w₀ => rw [hf₀] at hf; cases hf; exact ⟨w, rfl, Or.inl rfl⟩
        | none => rw [hf₀] at hf; exact ih₁ hlook hz₁ (by omega) hf
  | left z₀ _ ih | right z₀ _ ih | borrowMut _ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hupd
      simp only [Val.findSharedLoan?] at hf ⊢
      exact ih hlook hz₀ hcnt hf
  | _ => simp [Val.findSharedLoan?] at hf

private theorem State.findSharedLoanVal?_expandPair {Ω Ω' : State} {h : Hole}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {ℓ : Loan} {w : Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (_huniq : h.UniqueAbsIn Ω) (hf : Ω.findSharedLoanVal? ℓ = some w) :
    ∃ w', Ω'.findSharedLoanVal? ℓ = some w' ∧
      (w' = w ∨ ∃ vh_w, w.lookup vh_w = some (.sym σ (.pair τ₀ τ₁)) ∧
        w.update vh_w (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w') := by
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget₀, hvl₀, hvu₀, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hia hlook hupd
    rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ)] at hf
    simp only [State.findSharedLoanVal?_eq_some_iff (hu' ℓ)]
    rcases hf with ⟨id', z, hg', hfz⟩ | ⟨A, hA, z, hz, hfz⟩
    · by_cases heq : id' = id₀
      · subst heq; rw [hget₀] at hg'; cases hg'
        obtain ⟨w', hfw', hrel⟩ := Val.findSharedLoan?_expandPair hvl₀ hvu₀ ((hu ℓ).1 id' v_r hget₀) hfz
        exact ⟨w', Or.inl ⟨id', v_r', State.set_self .., hfw'⟩, hrel⟩
      · exact ⟨w, Or.inl ⟨id', z, by rw [State.set_ne _ _ heq]; exact hg', hfz⟩, Or.inl rfl⟩
    · exact ⟨w, Or.inr ⟨A, hA, z, hz, hfz⟩, Or.inl rfl⟩
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind₀, hidx₀, hlt₀, hvl₀, hvu₀, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA₀ : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind₀
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind₀
    rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ)] at hf
    simp only [State.findSharedLoanVal?_eq_some_iff (hu' ℓ)]
    rcases hf with ⟨id', z, hg', hfz⟩ | ⟨B, hB, z, hz, hfz⟩
    · exact ⟨w, Or.inl ⟨id', z, hg', hfz⟩, Or.inl rfl⟩
    · by_cases heq_id : B.absId = absId
      · have hBA : B = A := abs_eq_of_nodup_absId hall hB hA₀ (heq_id.trans hAid.symm)
        subst B
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
        by_cases heq_j : j = idx
        · subst heq_j
          have hzr : z = v_r := by
            have h₁ : A.vals[j]? = some z := by rw [← hj_eq]; exact getElem?_pos A.vals j hj_lt
            rw [hidx₀] at h₁; exact (Option.some.inj h₁).symm
          have hle : z.countLoanShr ℓ ≤ 1 := by
            have hsum := (hu ℓ).2.2.1
            have le_sum : ∀ {x : Nat} {xs : List Nat}, x ∈ xs → x ≤ xs.sum := fun {x xs} hx => by
              induction xs with
              | nil => cases hx
              | cons a tl ih =>
                rcases List.mem_cons.mp hx with rfl | htl
                · simp
                · have := ih htl; simp only [List.sum_cons]; omega
            exact Nat.le_trans
              (le_sum (List.mem_map_of_mem (f := Val.countLoanShr ℓ) hz))
              (Nat.le_trans (le_sum (List.mem_map_of_mem
                (f := fun B => listSumCnt (Val.countLoanShr ℓ) B.vals) hA₀)) hsum)
          rw [← hzr] at hvl₀ hvu₀
          obtain ⟨w', hfw', hrel⟩ := Val.findSharedLoan?_expandPair hvl₀ hvu₀ hle hfz
          refine ⟨w', Or.inr ⟨{ A with vals := A.vals.set j v_r' },
            List.mem_map.mpr ⟨A, hA₀, by simp [hAid]⟩,
            v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hlt₀, by simp⟩, hfw'⟩, hrel⟩
        · have hz_mem : z ∈ (A.vals.set idx v_r') := by
            rw [← hj_eq]; exact List.mem_iff_getElem.mpr
              ⟨j, by simpa using hj_lt, by simp [List.getElem_set_ne (Ne.symm heq_j)]⟩
          refine ⟨w, Or.inr ⟨{ A with vals := A.vals.set idx v_r' },
            List.mem_map.mpr ⟨A, hA₀, by simp [hAid]⟩, z, hz_mem, hfz⟩, Or.inl rfl⟩
      · refine ⟨w, Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne heq_id]⟩, z, hz, hfz⟩, Or.inl rfl⟩

private theorem evalVal_expandPair_both {Ω Ω' : State} {ρ ρ' : DataEnv}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal} {h : Hole}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hρ_σ : ρ.lookup? (.sym σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hv₀) (hρ₁ : ρ'.lookup? (.sym σ₁) = some hv₁)
    (hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ'))
    (hsym_in : ∀ ℓ' w', Ω.findSharedLoanVal? ℓ' = some w' → ∀ σ', w'.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') :
    ∀ w hv?, EvalValData Ω ρ w hv? →
      (∀ σ', w.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') →
      EvalValData Ω' ρ' w hv? ∧
        ∀ vh_w w', w.lookup vh_w = some (.sym σ (.pair τ₀ τ₁)) →
          w.update vh_w (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
          EvalValData Ω' ρ' w' hv? := by
  intro w hv? he hw_sym
  induction he with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | ignored _ =>
    refine ⟨by constructor, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | sym σ' τ' =>
    have heq' : ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ') :=
      hρ_old σ' (hw_sym σ' (by simp [Val.containsSym]))
    refine ⟨by rw [← heq']; exact .sym σ' τ', fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlk hup
      rcases hlk with ⟨rfl, hτ⟩; cases hτ; subst hup
      have hs0 := EvalValData.sym (Ω := Ω') (ρ := ρ') σ₀ τ₀; rw [hρ₀] at hs0
      have hs1 := EvalValData.sym (Ω := Ω') (ρ := ρ') σ₁ τ₁; rw [hρ₁] at hs1
      simpa [pairDataOpt, hρ_σ] using EvalValData.pair hs0 hs1
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | symB σ' τ' =>
    have heq' : ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ') :=
      hρ_old σ' (hw_sym σ' (by simp [Val.containsSym]))
    refine ⟨by rw [← heq']; exact .symB σ' τ', fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair _ _ ih₀ ih₁ =>
    have h0 := ih₀ fun σ' hc => hw_sym σ' (by simp [Val.containsSym, hc])
    have h1 := ih₁ fun σ' hc => hw_sym σ' (by simp [Val.containsSym, hc])
    refine ⟨.pair h0.1 h1.1, fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlk hup <;> try contradiction
      · obtain ⟨w₀', h₀, rfl⟩ := hup; exact .pair (h0.2 vh' w₀' hlk h₀) h1.1
      · obtain ⟨w₁', h₁, rfl⟩ := hup; exact .pair h0.1 (h1.2 vh' w₁' hlk h₁)
  | left τ _ ih | right τ _ ih | borrowMut τ _ ih | loanShr τ _ ih =>
    have h0 := ih hw_sym
    refine ⟨by first | exact .left τ h0.1 | exact .right τ h0.1 | exact .borrowMut τ h0.1 | exact .loanShr τ h0.1,
      fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlk hup <;> try contradiction
      obtain ⟨w₀', h₀, rfl⟩ := hup
      first | exact .left τ (h0.2 vh' w₀' hlk h₀) | exact .right τ (h0.2 vh' w₀' hlk h₀)
            | exact .borrowMut τ (h0.2 vh' w₀' hlk h₀) | exact .loanShr τ (h0.2 vh' w₀' hlk h₀)
  | @borrowShr ℓ₀ τ w₀ hv_w hfind _ ih =>
    obtain ⟨w₀', hfind', hrel⟩ := State.findSharedLoanVal?_expandPair hall hu hu' hlook hupd huniq hfind
    have h0 := ih (hsym_in ℓ₀ w₀ hfind)
    have hev : EvalValData Ω' ρ' (.borrowShr ℓ₀ τ) hv_w := by
      rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
      · exact .borrowShr τ hfind' h0.1
      · exact .borrowShr τ hfind' (h0.2 vh_w w₀' hlk hup)
    refine ⟨hev, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | @borrowRes ℓ₀ τ w₀ hv_w hfind _ ih =>
    obtain ⟨w₀', hfind', hrel⟩ := State.findSharedLoanVal?_expandPair hall hu hu' hlook hupd huniq hfind
    have h0 := ih (hsym_in ℓ₀ w₀ hfind)
    have hev : EvalValData Ω' ρ' (.borrowRes ℓ₀ τ) hv_w := by
      rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
      · exact .borrowRes τ hfind' h0.1
      · exact .borrowRes τ hfind' (h0.2 vh_w w₀' hlk hup)
    refine ⟨hev, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem Val.expandPair_props {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {v v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : v.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v') :
    v'.ty = v.ty ∧
    activeLoanMutTys v' = activeLoanMutTys v ∧ activeBorrowMutTys v' = activeBorrowMutTys v ∧
    valAllSymBs v' = valAllSymBs v ∧
    (∀ ℓ, v'.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ ∧
          v'.containsLoanShr ℓ = v.containsLoanShr ℓ ∧
          v'.containsLoan ℓ = v.containsLoan ℓ ∧
          v'.containsLoanMut ℓ = v.containsLoanMut ℓ) ∧
    (∀ ℓ, v'.containsTopBorrowShrRes ℓ = v.containsTopBorrowShrRes ℓ) := by
  induction v generalizing vh v' with
  | sym σ' τ' =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlook hupd
      rcases hlook with ⟨rfl, rfl⟩; subst hupd
      exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | pair _ _ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      · obtain ⟨v₀', h₀, rfl⟩ := hupd; obtain ⟨p0, p1, p2, p3, p4, p5⟩ := ih₀ hlook h₀
        exact ⟨by simp [Val.ty, p0], by simp [activeLoanMutTys, p1],
          by simp [activeBorrowMutTys, p2], by simp [valAllSymBs, p3],
          fun ℓ => by simp [Val.containsBorrowShrRes, Val.containsLoanShr, Val.containsLoan,
            Val.containsLoanMut, p4 ℓ],
          fun ℓ => by simp [Val.containsTopBorrowShrRes, p5 ℓ]⟩
      · obtain ⟨v₁', h₁, rfl⟩ := hupd; obtain ⟨p0, p1, p2, p3, p4, p5⟩ := ih₁ hlook h₁
        exact ⟨by simp [Val.ty, p0], by simp [activeLoanMutTys, p1],
          by simp [activeBorrowMutTys, p2], by simp [valAllSymBs, p3],
          fun ℓ => by simp [Val.containsBorrowShrRes, Val.containsLoanShr, Val.containsLoan,
            Val.containsLoanMut, p4 ℓ],
          fun ℓ => by simp [Val.containsTopBorrowShrRes, p5 ℓ]⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨v₀', h₀, rfl⟩ := hupd; obtain ⟨p0, p1, p2, p3, p4, p5⟩ := ih hlook h₀
      first
      | exact ⟨by simp [Val.ty, p0], p1, p2, p3,
          fun ℓ => by simp [Val.containsBorrowShrRes, Val.containsLoanShr, Val.containsLoan, Val.containsLoanMut, p4 ℓ],
          fun ℓ => by simp [Val.containsTopBorrowShrRes, p5 ℓ]⟩
      | exact ⟨by simp [Val.ty, p0], p1, by simp [activeBorrowMutTys, p0], p3,
          fun ℓ => by simp [Val.containsBorrowShrRes, Val.containsLoanShr, Val.containsLoan, Val.containsLoanMut, p4 ℓ],
          fun ℓ => by simp [Val.containsTopBorrowShrRes, p5 ℓ]⟩
      | exact ⟨p0, p1, p2, p3,
          fun ℓ => by simp [Val.containsBorrowShrRes, Val.containsLoanShr, Val.containsLoan, Val.containsLoanMut, p4 ℓ],
          fun ℓ => by simp [Val.containsTopBorrowShrRes]⟩
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

private theorem ValMatchesLLBCShr.expandPair {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ' : DataEnv}
    {S_sym : SymCtx} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal}
    (hρσ : ρ'.lookup? (.sym σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hv₀)
    (hρ₁ : ρ'.lookup? (.sym σ₁) = some hv₁) :
    ∀ {w w' : Val} {vh : ValHole} {u_pl : LLBC.Val} {hv_s : DataVal},
      w.lookup vh = some (.sym σ (.pair τ₀ τ₁)) →
      w.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
      ValMatchesLLBCShr L S ρ' w u_pl hv_s S_sym →
      ValMatchesLLBCShr L S ρ' w' u_pl hv_s S_sym := by
  intro w
  induction w with
  | sym σ' τ' =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlk hup
      rcases hlk with ⟨rfl, rfl⟩; subst hup
      rcases hvm with ⟨hρ_s, hp_pair, _⟩
      rw [hρσ] at hρ_s; cases hρ_s
      obtain ⟨v₀, v₁, hv₀', hv₁', rfl, heq_p, hp₀, hp₁⟩ := ShrPlainValTy.inv_pair hp_pair
      cases heq_p
      exact ⟨v₀, v₁, hv₀, hv₁, rfl, rfl, ⟨hρ₀, hp₀, hp₀.sizeof_eq⟩, ⟨hρ₁, hp₁, hp₁.sizeof_eq⟩⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair z₀ z₁ ih₀ ih₁ =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      · obtain ⟨z₀', hz₀, rfl⟩ := hup; exact ⟨u₀, u₁, h₀, h₁, rfl, rfl, ih₀ hlk hz₀ hm₀, hm₁⟩
      · obtain ⟨z₁', hz₁, rfl⟩ := hup; exact ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, ih₁ hlk hz₁ hm₁⟩
  | left z₀ _ ih | right z₀ _ ih =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup; exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hlk hz₀ hm₀⟩
  | borrowMut _ z₀ ih =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨u₀, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup; exact ⟨u₀, rfl, ih hlk hz₀ hm₀⟩
  | loanShr _ z₀ ih =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨hS₀, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup; exact ⟨hS₀, ih hlk hz₀ hm₀⟩
  | _ =>
    intro _ vh _ _ hlk _ _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem OwnShrPayload.expandPair_at_hole {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {ρ' : DataEnv} {S_sym : SymCtx} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal}
    (hρσ : ρ'.lookup? (.sym σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hv₀)
    (hρ₁ : ρ'.lookup? (.sym σ₁) = some hv₁) :
    ∀ {w w' : Val} {vh : ValHole} {q_amb : PosFrac} {a : PL.Addr} {fb fl : FracMap}
      {u_llbc : LLBC.Val} {hv : DataVal},
      w.lookup vh = some (.sym σ (.pair τ₀ τ₁)) →
      w.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
      OwnShrPayload (GF := GF) γt L S ρ' q_amb a fb fl w u_llbc hv S_sym ⊢
        OwnShrPayload γt L S ρ' q_amb a fb fl w' u_llbc hv S_sym := by
  intro w
  induction w with
  | sym σ' τ' =>
    intro w' vh q_amb a fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlk hup
      rcases hlk with ⟨rfl, rfl⟩; subst hup
      dsimp only [OwnShrPayload]
      iintro ⟨⟨%hρ_u, %hp_pair, _, %hfb, %hfl⟩, Hcells⟩
      rw [hρσ] at hρ_u; cases hρ_u
      obtain ⟨v₀, v₁, hv₀', hv₁', rfl, heq_p, hp₀, hp₁⟩ := ShrPlainValTy.inv_pair hp_pair
      cases heq_p
      dsimp only [shrValCellsN]; icases Hcells with ⟨Hc₀, Hc₁⟩
      iexists v₀, v₁, hv₀, hv₁, FracMap.empty, FracMap.empty, FracMap.empty, FracMap.empty
      isplitl []; · ipureintro; exact ⟨rfl, rfl, by rw [hfb, FracMap.add_empty], by rw [hfl, FracMap.add_empty]⟩
      isplitl [Hc₀]
      · dsimp only [PosFrac.step]; iframe Hc₀; ipureintro; exact ⟨hρ₀, hp₀, hp₀.sizeof_eq, rfl, rfl⟩
      · dsimp only [PosFrac.step]; iframe Hc₁; ipureintro; exact ⟨hρ₁, hp₁, hp₁.sizeof_eq, rfl, rfl⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair z₀ z₁ ih₀ ih₁ =>
    intro w' vh q_amb a fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      dsimp only [OwnShrPayload]
      iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      · obtain ⟨z₀', hz₀, rfl⟩ := hup
        dsimp only [OwnShrPayload]
        iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        isplitl [H₀]; · iapply (ih₀ hlk hz₀) $$ H₀
        · iexact H₁
      · obtain ⟨z₁', hz₁, rfl⟩ := hup
        dsimp only [OwnShrPayload]
        iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        isplitl [H₀]; · iexact H₀
        · iapply (ih₁ hlk hz₁) $$ H₁
  | left z₀ _ ih | right z₀ _ ih =>
    intro w' vh q_amb a fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnShrPayload]
      iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
      iexists u₀, τ', h₀; iframe Htag Hpad
      isplitl []; · ipureintro; exact hp
      iapply (ih hlk hz₀) $$ Hsub
  | borrowMut _ z₀ ih =>
    intro w' vh q_amb a fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnShrPayload]
      iintro ⟨%a', %v_in, %heq, #Haddr, Hptr, Hsub⟩
      iexists a', v_in; iframe Haddr Hptr
      isplitl []; · ipureintro; exact heq
      iapply (ih hlk hz₀) $$ Hsub
  | loanShr _ z₀ ih =>
    intro w' vh q_amb a fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnShrPayload]
      iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
      iexists q_k, q_o, v_in, fl_in; iframe Haddr
      isplitl []; · ipureintro; exact hp
      iapply (ih hlk hz₀) $$ Hsub
  | _ =>
    intro _ vh _ _ _ _ _ _ hlk _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem OwnValLoanFrac.expandPair_at_hole {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {ρ' : DataEnv} {S_sym : SymCtx} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal}
    (hρσ : ρ'.lookup? (.sym σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hv₀)
    (hρ₁ : ρ'.lookup? (.sym σ₁) = some hv₁) :
    ∀ {w w' : Val} {vh : ValHole} {fb fl : FracMap} {u_llbc : LLBC.Val} {hv : DataVal},
      w.lookup vh = some (.sym σ (.pair τ₀ τ₁)) →
      w.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
      OwnValLoanFrac (GF := GF) γt L S ρ' fb fl w u_llbc hv S_sym ⊢
        OwnValLoanFrac γt L S ρ' fb fl w' u_llbc hv S_sym := by
  intro w
  induction w with
  | sym σ' τ' =>
    intro w' vh fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlk hup
      rcases hlk with ⟨rfl, rfl⟩; subst hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨%hρ_u, %hp_pair, _, %hfb, %hfl⟩
      rw [hρσ] at hρ_u; cases hρ_u
      obtain ⟨v₀, v₁, hv₀', hv₁', rfl, heq_p, hp₀, hp₁⟩ := OwnPlainValTy.inv_pair hp_pair
      cases heq_p
      iexists v₀, v₁, hv₀, hv₁, FracMap.empty, FracMap.empty, FracMap.empty, FracMap.empty
      isplitl []; · ipureintro; exact ⟨rfl, rfl, by rw [hfb, FracMap.add_empty], by rw [hfl, FracMap.add_empty]⟩
      isplitl []
      · ipureintro; exact ⟨hρ₀, hp₀, hp₀.sizeof_eq, rfl, rfl⟩
      · ipureintro; exact ⟨hρ₁, hp₁, hp₁.sizeof_eq, rfl, rfl⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair z₀ z₁ ih₀ ih₁ =>
    intro w' vh fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      · obtain ⟨z₀', hz₀, rfl⟩ := hup
        dsimp only [OwnValLoanFrac]
        iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        isplitl [H₀]; · iapply (ih₀ hlk hz₀) $$ H₀
        · iexact H₁
      · obtain ⟨z₁', hz₁, rfl⟩ := hup
        dsimp only [OwnValLoanFrac]
        iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        isplitl [H₀]; · iexact H₀
        · iapply (ih₁ hlk hz₁) $$ H₁
  | left z₀ _ ih | right z₀ _ ih =>
    intro w' vh fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨%u₀, %τ', %h₀, %hp, Hsub⟩
      iexists u₀, τ', h₀; isplitl []; · ipureintro; exact hp
      iapply (ih hlk hz₀) $$ Hsub
  | borrowMut _ z₀ ih =>
    intro w' vh fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨%v_in, %heq, Hsub⟩
      iexists v_in; isplitl []; · ipureintro; exact heq
      iapply (ih hlk hz₀) $$ Hsub
  | loanShr _ z₀ _ =>
    intro w' vh fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
      iexists q_k, q_o, a, v_in, fl_in; iframe Haddr
      isplitl []; · ipureintro; exact hp
      iapply (OwnShrPayload.expandPair_at_hole hρσ hρ₀ hρ₁ hlk hz₀) $$ Hsub
  | _ =>
    intro _ vh _ _ _ _ hlk _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem expandPair_abs_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {m : SymMode} {Ω Ω' : State} {ρ : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hia : h.insideAbs = Bool.true)
    (hρ_σ : ρ.getVar (.sym σ) = some (.pair hv₀ hv₁))
    (hwt₀ : DataValHasTy hv₀ (eraseTyData τ₀))
    (hwt₁ : DataValHasTy hv₁ (eraseTyData τ₁))
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      ⌜NestedReorgBaseWF Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁)⌝ ∗
      OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω'
        ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁) S_sym_ext := by
  let ρ' := (ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁
  have hwf' := hwf.preserves_expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq hwt₀ hwt₁
  obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
  obtain ⟨_, hlm_eq, hbm_eq, hsymbs_eq, hloan_eq, htbr_eq⟩ := Val.expandPair_props hvl hvu
  have hflat_eq : ∀ {α : Type} (f : Val → List α) (vs : List Val) (i : Nat),
      vs[i]? = some v_r → f v_r' = f v_r → (vs.set i v_r').flatMap f = vs.flatMap f := by
    intro α f vs i; induction vs generalizing i <;> cases i <;> simp_all
  have hany_eq : ∀ (p : Val → Bool) (vs : List Val) (i : Nat),
      vs[i]? = some v_r → p v_r' = p v_r → (vs.set i v_r').any p = vs.any p := by
    intro p vs i; induction vs generalizing i <;> cases i <;> simp_all
  let A' : RegionAbs := { A with vals := A.vals.set idx v_r' }
  have hA'_lm : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := hflat_eq _ A.vals idx hidx hlm_eq
  have hA'_bm : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := hflat_eq _ A.vals idx hidx hbm_eq
  have hA'_br : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ :=
    fun ℓ => hany_eq (Val.containsBorrowShrRes ℓ) A.vals idx hidx (hloan_eq ℓ).1
  have hA'_tbr : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ :=
    fun ℓ => hany_eq (Val.containsTopBorrowShrRes ℓ) A.vals idx hidx (htbr_eq ℓ)
  have hA'_ls : ∀ ℓ, A'.containsLoanShr ℓ = A.containsLoanShr ℓ :=
    fun ℓ => hany_eq (Val.containsLoanShr ℓ) A.vals idx hidx (hloan_eq ℓ).2.1
  have hA'_cl : ∀ ℓ, A'.containsLoan ℓ = A.containsLoan ℓ := fun ℓ => by
    simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan, A']
    rw [hany_eq (Val.containsLoan ℓ) A.vals idx hidx (hloan_eq ℓ).2.2.1]
  have hA'_cm : ∀ ℓ, A'.containsLoanMut ℓ = A.containsLoanMut ℓ :=
    fun ℓ => hany_eq (Val.containsLoanMut ℓ) A.vals idx hidx (hloan_eq ℓ).2.2.2
  have hA'_symbs : A'.vals.flatMap valAllSymBs = A.vals.flatMap valAllSymBs :=
    hflat_eq valAllSymBs A.vals idx hidx hsymbs_eq
  have hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hnf => by
    have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    have hne₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
    simp [ρ', SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀]
  have hρ_id : ∀ id v, Ω.get? id = some v → v.isBot = Bool.false →
      ρ'.getVar (identKey id) = ρ.getVar (identKey id) := fun id _ _ _ => by
    simp [ρ', SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, identKey_ne_sym]
  have hρ_back : ∀ B ∈ Ω.abs,
      if B.isStatic then (ρ'.getBack B.absId).isSome = (ρ.getBack B.absId).isSome
      else ρ'.getBack B.absId = ρ.getBack B.absId := fun _ _ => by split <;> rfl
  have hnot_fresh_σ : ¬ Ω.FreshSym σ := fun hfr => by
    refine hfr (Or.inr ⟨A, hA, ?_⟩)
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨v_r, List.mem_of_getElem? hidx,
      containsSym_of_valContainsSymWithTy
        (valContainsSymWithTy_of_lookup (τ := τ₀.pair τ₁) hvl (by simp [valContainsSymWithTy]))⟩
  have hρ₀ : ρ'.vars.lookup? (.sym σ₀) = some hv₀ := by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ₁ : ρ'.vars.lookup? (.sym σ₁) = some hv₁ := by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
  have hρ'_σ : ρ'.vars.lookup? (.sym σ) = some (.pair hv₀ hv₁) := (hρ_old σ hnot_fresh_σ).trans hρ_σ
  iintro Hframe
  isplitl []; · ipureintro; exact hwf'
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges,
      %hExt, ⟨⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env,
        %hshr_abs, %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  ihave Hstate_ρ' : OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ' $$ [Henv Habs Hpool Hsb]
  · iapply (OwnStateNested.congr_env hρ_old hρ_id hρ_back)
    dsimp only [OwnStateNested]; iexists edges
    isplitl []
    · ipureintro; exact ⟨⟨habs_nodup, hsb_nd, hsb_dom, hproj_dom, hls_nodup, hpool_mem, hpool_res,
        hshr_env, hshr_abs, hq, hS, hval, hagree, hL_ext, hS_ext, hdag⟩, hedges⟩
    iframe Henv Habs Hpool Hsb
  icases (OwnStateNested.updateAbsVals hA) $$ Hstate_ρ' with ⟨%edges', _, HabsA, Hpool', Hclose⟩
  icases OwnAbsEntryNested.extract_dom $$ HabsA with ⟨HabsA, ⟨%hq_req, _⟩⟩
  ihave HabsA' : OwnAbsEntryNested γt M L S S_sym ρ' ctx (fracsReq A.absId) (fracsOut A.absId) A'
      (edgesExtraOuts edges' A.absId) (edgesExtraIns edges' A.absId)
      (edgesExtraShrOuts edges' A.absId) (edgesExtraShrIns edges' A.absId) $$ [HabsA]
  · iapply (OwnAbsEntryNested.congr_abs (A := A) (A' := A') rfl hA'_lm hA'_bm hA'_tbr
      (fun ℓ hq' => by rw [hA'_ls]; exact hq_req ℓ hq') rfl rfl
      (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
        (ShrSkelLe.of_noLoanShr (by simp [valHasNoLoanShr]))))
      (hstaticWF := fun hs _ =>
        hwf'.staticRegionsWF.staticWF_of_isStatic
          (List.mem_map.mpr ⟨A, hA, by simp [hAid, A']⟩) hs)) $$ HabsA
  dsimp only [OwnStateNestedBaseFrameAt]
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv,
    (fun a => if a == A.absId then fracsReq A.absId else fracsReq a),
    (fun a => if a == A.absId then fracsOut A.absId else fracsOut a), f_pool, ls_pool
  isplitl []
  · ipureintro
    exact ExtSymCtxPin.of_update' hExt hupd
      (fun σ' ⟨B, hB, τ_b, R_b, hp⟩ _ => by
        have hcs : Ω.containsSym σ' := .inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hp, by simp [AbsProj.containsSym]⟩⟩
        have hne₀ : σ₀ ≠ σ' := fun he => hfresh₀ (he ▸ hcs)
        have hne₁ : σ₁ ≠ σ' := fun he => hfresh₁ (he ▸ hcs)
        simp [Val.containsSym, hne₀.symm, hne₁.symm])
      (fun _ _ _ _ _ => rfl)
  rw [← hAid]
  iapply Hclose $$ %(A.vals.set idx v_r') %(fracsReq A.absId) %(fracsOut A.absId) %f_pool %ls_pool [] HabsA' Hpool'
  ipureintro
  have hreq_eq : (fun a => if a == A.absId then fracsReq A.absId else fracsReq a) = fracsReq :=
    funext fun a => by by_cases ha : a = A.absId <;> simp [ha]
  have hout_eq : (fun a => if a == A.absId then fracsOut A.absId else fracsOut a) = fracsOut :=
    funext fun a => by by_cases ha : a = A.absId <;> simp [ha]
  have hfold_eq : foldAbsFrac (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).abs
      (fun a => if a == A.absId then fracsOut A.absId else fracsOut a) =
      foldAbsFrac Ω.abs fracsOut := by
    rw [hout_eq]; exact foldAbsFrac_updateAbsVals fracsOut A.absId (A.vals.set idx v_r')
  have hcls_back : ∀ ℓ, (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
    rintro ℓ (⟨id, v, hg, hcs⟩ | ⟨B, hB, hcs⟩)
    · exact .inl ⟨id, v, hg, hcs⟩
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA hBid
        rw [hBA] at hcs; simp only [beq_self_eq_true, ↓reduceIte] at hcs
        have hcs' : A'.containsLoanShr ℓ = true := hcs
        rw [hA'_ls] at hcs'; exact .inr ⟨A, hA, hcs'⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcs
        exact .inr ⟨B₀, hB₀, hcs⟩
  have hbr_fwd : ∀ ℓ, Ω.containsBorrowShrRes ℓ → (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id, v, hg, hc⟩ | ⟨B₀, hB₀, hc⟩)
    · exact .inl ⟨id, v, hg, hc⟩
    · refine .inr ⟨if B₀.absId == A.absId then { B₀ with vals := A.vals.set idx v_r' } else B₀,
        List.mem_map_of_mem hB₀, ?_⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA hBid
        rw [hBA] at hc ⊢; simp only [beq_self_eq_true, ↓reduceIte]; exact (hA'_br ℓ).trans hc
      · simp [beq_false_of_ne hBid, hc]
  have hfind_bwd : ∀ ℓ v_shr, (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ = some v_shr →
      ∃ w, Ω.findSharedLoanVal? ℓ = some w ∧
        (v_shr = w ∨ ∃ vh_w, w.lookup vh_w = some (.sym σ (τ₀.pair τ₁)) ∧
          w.update vh_w (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v_shr) := by
    intro ℓ v_shr hf'
    have hΩ'_eq : Ω.updateAbsVals A.absId (A.vals.set idx v_r') = Ω.updateAbsVals absId (A.vals.set idx v_r') := by rw [hAid]
    have hc_Ω : Ω.containsLoanShr ℓ := by
      have hc' : (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).containsLoanShr ℓ := by
        rw [hΩ'_eq]; rcases (State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ)).mp (hΩ'_eq ▸ hf') with
          ⟨id', z, hg', hfz⟩ | ⟨B', hB', z, hz, hfz⟩
        · exact .inl ⟨id', z, hg', Val.containsLoanShr_iff_countLoanShr_pos.mpr
            (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩
        · exact .inr ⟨B', hB', List.any_eq_true.mpr ⟨z, hz, Val.containsLoanShr_iff_countLoanShr_pos.mpr
            (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩⟩
      exact hcls_back ℓ hc'
    obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ) hc_Ω
    obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_expandPair hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hlook hupd huniq hfw
    rw [← hΩ'_eq, hf'] at hfw'; cases hfw'
    exact ⟨w, hfw, hrel⟩
  refine ⟨hA'_symbs ▸ List.Perm.refl _, hls_nodup, hpool_mem, fun ℓ hc => hpool_res ℓ (hcls_back ℓ hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ⟨id, v, hg, hcs⟩; rw [hfold_eq]; exact hshr_env ℓ ⟨id, v, hg, hcs⟩
  · intro ℓ B hB hcs
    rw [hfold_eq]
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBid : B₀.absId = A.absId
    · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA hBid
      rw [hBA] at hcs ⊢; simp only [beq_self_eq_true, ↓reduceIte] at hcs ⊢
      have hcs' : A'.containsLoanShr ℓ = true := hcs
      rw [hA'_ls] at hcs'; exact hshr_abs ℓ A hA hcs'
    · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcs ⊢; exact hshr_abs ℓ B₀ hB₀ hcs
  · intro ℓ q hqf
    obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ q hqf
    exact ⟨hbr_fwd ℓ hbr_q, fun hc' => hnoc (hcls_back ℓ hc'), by rw [hfold_eq]; exact hft⟩
  · intro ℓ hs; rw [hfold_eq] at hs; exact hS ℓ hs
  · intro ℓ v_shr hf'
    obtain ⟨w, hfw, hrel⟩ := hfind_bwd ℓ v_shr hf'
    obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ w hfw
    have hvm' : ValMatchesLLBCShr L S ρ'.vars w u_pl hv_s S_sym :=
      ValMatchesLLBCShr.congr_env (fun σ' hc => (hρ_old σ' (not_freshSym_of_findSharedLoanVal? hfw hc)).symm) hvm
    refine ⟨u_pl, hv_s, hSℓ, hno_ls, ?_⟩
    rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
    · exact hvm'
    · exact ValMatchesLLBCShr.expandPair hρ'_σ hρ₀ hρ₁ hlk hup hvm'
  · rw [hAid]
    intro ℓ u_pl hv_s hq_l hS_l
    obtain ⟨w, hfw, hew⟩ := hagree ℓ u_pl hv_s hq_l hS_l
    obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_expandPair hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hlook hupd huniq hfw
    have hboth := evalVal_expandPair_both hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hlook hupd huniq hρ_σ hρ₀ hρ₁ hρ_old
      (fun ℓ' w'' hf'' σ'' hc'' => not_freshSym_of_findSharedLoanVal? hf'' hc'')
      w (some hv_s) hew (fun σ'' hc'' => not_freshSym_of_findSharedLoanVal? hfw hc'')
    rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
    · exact ⟨w', hfw', hboth.1⟩
    · exact ⟨w', hfw', hboth.2 vh_w w' hlk hup⟩
  · intro ℓ ℓ_pl hLe
    obtain ⟨hcl, hnls, hnlm, _⟩ := hL_ext ℓ ℓ_pl hLe
    refine ⟨?_, ?_, ?_⟩
    · rcases hcl with ⟨id, v, hg, hc⟩ | ⟨B₀, hB₀, hc⟩
      · exact .inl ⟨id, v, hg, hc⟩
      · refine .inr ⟨if B₀.absId == A.absId then { B₀ with vals := A.vals.set idx v_r' } else B₀,
          List.mem_map_of_mem hB₀, ?_⟩
        by_cases hBid : B₀.absId = A.absId
        · rw [abs_eq_of_nodup_absId habs_nodup hB₀ hA hBid] at hc ⊢
          simp only [beq_self_eq_true, ↓reduceIte]; exact (hA'_cl ℓ).trans hc
        · simp [beq_false_of_ne hBid, hc]
    · rw [hA'_ls]; exact Bool.eq_false_iff.mpr fun hc => hnls (.inr ⟨A, hA, hc⟩)
    · rw [hA'_cm]; exact Bool.eq_false_iff.mpr fun hc => hnlm (.inr ⟨A, hA, hc⟩)

private theorem expandPair_nonAbs_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {m : SymMode} {Ω Ω' : State} {ρ : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hna : h.insideAbs = Bool.false)
    (hρ_σ : ρ.getVar (.sym σ) = some (.pair hv₀ hv₁))
    (hwt₀ : DataValHasTy hv₀ (eraseTyData τ₀))
    (hwt₁ : DataValHasTy hv₁ (eraseTyData τ₁))
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      |={M}=> ⌜NestedReorgBaseWF Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁)⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω'
          ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁) S_sym_ext := by
  let ρ' := (ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁
  have hwf' := hwf.preserves_expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq hwt₀ hwt₁
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  obtain ⟨_, _, _, hsymbs_eq, hloan_eq, _⟩ := Val.expandPair_props hvl hvu
  have hcs_r : v_r.containsSym σ = Bool.true :=
    containsSym_of_valContainsSymWithTy (valContainsSymWithTy_of_lookup (τ := τ₀.pair τ₁) hvl (by simp [valContainsSymWithTy]))
  have hnot_fresh_σ : ¬ Ω.FreshSym σ := fun hfr => hfr (Or.inl ⟨id, v_r, hget, hcs_r⟩)
  have hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hnf => by
    have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    have hne₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
    simp [ρ', SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀]
  have hρ_id : ∀ id' v', Ω.get? id' = some v' → v'.isBot = Bool.false →
      ρ'.getVar (identKey id') = ρ.getVar (identKey id') := fun id' _ _ _ => by
    simp [ρ', SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, identKey_ne_sym]
  have hρ_back : ∀ B ∈ Ω.abs,
      if B.isStatic then (ρ'.getBack B.absId).isSome = (ρ.getBack B.absId).isSome
      else ρ'.getBack B.absId = ρ.getBack B.absId := fun _ _ => by split <;> rfl
  have hρ₀ : ρ'.vars.lookup? (.sym σ₀) = some hv₀ := by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ₁ : ρ'.vars.lookup? (.sym σ₁) = some hv₁ := by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
  have hρ'_σ : ρ'.vars.lookup? (.sym σ) = some (.pair hv₀ hv₁) := (hρ_old σ hnot_fresh_σ).trans hρ_σ
  iintro Hframe
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges,
      %hExt, ⟨⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env,
        %hshr_abs, %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  ihave Hstate_ρ' : OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ' $$ [Henv Habs Hpool Hsb]
  · iapply (OwnStateNested.congr_env hρ_old hρ_id hρ_back)
    dsimp only [OwnStateNested]; iexists edges
    isplitl []
    · ipureintro; exact ⟨⟨habs_nodup, hsb_nd, hsb_dom, hproj_dom, hls_nodup, hpool_mem, hpool_res,
        hshr_env, hshr_abs, hq, hS, hval, hagree, hL_ext, hS_ext, hdag⟩, hedges⟩
    iframe Henv Habs Hpool Hsb
  icases (OwnStateNested.focus_id_update_acc hget) $$ Hstate_ρ' with ⟨Hid, Hclose_st⟩
  icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%_, %_, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
  ihave Hvf' := (OwnValLoanFrac.expandPair_at_hole hρ'_σ hρ₀ hρ₁ hvl hvu) $$ Hvf
  ihave Hid' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap
      (fun id' => if id' == id then fracsEnv id else fracsEnv id')
      (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id') id v_r' $$ [Hclose_id Hpt Hvf']
  · iapply Hclose_id $$ %v_r' %v_llbc %hv_r %(fracsEnv id) %(loanFracsEnv id) [] Hpt Hvf'
    ipureintro
    exact ⟨fun _ => hρ_r (by
        cases hv_eq : v_r <;> simp [Val.isBot]
        rcases Hole.ValHole.cases_head (holeToValHole h) with he | ⟨δ, _, he⟩ <;>
          rw [hv_eq, he] at hvl
        · cases hvl
        · rw [Val.lookup_prepend] at hvl; cases δ <;> cases hvl),
      fun hn => valHasNoBorrowMutAndLoans_of_update (hno_r hn) (by simp [valHasNoBorrowMutAndLoans]) hvu⟩
  ihave Hout : (|={M}=> OwnStateNested γt M L S S_sym uMap bMap ctx
      (fun id' => if id' == id then fracsEnv id else fracsEnv id')
      (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id')
      fracsReq fracsOut f_pool qTargets ls_pool L_ext S_ext (Ω.set id v_r') ρ') $$ [Hclose_st Hid']
  · iapply Hclose_st $$ %v_r' %(fracsEnv id) %(loanFracsEnv id) %uMap %bMap %f_pool %ls_pool [] [] Hid'
    · ipureintro
      have hfold_eq : foldEnvFrac (Ω.set id v_r').env
          (fun id' => if (id' == id) = true then fracsEnv id else fracsEnv id') =
          foldEnvFrac Ω.env fracsEnv := by
        dsimp only [State.set]
        rw [foldEnvFrac_set_of_some fracsEnv (fracsEnv id) hget, ← foldEnvFrac_delete fracsEnv hget]
      have hfold_l_eq : foldEnvFrac (Ω.set id v_r').env
          (fun id' => if (id' == id) = true then loanFracsEnv id else loanFracsEnv id') =
          foldEnvFrac Ω.env loanFracsEnv := by
        dsimp only [State.set]
        rw [foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id) hget, ← foldEnvFrac_delete loanFracsEnv hget]
      have hcls_back : ∀ ℓ, (Ω.set id v_r').containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
        rintro ℓ (⟨id', u', hg', hcs⟩ | ⟨B, hB, hcs⟩)
        · by_cases hid' : id' = id
          · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [(hloan_eq ℓ).2.1] at hcs
            exact .inl ⟨id', v_r, hget, hcs⟩
          · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', u', hg', hcs⟩
        · exact .inr ⟨B, hB, hcs⟩
      have hbr_fwd : ∀ ℓ, Ω.containsBorrowShrRes ℓ → (Ω.set id v_r').containsBorrowShrRes ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
        · by_cases hid' : id' = id
          · subst hid'; rw [hget] at hg; cases hg
            exact .inl ⟨id', v_r', State.set_self .., (hloan_eq ℓ).1.trans hc⟩
          · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
        · exact .inr ⟨B, hB, hc⟩
      have hfind_bwd : ∀ ℓ v_shr, (Ω.set id v_r').findSharedLoanVal? ℓ = some v_shr →
          ∃ w, Ω.findSharedLoanVal? ℓ = some w ∧
            (v_shr = w ∨ ∃ vh_w, w.lookup vh_w = some (.sym σ (τ₀.pair τ₁)) ∧
              w.update vh_w (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v_shr) := by
        intro ℓ v_shr hf'
        have hc_Ω : Ω.containsLoanShr ℓ := by
          have hc' : (Ω.set id v_r').containsLoanShr ℓ := by
            rcases (State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ)).mp hf' with
              ⟨id', z, hg', hfz⟩ | ⟨B', hB', z, hz, hfz⟩
            · exact .inl ⟨id', z, hg', Val.containsLoanShr_iff_countLoanShr_pos.mpr
                (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩
            · exact .inr ⟨B', hB', List.any_eq_true.mpr ⟨z, hz, Val.containsLoanShr_iff_countLoanShr_pos.mpr
                (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩⟩
          exact hcls_back ℓ hc'
        obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ) hc_Ω
        obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_expandPair hwf.wf.allUniqueAbs
          hwf.uniqueLoanShr hwf'.uniqueLoanShr hlook hupd huniq hfw
        rw [hf'] at hfw'; cases hfw'
        exact ⟨w, hfw, hrel⟩
      refine ⟨hsymbs_eq ▸ List.Perm.refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, hls_nodup, hpool_mem,
        fun ℓ hc => hpool_res ℓ (hcls_back ℓ hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ ⟨id', u', hg', hcs⟩; rw [hfold_eq, hfold_l_eq]
        by_cases hid' : id' = id
        · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [(hloan_eq ℓ).2.1] at hcs
          exact hshr_env ℓ ⟨id', v_r, hget, hcs⟩
        · rw [State.set_ne _ _ hid'] at hg'; exact hshr_env ℓ ⟨id', u', hg', hcs⟩
      · intro ℓ B hB hcs; rw [hfold_eq]; exact hshr_abs ℓ B hB hcs
      · intro ℓ q hqf
        obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ q hqf
        exact ⟨hbr_fwd ℓ hbr_q, fun hc' => hnoc (hcls_back ℓ hc'), by rw [hfold_eq]; exact hft⟩
      · intro ℓ hs; rw [hfold_eq] at hs; exact hS ℓ hs
      · intro ℓ v_shr hf'
        obtain ⟨w, hfw, hrel⟩ := hfind_bwd ℓ v_shr hf'
        obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ w hfw
        have hvm' : ValMatchesLLBCShr L S ρ'.vars w u_pl hv_s S_sym :=
          ValMatchesLLBCShr.congr_env (fun σ' hc => (hρ_old σ' (not_freshSym_of_findSharedLoanVal? hfw hc)).symm) hvm
        refine ⟨u_pl, hv_s, hSℓ, hno_ls, ?_⟩
        rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
        · exact hvm'
        · exact ValMatchesLLBCShr.expandPair hρ'_σ hρ₀ hρ₁ hlk hup hvm'
      · intro ℓ u_pl hv_s hq_l hS_l
        obtain ⟨w, hfw, hew⟩ := hagree ℓ u_pl hv_s hq_l hS_l
        obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_expandPair hwf.wf.allUniqueAbs
          hwf.uniqueLoanShr hwf'.uniqueLoanShr hlook hupd huniq hfw
        have hboth := evalVal_expandPair_both hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
          hlook hupd huniq hρ_σ hρ₀ hρ₁ hρ_old
          (fun ℓ' w'' hf'' σ'' hc'' => not_freshSym_of_findSharedLoanVal? hf'' hc'')
          w (some hv_s) hew (fun σ'' hc'' => not_freshSym_of_findSharedLoanVal? hfw hc'')
        rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
        · exact ⟨w', hfw', hboth.1⟩
        · exact ⟨w', hfw', hboth.2 vh_w w' hlk hup⟩
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnls, hnlm, _⟩ := hL_ext ℓ ℓ_pl hLe
        refine ⟨?_, Bool.eq_false_iff.mpr fun hc => hnls (.inl ⟨id, v_r, hget, (hloan_eq ℓ).2.1 ▸ hc⟩),
          Bool.eq_false_iff.mpr fun hc => hnlm (.inl ⟨id, v_r, hget, (hloan_eq ℓ).2.2.2 ▸ hc⟩)⟩
        rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
        · by_cases hid' : id' = id
          · subst hid'; rw [hget] at hg; cases hg
            exact .inl ⟨id', v_r', State.set_self .., (hloan_eq ℓ).2.2.1.trans hc⟩
          · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
        · exact .inr ⟨B, hB, hc⟩
    · iintro Htp; imodintro; iexact Htp
  imod Hout with Hout; imodintro; isplitl []; · ipureintro; exact hwf'
  dsimp only [OwnStateNestedBaseFrameAt]
  iexists L, S, S_sym, uMap, _, _, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []
  · ipureintro
    exact ExtSymCtxPin.of_update' hExt hupd
      (fun σ' ⟨B, hB, τ_b, R_b, hp⟩ _ => by
        have hcs : Ω.containsSym σ' := .inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hp, by simp [AbsProj.containsSym]⟩⟩
        have hne₀ : σ₀ ≠ σ' := fun he => hfresh₀ (he ▸ hcs)
        have hne₁ : σ₁ ≠ σ' := fun he => hfresh₁ (he ▸ hcs)
        simp [Val.containsSym, hne₀.symm, hne₁.symm])
      (fun _ _ _ _ _ => rfl)
  · iexact Hout

theorem reorg_expandPair_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {m : SymMode} {Ω Ω' : State} {ρ : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {R : Type} {Φ_fail : LeanDev.ITree.Iris.FailPost GF}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgExpandPairITree Ω h σ₀ σ₁ k ρ) Φ ={M}=∗
      ∃ ρ', ⌜NestedReorgBaseWF Ω' ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ := by
  have hsym_σ := hwf.symWT σ (.pair τ₀ τ₁)
    (stateContainsSymWithTy_of_lookup hlook (by simp [valContainsSymWithTy]))
  obtain ⟨hv, hρ_σ, hwt⟩ := hsym_σ
  cases hwt with
  | pair hwt₀ hwt₁ =>
    rename_i hv₀ hv₁
    have hrd : readHoleStateData? Ω ρ.vars h = some (.pair hv₀ hv₁) :=
      (readHoleStateData?_sym (τ := .pair τ₀ τ₁) (by simp [hlook, Val.stripLoans])).trans hρ_σ
    obtain ⟨f_h, hf_h⟩ := holeToITreeState_isSome_of_readHoleStateData (E := Eff) hrd
    have hfρ := holeToITreeState_eq_ret hf_h hrd
    iintro Hframe Hwp
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [wpWithFail_applyReorgExpandPairITree _ M Φ_fail Ω h σ₀ σ₁ k ρ hf_h hfρ]
    iintro Hwp
    cases hia : h.insideAbs with
    | true =>
      ihave Hres : (⌜NestedReorgBaseWF Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁)⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω'
            ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁) S_sym_ext) $$ [Hframe]
      · iapply (expandPair_abs_nested_sound hwf hm hlook hfresh₀ hfresh₁ hne hupd huniq hia hρ_σ hwt₀ hwt₁)
        iexact Hframe
      icases Hres with ⟨%hwf', Hframe'⟩; imodintro
      iexists _; isplitl []; · ipureintro; exact hwf'
      iframe Hframe' Hwp
    | false =>
      ihave Hres : (|={M}=> ⌜NestedReorgBaseWF Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁)⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω'
            ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁) S_sym_ext) $$ [Hframe]
      · iapply (expandPair_nonAbs_nested_sound hwf hm hlook hfresh₀ hfresh₁ hne hupd huniq hia hρ_σ hwt₀ hwt₁)
        iexact Hframe
      imod Hres with ⟨%hwf', Hframe'⟩; imodintro
      iexists _; isplitl []; · ipureintro; exact hwf'
      iframe Hframe' Hwp

end NestedExpandPair

end LeanDev.LLBCSharp.IrisWP
