import LeanDev.LLBCSharp.IrisWP.OwnState
import LeanDev.LLBCSharp.IrisWP.OwnStateProj
import LeanDev.LLBCSharp.IrisWP.ITreeSemRules
import LeanDev.LLBCSharp.IrisWP.ReorgSoundProj
import LeanDev.LLBCSharp.StateWF.SemanticsLoanShr

/-!
# Helper Lemmas for `expandSymPair`, `expandSymRefMut`, and `expandSymRef` (`ReorgSoundExpand`)

Factored out of `ReorgSound.lean` to keep both modules concise and fast to compile.
Provides:
1. `OwnAbsEntry.congr_symCtx_lv_shr`: `OwnAbsEntry` depends only on `(r.lv, r.shrOrig)` at
   projection symbols, not `r.isOwn`.
2. `symRawShrBagOf_erase_acc` and `stateValSymBs` permutation lemmas across `expandSym*`.
3. Generic `State.findSharedLoanVal?` and `ValMatchesLLBCShr.update_at_hole` lemmas for
   substitutions inside shared values (`h.insideSharedValue = Bool.true`).
4. Local `ValMatchesLLBCShr.expandSym*` lemmas, `OwnValLoanFrac.expandSymRef_with_raw`, and
   `applyAbsBackWrap?` helpers.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section ExpandHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ### 2. `symRawShrBagOf` Extraction and `stateValSymBs` Permutations -/

theorem symRawShrBagOf_erase_acc {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {bs : List SymId} {r : SymReal}
    (hmem : σ ∈ bs) (hnd : bs.Nodup) (hS : S_sym σ = some r) :
    symRawShrBagOf (GF := GF) γt S_sym bs ⊣⊢
      symRawShrTokBag γt r.shrOrig ∗ symRawShrBagOf γt S_sym (bs.erase σ) := by
  induction bs with
  | nil => cases hmem
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    by_cases heq : b = σ
    · subst heq
      rw [List.erase_cons_head]
      dsimp only [symRawShrBagOf]
      rw [hS]; exact .rfl
    · have hmem' : σ ∈ bs := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact False.elim (heq rfl)
        · exact hm
      have herase : (b :: bs).erase σ = b :: bs.erase σ := by
        simp [heq]
      rw [herase]
      dsimp only [symRawShrBagOf]
      have hih := ih hmem' hnd.2
      constructor
      · iintro ⟨H1, H2⟩
        icases hih.mp $$ H2 with ⟨Htok, Hrest⟩
        iframe Htok H1 Hrest
      · iintro ⟨Htok, H1, Hrest⟩
        iframe H1
        iapply hih.mpr
        iframe Htok Hrest

theorem Val.allSymBs_update_perm {v v' u w : Val} {vh : ValHole}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v') :
    (valAllSymBs v' ++ valAllSymBs u).Perm (valAllSymBs v ++ valAllSymBs w) := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu
      subst hvl hvu
      exact List.perm_append_comm
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu
      subst hvl hvu
      exact List.perm_append_comm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup] at hvl hvu <;> try contradiction
      · rw [Option.map_eq_some_iff] at hvu; obtain ⟨z₀', hz₀, rfl⟩ := hvu
        have hc := ih₀ hvl hz₀
        rw [List.perm_iff_count] at hc ⊢
        intro σ; have h := hc σ
        simp only [valAllSymBs, List.count_append] at h ⊢; omega
      · rw [Option.map_eq_some_iff] at hvu; obtain ⟨z₁', hz₁, rfl⟩ := hvu
        have hc := ih₁ hvl hz₁
        rw [List.perm_iff_count] at hc ⊢
        intro σ; have h := hc σ
        simp only [valAllSymBs, List.count_append] at h ⊢; omega
  | left z₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu
      subst hvl hvu
      exact List.perm_append_comm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup] at hvl hvu <;> try contradiction
      rw [Option.map_eq_some_iff] at hvu; obtain ⟨z₀', hz₀, rfl⟩ := hvu
      exact ih (v' := z₀') hvl hz₀
  | right z₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu
      subst hvl hvu
      exact List.perm_append_comm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup] at hvl hvu <;> try contradiction
      rw [Option.map_eq_some_iff] at hvu; obtain ⟨z₀', hz₀, rfl⟩ := hvu
      exact ih (v' := z₀') hvl hz₀
  | borrowMut _ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu
      subst hvl hvu
      exact List.perm_append_comm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup] at hvl hvu <;> try contradiction
      rw [Option.map_eq_some_iff] at hvu; obtain ⟨z₀', hz₀, rfl⟩ := hvu
      exact ih (v' := z₀') hvl hz₀
  | loanShr _ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu
      subst hvl hvu
      exact List.perm_append_comm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup] at hvl hvu <;> try contradiction
      rw [Option.map_eq_some_iff] at hvu; obtain ⟨z₀', hz₀, rfl⟩ := hvu
      exact ih (v' := z₀') hvl hz₀

theorem stateValSymBs_set_perm_diff {Ω : State} {id₀ : Ident} {v_r v_r' u w : Val} {vh : ValHole}
    (hget : Ω id₀ = some v_r) (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') :
    (stateValSymBs (Ω.set id₀ v_r') ++ valAllSymBs u).Perm (stateValSymBs Ω ++ valAllSymBs w) := by
  have hv_perm := List.perm_iff_count.mp (Val.allSymBs_update_perm hvl hvu)
  have h1 := List.perm_iff_count.mp (stateEnvSymBs_insert_delete (env := Ω.env) (id := id₀) (w := v_r'))
  have h0 := List.perm_iff_count.mp (stateEnvSymBs_delete hget)
  rw [List.perm_iff_count]
  intro σ
  dsimp only [stateValSymBs, State.set]
  have h1s := h1 σ
  have h0s := h0 σ
  have hvs := hv_perm σ
  simp only [List.count_append] at h1s h0s hvs ⊢
  omega

private theorem list_flatMap_set_perm {v_r v_r' : Val} :
    ∀ {vs : List Val} {i : Nat}, vs[i]? = some v_r →
      ((vs.set i v_r').flatMap valAllSymBs ++ valAllSymBs v_r).Perm
        (vs.flatMap valAllSymBs ++ valAllSymBs v_r')
  | [], _, h => by cases h
  | x :: xs, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    rw [List.perm_iff_count]; intro σ
    simp only [List.set_cons_zero, List.flatMap_cons, List.count_append]; omega
  | x :: xs, i + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := List.perm_iff_count.mp (list_flatMap_set_perm h (v_r' := v_r'))
    rw [List.perm_iff_count]; intro σ; have hs := ih σ
    simp only [List.set_cons_succ, List.flatMap_cons, List.count_append] at hs ⊢; omega

private theorem list_map_if_absId_eq_other {ownerId : AbsId}
    (f g : RegionAbs → RegionAbs) :
    ∀ {Bs : List RegionAbs}, (∀ C ∈ Bs, C.absId ≠ ownerId) →
      (Bs.map fun C => if C.absId == ownerId then f C else g C) = Bs.map g
  | [], _ => rfl
  | C :: Cs, h => by
    have hne := h C (.head _)
    simp only [List.map_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
      list_map_if_absId_eq_other f g (fun D hD => h D (.tail _ hD))]

private theorem absList_flatMap_updateAbsVals_perm {absId : AbsId} {A : RegionAbs} {idx : Nat}
    {v_r v_r' : Val} (hidx : A.vals[idx]? = some v_r) :
    ∀ {As : List RegionAbs}, (As.map RegionAbs.absId).Nodup → A ∈ As → A.absId = absId →
      ((As.map fun B => if B.absId == absId then { B with vals := A.vals.set idx v_r' } else B).flatMap
          (fun B => B.vals.flatMap valAllSymBs) ++ valAllSymBs v_r).Perm
        (As.flatMap (fun B => B.vals.flatMap valAllSymBs) ++ valAllSymBs v_r')
  | [], _, hm, _ => by cases hm
  | B :: Bs, hnd, hm, hAid => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with hBA | htl
    · have htail := list_map_if_absId_eq_other (ownerId := absId)
        (fun C => { C with vals := A.vals.set idx v_r' }) (fun C => C)
        fun C hC he => hnd.1 (by rw [← hBA, hAid, ← he]; exact List.mem_map_of_mem hC)
      rw [hBA] at hAid
      rw [List.map_cons]; simp only [hAid, beq_self_eq_true, ↓reduceIte]; rw [htail]
      have hidx' : B.vals[idx]? = some v_r := hBA ▸ hidx
      have hs := List.perm_iff_count.mp (list_flatMap_set_perm hidx' (v_r' := v_r'))
      rw [List.perm_iff_count]; intro σ; have hc := hs σ
      simp only [List.map_id', List.flatMap_cons, List.count_append, hBA] at hc ⊢
      omega
    · have hne : B.absId ≠ absId := fun he => hnd.1 (he ▸ hAid ▸ List.mem_map_of_mem htl)
      have ih := List.perm_iff_count.mp (absList_flatMap_updateAbsVals_perm (v_r' := v_r') hidx hnd.2 htl hAid)
      rw [List.perm_iff_count]; intro σ; have hc := ih σ
      simp only [List.map_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_cons, List.count_append] at hc ⊢
      omega

theorem stateValSymBs_updateAbsVals_perm_diff {Ω : State} {absId : AbsId} {A : RegionAbs} {idx : Nat}
    {v_r v_r' u w : Val} {vh : ValHole}
    (hall : Ω.AllUniqueAbs) (hfind : Ω.findAbs? absId = some A)
    (hidx : A.vals[idx]? = some v_r) (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') :
    (stateValSymBs (Ω.updateAbsVals absId (A.vals.set idx v_r')) ++ valAllSymBs u).Perm
      (stateValSymBs Ω ++ valAllSymBs w) := by
  have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
  have h1 := List.perm_iff_count.mp (absList_flatMap_updateAbsVals_perm hidx hall hA hAid (v_r' := v_r'))
  have h2 := List.perm_iff_count.mp (Val.allSymBs_update_perm hvl hvu)
  rw [List.perm_iff_count]; intro σ
  have h1s := h1 σ; have h2s := h2 σ
  simp only [stateValSymBs, State.updateAbsVals, List.count_append] at h1s h2s ⊢
  omega

theorem stateValSymBs_expandSymPairProjs (Ω : State) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) :
    stateValSymBs (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) = stateValSymBs Ω := by
  simp only [stateValSymBs, State.expandSymPairProjs, List.flatMap_map]
  rfl

theorem stateValSymBs_updateAbs_loanMut {Ω : State} {ownerId : AbsId} {A_owner : RegionAbs}
    {ℓ : Loan} {τ₀ : Ty} {projs' : List AbsProj}
    (hall : Ω.AllUniqueAbs) (howner : Ω.findAbs? ownerId = some A_owner) :
    (stateValSymBs (Ω.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) projs')).Perm
      (stateValSymBs Ω) := by
  have hmem := List.mem_of_find?_eq_some howner
  have hAid : A_owner.absId = ownerId := by simpa [State.findAbs?] using List.find?_some howner
  have hperm_abs : ∀ {As : List RegionAbs}, (As.map RegionAbs.absId).Nodup → A_owner ∈ As →
      ((As.map fun B => if B.absId == ownerId then
          { B with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := projs' } else B).flatMap
        (fun B => B.vals.flatMap valAllSymBs)).Perm
        (As.flatMap (fun B => B.vals.flatMap valAllSymBs)) := by
    intro As hnd hm
    induction As with
    | nil => cases hm
    | cons B Bs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with hBA | htl
      · have htail := list_map_if_absId_eq_other (ownerId := ownerId)
          (fun C => { C with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := projs' }) (fun C => C)
          fun C hC he => hnd.1 (by rw [← hBA, hAid, ← he]; exact List.mem_map_of_mem hC)
        rw [hBA] at hAid
        rw [List.map_cons]
        simp only [hAid, beq_self_eq_true, ↓reduceIte]
        rw [htail]
        simp only [List.map_id', List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
          valAllSymBs, List.append_nil, hBA]
        exact .refl _
      · have hne : B.absId ≠ ownerId := fun he => hnd.1 (he ▸ hAid ▸ List.mem_map_of_mem htl)
        simp only [List.map_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
        exact List.Perm.append_left _ (ih hnd.2 htl)
  dsimp only [stateValSymBs, State.updateAbs]
  exact List.Perm.append_left _ (hperm_abs hall hmem)

theorem stateValSymBs_expandSymRefProjs {Ω : State} {ownerId : AbsId} {A_owner : RegionAbs}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hall : Ω.AllUniqueAbs) (howner : Ω.findAbs? ownerId = some A_owner) :
    (stateValSymBs (Ω.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀)).Perm
      (stateValSymBs Ω ++ valAllSymBs (Val.mkSym σ₀ τ₀)) := by
  have hmem := List.mem_of_find?_eq_some howner
  have hAid : A_owner.absId = ownerId := by simpa [State.findAbs?] using List.find?_some howner
  have hmap_vals : ∀ (Bs : List RegionAbs),
      ((Bs.map (RegionAbs.expandSymRef σ σ₀ r τ₀)).flatMap (fun B => B.vals.flatMap valAllSymBs)) =
        Bs.flatMap (fun B => B.vals.flatMap valAllSymBs) := by
    intro Bs; induction Bs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.flatMap_cons, RegionAbs.expandSymRef, ih]
  have hperm_abs : ∀ {As : List RegionAbs}, (As.map RegionAbs.absId).Nodup → A_owner ∈ As →
      ((As.map fun B =>
          let B' := B.expandSymRef σ σ₀ r τ₀
          if B.absId == ownerId then { B' with vals := B'.vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else B').flatMap
        (fun B => B.vals.flatMap valAllSymBs)).Perm
        (As.flatMap (fun B => B.vals.flatMap valAllSymBs) ++ valAllSymBs (Val.mkSym σ₀ τ₀)) := by
    intro As hnd hm
    induction As with
    | nil => cases hm
    | cons B Bs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with hBA | htl
      · have htail := list_map_if_absId_eq_other (ownerId := ownerId)
          (fun C => let C' := C.expandSymRef σ σ₀ r τ₀
            { C' with vals := C'.vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] })
          (RegionAbs.expandSymRef σ σ₀ r τ₀)
          fun C hC he => hnd.1 (by rw [← hBA, hAid, ← he]; exact List.mem_map_of_mem hC)
        rw [hBA] at hAid
        rw [List.perm_iff_count]; intro s
        rw [List.map_cons]; simp only [hAid, beq_self_eq_true, ↓reduceIte]
        rw [htail]
        simp only [List.flatMap_cons, RegionAbs.expandSymRef, List.flatMap_append, List.flatMap_nil,
          valAllSymBs, List.append_nil, hmap_vals Bs, List.count_append]
        omega
      · have hne : B.absId ≠ ownerId := fun he => hnd.1 (he ▸ hAid ▸ List.mem_map_of_mem htl)
        have ih' := List.perm_iff_count.mp (ih hnd.2 htl)
        rw [List.perm_iff_count]; intro s; have hs := ih' s
        simp only [List.map_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
          List.flatMap_cons, RegionAbs.expandSymRef, List.count_append] at hs ⊢
        omega
  have hp := List.perm_iff_count.mp (hperm_abs hall hmem)
  rw [List.perm_iff_count]; intro s; have hs := hp s
  simp only [stateValSymBs, State.expandSymRefProjs, List.count_append] at hs ⊢
  omega

/-! ### 3. Generic `State.findSharedLoanVal?` and `ValMatchesLLBCShr` Hole Updates -/

private theorem countLoanShr_update_zero {ℓ : Loan} {w : Val} (hw : w.countLoanShr ℓ = 0) :
    ∀ {v v' : Val} {vh : ValHole},
      v.update vh w = some v' → v.countLoanShr ℓ = 0 → v'.countLoanShr ℓ = 0 := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v' vh hup _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hup; subst hup; exact hw
    · rw [Val.update_prepend] at hup; cases δ₀ <;> cases hup
  | pair a b iha ihb =>
    intro v' vh hup hz
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hup; subst hup; exact hw
    · rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only at hup <;> try contradiction
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup
        simp only [Val.countLoanShr] at hz ⊢; have := iha ha' (by omega); omega
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨b', hb', rfl⟩ := hup
        simp only [Val.countLoanShr] at hz ⊢; have := ihb hb' (by omega); omega
  | left a τ₁ iha | right a τ₁ iha | borrowMut _ a iha | loanShr _ a iha =>
    intro v' vh hup hz
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hup; subst hup; exact hw
    · rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only at hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup
      simp only [Val.countLoanShr] at hz ⊢
      have := iha ha' (by omega); omega

theorem Val.findSharedLoan?_update_of_countZero {ℓ : Loan} {u w : Val}
    (hu_no : u.countLoanShr ℓ = 0) (hw_no : w.countLoanShr ℓ = 0) :
    ∀ {v v' : Val} {vh : ValHole} {z : Val},
      v.lookup vh = some u → v.update vh w = some v' → v.countLoanShr ℓ ≤ 1 →
      v.findSharedLoan? ℓ = some z →
      ∃ z', v'.findSharedLoan? ℓ = some z' ∧
        (z' = z ∨ ∃ vh_z, z.lookup vh_z = some u ∧ z.update vh_z w = some z') := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro _ vh z _ _ _ hf
    simp [Val.findSharedLoan?] at hf
  | pair a b iha ihb =>
    intro v' vh z hlk hup hcnt hf
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk
      rw [Val.findSharedLoan?_eq_none_iff.mpr hu_no] at hf; cases hf
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup
        have hcnt' : a.countLoanShr ℓ ≤ 1 := by simp only [Val.countLoanShr] at hcnt; omega
        cases hfa : a.findSharedLoan? ℓ with
        | none =>
          simp only [Val.findSharedLoan?, hfa] at hf
          have hza : a.countLoanShr ℓ = 0 := Val.findSharedLoan?_eq_none_iff.mp hfa
          have hz_u : a'.countLoanShr ℓ = 0 := countLoanShr_update_zero hw_no ha' hza
          simp only [Val.findSharedLoan?, Val.findSharedLoan?_eq_none_iff.mpr hz_u]
          exact ⟨z, hf, .inl rfl⟩
        | some za =>
          simp only [Val.findSharedLoan?, hfa] at hf; cases hf
          obtain ⟨z', hfa', hrel⟩ := iha hlk ha' hcnt' hfa
          exact ⟨z', by simp [Val.findSharedLoan?, hfa'], hrel⟩
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨b', hb', rfl⟩ := hup
        have hcnt' : b.countLoanShr ℓ ≤ 1 := by simp only [Val.countLoanShr] at hcnt; omega
        cases hfa : a.findSharedLoan? ℓ with
        | some _ =>
          simp only [Val.findSharedLoan?, hfa] at hf ⊢; cases hf
          exact ⟨z, rfl, .inl rfl⟩
        | none =>
          simp only [Val.findSharedLoan?, hfa] at hf ⊢
          exact ihb hlk hb' hcnt' hf
  | left a τ₁ iha =>
    intro v' vh z hlk hup hcnt hf
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk
      rw [Val.findSharedLoan?_eq_none_iff.mpr hu_no] at hf; cases hf
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup
      exact iha (v' := a') hlk ha' hcnt hf
  | right a τ₀ iha =>
    intro v' vh z hlk hup hcnt hf
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk
      rw [Val.findSharedLoan?_eq_none_iff.mpr hu_no] at hf; cases hf
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup
      exact iha (v' := a') hlk ha' hcnt hf
  | borrowMut ℓ' a iha =>
    intro v' vh z hlk hup hcnt hf
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk
      rw [Val.findSharedLoan?_eq_none_iff.mpr hu_no] at hf; cases hf
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup
      exact iha (v' := a') hlk ha' hcnt hf
  | loanShr ℓ' a iha =>
    intro v' vh z hlk hup hcnt hf
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk
      rw [Val.findSharedLoan?_eq_none_iff.mpr hu_no] at hf; cases hf
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup
      by_cases heq : ℓ' = ℓ
      · subst heq
        simp only [Val.findSharedLoan?, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf ⊢
        subst hf
        exact ⟨a', rfl, .inr ⟨vh', hlk, ha'⟩⟩
      · have hcnt' : a.countLoanShr ℓ ≤ 1 := by simp only [Val.countLoanShr] at hcnt; omega
        simp only [Val.findSharedLoan?, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        exact iha (v' := a') hlk ha' hcnt' hf

theorem State.findSharedLoanVal?_set_of_countZero {Ω : State} {id₀ : Ident}
    {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan} {v_shr : Val}
    (hu : Ω.UniqueLoanShr) (hu₁ : (Ω.set id₀ v_r').UniqueLoanShr)
    (hget₀ : Ω id₀ = some v_r) (hvl₀ : v_r.lookup vh = some u) (hvu₀ : v_r.update vh w = some v_r')
    (hu_no : u.countLoanShr ℓ = 0) (hw_no : w.countLoanShr ℓ = 0)
    (hf : Ω.findSharedLoanVal? ℓ = some v_shr) :
    ∃ v_shr', (Ω.set id₀ v_r').findSharedLoanVal? ℓ = some v_shr' ∧
      (v_shr' = v_shr ∨ ∃ vh_v, v_shr.lookup vh_v = some u ∧ v_shr.update vh_v w = some v_shr') := by
  rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ)] at hf
  simp only [State.findSharedLoanVal?_eq_some_iff (hu₁ ℓ)]
  rcases hf with ⟨id', z, hg', hfz⟩ | ⟨A, hA, z, hz, hfz⟩
  · by_cases heq : id' = id₀
    · subst heq; rw [hget₀] at hg'; cases hg'
      have hle : v_r.countLoanShr ℓ ≤ 1 := (hu ℓ).1 id' v_r hget₀
      obtain ⟨z', hfz', hrel⟩ := Val.findSharedLoan?_update_of_countZero hu_no hw_no hvl₀ hvu₀ hle hfz
      exact ⟨z', Or.inl ⟨id', v_r', State.set_self .., hfz'⟩, hrel⟩
    · exact ⟨v_shr, Or.inl ⟨id', z, by rw [State.set_ne _ _ heq]; exact hg', hfz⟩, Or.inl rfl⟩
  · exact ⟨v_shr, Or.inr ⟨A, hA, z, hz, hfz⟩, Or.inl rfl⟩

theorem State.findSharedLoanVal?_updateAbsVals_of_countZero {Ω : State} {absId : AbsId}
    {A : RegionAbs} {idx : Nat} {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan} {v_shr : Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hu₁ : (Ω.updateAbsVals absId (A.vals.set idx v_r')).UniqueLoanShr)
    (hfind₀ : Ω.findAbs? absId = some A) (hidx₀ : A.vals[idx]? = some v_r)
    (hvl₀ : v_r.lookup vh = some u) (hvu₀ : v_r.update vh w = some v_r')
    (hu_no : u.countLoanShr ℓ = 0) (hw_no : w.countLoanShr ℓ = 0)
    (hf : Ω.findSharedLoanVal? ℓ = some v_shr) :
    ∃ v_shr', (Ω.updateAbsVals absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ = some v_shr' ∧
      (v_shr' = v_shr ∨ ∃ vh_v, v_shr.lookup vh_v = some u ∧ v_shr.update vh_v w = some v_shr') := by
  have hA₀ : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind₀
  have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind₀
  have hall_abs : ∀ {abs : List RegionAbs}, (abs.map RegionAbs.absId).Nodup →
      ∀ B ∈ abs, B.absId = A.absId → A ∈ abs → B = A := by
    intro abs hnd; induction abs with
    | nil => intro _ h; cases h
    | cons X xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd ⊢
      rintro B (rfl | hB) hBid (rfl | hA')
      · rfl
      · exact False.elim (hnd.1 (hBid ▸ List.mem_map_of_mem hA'))
      · exact False.elim (hnd.1 (hBid ▸ List.mem_map_of_mem hB))
      · exact ih hnd.2 B hB hBid hA'
  rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ)] at hf
  simp only [State.findSharedLoanVal?_eq_some_iff (hu₁ ℓ)]
  rcases hf with ⟨id', z, hg', hfz⟩ | ⟨B, hB, z, hz, hfz⟩
  · exact ⟨v_shr, Or.inl ⟨id', z, hg', hfz⟩, Or.inl rfl⟩
  · by_cases heq_id : B.absId = absId
    · have hBA : B = A := hall_abs hall B hB (heq_id.trans hAid.symm) hA₀
      subst B
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
      by_cases heq_j : j = idx
      · subst heq_j
        have hzr : z = v_r := by
          have h₁ : A.vals[j]? = some z := by rw [← hj_eq]; exact getElem?_pos A.vals j hj_lt
          rw [hidx₀] at h₁; exact Option.some.inj h₁.symm
        have hle : z.countLoanShr ℓ ≤ 1 := by
          have hsum := (hu ℓ).2.2.1
          have le_sum : ∀ {x : Nat} {xs : List Nat}, x ∈ xs → x ≤ xs.sum := fun {x xs} hx => by
            induction xs with
            | nil => cases hx
            | cons a tl ih =>
              rcases List.mem_cons.mp hx with rfl | htl
              · simp
              · have := ih htl; simp only [List.sum_cons]; omega
          have hmemA := le_sum (List.mem_map_of_mem hA₀ (f := fun B => listSumCnt (Val.countLoanShr ℓ) B.vals))
          have hmemz := le_sum (List.mem_map_of_mem hz (f := Val.countLoanShr ℓ))
          exact Nat.le_trans hmemz (Nat.le_trans hmemA hsum)
        rw [← hzr] at hvl₀ hvu₀
        obtain ⟨z', hfz', hrel⟩ := Val.findSharedLoan?_update_of_countZero hu_no hw_no hvl₀ hvu₀ hle hfz
        refine ⟨z', Or.inr ⟨{ A with vals := A.vals.set j v_r' }, ?_, v_r', ?_, hfz'⟩, hrel⟩
        · dsimp only [State.updateAbsVals]; exact List.mem_map.mpr ⟨A, hA₀, by simp [hAid]⟩
        · exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩
      · refine ⟨v_shr, Or.inr ⟨{ A with vals := A.vals.set idx v_r' }, ?_, z, ?_, hfz⟩, Or.inl rfl⟩
        · dsimp only [State.updateAbsVals]; exact List.mem_map.mpr ⟨A, hA₀, by simp [hAid]⟩
        · rw [← hj_eq]; exact List.mem_iff_getElem.mpr
            ⟨j, by simpa using hj_lt, by simp [List.getElem_set_ne (Ne.symm heq_j)]⟩
    · refine ⟨v_shr, Or.inr ⟨B, ?_, z, hz, hfz⟩, Or.inl rfl⟩
      dsimp only [State.updateAbsVals]
      exact List.mem_map.mpr ⟨B, hB, by simp [heq_id]⟩

theorem State.findSharedLoanVal?_expandSymPairProjs (Ω : State) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (ℓ : Loan) :
    (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  dsimp only [State.findSharedLoanVal?, State.expandSymPairProjs]
  congr 1; simp only [List.findSome?_map]; rfl

private theorem list_findSome?_append_none {α β : Type} (f : α → Option β) (xs : List α) (w : α)
    (hw : f w = none) :
    (xs ++ [w]).findSome? f = xs.findSome? f := by
  induction xs with
  | nil => simp [List.findSome?, hw]
  | cons a xs ih =>
    simp only [List.cons_append, List.findSome?_cons]
    cases f a <;> simp [ih]

theorem State.findSharedLoanVal?_updateAbs_append_noLoanShr {Ω : State} {ownerId : AbsId}
    {A_owner : RegionAbs} {w_extra : Val} {projs' : List AbsProj} {ℓ : Loan}
    (hall : Ω.AllUniqueAbs)
    (howner : Ω.findAbs? ownerId = some A_owner)
    (hw_none : w_extra.findSharedLoan? ℓ = none) :
    (Ω.updateAbs ownerId (A_owner.vals ++ [w_extra]) projs').findSharedLoanVal? ℓ =
      Ω.findSharedLoanVal? ℓ := by
  have hmem := List.mem_of_find?_eq_some howner
  have hAid : A_owner.absId = ownerId := by simpa [State.findAbs?] using List.find?_some howner
  have hmap : ∀ {As : List RegionAbs}, (As.map RegionAbs.absId).Nodup → A_owner ∈ As →
      (As.map (fun A => if A.absId == ownerId then
          { A with vals := A_owner.vals ++ [w_extra], projs := projs' } else A)).findSome?
        (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) =
      As.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) := by
    intro As hnd hm
    induction As with
    | nil => cases hm
    | cons A As ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with hBA | htl
      · have htail := list_map_if_absId_eq_other (ownerId := ownerId)
          (fun C => { C with vals := A_owner.vals ++ [w_extra], projs := projs' }) (fun C => C)
          fun C hC he => hnd.1 (by rw [← hBA, hAid, ← he]; exact List.mem_map_of_mem hC)
        rw [hBA] at hAid
        rw [List.map_cons]; simp only [hAid, beq_self_eq_true, ↓reduceIte]
        rw [htail, List.map_id', List.findSome?_cons, List.findSome?_cons, ← hBA,
          list_findSome?_append_none _ A_owner.vals w_extra hw_none]
      · have hne : A.absId ≠ ownerId := fun he => hnd.1 (he ▸ hAid ▸ List.mem_map_of_mem htl)
        simp only [List.map_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, List.findSome?_cons]
        cases A.vals.findSome? (fun v => v.findSharedLoan? ℓ) with
        | none => exact ih hnd.2 htl
        | some _ => rfl
  simp only [State.findSharedLoanVal?, State.updateAbs, hmap hall hmem]

theorem State.findSharedLoanVal?_updateAbs_loanMut {Ω : State} {ownerId : AbsId} {A_owner : RegionAbs}
    {ℓ_new : Loan} {τ₀ : Ty} {projs' : List AbsProj}
    (hall : Ω.AllUniqueAbs)
    (howner : Ω.findAbs? ownerId = some A_owner) (ℓ : Loan) :
    (Ω.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ_new τ₀]) projs').findSharedLoanVal? ℓ =
      Ω.findSharedLoanVal? ℓ :=
  State.findSharedLoanVal?_updateAbs_append_noLoanShr hall howner rfl

theorem State.findSharedLoanVal?_expandSymRefProjs_ne {Ω : State} {ownerId : AbsId}
    {A_owner : RegionAbs} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {ℓ' : Loan}
    (hall : Ω.AllUniqueAbs) (howner : Ω.findAbs? ownerId = some A_owner) (hne : ℓ' ≠ ℓ) :
    (Ω.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).findSharedLoanVal? ℓ' =
      Ω.findSharedLoanVal? ℓ' := by
  have hmem := List.mem_of_find?_eq_some howner
  have hAid : A_owner.absId = ownerId := by simpa [State.findAbs?] using List.find?_some howner
  have hw_none : (Val.loanShr ℓ (Val.mkSym σ₀ τ₀)).findSharedLoan? ℓ' = none := by
    have hmk : (Val.mkSym σ₀ τ₀).findSharedLoan? ℓ' = none := by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm hne), hmk]
  have hmap_base : ∀ (Bs : List RegionAbs),
      (Bs.map (RegionAbs.expandSymRef σ σ₀ r τ₀)).findSome?
        (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ')) =
      Bs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ')) := by
    intro Bs; induction Bs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.findSome?_cons, RegionAbs.expandSymRef]
      cases B.vals.findSome? (fun v => v.findSharedLoan? ℓ') with
      | none => exact ih
      | some _ => rfl
  have hmap : ∀ {As : List RegionAbs}, (As.map RegionAbs.absId).Nodup → A_owner ∈ As →
      (As.map fun A =>
          let A' := A.expandSymRef σ σ₀ r τ₀
          if A.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else A').findSome?
        (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ')) =
      As.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ')) := by
    intro As hnd hm
    induction As with
    | nil => cases hm
    | cons A As ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with hBA | htl
      · have htail := list_map_if_absId_eq_other (ownerId := ownerId)
          (fun C => let C' := C.expandSymRef σ σ₀ r τ₀
            { C' with vals := C'.vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] })
          (RegionAbs.expandSymRef σ σ₀ r τ₀)
          fun C hC he => hnd.1 (by rw [← hBA, hAid, ← he]; exact List.mem_map_of_mem hC)
        rw [hBA] at hAid
        rw [List.map_cons]; simp only [hAid, beq_self_eq_true, ↓reduceIte]
        rw [htail, List.findSome?_cons, List.findSome?_cons]
        dsimp only [RegionAbs.expandSymRef]
        rw [hmap_base As, list_findSome?_append_none _ A.vals _ hw_none]
      · have hne' : A.absId ≠ ownerId := fun he => hnd.1 (by rw [he, ← hAid]; exact List.mem_map_of_mem htl)
        simp only [List.map_cons, beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte,
          List.findSome?_cons, RegionAbs.expandSymRef]
        cases A.vals.findSome? (fun v => v.findSharedLoan? ℓ') with
        | none => exact ih hnd.2 htl
        | some _ => rfl
  simp only [State.findSharedLoanVal?, State.expandSymRefProjs, hmap hall hmem]

theorem State.findSharedLoanVal?_expandSymRefProjs_self {Ω : State} {ownerId : AbsId}
    {A_owner : RegionAbs} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hu' : (Ω.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).UniqueLoanShr)
    (howner : Ω.findAbs? ownerId = some A_owner) :
    (Ω.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).findSharedLoanVal? ℓ = some (Val.mkSym σ₀ τ₀) := by
  have hmem := List.mem_of_find?_eq_some howner
  have hAid : A_owner.absId = ownerId := by simpa [State.findAbs?] using List.find?_some howner
  rw [State.findSharedLoanVal?_eq_some_iff (hu' ℓ)]
  refine .inr ⟨{ A_owner.expandSymRef σ σ₀ r τ₀ with vals := A_owner.vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] },
    ?_, .loanShr ℓ (Val.mkSym σ₀ τ₀), by simp, by simp [Val.findSharedLoan?]⟩
  dsimp only [State.expandSymRefProjs]
  exact List.mem_map.mpr ⟨A_owner, hmem, by simp [hAid]⟩

theorem ValMatchesLLBCShr.update_at_hole {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {u w : Val}
    (huw : ∀ {u_llbc hu}, ValMatchesLLBCShr L S ρ u u_llbc hu S_sym →
      ValMatchesLLBCShr L S ρ w u_llbc hu S_sym) :
    ∀ {v v' : Val} {vh : ValHole} {v_llbc : LLBC.Val} {hv : DataVal},
      v.lookup vh = some u → v.update vh w = some v' →
      ValMatchesLLBCShr L S ρ v v_llbc hv S_sym →
      ValMatchesLLBCShr L S ρ v' v_llbc hv S_sym := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v' vh v_llbc hv hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk; cases hup; exact huw hvm
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair z₀ z₁ ih₀ ih₁ =>
    intro v' vh v_llbc hv hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk; cases hup; exact huw hvm
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
        exact ⟨u₀, u₁, h₀, h₁, rfl, rfl, ih₀ hlk hz₀ hm₀, hm₁⟩
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨z₁', hz₁, rfl⟩ := hup
        exact ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, ih₁ hlk hz₁ hm₁⟩
  | left z₀ _ ih =>
    intro v' vh v_llbc hv hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk; cases hup; exact huw hvm
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hlk hz₀ hm₀⟩
  | right z₀ _ ih =>
    intro v' vh v_llbc hv hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk; cases hup; exact huw hvm
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hlk hz₀ hm₀⟩
  | borrowMut _ z₀ ih =>
    intro v' vh v_llbc hv hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk; cases hup; exact huw hvm
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨u₀, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      exact ⟨u₀, rfl, ih hlk hz₀ hm₀⟩
  | loanShr _ z₀ ih =>
    intro v' vh v_llbc hv hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk; cases hup; exact huw hvm
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨hS₀, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      exact ⟨hS₀, ih hlk hz₀ hm₀⟩

/-! ### 4. Local `ValMatchesLLBCShr.expandSym*` and `OwnValLoanFrac.expandSymRef_with_raw` -/

theorem ValMatchesLLBCShr.expandSymPair {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym S_sym' : SymCtx} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : DataVal} {shrOrig shr₀ shr₁ : ShrList}
    (hρ_old : ρ.lookup? (.sym σ) = some (.pair hv₀ hv₁))
    (hS_old : S_sym σ = some (.shared (.pair v₀ v₁) shrOrig))
    (hmatch₀ : SymTyMatchesShr τ₀ v₀ hv₀) (hmatch₁ : SymTyMatchesShr τ₁ v₁ hv₁)
    (htok₀ : SymShrTokMatch shr₀ (symShrLeaves τ₀ v₀ hv₀))
    (htok₁ : SymShrTokMatch shr₁ (symShrLeaves τ₁ v₁ hv₁))
    (hρ₀ : ρ.lookup? (.sym σ₀) = some hv₀) (hρ₁ : ρ.lookup? (.sym σ₁) = some hv₁)
    (hS₀ : S_sym' σ₀ = some (.shared v₀ shr₀))
    (hS₁ : S_sym' σ₁ = some (.shared v₁ shr₁))
    {u_llbc : LLBC.Val} {hu : DataVal}
    (hvm : ValMatchesLLBCShr L S ρ (.symB σ (.pair τ₀ τ₁)) u_llbc hu S_sym) :
    ValMatchesLLBCShr L S ρ (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) u_llbc hu S_sym' := by
  dsimp only [ValMatchesLLBCShr] at hvm
  rcases hvm with ⟨shr', hρ', hsym', hm', _, _⟩
  rw [hρ_old] at hρ'; cases hρ'
  rw [hS_old] at hsym'; cases hsym'
  refine ⟨v₀, v₁, hv₀, hv₁, rfl, rfl, ?_, ?_⟩
  · cases hhb₀ : τ₀.hasBorrows <;> dsimp only [Val.mkSym] <;> simp only [hhb₀, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hρ₀, hmatch₀.to_shrPlainValTy hhb₀, hmatch₀.sizeof_eq⟩
    · exact ⟨_, hρ₀, hS₀, hmatch₀, htok₀, hmatch₀.sizeof_eq⟩
  · cases hhb₁ : τ₁.hasBorrows <;> dsimp only [Val.mkSym] <;> simp only [hhb₁, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hρ₁, hmatch₁.to_shrPlainValTy hhb₁, hmatch₁.sizeof_eq⟩
    · exact ⟨_, hρ₁, hS₁, hmatch₁, htok₁, hmatch₁.sizeof_eq⟩

theorem ValMatchesLLBCShr.expandSymRefMut {L L' : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {shrOrig : ShrList}
    (hnoBor : τ₀.hasBorrows = Bool.false)
    (hS_old : S_sym σ = some (.shared (.borrowMut ℓ_pl v_in) shrOrig))
    (hL_new : L' ℓ = ℓ_pl)
    {u_llbc : LLBC.Val} {hu : DataVal}
    (hρ₀ : ρ.lookup? (.sym σ₀) = some hu)
    (hvm : ValMatchesLLBCShr L S ρ (.symB σ (.refMut r τ₀)) u_llbc hu S_sym) :
    ValMatchesLLBCShr L' S ρ (.borrowMut ℓ (.sym σ₀ τ₀)) u_llbc hu S_sym := by
  dsimp only [ValMatchesLLBCShr] at hvm
  rcases hvm with ⟨shr', _, hsym', hm', _, _⟩
  rw [hS_old] at hsym'; cases hsym'
  cases hm' with | refMut _ _ _ hsz _ hplain =>
  exact ⟨v_in, by simp [hL_new], hρ₀, hplain hnoBor, hsz⟩

theorem ValMatchesLLBCShr.expandSymRef {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {ℓ : Loan} {σ : SymId} {r : RegionVar} {τ₀ : Ty}
    {ℓ_pl : LLBC.Loan} {u_pl : LLBC.Val} {hv : DataVal} {shrOrig : ShrList}
    (hρ_old : ρ.lookup? (.sym σ) = some hv)
    (hS_old : S_sym σ = some (.shared (.borrowShr ℓ_pl) shrOrig))
    (hL_new : L' ℓ = ℓ_pl) (hS_new : S' ℓ = some (u_pl, hv))
    {u_llbc : LLBC.Val} {hu : DataVal}
    (hvm : ValMatchesLLBCShr L S ρ (.symB σ (.ref r τ₀)) u_llbc hu S_sym) :
    ValMatchesLLBCShr L' S' ρ (.borrowShr ℓ τ₀) u_llbc hu S_sym := by
  dsimp only [ValMatchesLLBCShr] at hvm
  rcases hvm with ⟨shr', hρ', hsym', hm', _, _⟩
  rw [hρ_old] at hρ'; cases hρ'
  rw [hS_old] at hsym'; cases hsym'
  exact ⟨u_pl, by simp [hL_new], hS_new⟩

theorem OwnValLoanFrac.expandSymRef_with_raw {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {σ : SymId} {r : RegionVar} {τ₀ : LLBCSharp.Ty}
    {ℓ : LLBC.Loan} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx} {shrOrig : ShrList}
    (hS_sym : S_sym σ = some (.owned v_llbc shrOrig)) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan (.symB σ (.ref r τ₀)) v_llbc hv S_sym ∗
      symRawShrTokBag γt shrOrig ⊢
      ∃ (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val) (shr_rest : ShrList),
        ⌜v_llbc = .borrowShr ℓ_pl ∧ shrOrig = (ℓ_pl, q, u_pl) :: shr_rest ∧
          SymTyMatchesShr τ₀ u_pl hv ∧ u_pl.sizeof = τ₀.sizeof ∧
          (τ₀.hasRef = Bool.true → SymShrTokMatch shr_rest (symShrLeaves τ₀ u_pl hv)) ∧
          (τ₀.hasRef = Bool.false → shr_rest = []) ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        let L' := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
        let S' := S.put ℓ (some (u_pl, hv))
        iprop(optShrTok γt L' S' ℓ (some q.half.toShrFrac) ∗
          OwnValLoanFrac γt L' S' ρ (FracMap.single ℓ q.half.toShrFrac) FracMap.empty
            (.borrowShr ℓ τ₀) (.borrowShr ℓ_pl) hv S_sym ∗
          symRawShrTokBag γt shr_rest) := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨⟨%shr', %hp⟩, Hraw⟩
  rcases hp with ⟨_, hsym', hmatch, htok, _, rfl, rfl⟩
  rw [hS_sym] at hsym'; cases hsym'
  cases hmatch with | @ref _ _ ℓ_pl _ ht =>
  cases shrOrig with
  | nil => simp [symShrLeaves] at htok
  | cons p rest =>
    rcases p with ⟨ℓ_p, q_p, u_p⟩
    simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
    rcases htok with ⟨rfl, hshr_u, hsz_u, htail⟩
    have hrest_props :
        (τ₀.hasRef = Bool.true → SymShrTokMatch rest (symShrLeaves τ₀ u_p hv)) ∧
        (τ₀.hasRef = Bool.false → rest = []) := by
      constructor
      · intro hhs
        simp only [hhs, ↓reduceIte] at htail
        cases hsp : splitShrFor τ₀ u_p rest with
        | none => rw [hsp] at htail; cases htail
        | some pair =>
          rcases pair with ⟨shr_sub, shr_after⟩
          rw [hsp] at htail
          dsimp only at htail
          rw [SymShrTokMatch.nil_iff] at htail
          rcases htail with ⟨hsub, rfl⟩
          have happ := (splitShrListFor_eq_some_append _ hsp).1
          rw [List.append_nil] at happ
          exact happ ▸ hsub
      · intro hhs
        simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail
        exact htail
    dsimp only [symRawShrTokBag, symRawShrTok]
    icases Hraw with ⟨⟨%a_pl, Htok_s, #Haddr⟩, Hrest⟩
    icases (shrLoanTokFrac_half (GF := GF)).mp $$ Htok_s with ⟨H₁, H₂⟩
    have hhalf : q_p.toShrFrac.half = q_p.half.toShrFrac := Subtype.ext rfl
    ihave H₁' : shrLoanTokFrac (GF := GF) γt ℓ_p q_p.half.toShrFrac u_p $$ [H₁]
    · rw [← hhalf]; iexact H₁
    ihave H₂' : shrLoanTokFrac (GF := GF) γt ℓ_p q_p.half.toShrFrac u_p $$ [H₂]
    · rw [← hhalf]; iexact H₂
    iexists ℓ_p, q_p, u_p, rest
    isplit; · ipureintro; exact ⟨rfl, rfl, hshr_u, hsz_u, hrest_props.1, hrest_props.2, rfl, rfl⟩
    have hL_self : (if (ℓ == ℓ) = Bool.true then ℓ_p else L ℓ) = ℓ_p := by simp
    have hS_self : (S.put ℓ (some (u_p, hv))) ℓ = some (u_p, hv) := ShrCtx.put_self _ _ _
    isplitl [H₁']
    · dsimp only [optShrTok]
      iexists a_pl, u_p, hv
      rw [hL_self]; iframe H₁' Haddr; ipureintro; exact hS_self
    · isplitl [H₂']
      · iexists q_p.half, a_pl, u_p, hv
        rw [hL_self]; iframe H₂' Haddr; ipureintro; simp
      · iexact Hrest

theorem OwnValLoanFrac.expandSymRef_with_raw_flat {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {σ : SymId} {r : RegionVar} {τ₀ : LLBCSharp.Ty}
    {ℓ : LLBC.Loan} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx} {shrOrig : ShrList}
    (hnoShr : τ₀.hasShrBorrows = Bool.false)
    (hS_sym : S_sym σ = some (.owned v_llbc shrOrig)) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan (.symB σ (.ref r τ₀)) v_llbc hv S_sym ∗
      symRawShrTokBag γt shrOrig ⊢
      ∃ (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val),
        ⌜v_llbc = .borrowShr ℓ_pl ∧ shrOrig = [(ℓ_pl, q, u_pl)] ∧
          SymTyMatchesShr τ₀ u_pl hv ∧ u_pl.sizeof = τ₀.sizeof ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        let L' := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
        let S' := S.put ℓ (some (u_pl, hv))
        iprop(optShrTok γt L' S' ℓ (some q.half.toShrFrac) ∗
          OwnValLoanFrac γt L' S' ρ (FracMap.single ℓ q.half.toShrFrac) FracMap.empty
            (.borrowShr ℓ τ₀) (.borrowShr ℓ_pl) hv S_sym) := by
  iintro H
  icases (OwnValLoanFrac.expandSymRef_with_raw (ℓ := ℓ) hS_sym) $$ H with
    ⟨%ℓ_pl, %q, %u_pl, %shr_rest, ⟨%hv_eq, %hshr_eq, %hshr_u, %hsz_u, _, %hflat_rest, %hfb, %hfl⟩,
      Hpool, Hbor, _⟩
  have hnil := hflat_rest (LLBCSharp.Ty.hasRef_eq_false_of_hasShrBorrows_false hnoShr)
  subst hnil
  iexists ℓ_pl, q, u_pl
  isplit; · ipureintro; exact ⟨hv_eq, hshr_eq, hshr_u, hsz_u, hfb, hfl⟩
  isplitl [Hpool]
  · iexact Hpool
  · iexact Hbor

/-! ### 5. `applyAbsBackWrap?` Helpers -/

theorem applyAbsBackWrap?_vars {E : LeanDev.ITree.Effect} {σ : SymId}
    {wrapA : RegionAbs → BackClosure E → BackClosure E}
    {As : List RegionAbs} {ρ ρ' : SemEnv E}
    (h : applyAbsBackWrap? σ wrapA As ρ = some ρ') :
    ρ'.vars = ρ.vars := by
  induction As generalizing ρ with
  | nil => simp only [applyAbsBackWrap?, Option.some.injEq] at h; subst h; rfl
  | cons A As ih =>
    dsimp only [applyAbsBackWrap?] at h
    split at h
    · cases hb : ρ.getBack A.absId with
      | none => rw [hb] at h; cases h
      | some _ => rw [hb] at h; exact (ih h).trans rfl
    · exact ih h

theorem applyAbsBackWrap?_exists_of_all_backs {E : LeanDev.ITree.Effect} (σ : SymId)
    (wrapA : RegionAbs → BackClosure E → BackClosure E)
    (As : List RegionAbs) (ρ : SemEnv E)
    (hbacks : ∀ A ∈ As, (ρ.getBack A.absId).isSome = Bool.true) :
    ∃ ρ', applyAbsBackWrap? σ wrapA As ρ = some ρ' :=
  applyAbsBackWrap?_exists_of_backs σ wrapA As ρ fun A hA _ => hbacks A hA

/-! ### 6. Updating `OwnShrPayload` / `OwnValLoanFrac` / `OwnIdEntry` Inside Shared Holes -/

private theorem OwnShrPayload.congr_all {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hS : ∀ ℓ, v.containsLoanShr ℓ = Bool.true ∨ valContainsBorrowShrRes ℓ v = Bool.true → S' ℓ = S ℓ)
    (hρ : ∀ σ', v.containsSym σ' = Bool.true → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ'))
    (hSs : ∀ σ', v.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ') :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      OwnShrPayload γt L' S' ρ' q_amb a f_bor f_loan v v_llbc hv S_sym' := by
  refine (OwnShrPayload.congr_loanMap (fun ℓ hc => (hL ℓ hc).symm)).trans ?_
  refine (OwnShrPayload.congr_shrCtx (fun ℓ hc => (hS ℓ hc).symm)).trans ?_
  refine (OwnShrPayload.congr_env (fun σ hc => (hρ σ hc).symm)).trans ?_
  exact OwnShrPayload.congr_symCtx (fun σ hc => (hSs σ hc).symm)

private theorem OwnValLoanFrac.congr_all {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx}
    {f_bor f_loan : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hS : ∀ ℓ, v.containsLoanShr ℓ = Bool.true ∨ valContainsBorrowShrRes ℓ v = Bool.true → S' ℓ = S ℓ)
    (hρ : ∀ σ', v.containsSym σ' = Bool.true → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ'))
    (hSs : ∀ σ', v.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ') :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L' S' ρ' f_bor f_loan v v_llbc hv S_sym' := by
  refine (OwnValLoanFrac.congr_loanMap (fun ℓ hc => (hL ℓ hc).symm)).trans ?_
  refine (OwnValLoanFrac.congr_shrCtx (fun ℓ hc => (hS ℓ hc).symm)).trans ?_
  refine (OwnValLoanFrac.congr_env (fun σ hc => (hρ σ hc).symm)).trans ?_
  exact OwnValLoanFrac.congr_symCtx (fun σ hc => (hSs σ hc).symm)

theorem OwnShrPayload.update_at_hole {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx}
    {u w : Val} {P_tok : IProp GF} {f_w : FracMap}
    (huw : ∀ {q_amb a f_b f_l u_llbc hu},
      OwnShrPayload (GF := GF) γt L S ρ q_amb a f_b f_l u u_llbc hu S_sym ∗ P_tok ⊢
        ⌜f_b = FracMap.empty ∧ f_l = FracMap.empty⌝ ∗
        OwnShrPayload γt L' S' ρ' q_amb a f_w FracMap.empty w u_llbc hu S_sym') :
    ∀ {v v' : Val} {vh : ValHole} {q_amb a f_bor f_loan v_llbc hv},
      v.lookup vh = some u → v.update vh w = some v' →
      (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) →
      (∀ ℓ, v.containsLoanShr ℓ = Bool.true ∨ valContainsBorrowShrRes ℓ v = Bool.true → S' ℓ = S ℓ) →
      (∀ σ', v.containsSym σ' = Bool.true → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ')) →
      (∀ σ', v.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ') →
      OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ∗ P_tok ⊢
        OwnShrPayload γt L' S' ρ' q_amb a (FracMap.add f_w f_bor) f_loan v' v_llbc hv S_sym' := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v' vh q_amb a f_bor f_loan v_llbc hv hlk hup _ _ _ _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      iintro ⟨Hu, Htok⟩
      icases huw $$ [Hu Htok] with ⟨⟨%hfb, %hfl⟩, Hw⟩
      · iframe Hu Htok
      · subst hfb hfl; rw [FracMap.add_empty]; iexact Hw
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair z₀ z₁ ih₀ ih₁ =>
    intro v' vh q_amb a f_bor f_loan v_llbc hv hlk hup hL hS hρ hSs
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      iintro ⟨Hu, Htok⟩
      icases huw $$ [Hu Htok] with ⟨⟨%hfb, %hfl⟩, Hw⟩
      · iframe Hu Htok
      · subst hfb hfl; rw [FracMap.add_empty]; iexact Hw
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      dsimp only [OwnShrPayload]
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
        iintro ⟨⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %heq, H₀, H₁⟩, Htok⟩
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        ihave H₀' := ih₀ hlk hz₀
          (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
          (fun ℓ hc => hS ℓ (hc.imp (fun h => by simp [Val.containsLoanShr, h])
            (fun h => by simp [valContainsBorrowShrRes, h])))
          (fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
          (fun σ hc => hSs σ (by simp [Val.containsSym, hc])) $$ [H₀ Htok]
        · iframe H₀ Htok
        have hfb_add : FracMap.add f_w (FracMap.add fb₀ fb₁) = FracMap.add (FracMap.add f_w fb₀) fb₁ :=
          (FracMap.add_assoc f_w fb₀ fb₁).symm
        rw [hfb_add]
        dsimp only [OwnShrPayload]
        iexists u₀, u₁, h₀, h₁, (FracMap.add f_w fb₀), fb₁, fl₀, fl₁
        isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        isplitl [H₀']; · iexact H₀'
        iapply (OwnShrPayload.congr_all
          (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
          (fun ℓ hc => hS ℓ (hc.imp (fun h => by simp [Val.containsLoanShr, h])
            (fun h => by simp [valContainsBorrowShrRes, h])))
          (fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
          (fun σ hc => hSs σ (by simp [Val.containsSym, hc]))) $$ H₁
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨z₁', hz₁, rfl⟩ := hup
        iintro ⟨⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %heq, H₀, H₁⟩, Htok⟩
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        ihave H₁' := ih₁ hlk hz₁
          (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
          (fun ℓ hc => hS ℓ (hc.imp (fun h => by simp [Val.containsLoanShr, h])
            (fun h => by simp [valContainsBorrowShrRes, h])))
          (fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
          (fun σ hc => hSs σ (by simp [Val.containsSym, hc])) $$ [H₁ Htok]
        · iframe H₁ Htok
        have hfb_add : FracMap.add f_w (FracMap.add fb₀ fb₁) = FracMap.add fb₀ (FracMap.add f_w fb₁) := by
          rw [← FracMap.add_assoc, FracMap.add_comm f_w fb₀, FracMap.add_assoc]
        rw [hfb_add]
        dsimp only [OwnShrPayload]
        iexists u₀, u₁, h₀, h₁, fb₀, (FracMap.add f_w fb₁), fl₀, fl₁
        isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        isplitl [H₀]
        · iapply (OwnShrPayload.congr_all
            (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
            (fun ℓ hc => hS ℓ (hc.imp (fun h => by simp [Val.containsLoanShr, h])
              (fun h => by simp [valContainsBorrowShrRes, h])))
            (fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
            (fun σ hc => hSs σ (by simp [Val.containsSym, hc]))) $$ H₀
        · iexact H₁'
  | left z₀ τ₁ ih =>
    intro v' vh q_amb a f_bor f_loan v_llbc hv hlk hup hL hS hρ hSs
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      iintro ⟨Hu, Htok⟩
      icases huw $$ [Hu Htok] with ⟨⟨%hfb, %hfl⟩, Hw⟩
      · iframe Hu Htok
      · subst hfb hfl; rw [FracMap.add_empty]; iexact Hw
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnShrPayload]
      iintro ⟨⟨%u₀, %τ', %h₀, %heq, Htag, Hsub, Hpad⟩, Htok⟩
      rcases heq with ⟨rfl, hsz, rfl⟩
      iexists u₀, τ', h₀; iframe Htag Hpad
      isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
      iapply (ih hlk hz₀
        (fun ℓ hc => hL ℓ (by simpa [Val.containsLoan] using hc))
        (fun ℓ hc => hS ℓ (hc.imp (fun h => by simpa [Val.containsLoanShr] using h)
          (fun h => by simpa [valContainsBorrowShrRes] using h)))
        (fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))
        (fun σ hc => hSs σ (by simpa [Val.containsSym] using hc))) $$ [Hsub Htok]
      iframe Hsub Htok
  | right z₀ τ₀ ih =>
    intro v' vh q_amb a f_bor f_loan v_llbc hv hlk hup hL hS hρ hSs
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      iintro ⟨Hu, Htok⟩
      icases huw $$ [Hu Htok] with ⟨⟨%hfb, %hfl⟩, Hw⟩
      · iframe Hu Htok
      · subst hfb hfl; rw [FracMap.add_empty]; iexact Hw
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnShrPayload]
      iintro ⟨⟨%u₀, %τ', %h₀, %heq, Htag, Hsub, Hpad⟩, Htok⟩
      rcases heq with ⟨rfl, hsz, rfl⟩
      iexists u₀, τ', h₀; iframe Htag Hpad
      isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
      iapply (ih hlk hz₀
        (fun ℓ hc => hL ℓ (by simpa [Val.containsLoan] using hc))
        (fun ℓ hc => hS ℓ (hc.imp (fun h => by simpa [Val.containsLoanShr] using h)
          (fun h => by simpa [valContainsBorrowShrRes] using h)))
        (fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))
        (fun σ hc => hSs σ (by simpa [Val.containsSym] using hc))) $$ [Hsub Htok]
      iframe Hsub Htok
  | borrowMut ℓ' z₀ ih =>
    intro v' vh q_amb a f_bor f_loan v_llbc hv hlk hup hL hS hρ hSs
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      iintro ⟨Hu, Htok⟩
      icases huw $$ [Hu Htok] with ⟨⟨%hfb, %hfl⟩, Hw⟩
      · iframe Hu Htok
      · subst hfb hfl; rw [FracMap.add_empty]; iexact Hw
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnShrPayload]
      iintro ⟨⟨%a', %v_in, %heq, #Haddr, Hptr, Hsub⟩, Htok⟩
      have hL' := hL ℓ' (by simp [Val.containsLoan])
      iexists a', v_in; rw [hL']; iframe Haddr Hptr
      isplitl []; · ipureintro; exact heq
      iapply (ih hlk hz₀
        (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
        (fun ℓ hc => hS ℓ (hc.imp (fun h => by simpa [Val.containsLoanShr] using h)
          (fun h => by simpa [valContainsBorrowShrRes] using h)))
        (fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))
        (fun σ hc => hSs σ (by simpa [Val.containsSym] using hc))) $$ [Hsub Htok]
      iframe Hsub Htok
  | loanShr ℓ' z₀ ih =>
    intro v' vh q_amb a f_bor f_loan v_llbc hv hlk hup hL hS hρ hSs
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      iintro ⟨Hu, Htok⟩
      icases huw $$ [Hu Htok] with ⟨⟨%hfb, %hfl⟩, Hw⟩
      · iframe Hu Htok
      · subst hfb hfl; rw [FracMap.add_empty]; iexact Hw
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnShrPayload]
      iintro ⟨⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩, Htok⟩
      have hL' := hL ℓ' (by simp [Val.containsLoan])
      have hS' := hS ℓ' (Or.inl (by simp [Val.containsLoanShr]))
      iexists q_k, q_o, v_in, fl_in; rw [hL', hS']; iframe Haddr
      isplitl []; · ipureintro; exact hp
      iapply (ih hlk hz₀
        (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
        (fun ℓ hc => hS ℓ (hc.imp (fun h => by simp [Val.containsLoanShr, h])
          (fun h => by simpa [valContainsBorrowShrRes] using h)))
        (fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))
        (fun σ hc => hSs σ (by simpa [Val.containsSym] using hc))) $$ [Hsub Htok]
      iframe Hsub Htok

private theorem insideSharedValue_prepend (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideSharedValue = (if δ = .loanShr then Bool.true else vh.insideSharedValue) := by
  induction vh with
  | here => cases δ <;> rfl
  | step vh δ' ih =>
    cases δ' <;> simp only [Hole.ValHole.prepend, ValHole.insideSharedValue, ih] <;> split <;> rfl

theorem OwnValLoanFrac.update_at_shared_hole {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx}
    {u w : Val} {P_tok : IProp GF} {f_w : FracMap}
    (huw : ∀ {q_amb a f_b f_l u_llbc hu},
      OwnShrPayload (GF := GF) γt L S ρ q_amb a f_b f_l u u_llbc hu S_sym ∗ P_tok ⊢
        ⌜f_b = FracMap.empty ∧ f_l = FracMap.empty⌝ ∗
        OwnShrPayload γt L' S' ρ' q_amb a f_w FracMap.empty w u_llbc hu S_sym') :
    ∀ {v v' : Val} {vh : ValHole} {f_bor f_loan v_llbc hv},
      v.lookup vh = some u → v.update vh w = some v' →
      vh.insideSharedValue = Bool.true →
      (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) →
      (∀ ℓ, v.containsLoanShr ℓ = Bool.true ∨ valContainsBorrowShrRes ℓ v = Bool.true → S' ℓ = S ℓ) →
      (∀ σ', v.containsSym σ' = Bool.true → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ')) →
      (∀ σ', v.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ') →
      OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ∗ P_tok ⊢
        OwnValLoanFrac γt L' S' ρ' (FracMap.add f_w f_bor) f_loan v' v_llbc hv S_sym' := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v' vh _ _ _ _ hlk _ hin _ _ _ _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hin
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair z₀ z₁ ih₀ ih₁ =>
    intro v' vh f_bor f_loan v_llbc hv hlk hup hin hL hS hρ hSs
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hin
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      dsimp only [OwnValLoanFrac]
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      · have hin' : vh'.insideSharedValue = Bool.true := by
          simpa [insideSharedValue_prepend] using hin
        rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
        iintro ⟨⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %heq, H₀, H₁⟩, Htok⟩
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        ihave H₀' := ih₀ hlk hz₀ hin'
          (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
          (fun ℓ hc => hS ℓ (hc.imp (fun h => by simp [Val.containsLoanShr, h])
            (fun h => by simp [valContainsBorrowShrRes, h])))
          (fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
          (fun σ hc => hSs σ (by simp [Val.containsSym, hc])) $$ [H₀ Htok]
        · iframe H₀ Htok
        rw [(FracMap.add_assoc f_w fb₀ fb₁).symm]
        dsimp only [OwnValLoanFrac]
        iexists u₀, u₁, h₀, h₁, (FracMap.add f_w fb₀), fb₁, fl₀, fl₁
        isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        isplitl [H₀']; · iexact H₀'
        iapply (OwnValLoanFrac.congr_all
          (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
          (fun ℓ hc => hS ℓ (hc.imp (fun h => by simp [Val.containsLoanShr, h])
            (fun h => by simp [valContainsBorrowShrRes, h])))
          (fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
          (fun σ hc => hSs σ (by simp [Val.containsSym, hc]))) $$ H₁
      · have hin' : vh'.insideSharedValue = Bool.true := by
          simpa [insideSharedValue_prepend] using hin
        rw [Option.map_eq_some_iff] at hup; obtain ⟨z₁', hz₁, rfl⟩ := hup
        iintro ⟨⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %heq, H₀, H₁⟩, Htok⟩
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        ihave H₁' := ih₁ hlk hz₁ hin'
          (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
          (fun ℓ hc => hS ℓ (hc.imp (fun h => by simp [Val.containsLoanShr, h])
            (fun h => by simp [valContainsBorrowShrRes, h])))
          (fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
          (fun σ hc => hSs σ (by simp [Val.containsSym, hc])) $$ [H₁ Htok]
        · iframe H₁ Htok
        have hfb_add : FracMap.add f_w (FracMap.add fb₀ fb₁) = FracMap.add fb₀ (FracMap.add f_w fb₁) := by
          rw [← FracMap.add_assoc, FracMap.add_comm f_w fb₀, FracMap.add_assoc]
        rw [hfb_add]
        dsimp only [OwnValLoanFrac]
        iexists u₀, u₁, h₀, h₁, fb₀, (FracMap.add f_w fb₁), fl₀, fl₁
        isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        isplitl [H₀]
        · iapply (OwnValLoanFrac.congr_all
            (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
            (fun ℓ hc => hS ℓ (hc.imp (fun h => by simp [Val.containsLoanShr, h])
              (fun h => by simp [valContainsBorrowShrRes, h])))
            (fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
            (fun σ hc => hSs σ (by simp [Val.containsSym, hc]))) $$ H₀
        · iexact H₁'
  | left z₀ τ₁ ih =>
    intro v' vh f_bor f_loan v_llbc hv hlk hup hin hL hS hρ hSs
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hin
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      have hin' : vh'.insideSharedValue = Bool.true := by
        simpa [insideSharedValue_prepend] using hin
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨⟨%u₀, %τ', %h₀, %heq, Hsub⟩, Htok⟩
      iexists u₀, τ', h₀; isplitl []; · ipureintro; exact heq
      iapply (ih hlk hz₀ hin'
        (fun ℓ hc => hL ℓ (by simpa [Val.containsLoan] using hc))
        (fun ℓ hc => hS ℓ (hc.imp (fun h => by simpa [Val.containsLoanShr] using h)
          (fun h => by simpa [valContainsBorrowShrRes] using h)))
        (fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))
        (fun σ hc => hSs σ (by simpa [Val.containsSym] using hc))) $$ [Hsub Htok]
      iframe Hsub Htok
  | right z₀ τ₀ ih =>
    intro v' vh f_bor f_loan v_llbc hv hlk hup hin hL hS hρ hSs
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hin
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      have hin' : vh'.insideSharedValue = Bool.true := by
        simpa [insideSharedValue_prepend] using hin
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨⟨%u₀, %τ', %h₀, %heq, Hsub⟩, Htok⟩
      iexists u₀, τ', h₀; isplitl []; · ipureintro; exact heq
      iapply (ih hlk hz₀ hin'
        (fun ℓ hc => hL ℓ (by simpa [Val.containsLoan] using hc))
        (fun ℓ hc => hS ℓ (hc.imp (fun h => by simpa [Val.containsLoanShr] using h)
          (fun h => by simpa [valContainsBorrowShrRes] using h)))
        (fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))
        (fun σ hc => hSs σ (by simpa [Val.containsSym] using hc))) $$ [Hsub Htok]
      iframe Hsub Htok
  | borrowMut ℓ' z₀ ih =>
    intro v' vh f_bor f_loan v_llbc hv hlk hup hin hL hS hρ hSs
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hin
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      have hin' : vh'.insideSharedValue = Bool.true := by
        simpa [insideSharedValue_prepend] using hin
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnValLoanFrac]
      have hL' := hL ℓ' (by simp [Val.containsLoan])
      iintro ⟨⟨%v_in, %heq, Hsub⟩, Htok⟩
      iexists v_in; rw [hL']; isplitl []; · ipureintro; exact heq
      iapply (ih hlk hz₀ hin'
        (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
        (fun ℓ hc => hS ℓ (hc.imp (fun h => by simpa [Val.containsLoanShr] using h)
          (fun h => by simpa [valContainsBorrowShrRes] using h)))
        (fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))
        (fun σ hc => hSs σ (by simpa [Val.containsSym] using hc))) $$ [Hsub Htok]
      iframe Hsub Htok
  | loanShr ℓ' z₀ _ =>
    intro v' vh f_bor f_loan v_llbc hv hlk hup hin hL hS hρ hSs
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hin
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnValLoanFrac]
      have hL' := hL ℓ' (by simp [Val.containsLoan])
      have hS' := hS ℓ' (Or.inl (by simp [Val.containsLoanShr]))
      iintro ⟨⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, Hsub⟩, Htok⟩
      iexists q_k, q_o, a, v_in, fl_in; rw [hL', hS']; iframe Haddr
      isplitl []; · ipureintro; exact hp
      iapply (OwnShrPayload.update_at_hole huw hlk hz₀
        (fun ℓ hc => hL ℓ (by simp [Val.containsLoan, hc]))
        (fun ℓ hc => hS ℓ (hc.imp (fun h => by simp [Val.containsLoanShr, h])
          (fun h => by simpa [valContainsBorrowShrRes] using h)))
        (fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))
        (fun σ hc => hSs σ (by simpa [Val.containsSym] using hc))) $$ [Hsub Htok]
      iframe Hsub Htok

theorem OwnShrPayload.expandSymPair {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx}
    {q_amb : PosFrac} {a : PL.Addr} {f_b f_l : FracMap}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {u_llbc : LLBC.Val} {hu : DataVal}
    {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : DataVal} {shrOrig shr₀ shr₁ : ShrList}
    (hρ_old : ρ.lookup? (.sym σ) = some (.pair hv₀ hv₁))
    (hS_old : S_sym σ = some (.shared (.pair v₀ v₁) shrOrig))
    (hmatch₀ : SymTyMatchesShr τ₀ v₀ hv₀) (hmatch₁ : SymTyMatchesShr τ₁ v₁ hv₁)
    (htok₀ : SymShrTokMatch shr₀ (symShrLeaves τ₀ v₀ hv₀))
    (htok₁ : SymShrTokMatch shr₁ (symShrLeaves τ₁ v₁ hv₁))
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hv₀) (hρ₁ : ρ'.lookup? (.sym σ₁) = some hv₁)
    (hS₀ : S_sym' σ₀ = some (.shared v₀ shr₀))
    (hS₁ : S_sym' σ₁ = some (.shared v₁ shr₁)) :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_b f_l (.symB σ (.pair τ₀ τ₁)) u_llbc hu S_sym ⊢
      ⌜f_b = FracMap.empty ∧ f_l = FracMap.empty⌝ ∗
      OwnShrPayload γt L S ρ' q_amb a FracMap.empty FracMap.empty
        (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) u_llbc hu S_sym' := by
  dsimp only [OwnShrPayload]
  iintro ⟨%shr', ⟨%hρ', %hS', _, _, _, %hfb, %hfl⟩, Hcells⟩
  rw [hρ_old] at hρ'; injection hρ' with heq_hv; subst heq_hv
  rw [hS_old] at hS'; injection hS' with heq_sr
  have heq_u : u_llbc = .pair v₀ v₁ := (SymReal.shared.inj heq_sr).1.symm
  subst heq_u
  isplitl []; · ipureintro; exact ⟨hfb, hfl⟩
  dsimp only [shrValCellsN]
  icases Hcells with ⟨Hc₀, Hc₁⟩
  iexists v₀, v₁, hv₀, hv₁, FracMap.empty, FracMap.empty, FracMap.empty, FracMap.empty
  isplitl []; · ipureintro; exact ⟨rfl, rfl, (FracMap.add_empty _).symm, (FracMap.add_empty _).symm⟩
  have hst₀ : q_amb.val.step .fst = (q_amb.step .fst).val := rfl
  have hst₁ : q_amb.val.step .snd = (q_amb.step .snd).val := rfl
  isplitl [Hc₀]
  · cases hhb₀ : τ₀.hasBorrows <;> dsimp only [Val.mkSym] <;> simp only [hhb₀, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [OwnShrPayload]
      isplitl []; · ipureintro; exact ⟨hρ₀, hmatch₀.to_shrPlainValTy hhb₀, hmatch₀.sizeof_eq, rfl, rfl⟩
      · rw [← hst₀]; iexact Hc₀
    · dsimp only [OwnShrPayload]; iexists _
      isplitl []; · ipureintro; exact ⟨hρ₀, hS₀, hmatch₀, htok₀, hmatch₀.sizeof_eq, rfl, rfl⟩
      · rw [← hst₀]; iexact Hc₀
  · cases hhb₁ : τ₁.hasBorrows <;> dsimp only [Val.mkSym] <;> simp only [hhb₁, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [OwnShrPayload]
      isplitl []; · ipureintro; exact ⟨hρ₁, hmatch₁.to_shrPlainValTy hhb₁, hmatch₁.sizeof_eq, rfl, rfl⟩
      · rw [← hst₁]; iexact Hc₁
    · dsimp only [OwnShrPayload]; iexists _
      isplitl []; · ipureintro; exact ⟨hρ₁, hS₁, hmatch₁, htok₁, hmatch₁.sizeof_eq, rfl, rfl⟩
      · rw [← hst₁]; iexact Hc₁

theorem OwnShrPayload.expandSymRefMut {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S : ShrCtx} {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx}
    {q_amb : PosFrac} {a : PL.Addr} {f_b f_l : FracMap}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {u_llbc : LLBC.Val} {hu : DataVal}
    {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {shrOrig : ShrList}
    (hnoBor : τ₀.hasBorrows = Bool.false)
    (hS_old : S_sym σ = some (.shared (.borrowMut ℓ_pl v_in) shrOrig))
    (hL_new : L' ℓ = ℓ_pl)
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hu) :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_b f_l (.symB σ (.refMut r τ₀)) u_llbc hu S_sym ⊢
      ⌜f_b = FracMap.empty ∧ f_l = FracMap.empty⌝ ∗
      OwnShrPayload γt L' S ρ' q_amb a FracMap.empty FracMap.empty
        (.borrowMut ℓ (.sym σ₀ τ₀)) u_llbc hu S_sym' := by
  dsimp only [OwnShrPayload]
  iintro ⟨%shr', ⟨_, %hS', %hm', _, _, %hfb, %hfl⟩, Hcells⟩
  rw [hS_old] at hS'; injection hS' with heq_sr
  have heq_u : u_llbc = .borrowMut ℓ_pl v_in := (SymReal.shared.inj heq_sr).1.symm
  subst heq_u
  cases hm' with | refMut _ _ _ hsz _ hplain =>
  isplitl []; · ipureintro; exact ⟨hfb, hfl⟩
  have hpos : 0 < (q_amb.val.here).val := q_amb.property []
  have hact : valActive q_amb.val (.borrowMut ℓ_pl v_in) = Bool.true := by
    simp [valActive, hpos]
  dsimp only [shrValCellsN]; simp only [hact, ↓reduceIte]
  icases Hcells with ⟨%a', #Haddr, Hptr, Hsub⟩
  dsimp only [pointsToCellQnn]; simp only [hpos, ↓reduceDIte]
  have hhere : (⟨(q_amb.val.here).val, hpos⟩ : Qp) = q_amb.here := Subtype.ext rfl
  have hst : q_amb.val.step .borrowMut = (q_amb.step .borrowMut).val := rfl
  rw [hhere, hst]
  iexists a', v_in; rw [hL_new]; iframe Haddr Hptr
  isplitl []; · ipureintro; rfl
  iframe Hsub; ipureintro; exact ⟨hρ₀, hplain hnoBor, hsz, trivial, trivial⟩

theorem OwnShrPayload.expandSymRef {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx}
    {q_amb : PosFrac} {a : PL.Addr} {f_b f_l : FracMap}
    {ℓ : Loan} {σ : SymId} {r : RegionVar} {τ₀ : Ty} {u_llbc : LLBC.Val} {hu : DataVal}
    {ℓ_pl : LLBC.Loan} {q_bor : PosFrac} {u_pl : LLBC.Val} {a_pl : PL.Addr} {shrOrig : ShrList}
    (hS_old : S_sym σ = some (.shared (.borrowShr ℓ_pl) shrOrig))
    (hL_new : L' ℓ = ℓ_pl) (hS_new : S' ℓ = some (u_pl, hu)) :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_b f_l (.symB σ (.ref r τ₀)) u_llbc hu S_sym ∗
      (shrLoanTokFrac γt ℓ_pl q_bor.toShrFrac u_pl ∗ (ℓ_pl ↦addr a_pl)) ⊢
      ⌜f_b = FracMap.empty ∧ f_l = FracMap.empty⌝ ∗
      OwnShrPayload γt L' S' ρ' q_amb a (FracMap.single ℓ q_bor.toShrFrac) FracMap.empty
        (.borrowShr ℓ τ₀) u_llbc hu S_sym' := by
  dsimp only [OwnShrPayload]
  iintro ⟨⟨%shr', ⟨_, %hS', _, _, _, %hfb, %hfl⟩, Hcells⟩, Htok, #Haddr⟩
  rw [hS_old] at hS'; injection hS' with heq_sr
  have heq_u : u_llbc = .borrowShr ℓ_pl := (SymReal.shared.inj heq_sr).1.symm
  subst heq_u
  isplitl []; · ipureintro; exact ⟨hfb, hfl⟩
  iexists q_bor, a_pl, u_pl, hu
  rw [hL_new, hS_new]
  iframe Htok Haddr Hcells
  ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem OwnIdEntry.update_at_shared_hole {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident}
    {v v' u w : Val} {vh : ValHole} {P_tok : IProp GF} {f_w : FracMap}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hin : vh.insideSharedValue = Bool.true)
    (h_isBot : v'.isBot = v.isBot)
    (h_noMut : valHasNoBorrowMutAndLoans v = Bool.true → valHasNoBorrowMutAndLoans v' = Bool.true)
    (hid_ρ : v.isBot = Bool.false → ρ'.lookup? (identKey id) = ρ.lookup? (identKey id))
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hS : ∀ ℓ, v.containsLoanShr ℓ = Bool.true ∨ valContainsBorrowShrRes ℓ v = Bool.true → S' ℓ = S ℓ)
    (hρ : ∀ σ', v.containsSym σ' = Bool.true → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ'))
    (hSs : ∀ σ', v.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ')
    (huw : ∀ {q_amb a f_b f_l u_llbc hu},
      OwnShrPayload (GF := GF) γt L S ρ q_amb a f_b f_l u u_llbc hu S_sym ∗ P_tok ⊢
        ⌜f_b = FracMap.empty ∧ f_l = FracMap.empty⌝ ∗
        OwnShrPayload γt L' S' ρ' q_amb a f_w FracMap.empty w u_llbc hu S_sym') :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ∗ P_tok ⊢
      OwnIdEntry γt L' S' S_sym' ρ' uMap bMap
        (fun id' => if id' == id then FracMap.add f_w (fracs id) else fracs id')
        loanFracs id v' := by
  iintro ⟨Hid, Htok⟩
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%hvar, %hno, %hr⟩, Hpt, Hv⟩
  iapply (OwnIdEntry_equiv id v').mpr
  iexists v_llbc, hv
  isplitl []
  · ipureintro
    refine ⟨hvar, fun hnone => h_noMut (hno hnone), fun hnb => ?_⟩
    rw [h_isBot] at hnb
    exact (hid_ρ hnb).trans (hr hnb)
  isplitl [Hpt]; · iexact Hpt
  simp only [beq_self_eq_true, ↓reduceIte]
  iapply (OwnValLoanFrac.update_at_shared_hole huw hvl hvu hin hL hS hρ hSs) $$ [Hv Htok]
  iframe Hv Htok

theorem State.exists_findSharedLoanVal?_of_lookup {Ω : State}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) :
    ∀ {h : Hole} {u : Val},
      Ω.lookup h = some u → h.insideSharedValue = Bool.true →
      ∃ ℓ_shr v_shr vh_sub,
        Ω.findSharedLoanVal? ℓ_shr = some v_shr ∧ v_shr.lookup vh_sub = some u
  | .id _, _, _, hin => by cases hin
  | .abs _ _, _, _, hin => by cases hin
  | .step h₀ δ, u, hlook, hin => by
    cases h₀_in : h₀.insideSharedValue with
    | false =>
      have hδ : δ = .loanShr := by
        cases δ <;> simp [Hole.insideSharedValue, ValStep.isShared, h₀_in] at hin; rfl
      subst hδ
      simp only [State.lookup] at hlook
      cases hk : Ω.lookup h₀ with
      | none => rw [hk] at hlook; cases hlook
      | some p =>
        rw [hk] at hlook
        cases p <;> simp only at hlook <;> try contradiction
        rename_i ℓ_shr w
        simp only [Option.some.injEq] at hlook; subst w
        have hfind := State.findSharedLoanVal?_of_lookup (w := u) (hu ℓ_shr) hk (hall.uniqueAbsIn h₀)
          (by simp [Val.findSharedLoan?])
        exact ⟨ℓ_shr, u, .here, hfind, rfl⟩
    | true =>
      have hlook' : (Ω.lookup h₀).bind (fun p => p.lookup (.step .here δ)) = some u := by
        cases δ <;> simp only [State.lookup] at hlook <;>
          cases hk : Ω.lookup h₀ with
          | none => simp [hk] at hlook
          | some p =>
            simp only [hk, Option.bind_some] at hlook ⊢
            cases p <;> simp [Val.lookup] at hlook ⊢ <;> exact hlook
      rw [Option.bind_eq_some_iff] at hlook'
      obtain ⟨p, hp, hpu⟩ := hlook'
      obtain ⟨ℓ_shr, v_shr, vh_sub, hfind, hvl⟩ :=
        State.exists_findSharedLoanVal?_of_lookup hall hu hp h₀_in
      refine ⟨ℓ_shr, v_shr, vh_sub.step δ, hfind, ?_⟩
      cases δ <;> simp only [Val.lookup] at hpu ⊢ <;>
        cases p <;> simp only at hpu <;> try contradiction
      all_goals
        rw [hvl]; exact hpu

/-! ### 7. Shared Pure & Iris Helpers for `expandSymPair`, `expandSymRefMut`, `expandSymRef` -/

theorem symRawShrBagOf_mkSym {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} (τ : Ty) {r : SymReal} (hS : S_sym σ = some r) :
    symRawShrTokBag (GF := GF) γt r.shrOrig ⊢
      symRawShrBagOf γt S_sym (valAllSymBs (Val.mkSym σ τ)) := by
  cases hhb : τ.hasBorrows <;> simp only [Val.mkSym, hhb, Bool.false_eq_true, ↓reduceIte, valAllSymBs]
  · iintro _; dsimp only [symRawShrBagOf]; ipureintro; trivial
  · dsimp only [symRawShrBagOf]; rw [hS]; iintro H; iframe H

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem state_not_freshSym_of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val}
    (hu : Ω.UniqueLoanShr) (hf : Ω.findSharedLoanVal? ℓ = some w) :
    ∀ σ', w.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ' := fun σ' hc hfr => by
  rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ)] at hf
  rcases hf with ⟨id, z, hg, hfz⟩ | ⟨A, hA, z, hz, hfz⟩
  · exact hfr (Or.inl ⟨id, z, hg, Val.containsSym_of_findSharedLoan? hfz hc⟩)
  · refine hfr (Or.inr ⟨A, hA, ?_⟩)
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨z, hz, Val.containsSym_of_findSharedLoan? hfz hc⟩

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem evalVal_update_sym_both {Ω Ω' : State} {ρ ρ' : DataEnv}
    {σ : SymId} {τ_u : Ty} {w_new : Val} {hv_u : DataVal}
    (hρ_σ : ρ.lookup? (.sym σ) = some hv_u)
    (hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ'))
    (hw_eval : EvalValData Ω' ρ' w_new (some hv_u))
    (hfind_rel : ∀ ℓ' w₀, Ω.findSharedLoanVal? ℓ' = some w₀ →
      ∃ w₁, Ω'.findSharedLoanVal? ℓ' = some w₁ ∧
        (w₁ = w₀ ∨ ∃ vh_w, w₀.lookup vh_w = some (.symB σ τ_u) ∧ w₀.update vh_w w_new = some w₁))
    (hsym_in : ∀ ℓ' w', Ω.findSharedLoanVal? ℓ' = some w' → ∀ σ', w'.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') :
    ∀ w hv?, EvalValData Ω ρ w hv? →
      (∀ σ', w.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') →
      EvalValData Ω' ρ' w hv? ∧
        ∀ vh_w w', w.lookup vh_w = some (.symB σ τ_u) →
          w.update vh_w w_new = some w' →
          EvalValData Ω' ρ' w' hv? := by
  intro w hv? he hw_sym
  induction he with
  | lit l =>
    refine ⟨.lit l, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | rawPtr bi off τ =>
    refine ⟨.rawPtr bi off τ, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | bot τ =>
    refine ⟨.bot τ, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | loanMut ℓ₀ τ =>
    refine ⟨.loanMut ℓ₀ τ, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | ignored τ =>
    refine ⟨.ignored τ, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | sym σ' τ' =>
    have heq' : ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ') :=
      hρ_old σ' (hw_sym σ' (by simp [Val.containsSym]))
    refine ⟨by rw [← heq']; exact .sym σ' τ', fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | symB σ' τ' =>
    have heq' : ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ') :=
      hρ_old σ' (hw_sym σ' (by simp [Val.containsSym]))
    refine ⟨by rw [← heq']; exact .symB σ' τ', fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.symB.injEq] at hlk hup
      rcases hlk with ⟨rfl, _⟩; subst hup
      rw [hρ_σ]; exact hw_eval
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
  | left τ _ ih =>
    have h0 := ih hw_sym
    refine ⟨.left τ h0.1, fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlk hup <;> try contradiction
      obtain ⟨w₀', h₀, rfl⟩ := hup; exact .left τ (h0.2 vh' w₀' hlk h₀)
  | right τ _ ih =>
    have h0 := ih hw_sym
    refine ⟨.right τ h0.1, fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlk hup <;> try contradiction
      obtain ⟨w₀', h₀, rfl⟩ := hup; exact .right τ (h0.2 vh' w₀' hlk h₀)
  | borrowMut ℓ₀ _ ih =>
    have h0 := ih hw_sym
    refine ⟨.borrowMut ℓ₀ h0.1, fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlk hup <;> try contradiction
      obtain ⟨w₀', h₀, rfl⟩ := hup; exact .borrowMut ℓ₀ (h0.2 vh' w₀' hlk h₀)
  | loanShr ℓ₀ _ ih =>
    have h0 := ih hw_sym
    refine ⟨.loanShr ℓ₀ h0.1, fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlk hup <;> try contradiction
      obtain ⟨w₀', h₀, rfl⟩ := hup; exact .loanShr ℓ₀ (h0.2 vh' w₀' hlk h₀)
  | @borrowShr ℓ₀ τ w₀ hv_w hfind _ ih =>
    obtain ⟨w₁, hfind', hrel⟩ := hfind_rel ℓ₀ w₀ hfind
    have hboth := ih (hsym_in ℓ₀ w₀ hfind)
    have hev : EvalValData Ω' ρ' (.borrowShr ℓ₀ τ) hv_w := by
      rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
      · exact .borrowShr τ hfind' hboth.1
      · exact .borrowShr τ hfind' (hboth.2 vh_w w₁ hlk hup)
    refine ⟨hev, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | @borrowRes ℓ₀ τ w₀ hv_w hfind _ ih =>
    obtain ⟨w₁, hfind', hrel⟩ := hfind_rel ℓ₀ w₀ hfind
    have hboth := ih (hsym_in ℓ₀ w₀ hfind)
    have hev : EvalValData Ω' ρ' (.borrowRes ℓ₀ τ) hv_w := by
      rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
      · exact .borrowRes τ hfind' hboth.1
      · exact .borrowRes τ hfind' (hboth.2 vh_w w₁ hlk hup)
    refine ⟨hev, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ShrCtxLocalEvalAgree.update_sym_hole {Ω Ω' : State} {ρ ρ' : DataEnv}
    {qTargets : FracMap} {S : ShrCtx} {σ : SymId} {τ_u : Ty} {w_new : Val} {hv_u : DataVal}
    (hu : Ω.UniqueLoanShr)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ S)
    (hρ_σ : ρ.lookup? (.sym σ) = some hv_u)
    (hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ'))
    (hw_eval : EvalValData Ω' ρ' w_new (some hv_u))
    (hfind_rel : ∀ ℓ' w₀, Ω.findSharedLoanVal? ℓ' = some w₀ →
      ∃ w₁, Ω'.findSharedLoanVal? ℓ' = some w₁ ∧
        (w₁ = w₀ ∨ ∃ vh_w, w₀.lookup vh_w = some (.symB σ τ_u) ∧ w₀.update vh_w w_new = some w₁)) :
    ShrCtxLocalEvalAgree qTargets Ω' ρ' S := by
  intro ℓ' u_pl hv_s hqt hSℓ
  obtain ⟨w₀, hfw, hew⟩ := hagree ℓ' u_pl hv_s hqt hSℓ
  obtain ⟨w₁, hfw', hrel⟩ := hfind_rel ℓ' w₀ hfw
  have hboth := evalVal_update_sym_both hρ_σ hρ_old hw_eval hfind_rel
    (fun ℓ'' w'' hf'' => state_not_freshSym_of_findSharedLoanVal? hu hf'')
    w₀ (some hv_s) hew (state_not_freshSym_of_findSharedLoanVal? hu hfw)
  rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
  · exact ⟨w₁, hfw', hboth.1⟩
  · exact ⟨w₁, hfw', hboth.2 vh_w w₁ hlk hup⟩

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projLoans_mem_regions_false_of_other_abs {As : List RegionAbs} {σ : SymId} {r : RegionVar}
    (hnodup : (As.flatMap fun A =>
      (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Nodup)
    (hnd_id : (As.map RegionAbs.absId).Nodup)
    {A B : RegionAbs} (hA : A ∈ As) (hB : B ∈ As) (hne : B.absId ≠ A.absId)
    {p₁ p₂ : AbsProj} (hp₁ : p₁ ∈ A.projs) (hp₁_pl : p₁.isProjLoans = Bool.true) (hp₁_s : p₁.symId = σ)
    (hr₁ : r ∈ p₁.regions) (hp₂ : p₂ ∈ B.projs) (hp₂_pl : p₂.isProjLoans = Bool.true) (hp₂_s : p₂.symId = σ) :
    r ∉ p₂.regions := by
  intro hr₂
  have hmem_in : ∀ {C : RegionAbs} {p : AbsProj}, p ∈ C.projs →
      p.isProjLoans = Bool.true → p.symId = σ → r ∈ p.regions →
      r ∈ ((C.projs.filter fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions) :=
    fun hp hpl hs hr => List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hp, by simp [hpl, hs]⟩, hr⟩
  induction As with
  | nil => cases hA
  | cons C Cs ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnodup
    rw [List.map_cons, List.nodup_cons] at hnd_id
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · exact hne rfl
    · exact hnodup.2.2 r (hmem_in hp₁ hp₁_pl hp₁_s hr₁) r
        (List.mem_flatMap.mpr ⟨B, hB', hmem_in hp₂ hp₂_pl hp₂_s hr₂⟩) rfl
    · exact hnodup.2.2 r (hmem_in hp₂ hp₂_pl hp₂_s hr₂) r
        (List.mem_flatMap.mpr ⟨A, hA', hmem_in hp₁ hp₁_pl hp₁_s hr₁⟩) rfl
    · exact ih hnodup.2.1 hnd_id.2 hA' hB'

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projLoans_mem_regions_false_of_other_elem {As : List RegionAbs} {σ : SymId} {r : RegionVar}
    (hnodup : (As.flatMap fun A =>
      (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Nodup)
    {A : RegionAbs} (hA : A ∈ As) {pre suf : List AbsProj} {p₁ p₂ : AbsProj}
    (hprojs : A.projs = pre ++ [p₁] ++ suf)
    (hp₁_pl : p₁.isProjLoans = Bool.true) (hp₁_s : p₁.symId = σ) (hr₁ : r ∈ p₁.regions)
    (hp₂ : p₂ ∈ pre ++ suf) (hp₂_pl : p₂.isProjLoans = Bool.true) (hp₂_s : p₂.symId = σ) :
    r ∉ p₂.regions := by
  have hnd_A : ((A.projs.filter fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions).Nodup := by
    clear hprojs hr₁ hp₂
    induction As with
    | nil => cases hA
    | cons C Cs ih =>
      rw [List.flatMap_cons, List.nodup_append] at hnodup
      rcases List.mem_cons.mp hA with rfl | hA'
      · exact hnodup.1
      · exact ih hnodup.2.1 hA'
  rw [hprojs] at hnd_A
  simp only [List.append_assoc, List.filter_append, List.filter_cons, List.filter_nil,
    hp₁_pl, hp₁_s, beq_self_eq_true, Bool.and_true, ↓reduceIte, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append] at hnd_A
  intro hr₂
  rcases List.mem_append.mp hp₂ with hp₂_pre | hp₂_suf
  · exact hnd_A.2.2 r
      (List.mem_flatMap.mpr ⟨p₂, List.mem_filter.mpr ⟨hp₂_pre, by simp [hp₂_pl, hp₂_s]⟩, hr₂⟩)
      r (List.mem_append_left _ hr₁) rfl
  · exact hnd_A.2.1.2.2 r hr₁ r
      (List.mem_flatMap.mpr ⟨p₂, List.mem_filter.mpr ⟨hp₂_suf, by simp [hp₂_pl, hp₂_s]⟩, hr₂⟩) rfl

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem RegionAbs.expandSymPair_eq_self_of_no_projLoans (A : RegionAbs)
    (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (hno : A.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false) :
    A.expandSymPair σ σ₀ σ₁ τ₀ τ₁ = A := by
  dsimp only [RegionAbs.expandSymPair]
  suffices h : ∀ ps : List AbsProj,
      ps.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false →
      ps.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁) = ps by
    rw [h A.projs hno]
  intro ps hps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hps
    rw [List.flatMap_cons, ih hps.2]
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
    | projLoans σ' τ' R' =>
      have hne : (σ' == σ) = Bool.false := by simpa [AbsProj.isProjLoans, AbsProj.symId] using hps.1
      cases τ' <;> simp [AbsProj.expandSymPair, hne]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem RegionAbs.expandSymRef_eq_self_of_no_projLoans (A : RegionAbs)
    (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty)
    (hno : A.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false) :
    A.expandSymRef σ σ₀ r τ₀ = A := by
  dsimp only [RegionAbs.expandSymRef]
  suffices h : ∀ ps : List AbsProj,
      ps.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false →
      ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀) = ps by
    rw [h A.projs hno]
  intro ps hps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hps
    rw [List.flatMap_cons, ih hps.2]
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
    | projLoans σ' τ' R' =>
      have hne : (σ' == σ) = Bool.false := by simpa [AbsProj.isProjLoans, AbsProj.symId] using hps.1
      cases τ' <;> simp [AbsProj.expandSymRef, hne]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem foldAbsFrac_congr_absId {As Bs : List RegionAbs} {f g : AbsId → FracMap}
    (hids : As.map RegionAbs.absId = Bs.map RegionAbs.absId)
    (hfg : ∀ A ∈ As, f A.absId = g A.absId) :
    foldAbsFrac As f = foldAbsFrac Bs g := by
  induction As generalizing Bs with
  | nil =>
    cases Bs with
    | nil => rfl
    | cons _ _ => simp at hids
  | cons A As ih =>
    cases Bs with
    | nil => simp at hids
    | cons B Bs =>
      simp only [List.map_cons, List.cons.injEq] at hids
      dsimp only [foldAbsFrac]
      rw [List.foldr_cons, List.foldr_cons, ← hids.1, hfg A List.mem_cons_self]
      exact congrArg _ (ih hids.2 fun C hC => hfg C (List.mem_cons_of_mem _ hC))

end ExpandHelpers

end LeanDev.LLBCSharp.IrisWP
