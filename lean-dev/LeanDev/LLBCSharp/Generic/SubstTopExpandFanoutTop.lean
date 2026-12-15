import LeanDev.LLBCSharp.Generic.SubstTopExpandFanout
import LeanDev.LLBCSharp.Generic.SubstTopExpandFanoutMerge

/-!
# Flat Expand+Fanout Core Assembly (`SubstTopExpandFanoutTop.lean`)

Provides Sections 1–3a of the path-indexed `expandRefMut = true` fan-out lowering on top of
`.olean`-locked `SubstTopExpandFanout.lean` (supporting `id<(&'2 mut Int, &'3 mut Int)>` and
arbitrary flat multi-lifetime `(&mut, &mut)` product types):
1. Hint-with-fallback pickers (`ReorgHintEF`, `RelHintEF`, `FinalHintEF`) and shape/invariant helpers.
2. Merge-free `StateRelGen` soundness (`stateRelGen_subst_expandFanout`).
3. Generic type well-formedness guards (`tvarInEF`, `explicitRegsInEF`, `noMutAroundBorrowsEF`,
   `adtTyArgsNoBorrowsEF`), `lowerFlatAbsMapExpandFanout`, and `InitExternGen` /
   `InitExternGenList` lowering (`initExternGen_subst_flat_expand_fanout`,
   `initExternGenList_subst_flat_expand_fanout`).
Top-level `InitSymGen`/`FinalSymGen`/`SymEvalStmtGen` assembly lives in `SubstTopExpandFanoutFinal.lean`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.ITree

/-! ## Section 1: Hint-with-Fallback Pickers & Local Shape Helpers -/

abbrev ReorgHintEF (tps : List TyParamDecl) :=
  ∀ Ω₀ Ω₁ : GState, Option (ReorgGen tps Ω₀ Ω₁)

abbrev RelHintEF (tps : List TyParamDecl) :=
  ∀ Ω₀ Ω₁ : GState, Option (StateRelGen tps Ω₀ Ω₁)

abbrev FinalHintEF (gfd : GFunDecl) (absIds : List LLBCSharp.AbsId)
    (A_ext : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_ext M_ext : LLBC.RegionVar → List GAbsProj) (Ω₀ : GState) :=
  ∀ Ω' : GState, Option (PSigma fun Ω₁ => FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)

abbrev FinalPanicHintEF (gfd : GFunDecl) (absIds : List LLBCSharp.AbsId)
    (A_ext : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_ext M_ext : LLBC.RegionVar → List GAbsProj) (Ω₀ : GState) :=
  ∀ Ω' : GState, Option (PSigma fun Ω₁_p => FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p)

noncomputable def pickReorgEF {tps : List TyParamDecl} (reorgHint : ReorgHintEF tps)
    {Ω₀ Ω₁ : GState} (hne : Nonempty (ReorgGen tps Ω₀ Ω₁)) : ReorgGen tps Ω₀ Ω₁ :=
  match reorgHint Ω₀ Ω₁ with
  | some h => h
  | none => Classical.choice hne

noncomputable def pickRelEF {tps : List TyParamDecl} (relHint : RelHintEF tps)
    {Ω₀ Ω₁ : GState} (hne : Nonempty (StateRelGen tps Ω₀ Ω₁)) : StateRelGen tps Ω₀ Ω₁ :=
  match relHint Ω₀ Ω₁ with
  | some h => h
  | none => Classical.choice hne

noncomputable def pickFinalEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    (finalHint : FinalHintEF gfd absIds A_ext P_ext M_ext Ω₀)
    {Ω' : GState} (hex : ∃ Ω₁, Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)) :
    PSigma fun Ω₁ => FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ :=
  match finalHint Ω' with
  | some x => x
  | none => ⟨Classical.choose hex, Classical.choice (Classical.choose_spec hex)⟩

noncomputable def pickFinalPanicRawEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    (finalPanicHint : FinalPanicHintEF gfd absIds A_ext P_ext M_ext Ω₀)
    {Ω' : GState} (hex : ∃ Ω₁_p, Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p)) :
    PSigma fun Ω₁_p => FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p :=
  match finalPanicHint Ω' with
  | some x => x
  | none => ⟨Classical.choose hex, Classical.choice (Classical.choose_spec hex)⟩

def findReorgIdxEF? {tps : List TyParamDecl} (reorgHint : ReorgHintEF tps)
    (p : LLBCSharp.Outcome × GState) :
    (S : List (LLBCSharp.Outcome × GState)) →
    Option (Σ' j : { j : Nat // j < S.length },
      PLift (p.1 = (S[j.1]'j.2).1) × ReorgGen tps p.2 (S[j.1]'j.2).2)
  | [] => none
  | q :: qs =>
    if heq : p.1 = q.1 then
      match reorgHint p.2 q.2 with
      | some h => some ⟨⟨0, Nat.succ_pos _⟩, ⟨heq⟩, h⟩
      | none =>
        (findReorgIdxEF? reorgHint p qs).map fun ⟨⟨j, hj⟩, ⟨heq'⟩, h⟩ =>
          ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, ⟨heq'⟩, h⟩
    else
      (findReorgIdxEF? reorgHint p qs).map fun ⟨⟨j, hj⟩, ⟨heq'⟩, h⟩ =>
        ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, ⟨heq'⟩, h⟩

noncomputable def pickReorgBranchEF {tps : List TyParamDecl} (reorgHint : ReorgHintEF tps)
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    (hex : ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2)) :
    Σ' j : { j : Nat // j < S.length },
      PLift (p.1 = (S[j.1]'j.2).1) × ReorgGen tps p.2 (S[j.1]'j.2).2 :=
  match findReorgIdxEF? reorgHint p S with
  | some res => res
  | none =>
    let q := Classical.choose hex
    let hq := Classical.choose_spec hex
    let hidx := List.mem_iff_getElem.mp hq.1
    let j := Classical.choose hidx
    let hj := Classical.choose_spec hidx
    let hj_lt : j < S.length := Classical.choose hj
    let hget : S[j]'hj_lt = q := Classical.choose_spec hj
    ⟨⟨j, hj_lt⟩, ⟨hq.2.1.trans (congrArg Prod.fst hget.symm)⟩,
      pickReorgEF reorgHint (hget ▸ hq.2.2)⟩

def findReorgBackEF? {tps : List TyParamDecl} (reorgHint : ReorgHintEF tps)
    (q : LLBCSharp.Outcome × GState) :
    List (LLBCSharp.Outcome × GState) →
    Option (Σ' p : LLBCSharp.Outcome × GState,
      PLift (p.1 = q.1) × ReorgGen tps p.2 q.2)
  | [] => none
  | p :: ps =>
    if heq : p.1 = q.1 then
      match reorgHint p.2 q.2 with
      | some h => some ⟨p, ⟨heq⟩, h⟩
      | none => findReorgBackEF? reorgHint q ps
    else
      findReorgBackEF? reorgHint q ps

theorem findReorgBackEF?_mem {tps : List TyParamDecl} {reorgHint : ReorgHintEF tps}
    {q : LLBCSharp.Outcome × GState} :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {res},
      findReorgBackEF? reorgHint q S₀ = some res → res.1 ∈ S₀
  | [], _, h => by simp [findReorgBackEF?] at h
  | p :: ps, res, h => by
    dsimp only [findReorgBackEF?] at h
    split at h
    · split at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (findReorgBackEF?_mem h)
    · exact List.mem_cons_of_mem _ (findReorgBackEF?_mem h)

noncomputable def pickReorgBackEF {tps : List TyParamDecl} (reorgHint : ReorgHintEF tps)
    {q : LLBCSharp.Outcome × GState} {S₀ : List (LLBCSharp.Outcome × GState)}
    (hex : ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2)) :
    Σ' p : LLBCSharp.Outcome × GState,
      PLift (p ∈ S₀) × PLift (p.1 = q.1) × ReorgGen tps p.2 q.2 :=
  match hfind : findReorgBackEF? reorgHint q S₀ with
  | some ⟨p, heq, h⟩ => ⟨p, ⟨findReorgBackEF?_mem hfind⟩, heq, h⟩
  | none =>
    let p := Classical.choose hex
    let hp := Classical.choose_spec hex
    ⟨p, ⟨hp.1⟩, ⟨hp.2.1⟩, pickReorgEF reorgHint hp.2.2⟩

def findRelIdxEF? {tps : List TyParamDecl} (relHint : RelHintEF tps)
    (p : LLBCSharp.Outcome × GState) :
    (S : List (LLBCSharp.Outcome × GState)) →
    Option (Σ' j : { j : Nat // j < S.length },
      PLift (p.1 = (S[j.1]'j.2).1) × StateRelGen tps p.2 (S[j.1]'j.2).2)
  | [] => none
  | q :: qs =>
    if heq : p.1 = q.1 then
      match relHint p.2 q.2 with
      | some h => some ⟨⟨0, Nat.succ_pos _⟩, ⟨heq⟩, h⟩
      | none =>
        (findRelIdxEF? relHint p qs).map fun ⟨⟨j, hj⟩, ⟨heq'⟩, h⟩ =>
          ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, ⟨heq'⟩, h⟩
    else
      (findRelIdxEF? relHint p qs).map fun ⟨⟨j, hj⟩, ⟨heq'⟩, h⟩ =>
        ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, ⟨heq'⟩, h⟩

noncomputable def pickRelBranchEF {tps : List TyParamDecl} (relHint : RelHintEF tps)
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    (hex : ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2)) :
    Σ' j : { j : Nat // j < S.length },
      PLift (p.1 = (S[j.1]'j.2).1) × StateRelGen tps p.2 (S[j.1]'j.2).2 :=
  match findRelIdxEF? relHint p S with
  | some res => res
  | none =>
    let q := Classical.choose hex
    let hq := Classical.choose_spec hex
    let hidx := List.mem_iff_getElem.mp hq.1
    let j := Classical.choose hidx
    let hj := Classical.choose_spec hidx
    let hj_lt : j < S.length := Classical.choose hj
    let hget : S[j]'hj_lt = q := Classical.choose_spec hj
    ⟨⟨j, hj_lt⟩, ⟨hq.2.1.trans (congrArg Prod.fst hget.symm)⟩,
      pickRelEF relHint (hget ▸ hq.2.2)⟩

def findRelBackEF? {tps : List TyParamDecl} (relHint : RelHintEF tps)
    (q : LLBCSharp.Outcome × GState) :
    List (LLBCSharp.Outcome × GState) →
    Option (Σ' p : LLBCSharp.Outcome × GState,
      PLift (p.1 = q.1) × StateRelGen tps p.2 q.2)
  | [] => none
  | p :: ps =>
    if heq : p.1 = q.1 then
      match relHint p.2 q.2 with
      | some h => some ⟨p, ⟨heq⟩, h⟩
      | none => findRelBackEF? relHint q ps
    else
      findRelBackEF? relHint q ps

theorem findRelBackEF?_mem {tps : List TyParamDecl} {relHint : RelHintEF tps}
    {q : LLBCSharp.Outcome × GState} :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {res},
      findRelBackEF? relHint q S₀ = some res → res.1 ∈ S₀
  | [], _, h => by simp [findRelBackEF?] at h
  | p :: ps, res, h => by
    dsimp only [findRelBackEF?] at h
    split at h
    · split at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (findRelBackEF?_mem h)
    · exact List.mem_cons_of_mem _ (findRelBackEF?_mem h)

noncomputable def pickRelBackEF {tps : List TyParamDecl} (relHint : RelHintEF tps)
    {q : LLBCSharp.Outcome × GState} {S₀ : List (LLBCSharp.Outcome × GState)}
    (hex : ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2)) :
    Σ' p : LLBCSharp.Outcome × GState,
      PLift (p ∈ S₀) × PLift (p.1 = q.1) × StateRelGen tps p.2 q.2 :=
  match hfind : findRelBackEF? relHint q S₀ with
  | some ⟨p, heq, h⟩ => ⟨p, ⟨findRelBackEF?_mem hfind⟩, heq, h⟩
  | none =>
    let p := Classical.choose hex
    let hp := Classical.choose_spec hex
    ⟨p, ⟨hp.1⟩, ⟨hp.2.1⟩, pickRelEF relHint hp.2.2⟩

noncomputable def pickFinalRetEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalHint : FinalHintEF gfd absIds A_ext P_ext M_ext Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧
        Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧
        Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
    {p : LLBCSharp.Outcome × GState} (hp : p ∈ S) (hret : p.1 = .ret) :
    PSigma fun Ω₁ => FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁ :=
  pickFinalEF finalHint <| by
    rcases hexit p hp with ⟨_, hpan, _⟩ | ⟨Ω₁, _, hfin⟩
    · cases hret.symm.trans hpan
    · exact ⟨Ω₁, hfin⟩

noncomputable def pickFinalPanicEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalPanicHint : FinalPanicHintEF gfd absIds A_ext P_ext M_ext Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧
        Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧
        Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
    {p : LLBCSharp.Outcome × GState} (hp : p ∈ S) (hpan : p.1 = .panic) :
    PSigma fun Ω₁_p => FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p :=
  pickFinalPanicRawEF finalPanicHint <| by
    rcases hexit p hp with ⟨Ω₁_p, _, hfin_p⟩ | ⟨_, hret, _⟩
    · exact ⟨Ω₁_p, hfin_p⟩
    · cases hpan.symm.trans hret

def finalSymRelOfEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → StateRelGen gfd.tyParams Ω' Ω₁
  | .mk (hrel := hrel) .. => hrel

def finalPanicSymRelOfEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁_p : GState} :
    FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p → StateRelGen gfd.tyParams Ω' Ω₁_p
  | .mk (hrel := hrel) .. => hrel

def initMainImpIdsOfEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} :
    InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀ → List LLBCSharp.AbsId
  | .mk (mainImpIds := mainImpIds) .. => mainImpIds

def finalMainImpIdsOfEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → List LLBCSharp.AbsId
  | .mk (mainImpIds := mainImpIds) .. => mainImpIds

def finalPanicMainImpIdsOfEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁_p : GState} :
    FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p → List LLBCSharp.AbsId
  | .mk (mainImpIds := mainImpIds) .. => mainImpIds

private theorem list_eq_singleton_headD_ef_top {α : Type _} :
    ∀ (xs : List α) (d : α), xs.length = 1 → [xs.headD d] = xs
  | [_], _, _ => rfl

/-! ## Section 2: Merge-Free `StateRelGen` Soundness (`expandRefMut = true` Fan-Out) -/

private theorem toAbsGen_noSymB_props_top {tps : List TyParamDecl} :
    ∀ {v : GVal} {As : List GRegionAbs} (h : ToAbsGen tps v As), h.noSymBExpandFanout →
      ∀ A ∈ As, A.isPipe = false ∧ A.waitsOn = [] ∧ A.edgeOutIds = []
  | _, _, .empty _, _, _, hA => by cases hA
  | _, _, .plain .., _, _, hA => by
    simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl⟩
  | _, _, .sumLeft h, hn, A, hA => toAbsGen_noSymB_props_top h hn A hA
  | _, _, .sumRight h, hn, A, hA => toAbsGen_noSymB_props_top h hn A hA
  | _, _, .pair h₀ h₁ _, hn, A, hA => by
    rcases List.mem_append.mp hA with ha | ha
    · exact toAbsGen_noSymB_props_top h₀ hn.1 A ha
    · exact toAbsGen_noSymB_props_top h₁ hn.2 A ha
  | _, _, .sharedBorrow .., _, _, hA => by
    simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl⟩
  | _, _, .sharedLoan .., _, _, hA => by
    simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl⟩
  | _, _, .mutLoan .., _, _, hA => by
    simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl⟩
  | _, _, .mutBorrow .., _, _, hA => by
    simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl⟩
  | _, _, .symB .., hn, _, _ => False.elim hn

theorem uniqueAbsAt_pushAbsList_ef_top {Ω : GState} {aid : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt aid) :
    ∀ {As : List GRegionAbs},
      (As.map GRegionAbs.absId).Nodup →
      (∀ A ∈ As, Ω.FreshAbsId A.absId) →
      (Ω.pushAbsList As).UniqueAbsAt aid
  | [], _, _ => by simpa [GState.UniqueAbsAt, GState.pushAbsList] using h
  | A :: As, hnd, hfr => by
    simp only [GState.UniqueAbsAt, GState.pushAbsList, List.filter_append, List.length_append] at *
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases heq : A.absId = aid
    · subst heq
      have h0 : (Ω.abs.filter (fun B => B.absId == A.absId)).length = 0 := by
        cases hlen : (Ω.abs.filter (fun B => B.absId == A.absId)).length with
        | zero => rfl
        | succ k =>
          have hpos : 0 < (Ω.abs.filter (fun B => B.absId == A.absId)).length := hlen ▸ Nat.succ_pos k
          obtain ⟨B, hB⟩ := List.length_pos_iff_exists_mem.mp hpos
          rw [List.mem_filter] at hB
          have hhas : Ω.hasAbsId A.absId = true := List.any_eq_true.mpr ⟨B, hB.1, hB.2⟩
          have hfrA := hfr A List.mem_cons_self
          rw [GState.FreshAbsId, hhas] at hfrA
          cases hfrA
      have h1 : (As.filter (fun B => B.absId == A.absId)).length = 0 := by
        cases hlen : (As.filter (fun B => B.absId == A.absId)).length with
        | zero => rfl
        | succ k =>
          have hpos : 0 < (As.filter (fun B => B.absId == A.absId)).length := hlen ▸ Nat.succ_pos k
          obtain ⟨B, hB⟩ := List.length_pos_iff_exists_mem.mp hpos
          rw [List.mem_filter] at hB
          exact False.elim (hnd.1 ((beq_iff_eq.mp hB.2) ▸ List.mem_map_of_mem hB.1))
      simp [h0, h1]
    · have hbf : (A.absId == aid) = false := beq_false_of_ne heq
      have ih := uniqueAbsAt_pushAbsList_ef_top h hnd.2 (fun B hB => hfr B (List.mem_cons_of_mem _ hB))
      simp only [GState.UniqueAbsAt, GState.pushAbsList, List.filter_append, List.length_append] at ih
      simpa [List.filter_cons, hbf] using ih

private theorem uniqueAbsAt_eraseIdent_ef_top {Ω : GState} {aid : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt aid) (id : LLBCSharp.Ident) :
    (Ω.eraseIdent id).UniqueAbsAt aid := h

private theorem uniqueAbsAt_freshAbsId_eraseIdent_ef_top {Ω : GState} {id : LLBCSharp.Ident}
    {aid : LLBCSharp.AbsId} (h : Ω.FreshAbsId aid) :
    (Ω.eraseIdent id).FreshAbsId aid := h

theorem stateRelGen_uniqueAbsAt_ef {tps : List TyParamDecl} :
    ∀ {Ω_l Ω_r : GState} (d : StateRelGen tps Ω_l Ω_r),
      d.noMergeExpandFanout →
      (∀ aid, Ω_l.UniqueAbsAt aid) → ∀ aid, Ω_r.UniqueAbsAt aid
  | _, _, .refl _, _, h, aid => h aid
  | _, _, .trans h₀₁ h₁₂, hnm, h, aid =>
    stateRelGen_uniqueAbsAt_ef h₁₂ hnm.2 (stateRelGen_uniqueAbsAt_ef h₀₁ hnm.1 h) aid
  | _, _, .toSymbolic (hupd := hupd) .., _, h, aid =>
    uniqueAbsAt_updateHole? (h aid) hupd
  | _, _, .moveValue (hupd := hupd) .., _, h, aid =>
    uniqueAbsAt_setIdent (uniqueAbsAt_updateHole? (h aid) hupd) _ _
  | _, _, .toAbs _ _ hnodup hfresh, _, h, aid =>
    uniqueAbsAt_pushAbsList_ef_top (uniqueAbsAt_eraseIdent_ef_top (h aid) _) hnodup
      (fun A hA => uniqueAbsAt_freshAbsId_eraseIdent_ef_top (hfresh A hA))
  | _, _, .toAbsSymB (hfresh := hfresh) .., _, h, aid =>
    uniqueAbsAt_pushAbsList_ef_top (uniqueAbsAt_eraseIdent_ef_top (h aid) _) (by simp)
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact uniqueAbsAt_freshAbsId_eraseIdent_ef_top hfresh)
  | _, _, .substSymBAt _ σ_new σ_old .., _, h, aid =>
    uniqueAbsAt_map_of_absId (f := GRegionAbs.substSymB σ_new σ_old) (fun _ => rfl) (h aid)
  | _, _, .substLoan ℓ_new ℓ_old .., _, h, aid =>
    uniqueAbsAt_map_of_absId (f := GRegionAbs.substLoan ℓ_new ℓ_old) (fun _ => rfl) (h aid)
  | _, _, .reborrowMutBorrow (hupd := hupd) .., _, h, aid =>
    uniqueAbsAt_setIdent (uniqueAbsAt_updateHole? (h aid) hupd) _ _
  | _, _, .mergeAbs .., hnm, _, _ => False.elim hnm
  | _, _, .mergeAbsWaits .., hnm, _, _ => False.elim hnm
  | _, _, .mergeParentChildWaits .., hnm, _, _ => False.elim hnm
  | Ω_l, _, .absPerm (A := A) .., _, h, aid =>
    uniqueAbsAt_map_of_absId (fun B => by split <;> rfl) (h aid)
  | _, _, .absPermProjs .., _, h, aid => uniqueAbsAt_updateAbsProjs (h aid) _
  | _, _, .absClearValue .., _, h, aid =>
    uniqueAbsAt_map_of_absId (fun B => by split <;> rfl) (h aid)
  | _, _, .absTaintNoPureShr .., _, h, aid =>
    uniqueAbsAt_map_of_absId (fun B => by split <;> rfl) (h aid)
  | _, _, .dropStaticMut .., hnm, _, _
  | _, _, .dropStaticLoanMut .., hnm, _, _
  | _, _, .dropStaticShr .., hnm, _, _
  | _, _, .introEmptyAbs .., hnm, _, _ => False.elim hnm

theorem toAbsGen_erased_top {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {v : GVal} {As : List GRegionAbs},
      ToAbsGen tps v As → ∀ A ∈ As, A.isErased tps θ = true →
        A.vals = [] ∧ ∀ p ∈ A.projs, substGAbsProj? tps θ p = none
  | _, _, .empty _, _, hA, _ => by cases hA
  | _, _, .plain .., A, hA, her => by
    simp only [List.mem_singleton] at hA; subst hA; simp [GRegionAbs.isErased] at her
  | _, _, .sumLeft h, A, hA, her => toAbsGen_erased_top h A hA her
  | _, _, .sumRight h, A, hA, her => toAbsGen_erased_top h A hA her
  | _, _, .pair h₀ h₁ _, A, hA, her => by
    rcases List.mem_append.mp hA with ha | ha
    · exact toAbsGen_erased_top h₀ A ha her
    · exact toAbsGen_erased_top h₁ A ha her
  | _, _, .sharedBorrow .., A, hA, her => by
    simp only [List.mem_singleton] at hA; subst hA; simp [GRegionAbs.isErased] at her
  | _, _, .sharedLoan .., A, hA, her => by
    simp only [List.mem_singleton] at hA; subst hA; simp [GRegionAbs.isErased] at her
  | _, _, .mutLoan .., A, hA, her => by
    simp only [List.mem_singleton] at hA; subst hA; simp [GRegionAbs.isErased] at her
  | _, _, .mutBorrow (hinner := _) .., A, hA, her => by
    simp only [List.mem_singleton] at hA; subst hA
    simp [GRegionAbs.isErased] at her
  | _, _, .symB _ regions σ τ .., A, hA, her => by
    simp only [List.mem_singleton] at hA; subst hA
    refine ⟨rfl, fun p hp => ?_⟩
    simp only [List.mem_map] at hp
    rcases hp with ⟨r, hr, rfl⟩
    simp only [GRegionAbs.isErased, Bool.true_and, List.isEmpty_iff] at her
    have hmap_nil : mapRegion tps θ r = [] := by
      cases hm : mapRegion tps θ r with
      | nil => rfl
      | cons c cs =>
        have hmem : c ∈ regions.flatMap (mapRegion tps θ) :=
          List.mem_flatMap.mpr ⟨r, hr, hm ▸ List.mem_cons_self⟩
        rw [her] at hmem; cases hmem
    simp [substGAbsProj?, hmap_nil]

private theorem substGAbsProj?_substSymB_eq_none_top (tps : List TyParamDecl) (θ : TySubst)
    (σ_new σ_old : LLBCSharp.SymId) :
    ∀ p : GAbsProj, substGAbsProj? tps θ p = none →
      substGAbsProj? tps θ (p.substSymB σ_new σ_old) = none
  | .projLoans _ _ _, h | .projBorrows _ _ _, h
  | .pendingProjLoans _ _ _, h | .pendingProjBorrows _ _ _, h => by
    dsimp only [GAbsProj.substSymB, substGAbsProj?] at h ⊢
    split at h <;> simp_all

private theorem substGAbsProj?_substLoan_eq_none_top (tps : List TyParamDecl) (θ : TySubst)
    (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ p : GAbsProj, substGAbsProj? tps θ p = none →
      substGAbsProj? tps θ (p.substLoan ℓ_new ℓ_old) = none
  | .projLoans _ _ _, h | .projBorrows _ _ _, h
  | .pendingProjLoans _ _ _, h | .pendingProjBorrows _ _ _, h => by
    dsimp only [GAbsProj.substLoan, substGAbsProj?] at h ⊢
    split at h <;> simp_all

theorem stateRelGen_erasedAbsEmptyVals_ef {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω_l Ω_r : GState} (d : StateRelGen tps Ω_l Ω_r),
      d.noMergeExpandFanout →
      (∀ aid, Ω_l.UniqueAbsAt aid) →
      ErasedAbsEmptyVals tps θ Ω_l →
      ErasedAbsEmptyVals tps θ Ω_r
  | _, _, .refl _, _, _, her => her
  | _, _, .trans h₀₁ h₁₂, hnm, huniq, her =>
    stateRelGen_erasedAbsEmptyVals_ef h₁₂ hnm.2
      (stateRelGen_uniqueAbsAt_ef h₀₁ hnm.1 huniq)
      (stateRelGen_erasedAbsEmptyVals_ef h₀₁ hnm.1 huniq her)
  | Ω_l, _, .toSymbolic (hupd := hupd) (huniq := hu) .., _, _, her =>
    erasedAbsEmptyVals_updateHole? tps θ her hu hupd
  | Ω_l, _, .moveValue (hnotInAbs := hna) (hupd := hupd) .., _, _, her =>
    erasedAbsEmptyVals_setIdent tps θ
      (erasedAbsEmptyVals_updateHole? tps θ her (GHole.uniqueAbsIn_of_insideAbs_false Ω_l hna) hupd) _ _
  | Ω_l, _, .toAbs (htoAbs := htoAbs) .., _, _, her => by
    intro A hA herA
    simp only [GState.pushAbsList, GState.eraseIdent, List.mem_append] at hA
    rcases hA with hA | hA
    · exact her A hA herA
    · exact toAbsGen_erased_top htoAbs A hA herA
  | _, _, .toAbsSymB .., _, _, her => by
    intro A hA herA
    simp only [GState.pushAbs, GState.eraseIdent, List.mem_append, List.mem_singleton] at hA
    rcases hA with hA | rfl
    · exact her A hA herA
    · refine ⟨rfl, fun p hp => ?_⟩
      simp only [List.mem_map] at hp
      rcases hp with ⟨r, hr, rfl⟩
      simp only [GRegionAbs.isErased, Bool.true_and, List.isEmpty_iff] at herA
      have hmap_nil : mapRegion tps θ r = [] := by
        cases hm : mapRegion tps θ r with
        | nil => rfl
        | cons c cs =>
          have hmem : c ∈ _ := List.mem_flatMap.mpr ⟨r, hr, hm ▸ List.mem_cons_self⟩
          rw [herA] at hmem; cases hmem
      simp [substGAbsProj?, hmap_nil]
  | _, _, .substSymBAt _ σ_new σ_old .., _, _, her => by
    intro B hB hBer
    dsimp only [GState.substSymB] at hB
    rw [List.mem_map] at hB
    rcases hB with ⟨A, hA, rfl⟩
    simp only [GRegionAbs.substSymB, GRegionAbs.isErased] at hBer ⊢
    obtain ⟨hv, hp⟩ := her A hA hBer
    refine ⟨by simp [hv], fun q hq => ?_⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨p, hpA, rfl⟩
    exact substGAbsProj?_substSymB_eq_none_top tps θ σ_new σ_old p (hp p hpA)
  | _, _, .substLoan ℓ_new ℓ_old .., _, _, her => by
    intro B hB hBer
    dsimp only [GState.substLoan] at hB
    rw [List.mem_map] at hB
    rcases hB with ⟨A, hA, rfl⟩
    simp only [GRegionAbs.substLoan, GRegionAbs.isErased] at hBer ⊢
    obtain ⟨hv, hp⟩ := her A hA hBer
    refine ⟨by simp [hv], fun q hq => ?_⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨p, hpA, rfl⟩
    exact substGAbsProj?_substLoan_eq_none_top tps θ ℓ_new ℓ_old p (hp p hpA)
  | Ω_l, _, .reborrowMutBorrow (hupd := hupd) (huniq := hu) .., _, _, her =>
    erasedAbsEmptyVals_setIdent tps θ
      (erasedAbsEmptyVals_updateHole? tps θ her hu hupd) _ _
  | _, _, .mergeAbs .., hnm, _, _ => False.elim hnm
  | _, _, .mergeAbsWaits .., hnm, _, _ => False.elim hnm
  | _, _, .mergeParentChildWaits .., hnm, _, _ => False.elim hnm
  | Ω_l, _, .absPerm (A := A) (vals' := vals') hA hperm huniq, _, _, her => by
    intro B hB hBer
    dsimp only [GState.updateAbsVals] at hB
    rw [List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩
    by_cases hcid : (C.absId == A.absId) = true
    · simp only [hcid, ↓reduceIte] at hBer ⊢
      have hAid := beq_iff_eq.mp (List.find?_some (p := fun X : GRegionAbs => X.absId == A.absId) hA)
      have hC_eq : C = A := by
        have hmemA := List.mem_of_find?_eq_some hA
        have hcnt : (Ω_l.abs.filter (fun X => X.absId == A.absId)).length ≤ 1 := huniq
        cases hf : Ω_l.abs.filter (fun X => X.absId == A.absId) with
        | nil =>
          have hmf : A ∈ Ω_l.abs.filter (fun X => X.absId == A.absId) :=
            List.mem_filter.mpr ⟨hmemA, by rw [hAid]; exact beq_self_eq_true _⟩
          rw [hf] at hmf; cases hmf
        | cons x xs =>
          cases xs with
          | nil =>
            have hmx : C ∈ [x] := hf ▸ List.mem_filter.mpr ⟨hC, hcid⟩
            have hma : A ∈ [x] := hf ▸ List.mem_filter.mpr ⟨hmemA, by rw [hAid]; exact beq_self_eq_true _⟩
            simp only [List.mem_singleton] at hmx hma; exact hmx.trans hma.symm
          | cons y ys => rw [hf] at hcnt; simp at hcnt
      subst hC_eq
      obtain ⟨hnil, hprojs⟩ := her C hC hBer
      rw [hnil] at hperm
      exact ⟨hperm.symm.eq_nil, hprojs⟩
    · simp only [hcid, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
      exact her C hC hBer
  | Ω_l, _, .absPermProjs (A := A) (projs' := projs') hA hperm _ huniq, _, _, her =>
    erasedAbsEmptyVals_updateAbsProjs_fanout tps θ her A.absId projs' (fun B hB hBeq hBer p hp => by
      have hAid := beq_iff_eq.mp (List.find?_some (p := fun X : GRegionAbs => X.absId == A.absId) hA)
      have hmemA := List.mem_of_find?_eq_some hA
      have hBA : B = A := by
        have hcnt : (Ω_l.abs.filter (fun X => X.absId == A.absId)).length ≤ 1 := huniq
        cases hf : Ω_l.abs.filter (fun X => X.absId == A.absId) with
        | nil =>
          have hmf : A ∈ Ω_l.abs.filter (fun X => X.absId == A.absId) :=
            List.mem_filter.mpr ⟨hmemA, by rw [hAid]; exact beq_self_eq_true _⟩
          rw [hf] at hmf; cases hmf
        | cons x xs =>
          cases xs with
          | nil =>
            have hmb : B ∈ [x] := hf ▸ List.mem_filter.mpr ⟨hB, beq_iff_eq.mpr hBeq⟩
            have hma : A ∈ [x] := hf ▸ List.mem_filter.mpr ⟨hmemA, by rw [hAid]; exact beq_self_eq_true _⟩
            simp only [List.mem_singleton] at hmb hma; exact hmb.trans hma.symm
          | cons y ys => rw [hf] at hcnt; simp at hcnt
      subst hBA
      exact (her B hB hBer).2 p (hperm.mem_iff.mpr hp))
  | Ω_l, _, .absClearValue (A := A) (pre := pre) (suf := suf) hA _ hvals huniq, _, _, her => by
    intro B hB hBer
    dsimp only [GState.updateAbsVals] at hB
    rw [List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩
    by_cases hcid : (C.absId == A.absId) = true
    · simp only [hcid, ↓reduceIte] at hBer ⊢
      have hAid := beq_iff_eq.mp (List.find?_some (p := fun X : GRegionAbs => X.absId == A.absId) hA)
      have hC_eq : C = A := by
        have hmemA := List.mem_of_find?_eq_some hA
        have hcnt : (Ω_l.abs.filter (fun X => X.absId == A.absId)).length ≤ 1 := huniq
        cases hf : Ω_l.abs.filter (fun X => X.absId == A.absId) with
        | nil =>
          have hmf : A ∈ Ω_l.abs.filter (fun X => X.absId == A.absId) :=
            List.mem_filter.mpr ⟨hmemA, by rw [hAid]; exact beq_self_eq_true _⟩
          rw [hf] at hmf; cases hmf
        | cons x xs =>
          cases xs with
          | nil =>
            have hmx : C ∈ [x] := hf ▸ List.mem_filter.mpr ⟨hC, hcid⟩
            have hma : A ∈ [x] := hf ▸ List.mem_filter.mpr ⟨hmemA, by rw [hAid]; exact beq_self_eq_true _⟩
            simp only [List.mem_singleton] at hmx hma; exact hmx.trans hma.symm
          | cons y ys => rw [hf] at hcnt; simp at hcnt
      subst hC_eq
      have hC_emp := (her C hC hBer).1
      rw [hvals] at hC_emp
      cases pre <;> simp at hC_emp
    · simp only [hcid, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
      exact her C hC hBer
  | _, _, .absTaintNoPureShr (A := A) .., _, _, her => by
    intro B hB hBer
    dsimp only [GState.updateAbsNoPureShr] at hB
    rw [List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩
    by_cases hcid : (C.absId == A.absId) = true <;>
      simp only [hcid, ↓reduceIte, Bool.false_eq_true] at hBer ⊢
    · simpa [GRegionAbs.isErased] using her C hC hBer
    · exact her C hC hBer
  | _, _, .dropStaticMut .., hnm, _, _
  | _, _, .dropStaticLoanMut .., hnm, _, _
  | _, _, .dropStaticShr .., hnm, _, _
  | _, _, .introEmptyAbs .., hnm, _, _ => False.elim hnm

private theorem isPlainVal_hasOuterLoan_false_top {v : LLBCSharp.Val}
    (h : v.isPlainVal = true) : v.hasOuterLoan = false := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.hasOuterLoan]

private theorem isPlainVal_noNestedMutSlots_top {v : LLBCSharp.Val}
    (h : v.isPlainVal = true) : v.noNestedMutSlots = true := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.noNestedMutSlots]

private theorem toAbs_noNestedMutSlots_of_val_top :
    ∀ {v : LLBCSharp.Val} {As : List LLBCSharp.RegionAbs},
      LLBCSharp.ToAbs v As →
      v.noNestedMutSlots = true →
      ∀ A ∈ As, A.vals.all LLBCSharp.Val.noNestedMutSlots = true
  | _, _, .empty _, _, _, hA => by cases hA
  | _, _, .plain _ _ hplain _, _, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    simp [isPlainVal_noNestedMutSlots_top hplain]
  | _, _, .sumLeft hc, hnn, A, hA => toAbs_noNestedMutSlots_of_val_top hc hnn A hA
  | _, _, .sumRight hc, hnn, A, hA => toAbs_noNestedMutSlots_of_val_top hc hnn A hA
  | _, _, .pair hc₀ hc₁ _, hnn, A, hA => by
    simp only [LLBCSharp.Val.noNestedMutSlots, Bool.and_eq_true] at hnn
    rcases List.mem_append.mp hA with ha | ha
    · exact toAbs_noNestedMutSlots_of_val_top hc₀ hnn.1 A ha
    · exact toAbs_noNestedMutSlots_of_val_top hc₁ hnn.2 A ha
  | _, _, .sharedBorrow .., _, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA; rfl
  | _, _, .sharedLoan .., hnn, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.all_cons, List.all_nil, Bool.and_true, LLBCSharp.Val.noNestedMutSlots]
    exact hnn
  | _, _, .mutLoan .., hnn, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.all_cons, List.all_nil, Bool.and_true, LLBCSharp.Val.noNestedMutSlots]
    exact hnn
  | _, _, .mutBorrow (hinner := hc) (hty := hty) .., hnn, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    simp only [LLBCSharp.Val.noNestedMutSlots, Bool.and_eq_true] at hnn
    simp only [List.all_cons, Bool.and_eq_true, LLBCSharp.Val.noNestedMutSlots, LLBCSharp.Val.ty]
    refine ⟨by simpa [hty] using hnn.1, ?_⟩
    rw [List.all_eq_true]
    intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨B, hB, hxB⟩
    have hBall := toAbs_noNestedMutSlots_of_val_top hc hnn.2 B hB
    rw [List.all_eq_true] at hBall
    exact hBall x hxB
  | _, _, .symB .., _, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA; rfl

private theorem toAbsITree_noNestedMutSlots_of_val_top {E : Effect} {R : Type} :
    ∀ {m_u : LLBCSharp.SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) LLBCSharp.DataVal}
      {v : LLBCSharp.Val} {As : List LLBCSharp.RegionAbs}
      {k_r k_l : LLBCSharp.ContITree E R},
      LLBCSharp.ToAbsITree m_u v As k_r k_l →
      v.noNestedMutSlots = true →
      ∀ A ∈ As, A.vals.all LLBCSharp.Val.noNestedMutSlots = true
  | _, _, _, _, _, .empty _, _, _, hA => by cases hA
  | _, _, _, _, _, .plain _ _ hplain _, _, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    simp [isPlainVal_noNestedMutSlots_top hplain]
  | _, _, _, _, _, .sumLeft hc, hnn, A, hA =>
    toAbsITree_noNestedMutSlots_of_val_top hc hnn A hA
  | _, _, _, _, _, .sumRight hc, hnn, A, hA =>
    toAbsITree_noNestedMutSlots_of_val_top hc hnn A hA
  | _, _, _, _, _, .pair hc₀ hc₁ _, hnn, A, hA => by
    simp only [LLBCSharp.Val.noNestedMutSlots, Bool.and_eq_true] at hnn
    rcases List.mem_append.mp hA with ha | ha
    · exact toAbsITree_noNestedMutSlots_of_val_top hc₀ hnn.1 A ha
    · exact toAbsITree_noNestedMutSlots_of_val_top hc₁ hnn.2 A ha
  | _, _, _, _, _, .sharedBorrow .., _, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA; rfl
  | _, _, _, _, _, .sharedLoan .., hnn, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.all_cons, List.all_nil, Bool.and_true, LLBCSharp.Val.noNestedMutSlots]
    exact hnn
  | _, _, _, _, _, .mutLoan .., hnn, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.all_cons, List.all_nil, Bool.and_true, LLBCSharp.Val.noNestedMutSlots]
    exact hnn
  | _, _, _, _, _, .mutBorrow (hinner := hc) (hty := hty) .., hnn, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    simp only [LLBCSharp.Val.noNestedMutSlots, Bool.and_eq_true] at hnn
    simp only [List.all_cons, Bool.and_eq_true, LLBCSharp.Val.noNestedMutSlots, LLBCSharp.Val.ty]
    refine ⟨by simpa [hty] using hnn.1, ?_⟩
    rw [List.all_eq_true]
    intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨B, hB, hxB⟩
    have hBall := toAbs_noNestedMutSlots_of_val_top hc hnn.2 B hB
    rw [List.all_eq_true] at hBall
    exact hBall x hxB
  | _, _, _, _, _, .symB .., _, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA; rfl

private theorem expandSymBValAbsList_noNestedMutSlots_top (loanOf : PathLoanFn)
    (aid : LLBCSharp.AbsId) (σ : LLBCSharp.SymId) :
    ∀ path idx τ, flatTvarShapeOkExpandFanout τ = true →
      ∀ A ∈ expandSymBValAbsList loanOf aid σ path idx τ,
        A.vals.all LLBCSharp.Val.noNestedMutSlots = true
  | path, idx, .pair τ₀ τ₁, hok, A, hA => by
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hok
    rcases List.mem_append.mp hA with ha | ha
    · exact expandSymBValAbsList_noNestedMutSlots_top loanOf aid σ (path ++ [false]) idx τ₀ hok.1 A ha
    · exact expandSymBValAbsList_noNestedMutSlots_top loanOf aid σ (path ++ [true]) _ τ₁ hok.2 A ha
  | _, _, .refMut _ τ_in, hok, A, hA => by
    simp only [expandSymBValAbsList, List.mem_singleton] at hA; subst hA
    simp only [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] at hok
    simp [LLBCSharp.Val.noNestedMutSlots, LLBCSharp.Val.ty, hok]
  | _, _, .bool, _, _, hA | _, _, .int, _, _, hA | _, _, .unit, _, _, hA
  | _, _, .rawPtr _, _, _, hA | _, _, .ref _ _, _, _, hA | _, _, .sum _ _, _, _, hA
  | _, _, .unsafeCell _, _, _, hA | _, _, .adt _, _, _, hA => by cases hA

private theorem expandSymBValAbsList_map_absId_top (loanOf : PathLoanFn)
    (aid : LLBCSharp.AbsId) (σ : LLBCSharp.SymId) :
    ∀ path idx τ, (expandSymBValAbsList loanOf aid σ path idx τ).map (·.absId) =
      (List.range (tyRefMutRegionsEF τ).length).map (fun j => fanoutAbsId aid (idx + j))
  | path, idx, .pair τ₀ τ₁ => by
    simp only [expandSymBValAbsList, tyRefMutRegionsEF, List.map_append, List.length_append,
      List.range_add, List.map_map]
    rw [expandSymBValAbsList_map_absId_top loanOf aid σ (path ++ [false]) idx τ₀,
      expandSymBValAbsList_map_absId_top loanOf aid σ (path ++ [true]) (idx + (tyRefMutRegionsEF τ₀).length) τ₁]
    congr 1; apply List.map_congr_left; intro j _
    dsimp only [Function.comp_def]; rw [Nat.add_assoc]
  | _, _, .refMut _ _ => by simp [expandSymBValAbsList, tyRefMutRegionsEF]
  | _, _, .bool | _, _, .int | _, _, .unit | _, _, .rawPtr _
  | _, _, .ref _ _ | _, _, .sum _ _ | _, _, .unsafeCell _ | _, _, .adt _ => by
    simp [expandSymBValAbsList, tyRefMutRegionsEF]

def StateRelGen.validToAbsNonNestedExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst)
    {tps : List TyParamDecl} {Ω_l Ω_r : GState} (d : StateRelGen tps Ω_l Ω_r) : Prop :=
  match d with
  | .trans h₀₁ h₁₂ =>
    h₀₁.validToAbsNonNestedExpandFanout loanOf symOf θ ∧
    h₁₂.validToAbsNonNestedExpandFanout loanOf symOf θ
  | .toAbs (v := v) .. => (substGValExpandPath loanOf symOf θ v).noNestedMutSlots = true
  | _ => True

def StateRelGen.validTopExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    {Ω_l Ω_r : GState} (d : StateRelGen tps Ω_l Ω_r) : Prop :=
  d.noMergeExpandFanout ∧
  d.validForConcreteExpandFanout loanOf symOf tps fnRegs θ ∧
  d.validToAbsNonNestedExpandFanout loanOf symOf θ

private theorem expandSymBVal_hasNoLoansOrBorrows_of_false_top (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ : LLBCSharp.SymId) :
    ∀ path τ, τ.hasBorrows = false →
      (expandSymBVal loanOf symOf σ path τ).hasNoLoansOrBorrows = true
  | path, .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [expandSymBVal, LLBCSharp.Val.hasNoLoansOrBorrows,
      expandSymBVal_hasNoLoansOrBorrows_of_false_top loanOf symOf σ (path ++ [false]) τ₀ h.1,
      expandSymBVal_hasNoLoansOrBorrows_of_false_top loanOf symOf σ (path ++ [true]) τ₁ h.2]
  | _, .ref _ _, h | _, .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | path, .bool, h | path, .int, h | path, .unit, h | path, .rawPtr _, h
  | path, .sum _ _, h | path, .unsafeCell _, h | path, .adt _, h => by
    dsimp only [expandSymBVal]
    rw [h]
    cases path.isEmpty <;> rfl

private theorem holeToITreeState_borrowMut_top {E : Effect}
    (Ω_c : LLBCSharp.State) {h_c : LLBCSharp.Hole} {ℓ : LLBC.Loan} {v_c : LLBCSharp.Val}
    (hlook : Ω_c.lookup h_c = some (.borrowMut ℓ v_c)) (hna : h_c.insideAbs = false) :
    ∃ f, LLBCSharp.holeToITreeState (E := E) Ω_c h_c = some f := by
  obtain ⟨f_eval, heval⟩ := LLBCSharp.evalHoleITree_ne_none (E := E) hna
  unfold LLBCSharp.holeToITreeState
  rw [hlook, Option.map_some]
  simp only [LLBCSharp.Val.stripLoans]
  cases v_c with
  | sym _ _ | symB _ _ => exact ⟨_, rfl⟩
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | pair _ _ | left _ _ | right _ _
  | borrowMut _ _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | loanShr _ _ =>
    exact ⟨f_eval, heval⟩

private theorem substGAbsListExpandFanoutAux_eq_top (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta)
    (f : GRegionAbs → GRegionAbs)
    (hpm : ∀ B₁ B₂ : GRegionAbs, isFanoutPipeMainPair (f B₁) (f B₂) = isFanoutPipeMainPair B₁ B₂) :
    ∀ xs : List GRegionAbs,
      (∀ B ∈ xs, substGRegionAbsExpandFanout? loanOf symOf tps θ metaList (f B) =
        substGRegionAbsExpandFanout? loanOf symOf tps θ metaList B) →
      substGAbsListExpandFanoutAux loanOf symOf tps θ metaList (xs.map f) =
        substGAbsListExpandFanoutAux loanOf symOf tps θ metaList xs
  | [], _ => rfl
  | [B], h => h B List.mem_cons_self
  | B₁ :: B₂ :: rest, h => by
    simp only [List.map_cons, substGAbsListExpandFanoutAux, hpm B₁ B₂]
    split
    · rw [h B₁ List.mem_cons_self, h B₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        substGAbsListExpandFanoutAux_eq_top loanOf symOf tps θ metaList f hpm rest
          (fun B hB => h B (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB)))]
    · rw [h B₁ List.mem_cons_self]
      have ih := substGAbsListExpandFanoutAux_eq_top loanOf symOf tps θ metaList f hpm (B₂ :: rest)
        (fun B hB => h B (List.mem_cons_of_mem _ hB))
      rw [List.map_cons] at ih
      rw [ih]

theorem substGStateExpandFanout_mapAbs_erased_top (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {A : GRegionAbs}
    (hA : Ω.lookupAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (her : A.isErased tps θ = true)
    (f : GRegionAbs → GRegionAbs)
    (hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ ∧ (f B).isPipe = B.isPipe ∧
      (f B).waitsOn = B.waitsOn ∧ (f B).edgeOutIds = B.edgeOutIds)
    (hother : ∀ B ∈ Ω.abs, B.absId ≠ A.absId → f B = B) :
    substGStateExpandFanout loanOf symOf tps θ { Ω with abs := Ω.abs.map f } =
      substGStateExpandFanout loanOf symOf tps θ Ω := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateExpandFanout]
    have hmeta' : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
        (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
        (f B).fanoutCount tps θ = B.fanoutCount tps θ := fun B =>
      ⟨(hmeta B).1, (hmeta B).2.1, (hmeta B).2.2.1, (hmeta B).2.2.2.1, (hmeta B).2.2.2.2.1⟩
    have hmeta_eq : mkFanoutMeta tps θ (Ω.abs.map f) = mkFanoutMeta tps θ Ω.abs := by
      clear hA huniq her hother hmeta
      induction Ω.abs with
      | nil => rfl
      | cons B Bs ihBs =>
        simp only [List.map_cons, mkFanoutMeta, List.filterMap_cons, (hmeta' B).2.2.2.1]
        cases B.isErased tps θ
        · simp only [Bool.false_eq_true, ↓reduceIte, (hmeta' B).1, (hmeta' B).2.1,
            (hmeta' B).2.2.1, (hmeta' B).2.2.2.2]
          exact congrArg (_ :: ·) ihBs
        · exact ihBs
    rw [hmeta_eq]
    apply substGAbsListExpandFanoutAux_eq_top loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) f
    · intro B₁ B₂
      simp only [isFanoutPipeMainPair, (hmeta B₁).2.1, (hmeta B₁).2.2.1,
        (hmeta B₁).2.2.2.2.2.1, (hmeta B₁).2.2.2.2.2.2.2,
        (hmeta B₂).1, (hmeta B₂).2.1, (hmeta B₂).2.2.1,
        (hmeta B₂).2.2.2.2.2.1]
    · intro B hB
      by_cases hbid : B.absId = A.absId
      · have hBA : B = A := by
          have hAid := beq_iff_eq.mp (List.find?_some (p := fun X : GRegionAbs => X.absId == A.absId) hA)
          have hmemA := List.mem_of_find?_eq_some hA
          have hcnt : (Ω.abs.filter (fun X => X.absId == A.absId)).length ≤ 1 := huniq
          cases hf : Ω.abs.filter (fun X => X.absId == A.absId) with
          | nil =>
            have hmf : B ∈ Ω.abs.filter (fun X => X.absId == A.absId) :=
              List.mem_filter.mpr ⟨hB, beq_iff_eq.mpr hbid⟩
            rw [hf] at hmf; cases hmf
          | cons x xs =>
            cases xs with
            | nil =>
              have hmb : B ∈ [x] := hf ▸ List.mem_filter.mpr ⟨hB, beq_iff_eq.mpr hbid⟩
              have hma : A ∈ [x] := hf ▸ List.mem_filter.mpr ⟨hmemA, by rw [hAid]; exact beq_self_eq_true _⟩
              simp only [List.mem_singleton] at hmb hma; exact hmb.trans hma.symm
            | cons y ys => rw [hf] at hcnt; simp at hcnt
        subst hBA
        have hfer : (f B).isErased tps θ = true := (hmeta B).2.2.2.1 ▸ her
        simp [substGRegionAbsExpandFanout?, hfer, her]
      · rw [hother B hB hbid]

theorem nodup_map_fanoutAbsId_top (aid : LLBCSharp.AbsId) :
    ∀ xs : List Nat, xs.Nodup → (xs.map (fanoutAbsId aid)).Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_fanoutAbsId_top aid xs h.2⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨y, hy, hyEq⟩ := hm
    exact h.1 ((fanoutAbsId_inj hyEq).2 ▸ hy)

private theorem find?_updateAbsNoPureShr_ne_top (cid cid' : LLBCSharp.AbsId) (hne : cid' ≠ cid)
    {A' : LLBCSharp.RegionAbs} :
    ∀ abs : List LLBCSharp.RegionAbs,
      abs.find? (fun A => A.absId == cid') = some A' →
      (abs.map (fun B => if (B.absId == cid) = true then { B with noPureShr := true } else B)).find?
        (fun A => A.absId == cid') = some A'
  | [], h => by cases h
  | B :: Bs, h => by
    simp only [List.map_cons, List.find?_cons] at h ⊢
    by_cases hBc : B.absId = cid
    · have hb1 : (B.absId == cid) = true := beq_iff_eq.mpr hBc
      have hb2 : (B.absId == cid') = false := beq_false_of_ne (hBc ▸ hne.symm)
      simp only [hb1, hb2, ↓reduceIte] at h ⊢
      exact find?_updateAbsNoPureShr_ne_top cid cid' hne Bs h
    · have hb1 : (B.absId == cid) = false := beq_false_of_ne hBc
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      cases hBc' : B.absId == cid'
      · simp only [hBc'] at h ⊢; exact find?_updateAbsNoPureShr_ne_top cid cid' hne Bs h
      · simp only [hBc'] at h ⊢; exact h

private theorem foldl_updateAbsNoPureShr_stateRel_top {E : Effect} {R : Type}
    (cids : List LLBCSharp.AbsId) (S : LLBCSharp.State) (k_r : LLBCSharp.ContITree E R)
    (hnd : cids.Nodup)
    (hcond : ∀ cid ∈ cids, ∃ A_c : LLBCSharp.RegionAbs, S.findAbs? cid = some A_c ∧
      A_c.noPureShr = false ∧
      (∀ C ∈ S.abs, cid ∈ C.waitsOn → C.noPureShr = true) ∧
      S.UniqueAbsAt cid ∧
      A_c.isStatic = false) :
    LLBCSharp.StateRelITree S (cids.foldl (fun S cid => S.updateAbsNoPureShr cid true) S) k_r k_r := by
  induction cids generalizing S with
  | nil => exact .refl S k_r
  | cons cid rest ih =>
    rw [List.foldl_cons, List.nodup_cons] at *
    obtain ⟨A_c, hfind, hfalse, hnoPure, huniq, hnotStatic⟩ := hcond cid List.mem_cons_self
    have hAc_id : A_c.absId = cid := by
      exact beq_iff_eq.mp (List.find?_some (p := fun X : LLBCSharp.RegionAbs => X.absId == cid) hfind)
    have hstep : LLBCSharp.StateRelITree S (S.updateAbsNoPureShr cid true) k_r k_r := by
      have hstep0 := LLBCSharp.StateRelITree.absTaintNoPureShr (E := E) (R := R) (k_r := k_r)
        (by rw [hAc_id]; exact hfind) hfalse (by rw [hAc_id]; exact huniq) (by rw [hAc_id]; exact hnoPure)
        hnotStatic
      simpa [hAc_id] using hstep0
    have hrest : LLBCSharp.StateRelITree (S.updateAbsNoPureShr cid true)
        (rest.foldl (fun S cid => S.updateAbsNoPureShr cid true) (S.updateAbsNoPureShr cid true))
        k_r k_r := by
      refine ih (S.updateAbsNoPureShr cid true) hnd.2 ?_
      intro cid' hcid'
      have hne : cid' ≠ cid := fun heq => hnd.1 (heq ▸ hcid')
      obtain ⟨A', hf', hfl', hnp', hu', hns'⟩ := hcond cid' (List.mem_cons_of_mem cid hcid')
      refine ⟨A', find?_updateAbsNoPureShr_ne_top cid cid' hne S.abs hf', hfl', ?_, ?_, hns'⟩
      · intro C' hC' hw'
        dsimp only [LLBCSharp.State.updateAbsNoPureShr] at hC'
        rw [List.mem_map] at hC'
        obtain ⟨C, hC, rfl⟩ := hC'
        by_cases hCeq : (C.absId == cid) = true
        · simp [hCeq]
        · simp only [hCeq, Bool.false_eq_true, ↓reduceIte] at hw' ⊢
          exact hnp' C hC hw'
      · dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.updateAbsNoPureShr] at hu' ⊢
        rw [List.countP_map]
        have hpred : ((fun B : LLBCSharp.RegionAbs => B.absId == cid') ∘
            (fun B => if (B.absId == cid) = true then { B with noPureShr := true } else B)) =
            (fun B => B.absId == cid') := by
          funext B; dsimp only [Function.comp_def]; split <;> rfl
        rw [hpred]; exact hu'
    exact .trans hstep hrest

theorem substGRegionAbsExpandFanout?_length_top (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta) (A : GRegionAbs) :
    (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A).length =
      A.fanoutCount tps θ := by
  dsimp only [substGRegionAbsExpandFanout?, GRegionAbs.fanoutCount]
  split
  · rfl
  · split
    · simp [List.length_map, List.length_zipIdx]
    · rfl

theorem mem_substGRegionAbsExpandFanout?_unpack_top (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {θ : TySubst} {metaList : List FanoutMeta}
    {A : GRegionAbs} {Bc : LLBCSharp.RegionAbs}
    (h : Bc ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A) :
    ∃ idx cOpt regs,
      Bc = substGRegionAbsOneExpandPath loanOf symOf tps θ metaList A idx regs cOpt := by
  dsimp only [substGRegionAbsExpandFanout?] at h
  by_cases her : A.isErased tps θ
  · simp [her] at h
  · have herf : A.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte] at h
    cases hf : A.isFannedOut
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h; subst h
      exact ⟨0, none, A.fanoutRegions tps θ, rfl⟩
    · simp only [hf, ↓reduceIte, List.mem_map] at h
      rcases h with ⟨⟨c, idx⟩, _, rfl⟩
      exact ⟨idx, some c, [c], rfl⟩

private theorem map_snd_zipIdx_top {α : Type _} :
    ∀ (xs : List α) (n : Nat), (xs.zipIdx n).map Prod.snd = (List.range xs.length).map (n + ·)
  | [], _ => rfl
  | _ :: xs, n => by
    simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.range_succ_eq_map,
      List.map_map, map_snd_zipIdx_top xs (n + 1)]
    congr 1; exact List.map_congr_left (fun k _ => by dsimp only [Function.comp_def]; omega)

private theorem getElem?_zipIdx_top {α : Type _} :
    ∀ (xs : List α) (n i : Nat), (xs.zipIdx n)[i]? = xs[i]?.map (fun a => (a, n + i))
  | [], _, _ => by simp
  | x :: xs, n, 0 => by simp
  | x :: xs, n, i + 1 => by
    simp only [List.zipIdx_cons, List.getElem?_cons_succ, getElem?_zipIdx_top xs (n + 1) i]
    congr 1; funext a; exact Prod.ext rfl (by omega)

private theorem mem_mapFanoutTargetIds_fst_top (metaList : List FanoutMeta)
    (srcFanned : Bool) (srcRegs : List LLBC.RegionVar) (idx : Nat) (tid x : LLBCSharp.AbsId)
    (hx : x ∈ mapFanoutTargetIds metaList srcFanned srcRegs idx tid) :
    ∃ j, x = fanoutAbsId tid j := by
  dsimp only [mapFanoutTargetIds] at hx
  cases h : metaList.find? (fun e => e.1 == tid) with
  | none => simp [h] at hx
  | some e =>
    rcases e with ⟨_, dstFanned, dstRegs, cnt⟩
    simp only [h] at hx
    split at hx
    · split at hx
      · split at hx
        · simp only [List.mem_singleton] at hx; subst hx; exact ⟨idx, rfl⟩
        · cases hx
      · rw [List.mem_map] at hx; obtain ⟨j, _, rfl⟩ := hx; exact ⟨j, rfl⟩
    · split at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact ⟨0, rfl⟩
      · cases hx

private theorem nodup_map_inj_top {α β : Type _} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_inj_top hinj h.2⟩
    rw [List.mem_map] at hm
    obtain ⟨y, hy, hyEq⟩ := hm
    exact h.1 (hinj y x hyEq ▸ hy)

/-! ### Path-Wise `.substSymBAt` Lowering (`expandRefMut = true` Fan-Out) -/

private def expandSymBValLoanNewEF (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ_loan σ_sym : LLBCSharp.SymId) : List Bool → LLBCSharp.Ty → LLBCSharp.Val
  | path, .pair τ₀ τ₁ =>
    .pair (expandSymBValLoanNewEF loanOf symOf σ_loan σ_sym (path ++ [false]) τ₀)
          (expandSymBValLoanNewEF loanOf symOf σ_loan σ_sym (path ++ [true]) τ₁)
  | path, .refMut _ τ_in =>
    if !τ_in.hasBorrows then
      .borrowMut (loanOf σ_loan path) (.sym (symOf σ_sym path) τ_in)
    else .symB σ_sym (.refMut 0 τ_in)
  | path, τ =>
    if τ.hasBorrows then .symB σ_sym τ
    else if path.isEmpty then .sym σ_sym τ else .sym (symOf σ_sym path) τ

private theorem expandSymBValLoanNewEF_self (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ : LLBCSharp.SymId) :
    ∀ path τ, expandSymBValLoanNewEF loanOf symOf σ σ path τ = expandSymBVal loanOf symOf σ path τ
  | path, .pair τ₀ τ₁ => by
    simp [expandSymBValLoanNewEF, expandSymBVal,
      expandSymBValLoanNewEF_self loanOf symOf σ (path ++ [false]) τ₀,
      expandSymBValLoanNewEF_self loanOf symOf σ (path ++ [true]) τ₁]
  | path, .refMut _ τ_in => rfl
  | _, .bool | _, .int | _, .unit | _, .rawPtr _
  | _, .sum _ _ | _, .ref _ _ | _, .unsafeCell _ | _, .adt _ => rfl

private def foldValSubstLoanEF (loanOf : PathLoanFn) (σ_new σ_old : LLBCSharp.SymId)
    (v : LLBCSharp.Val) (ps : List (List Bool)) : LLBCSharp.Val :=
  ps.foldl (fun u p => u.substLoan (loanOf σ_new p) (loanOf σ_old p)) v

private theorem val_substLoan_of_containsLoan_false_top (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ {v : LLBCSharp.Val}, v.containsLoan ℓ_old = false → v.substLoan ℓ_new ℓ_old = v
  | .lit _, _ | .bot _, _ | .ignored _, _ | .rawPtr _ _ _, _
  | .sym _ _, _ | .symB _ _, _ => rfl
  | .pair v₀ v₁, h => by
    simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Val.substLoan,
      val_substLoan_of_containsLoan_false_top ℓ_new ℓ_old h.1,
      val_substLoan_of_containsLoan_false_top ℓ_new ℓ_old h.2]
  | .left v _, h | .right v _, h => by
    simp only [LLBCSharp.Val.containsLoan] at h
    simp [LLBCSharp.Val.substLoan, val_substLoan_of_containsLoan_false_top ℓ_new ℓ_old h]
  | .loanMut ℓ _, h | .borrowShr ℓ _, h | .borrowRes ℓ _, h => by
    have hne : (ℓ == ℓ_old) = false := by
      by_cases he : ℓ = ℓ_old
      · subst he; simp [LLBCSharp.Val.containsLoan] at h
      · exact beq_false_of_ne he
    simp [LLBCSharp.Val.substLoan, hne]
  | .borrowMut ℓ v, h | .loanShr ℓ v, h => by
    simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_false_iff] at h
    have hne : (ℓ == ℓ_old) = false := by
      by_cases he : ℓ = ℓ_old
      · subst he; simp at h
      · exact beq_false_of_ne he
    simp [LLBCSharp.Val.substLoan, hne, val_substLoan_of_containsLoan_false_top ℓ_new ℓ_old h.2]

private theorem foldValSubstLoanEF_of_containsLoan_false (loanOf : PathLoanFn)
    (σ_new σ_old : LLBCSharp.SymId) :
    ∀ {v : LLBCSharp.Val} {ps : List (List Bool)},
      (∀ p ∈ ps, v.containsLoan (loanOf σ_old p) = false) →
      foldValSubstLoanEF loanOf σ_new σ_old v ps = v
  | _, [], _ => rfl
  | v, p :: ps, h => by
    have heq := val_substLoan_of_containsLoan_false_top (loanOf σ_new p) (loanOf σ_old p)
      (h p List.mem_cons_self)
    dsimp only [foldValSubstLoanEF, List.foldl_cons]
    rw [heq]
    exact foldValSubstLoanEF_of_containsLoan_false loanOf σ_new σ_old
      (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem applySubstSymBLoanFoldEF_lookupIdent? (loanOf : PathLoanFn)
    (σ_new σ_old : LLBCSharp.SymId) (id : LLBCSharp.Ident) :
    ∀ (Ω : LLBCSharp.State) (ps : List (List Bool)),
      (applySubstSymBLoanFoldEF loanOf σ_new σ_old Ω ps) id =
        (Ω id).map (fun v => foldValSubstLoanEF loanOf σ_new σ_old v ps)
  | Ω, [] => by simp [applySubstSymBLoanFoldEF, foldValSubstLoanEF]
  | Ω, p :: ps => by
    simp only [applySubstSymBLoanFoldEF, foldValSubstLoanEF, List.foldl_cons]
    rw [applySubstSymBLoanFoldEF_lookupIdent? loanOf σ_new σ_old id _ ps,
      LLBCSharp.State.substLoan_apply, Option.map_map]
    rfl

private theorem applySubstSymBLoanFoldEF_abs (loanOf : PathLoanFn)
    (σ_new σ_old : LLBCSharp.SymId) :
    ∀ (Ω : LLBCSharp.State) (ps : List (List Bool)),
      (applySubstSymBLoanFoldEF loanOf σ_new σ_old Ω ps).abs =
        ps.foldl (fun absList p => absList.map (LLBCSharp.RegionAbs.substLoan (loanOf σ_new p) (loanOf σ_old p))) Ω.abs
  | _, [] => rfl
  | Ω, p :: ps =>
    applySubstSymBLoanFoldEF_abs loanOf σ_new σ_old (Ω.substLoan (loanOf σ_new p) (loanOf σ_old p)) ps

private theorem applySubstSymBLoanFoldEF_rel {E : Effect} {R : Type} (loanOf : PathLoanFn)
    (σ_new σ_old : LLBCSharp.SymId) (k : LLBCSharp.ContITree E R) :
    ∀ {Ω : LLBCSharp.State} {ps : List (List Bool)},
      validSubstSymBLoanFoldEF loanOf σ_new σ_old Ω ps →
      LLBCSharp.StateRelITree Ω (applySubstSymBLoanFoldEF loanOf σ_new σ_old Ω ps) k k
  | _, [], _ => .refl _ k
  | _, _ :: _, ⟨hfr, hval, hrest⟩ =>
    .trans (.substLoan hfr hval) (applySubstSymBLoanFoldEF_rel loanOf σ_new σ_old k hrest)

private theorem expandSymBValLoanNewEF_containsLoan_imp (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ_loan σ_sym : LLBCSharp.SymId) (ℓ : LLBC.Loan) :
    ∀ path τ, (expandSymBValLoanNewEF loanOf symOf σ_loan σ_sym path τ).containsLoan ℓ = true →
      ∃ q, List.IsPrefix path q ∧ loanOf σ_loan q = ℓ
  | path, .pair τ₀ τ₁, h => by
    simp only [expandSymBValLoanNewEF, LLBCSharp.Val.containsLoan, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨q, hp, heq⟩ := expandSymBValLoanNewEF_containsLoan_imp loanOf symOf σ_loan σ_sym ℓ
        (path ++ [false]) τ₀ h
      exact ⟨q, List.IsPrefix.trans ⟨[false], rfl⟩ hp, heq⟩
    · obtain ⟨q, hp, heq⟩ := expandSymBValLoanNewEF_containsLoan_imp loanOf symOf σ_loan σ_sym ℓ
        (path ++ [true]) τ₁ h
      exact ⟨q, List.IsPrefix.trans ⟨[true], rfl⟩ hp, heq⟩
  | path, .refMut _ τ_in, h => by
    dsimp only [expandSymBValLoanNewEF] at h
    split at h
    · simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h
      · exact ⟨path, List.prefix_refl path, rfl⟩
      · cases h
    · simp [LLBCSharp.Val.containsLoan] at h
  | path, .bool, h | path, .int, h | path, .unit, h | path, .rawPtr _, h
  | path, .sum _ _, h | path, .ref _ _, h | path, .unsafeCell _, h | path, .adt _, h => by
    dsimp only [expandSymBValLoanNewEF] at h
    split at h
    · simp [LLBCSharp.Val.containsLoan] at h
    · split at h <;> simp [LLBCSharp.Val.containsLoan] at h

private theorem refMutPathsEF_prefix :
    ∀ path τ q, q ∈ refMutPathsEF path τ → List.IsPrefix path q
  | path, .pair τ₀ τ₁, q, hq => by
    simp only [refMutPathsEF, List.mem_append] at hq
    rcases hq with hq | hq
    · exact List.IsPrefix.trans ⟨[false], rfl⟩ (refMutPathsEF_prefix (path ++ [false]) τ₀ q hq)
    · exact List.IsPrefix.trans ⟨[true], rfl⟩ (refMutPathsEF_prefix (path ++ [true]) τ₁ q hq)
  | path, .refMut _ τ_in, q, hq => by
    dsimp only [refMutPathsEF] at hq
    split at hq
    · simp only [List.mem_singleton] at hq; subst hq; exact List.prefix_refl _
    · cases hq
  | _, .bool, _, hq | _, .int, _, hq | _, .unit, _, hq | _, .rawPtr _, _, hq
  | _, .sum _ _, _, hq | _, .ref _ _, _, hq | _, .unsafeCell _, _, hq | _, .adt _, _, hq => by
    simp [refMutPathsEF] at hq

private theorem prefix_append_bool_disj {p q : List Bool} {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) :
    List.IsPrefix (p ++ [b₁]) q → List.IsPrefix (p ++ [b₂]) q → False := by
  rintro ⟨r₁, rfl⟩ ⟨r₂, h⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  have h1 := List.append_cancel_left h
  cases h1
  exact hne rfl

private theorem foldValSubstLoanEF_append (loanOf : PathLoanFn) (σ_new σ_old : LLBCSharp.SymId)
    (u : LLBCSharp.Val) (ps₁ ps₂ : List (List Bool)) :
    foldValSubstLoanEF loanOf σ_new σ_old u (ps₁ ++ ps₂) =
      foldValSubstLoanEF loanOf σ_new σ_old (foldValSubstLoanEF loanOf σ_new σ_old u ps₁) ps₂ :=
  List.foldl_append

private theorem foldValSubstLoanEF_pair (loanOf : PathLoanFn) (σ_new σ_old : LLBCSharp.SymId) :
    ∀ (ps : List (List Bool)) (u₀ u₁ : LLBCSharp.Val),
      foldValSubstLoanEF loanOf σ_new σ_old (.pair u₀ u₁) ps =
        .pair (foldValSubstLoanEF loanOf σ_new σ_old u₀ ps)
              (foldValSubstLoanEF loanOf σ_new σ_old u₁ ps)
  | [], _, _ => rfl
  | _ :: ps', u₀, u₁ => by
    dsimp only [foldValSubstLoanEF, List.foldl_cons, LLBCSharp.Val.substLoan]
    exact foldValSubstLoanEF_pair loanOf σ_new σ_old ps' _ _

private theorem list_map_eq_self_of_top {α : Type} {f : α → α} :
    ∀ xs : List α, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x List.mem_cons_self,
      list_map_eq_self_of_top xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem expandSymBVal_foldLoan (loanOf : PathLoanFn) (symOf : PathSymFn)
    {σ_new σ_old : LLBCSharp.SymId} (hinj : PathFnInjective loanOf) (hne : σ_new ≠ σ_old) :
    ∀ path τ,
      foldValSubstLoanEF loanOf σ_new σ_old (expandSymBVal loanOf symOf σ_old path τ)
        (refMutPathsEF path τ) =
      expandSymBValLoanNewEF loanOf symOf σ_new σ_old path τ
  | path, .pair τ₀ τ₁ => by
    dsimp only [refMutPathsEF, expandSymBVal, expandSymBValLoanNewEF]
    rw [foldValSubstLoanEF_append, foldValSubstLoanEF_pair, foldValSubstLoanEF_pair]
    have ih₀ := expandSymBVal_foldLoan loanOf symOf hinj hne (path ++ [false]) τ₀
    have ih₁ := expandSymBVal_foldLoan loanOf symOf hinj hne (path ++ [true]) τ₁
    have h0_keep : foldValSubstLoanEF loanOf σ_new σ_old
        (expandSymBValLoanNewEF loanOf symOf σ_new σ_old (path ++ [false]) τ₀)
        (refMutPathsEF (path ++ [true]) τ₁) =
        expandSymBValLoanNewEF loanOf symOf σ_new σ_old (path ++ [false]) τ₀ := by
      apply foldValSubstLoanEF_of_containsLoan_false
      intro q _
      by_cases hcl : (expandSymBValLoanNewEF loanOf symOf σ_new σ_old (path ++ [false]) τ₀).containsLoan
          (loanOf σ_old q) = true
      · obtain ⟨q', _, heq⟩ := expandSymBValLoanNewEF_containsLoan_imp loanOf symOf σ_new σ_old _
          (path ++ [false]) τ₀ hcl
        exact absurd (hinj _ _ _ _ heq).1 hne
      · exact Bool.eq_false_iff.mpr hcl
    have h1_keep : foldValSubstLoanEF loanOf σ_new σ_old
        (expandSymBVal loanOf symOf σ_old (path ++ [true]) τ₁)
        (refMutPathsEF (path ++ [false]) τ₀) =
        expandSymBVal loanOf symOf σ_old (path ++ [true]) τ₁ := by
      apply foldValSubstLoanEF_of_containsLoan_false
      intro q hq
      by_cases hcl : (expandSymBVal loanOf symOf σ_old (path ++ [true]) τ₁).containsLoan
          (loanOf σ_old q) = true
      · rw [← expandSymBValLoanNewEF_self] at hcl
        obtain ⟨q', hpre₁, heq⟩ := expandSymBValLoanNewEF_containsLoan_imp loanOf symOf σ_old σ_old _
          (path ++ [true]) τ₁ hcl
        have hq' : q' = q := (hinj _ _ _ _ heq).2
        subst hq'
        exact absurd (prefix_append_bool_disj (by decide) (refMutPathsEF_prefix _ _ _ hq) hpre₁)
          (fun x => x)
      · exact Bool.eq_false_iff.mpr hcl
    rw [ih₀, h0_keep, h1_keep, ih₁]
  | path, .refMut _ τ_in => by
    dsimp only [refMutPathsEF, expandSymBVal, expandSymBValLoanNewEF, foldValSubstLoanEF]
    cases !τ_in.hasBorrows
    · simp
    · simp [List.foldl_cons, LLBCSharp.Val.substLoan]
  | path, .bool | path, .int | path, .unit | path, .rawPtr _
  | path, .sum _ _ | path, .ref _ _ | path, .unsafeCell _ | path, .adt _ => by
    simp [refMutPathsEF, expandSymBVal, expandSymBValLoanNewEF, foldValSubstLoanEF]

private theorem expandSymProjBorrowsVals_containsLoan_prefix_top (loanOf : PathLoanFn)
    (σ₀ : LLBCSharp.SymId) (cOpt : Option LLBC.RegionVar) (ℓ : LLBC.Loan) :
    ∀ path τ, (expandSymProjBorrowsVals loanOf σ₀ cOpt path τ).any (·.containsLoan ℓ) = true →
      ∃ q, List.IsPrefix path q ∧ loanOf σ₀ q = ℓ
  | path, .pair τ₀ τ₁, h => by
    simp only [expandSymProjBorrowsVals, List.any_append, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨q, hp, heq⟩ :=
        expandSymProjBorrowsVals_containsLoan_prefix_top loanOf σ₀ cOpt ℓ (path ++ [false]) τ₀ h
      exact ⟨q, List.IsPrefix.trans ⟨[false], rfl⟩ hp, heq⟩
    · obtain ⟨q, hp, heq⟩ :=
        expandSymProjBorrowsVals_containsLoan_prefix_top loanOf σ₀ cOpt ℓ (path ++ [true]) τ₁ h
      exact ⟨q, List.IsPrefix.trans ⟨[true], rfl⟩ hp, heq⟩
  | path, .refMut ρ τ_in, h => by
    dsimp only [expandSymProjBorrowsVals] at h
    cases cOpt with
    | some c =>
      by_cases hc : ((ρ == c) && !τ_in.hasBorrows) = true
      · simp only [hc, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
          LLBCSharp.Val.containsLoan, beq_iff_eq] at h
        exact ⟨path, List.prefix_refl path, h.symm⟩
      · simp [hc] at h
    | none =>
      by_cases hc : (!τ_in.hasBorrows) = true
      · simp only [hc, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
          LLBCSharp.Val.containsLoan, beq_iff_eq] at h
        exact ⟨path, List.prefix_refl path, h.symm⟩
      · simp [hc] at h
  | _, .bool, h | _, .int, h | _, .unit, h | _, .rawPtr _, h
  | _, .sum _ _, h | _, .ref _ _, h | _, .unsafeCell _, h | _, .adt _, h => by
    simp [expandSymProjBorrowsVals] at h

private theorem expandSymProjLoansVals_containsLoan_prefix_top (loanOf : PathLoanFn)
    (σ₀ : LLBCSharp.SymId) (cOpt : Option LLBC.RegionVar) (ℓ : LLBC.Loan) :
    ∀ path τ, (expandSymProjLoansVals loanOf σ₀ cOpt path τ).any (·.containsLoan ℓ) = true →
      ∃ q, List.IsPrefix path q ∧ loanOf σ₀ q = ℓ
  | path, .pair τ₀ τ₁, h => by
    simp only [expandSymProjLoansVals, List.any_append, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨q, hp, heq⟩ :=
        expandSymProjLoansVals_containsLoan_prefix_top loanOf σ₀ cOpt ℓ (path ++ [false]) τ₀ h
      exact ⟨q, List.IsPrefix.trans ⟨[false], rfl⟩ hp, heq⟩
    · obtain ⟨q, hp, heq⟩ :=
        expandSymProjLoansVals_containsLoan_prefix_top loanOf σ₀ cOpt ℓ (path ++ [true]) τ₁ h
      exact ⟨q, List.IsPrefix.trans ⟨[true], rfl⟩ hp, heq⟩
  | path, .refMut ρ τ_in, h => by
    dsimp only [expandSymProjLoansVals] at h
    cases cOpt with
    | some c =>
      by_cases hc : ((ρ == c) && !τ_in.hasBorrows) = true
      · simp only [hc, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
          LLBCSharp.Val.containsLoan, beq_iff_eq] at h
        exact ⟨path, List.prefix_refl path, h.symm⟩
      · simp [hc] at h
    | none =>
      by_cases hc : (!τ_in.hasBorrows) = true
      · simp only [hc, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
          LLBCSharp.Val.containsLoan, beq_iff_eq] at h
        exact ⟨path, List.prefix_refl path, h.symm⟩
      · simp [hc] at h
  | _, .bool, h | _, .int, h | _, .unit, h | _, .rawPtr _, h
  | _, .sum _ _, h | _, .ref _ _, h | _, .unsafeCell _, h | _, .adt _, h => by
    simp [expandSymProjLoansVals] at h

private theorem expandSymProjBorrowsVals_foldLoan (loanOf : PathLoanFn)
    {σ_new σ_old : LLBCSharp.SymId} (hinj : PathFnInjective loanOf) (hne : σ_new ≠ σ_old) :
    ∀ cOpt path τ,
      (expandSymProjBorrowsVals loanOf σ_old cOpt path τ).map
          (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (refMutPathsEF path τ)) =
        expandSymProjBorrowsVals loanOf σ_new cOpt path τ
  | cOpt, path, .pair τ₀ τ₁ => by
    simp only [refMutPathsEF, expandSymProjBorrowsVals, List.map_append]
    have hmap_append : ∀ (vs : List LLBCSharp.Val) (ps₁ ps₂ : List (List Bool)),
        vs.map (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (ps₁ ++ ps₂)) =
          (vs.map (fun v => foldValSubstLoanEF loanOf σ_new σ_old v ps₁)).map
            (fun v => foldValSubstLoanEF loanOf σ_new σ_old v ps₂) := by
      intro vs ps₁ ps₂
      rw [List.map_map]
      apply List.map_congr_left
      intro v _
      exact List.foldl_append
    rw [hmap_append, hmap_append]
    have h0 := expandSymProjBorrowsVals_foldLoan loanOf hinj hne cOpt (path ++ [false]) τ₀
    have h1 := expandSymProjBorrowsVals_foldLoan loanOf hinj hne cOpt (path ++ [true]) τ₁
    have h0_keep : (expandSymProjBorrowsVals loanOf σ_new cOpt (path ++ [false]) τ₀).map
        (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (refMutPathsEF (path ++ [true]) τ₁)) =
        expandSymProjBorrowsVals loanOf σ_new cOpt (path ++ [false]) τ₀ := by
      apply list_map_eq_self_of_top
      intro v hv
      apply foldValSubstLoanEF_of_containsLoan_false
      intro q _
      by_cases hcl : v.containsLoan (loanOf σ_old q) = true
      · have hv_mem : (expandSymProjBorrowsVals loanOf σ_new cOpt (path ++ [false]) τ₀).any
            (·.containsLoan (loanOf σ_old q)) = true :=
          List.any_eq_true.mpr ⟨v, hv, hcl⟩
        obtain ⟨q', heq⟩ := expandSymProjBorrowsVals_containsLoan_imp loanOf σ_new cOpt _
          (path ++ [false]) τ₀ hv_mem
        exact absurd (hinj _ _ _ _ heq).1 hne
      · exact Bool.eq_false_iff.mpr hcl
    have h1_keep : (expandSymProjBorrowsVals loanOf σ_old cOpt (path ++ [true]) τ₁).map
        (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (refMutPathsEF (path ++ [false]) τ₀)) =
        expandSymProjBorrowsVals loanOf σ_old cOpt (path ++ [true]) τ₁ := by
      apply list_map_eq_self_of_top
      intro v hv
      apply foldValSubstLoanEF_of_containsLoan_false
      intro q hq
      by_cases hcl : v.containsLoan (loanOf σ_old q) = true
      · have hv_mem : (expandSymProjBorrowsVals loanOf σ_old cOpt (path ++ [true]) τ₁).any
            (·.containsLoan (loanOf σ_old q)) = true :=
          List.any_eq_true.mpr ⟨v, hv, hcl⟩
        obtain ⟨q', hpre, heq⟩ := expandSymProjBorrowsVals_containsLoan_prefix_top loanOf σ_old cOpt _
          (path ++ [true]) τ₁ hv_mem
        have hqq' : q' = q := (hinj _ _ _ _ heq).2
        subst hqq'
        exact absurd (prefix_append_bool_disj (by decide) (refMutPathsEF_prefix _ _ _ hq) hpre)
          (fun x => x)
      · exact Bool.eq_false_iff.mpr hcl
    rw [h0, h0_keep, h1_keep, h1]
  | cOpt, path, .refMut ρ τ_in => by
    dsimp only [refMutPathsEF, expandSymProjBorrowsVals, foldValSubstLoanEF]
    by_cases htb : (!τ_in.hasBorrows) = true
    · simp only [htb, ↓reduceIte, Bool.and_true, List.foldl_cons, List.foldl_nil]
      cases cOpt with
      | some c => by_cases hc : (ρ == c) = true <;> simp [hc, LLBCSharp.Val.substLoan]
      | none => simp [LLBCSharp.Val.substLoan]
    · simp [htb]
  | _, _, .bool | _, _, .int | _, _, .unit | _, _, .rawPtr _
  | _, _, .sum _ _ | _, _, .ref _ _ | _, _, .unsafeCell _ | _, _, .adt _ => rfl

private theorem expandSymProjLoansVals_foldLoan (loanOf : PathLoanFn)
    {σ_new σ_old : LLBCSharp.SymId} (hinj : PathFnInjective loanOf) (hne : σ_new ≠ σ_old) :
    ∀ cOpt path τ,
      (expandSymProjLoansVals loanOf σ_old cOpt path τ).map
          (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (refMutPathsEF path τ)) =
        expandSymProjLoansVals loanOf σ_new cOpt path τ
  | cOpt, path, .pair τ₀ τ₁ => by
    simp only [refMutPathsEF, expandSymProjLoansVals, List.map_append]
    have hmap_append : ∀ (vs : List LLBCSharp.Val) (ps₁ ps₂ : List (List Bool)),
        vs.map (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (ps₁ ++ ps₂)) =
          (vs.map (fun v => foldValSubstLoanEF loanOf σ_new σ_old v ps₁)).map
            (fun v => foldValSubstLoanEF loanOf σ_new σ_old v ps₂) := by
      intro vs ps₁ ps₂
      rw [List.map_map]
      apply List.map_congr_left
      intro v _
      exact List.foldl_append
    rw [hmap_append, hmap_append]
    have h0 := expandSymProjLoansVals_foldLoan loanOf hinj hne cOpt (path ++ [false]) τ₀
    have h1 := expandSymProjLoansVals_foldLoan loanOf hinj hne cOpt (path ++ [true]) τ₁
    have h0_keep : (expandSymProjLoansVals loanOf σ_new cOpt (path ++ [false]) τ₀).map
        (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (refMutPathsEF (path ++ [true]) τ₁)) =
        expandSymProjLoansVals loanOf σ_new cOpt (path ++ [false]) τ₀ := by
      apply list_map_eq_self_of_top
      intro v hv
      apply foldValSubstLoanEF_of_containsLoan_false
      intro q _
      by_cases hcl : v.containsLoan (loanOf σ_old q) = true
      · have hv_mem : (expandSymProjLoansVals loanOf σ_new cOpt (path ++ [false]) τ₀).any
            (·.containsLoan (loanOf σ_old q)) = true :=
          List.any_eq_true.mpr ⟨v, hv, hcl⟩
        obtain ⟨q', heq⟩ := expandSymProjLoansVals_containsLoan_imp loanOf σ_new cOpt _
          (path ++ [false]) τ₀ hv_mem
        exact absurd (hinj _ _ _ _ heq).1 hne
      · exact Bool.eq_false_iff.mpr hcl
    have h1_keep : (expandSymProjLoansVals loanOf σ_old cOpt (path ++ [true]) τ₁).map
        (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (refMutPathsEF (path ++ [false]) τ₀)) =
        expandSymProjLoansVals loanOf σ_old cOpt (path ++ [true]) τ₁ := by
      apply list_map_eq_self_of_top
      intro v hv
      apply foldValSubstLoanEF_of_containsLoan_false
      intro q hq
      by_cases hcl : v.containsLoan (loanOf σ_old q) = true
      · have hv_mem : (expandSymProjLoansVals loanOf σ_old cOpt (path ++ [true]) τ₁).any
            (·.containsLoan (loanOf σ_old q)) = true :=
          List.any_eq_true.mpr ⟨v, hv, hcl⟩
        obtain ⟨q', hpre, heq⟩ := expandSymProjLoansVals_containsLoan_prefix_top loanOf σ_old cOpt _
          (path ++ [true]) τ₁ hv_mem
        have hqq' : q' = q := (hinj _ _ _ _ heq).2
        subst hqq'
        exact absurd (prefix_append_bool_disj (by decide) (refMutPathsEF_prefix _ _ _ hq) hpre)
          (fun x => x)
      · exact Bool.eq_false_iff.mpr hcl
    rw [h0, h0_keep, h1_keep, h1]
  | cOpt, path, .refMut ρ τ_in => by
    dsimp only [refMutPathsEF, expandSymProjLoansVals, foldValSubstLoanEF]
    by_cases htb : (!τ_in.hasBorrows) = true
    · simp only [htb, ↓reduceIte, Bool.and_true, List.foldl_cons, List.foldl_nil]
      cases cOpt with
      | some c => by_cases hc : (ρ == c) = true <;> simp [hc, LLBCSharp.Val.substLoan]
      | none => simp [LLBCSharp.Val.substLoan]
    · simp [htb]
  | _, _, .bool | _, _, .int | _, _, .unit | _, _, .rawPtr _
  | _, _, .sum _ _ | _, _, .ref _ _ | _, _, .unsafeCell _ | _, _, .adt _ => rfl

private theorem containsSym_of_lookup_top {Ω : LLBCSharp.State} {h : LLBCSharp.Hole}
    {v : LLBCSharp.Val} {σ : LLBCSharp.SymId}
    (hlook : Ω.lookup h = some v) (hsym : v.containsSym σ = true) :
    Ω.containsSym σ := by
  induction h generalizing v with
  | id id' => exact .inl ⟨id', v, hlook, hsym⟩
  | abs absId idx =>
    simp only [LLBCSharp.State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook
      exact .inr ⟨A, List.mem_of_find?_eq_some hA, by
        simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
          Bool.or_eq_true, List.any_eq_true]
        exact Or.inl ⟨v, List.mem_of_getElem? hlook, hsym⟩⟩
  | step h δ ih =>
    cases δ <;> simp only [LLBCSharp.State.lookup] at hlook
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₁ hpair; exact ih hpair (by simp [LLBCSharp.Val.containsSym, hsym])
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₀ hpair; exact ih hpair (by simp [LLBCSharp.Val.containsSym, hsym])
    · split at hlook <;> try contradiction
      cases hlook; rename_i hleft; exact ih hleft (by simp [LLBCSharp.Val.containsSym, hsym])
    · split at hlook <;> try contradiction
      cases hlook; rename_i hright; exact ih hright (by simp [LLBCSharp.Val.containsSym, hsym])
    · split at hlook <;> try contradiction
      cases hlook; rename_i hbm; exact ih hbm (by simp [LLBCSharp.Val.containsSym, hsym])
    · split at hlook <;> try contradiction
      cases hlook; rename_i hls; exact ih hls (by simp [LLBCSharp.Val.containsSym, hsym])

private theorem freshSym_of_lookup_false_top {Ω : LLBCSharp.State} {h : LLBCSharp.Hole} {v : LLBCSharp.Val}
    {σ : LLBCSharp.SymId} (hfresh : Ω.FreshSym σ) (hlook : Ω.lookup h = some v) :
    v.containsSym σ = false := by
  by_cases hc : v.containsSym σ = true
  · exact absurd (containsSym_of_lookup_top hlook hc) hfresh
  · exact Bool.eq_false_iff.mpr hc

private theorem freshSym_of_update_top {Ω Ω' : LLBCSharp.State} {h : LLBCSharp.Hole} {w : LLBCSharp.Val}
    {σ : LLBCSharp.SymId} (hfresh : Ω.FreshSym σ) (hw : w.containsSym σ = false)
    (hna : h.insideAbs = false) (hupd : Ω.update h w = some Ω') :
    Ω'.FreshSym σ := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [LLBCSharp.State.update, Option.some.injEq] at hupd
    subst hupd
    intro hmem
    rcases hmem with ⟨id', v', hget, hv'⟩ | ⟨A', hA', hv'⟩
    · by_cases hi : id' = i
      · subst hi
        simp only [LLBCSharp.State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        subst hget; rw [hw] at hv'; cases hv'
      · rw [LLBCSharp.State.set_ne _ _ hi] at hget
        exact hfresh (Or.inl ⟨id', v', hget, hv'⟩)
    · exact hfresh (Or.inr ⟨A', hA', hv'⟩)
  | abs _ _ => simp [LLBCSharp.Hole.insideAbs] at hna
  | step h δ ih =>
    simp only [LLBCSharp.Hole.insideAbs] at hna
    cases δ <;> simp only [LLBCSharp.State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hmatch
      have hv := freshSym_of_lookup_false_top hfresh hmatch
      simp only [LLBCSharp.Val.containsSym, Bool.or_eq_false_iff] at hv
      exact ih (by simp [LLBCSharp.Val.containsSym, hw, hv.2]) hna hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hmatch
      have hv := freshSym_of_lookup_false_top hfresh hmatch
      simp only [LLBCSharp.Val.containsSym, Bool.or_eq_false_iff] at hv
      exact ih (by simp [LLBCSharp.Val.containsSym, hv.1, hw]) hna hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [LLBCSharp.Val.containsSym, hw]) hna hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [LLBCSharp.Val.containsSym, hw]) hna hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [LLBCSharp.Val.containsSym, hw]) hna hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [LLBCSharp.Val.containsSym, hw]) hna hupd

private theorem expandSymBValLoanNewEF_containsSym_imp (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ_loan σ_sym : LLBCSharp.SymId) (σ : LLBCSharp.SymId) :
    ∀ path τ, flatTvarShapeOkExpandFanout τ = true →
      (expandSymBValLoanNewEF loanOf symOf σ_loan σ_sym path τ).containsSym σ = true →
      (path.isEmpty = true ∧ σ = σ_sym) ∨ ∃ q, List.IsPrefix path q ∧ symOf σ_sym q = σ
  | path, .pair τ₀ τ₁, hflat, h => by
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hflat
    simp only [expandSymBValLoanNewEF, LLBCSharp.Val.containsSym, Bool.or_eq_true] at h
    rcases h with h | h
    · rcases expandSymBValLoanNewEF_containsSym_imp loanOf symOf σ_loan σ_sym σ
          (path ++ [false]) τ₀ hflat.1 h with ⟨he, _⟩ | ⟨q, hpre, heq⟩
      · simp at he
      · exact Or.inr ⟨q, List.IsPrefix.trans ⟨[false], rfl⟩ hpre, heq⟩
    · rcases expandSymBValLoanNewEF_containsSym_imp loanOf symOf σ_loan σ_sym σ
          (path ++ [true]) τ₁ hflat.2 h with ⟨he, _⟩ | ⟨q, hpre, heq⟩
      · simp at he
      · exact Or.inr ⟨q, List.IsPrefix.trans ⟨[true], rfl⟩ hpre, heq⟩
  | path, .refMut _ τ_in, hflat, h => by
    dsimp only [flatTvarShapeOkExpandFanout] at hflat
    simp only [expandSymBValLoanNewEF, hflat, ↓reduceIte,
      LLBCSharp.Val.containsSym, beq_iff_eq] at h
    exact Or.inr ⟨path, List.prefix_refl path, h.symm⟩
  | path, .bool, hflat, h | path, .int, hflat, h | path, .unit, hflat, h | path, .rawPtr _, hflat, h
  | path, .sum _ _, hflat, h | path, .ref _ _, hflat, h | path, .unsafeCell _, hflat, h
  | path, .adt _, hflat, h => by
    simp only [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] at hflat
    dsimp only [expandSymBValLoanNewEF] at h
    rw [hflat] at h
    by_cases he : path.isEmpty = true
    · simp only [he, ↓reduceIte, Bool.false_eq_true, LLBCSharp.Val.containsSym, beq_iff_eq] at h
      exact Or.inl ⟨he, h⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte, LLBCSharp.Val.containsSym, beq_iff_eq] at h
      exact Or.inr ⟨path, List.prefix_refl path, h.symm⟩

private theorem expandSymBVal_containsSym_false_of_ne_prefix (loanOf : PathLoanFn) (symOf : PathSymFn)
    (hinj : PathFnInjective symOf) (σ : LLBCSharp.SymId) (p q : List Bool) (b₁ b₂ : Bool)
    (hne : b₁ ≠ b₂) (τ : LLBCSharp.Ty) (hflat : flatTvarShapeOkExpandFanout τ = true) :
    (expandSymBVal loanOf symOf σ (p ++ [b₁]) τ).containsSym (symOf σ (p ++ [b₂] ++ q)) = false := by
  by_cases hc : (expandSymBVal loanOf symOf σ (p ++ [b₁]) τ).containsSym (symOf σ (p ++ [b₂] ++ q)) = true
  · rw [← expandSymBValLoanNewEF_self] at hc
    rcases expandSymBValLoanNewEF_containsSym_imp loanOf symOf σ σ _ (p ++ [b₁]) τ hflat hc with
      ⟨he, _⟩ | ⟨q', hpre, heq⟩
    · simp at he
    · have hqq' := (hinj _ _ _ _ heq).2
      subst hqq'
      exact absurd (prefix_append_bool_disj hne hpre ⟨q, by simp⟩) (fun x => x)
  · exact Bool.eq_false_iff.mpr hc

private theorem synthSubstSymBToSymITreeEF_sound {E : Effect} {R : Type}
    (loanOf : PathLoanFn) (symOf : PathSymFn) (σ_new σ_old : LLBCSharp.SymId)
    (hinjS : PathFnInjective symOf) :
    ∀ (τc : LLBCSharp.Ty) (Ω_s : LLBCSharp.State) (h_c : LLBCSharp.Hole) (p : List Bool)
      (k_r : LLBCSharp.ContITree E R),
      flatTvarShapeOkExpandFanout τc = true →
      h_c.insideAbs = false →
      h_c.UniqueAbsIn Ω_s →
      Ω_s.lookup h_c = some (expandSymBValLoanNewEF loanOf symOf σ_new σ_old p τc) →
      (p = [] → (match τc with | .pair _ _ => True | .refMut _ _ => True | _ => Ω_s.FreshSym σ_new)) →
      (∀ q, (match τc with | .pair _ _ => q ≠ [] | _ => True) →
        Ω_s.FreshSym (symOf σ_new (p ++ q))) →
      ∃ Ω_out,
        Ω_s.update h_c (expandSymBVal loanOf symOf σ_new p τc) = some Ω_out ∧
        LLBCSharp.StateRelITree Ω_s Ω_out k_r
          (synthSubstSymBToSymITreeEF loanOf symOf σ_new σ_old Ω_s h_c p τc k_r)
  | .pair τ₀ τ₁, Ω_s, h_c, p, k_r, hflat, hna, huniq, hlook, _, hfs => by
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hflat
    dsimp only [expandSymBValLoanNewEF] at hlook
    have hlook₀ : Ω_s.lookup (.step h_c .fst) =
        some (expandSymBValLoanNewEF loanOf symOf σ_new σ_old (p ++ [false]) τ₀) := by
      simp [LLBCSharp.State.lookup, hlook]
    have hlook₁ : Ω_s.lookup (.step h_c .snd) =
        some (expandSymBValLoanNewEF loanOf symOf σ_new σ_old (p ++ [true]) τ₁) := by
      simp [LLBCSharp.State.lookup, hlook]
    let k₁ := synthSubstSymBToSymITreeEF loanOf symOf σ_new σ_old
      (Ω_s.update (.step h_c .fst) (expandSymBVal loanOf symOf σ_new (p ++ [false]) τ₀) |>.getD Ω_s)
      (.step h_c .snd) (p ++ [true]) τ₁ k_r
    have hna₀ : (LLBCSharp.Hole.step h_c .fst).insideAbs = false := hna
    have hna₁ : (LLBCSharp.Hole.step h_c .snd).insideAbs = false := hna
    obtain ⟨Ω₁, hupd₁, hrel₁⟩ := synthSubstSymBToSymITreeEF_sound loanOf symOf σ_new σ_old hinjS
      τ₀ Ω_s (.step h_c .fst) (p ++ [false]) k₁ hflat.1 hna₀
      (by rw [LLBCSharp.Hole.UniqueAbsIn, LLBCSharp.Hole.absId?_eq_none_of_insideAbs_false hna₀]; trivial)
      hlook₀ (fun he => by simp at he)
      (fun q _ => by simpa [List.append_assoc] using hfs ([false] ++ q) (by simp))
    have hΩ₁_eq : (Ω_s.update (.step h_c .fst)
        (expandSymBVal loanOf symOf σ_new (p ++ [false]) τ₀) |>.getD Ω_s) = Ω₁ := by
      rw [hupd₁]; rfl
    have hlook₁' : Ω₁.lookup (.step h_c .snd) =
        some (expandSymBValLoanNewEF loanOf symOf σ_new σ_old (p ++ [true]) τ₁) := by
      rw [LLBCSharp.State.lookup_step_of_update_step_ne (by decide : LLBCSharp.ValStep.fst ≠ .snd) hupd₁,
        hlook₁]
    have huniq₁ : (LLBCSharp.Hole.step h_c .snd).UniqueAbsIn Ω₁ := by
      rw [LLBCSharp.Hole.UniqueAbsIn, LLBCSharp.Hole.absId?_eq_none_of_insideAbs_false hna₁]; trivial
    have hfs₁ : ∀ q, (match τ₁ with | .pair _ _ => q ≠ [] | _ => True) →
        Ω₁.FreshSym (symOf σ_new ((p ++ [true]) ++ q)) := fun q _ => by
      have hpre := hfs ([true] ++ q) (by simp)
      rw [← List.append_assoc] at hpre
      exact freshSym_of_update_top hpre
        (expandSymBVal_containsSym_false_of_ne_prefix loanOf symOf hinjS σ_new p q false true
          (by decide) τ₀ hflat.1)
        hna₀ hupd₁
    obtain ⟨Ω₂, hupd₂, hrel₂⟩ := synthSubstSymBToSymITreeEF_sound loanOf symOf σ_new σ_old hinjS
      τ₁ Ω₁ (.step h_c .snd) (p ++ [true]) k_r hflat.2 hna₁ huniq₁ hlook₁'
      (fun he => by simp at he) hfs₁
    have hupd_final : Ω_s.update h_c (expandSymBVal loanOf symOf σ_new p (.pair τ₀ τ₁)) = some Ω₂ := by
      dsimp only [LLBCSharp.State.update] at hupd₁ hupd₂
      simp only [hlook] at hupd₁
      have hlook_mid := LLBCSharp.State.lookup_of_update hupd₁
      simp only [hlook_mid] at hupd₂
      rw [LLBCSharp.State.update_idem hupd₁] at hupd₂
      exact hupd₂
    refine ⟨Ω₂, hupd_final, ?_⟩
    dsimp only [synthSubstSymBToSymITreeEF]
    rw [hΩ₁_eq]
    dsimp only [k₁] at hrel₁
    rw [hΩ₁_eq] at hrel₁
    exact .trans hrel₁ hrel₂
  | .refMut ρ τ_in, Ω_s, h_c, p, k_r, hflat, hna, huniq, hlook, _, hfs => by
    dsimp only [flatTvarShapeOkExpandFanout] at hflat
    have htb : τ_in.hasBorrows = false := by simpa using hflat
    dsimp only [expandSymBValLoanNewEF, hflat, ↓reduceIte] at hlook
    have hlook_step : Ω_s.lookup (.step h_c .borrowMut) = some (.sym (symOf σ_old p) τ_in) := by
      simp [LLBCSharp.State.lookup, hlook, htb]
    have hna_step : (LLBCSharp.Hole.step h_c .borrowMut).insideAbs = false := hna
    have huniq_step : (LLBCSharp.Hole.step h_c .borrowMut).UniqueAbsIn Ω_s := by simpa using huniq
    have hfs_step : Ω_s.FreshSym (symOf σ_new p) := by simpa using hfs [] trivial
    obtain ⟨Ω₁, hupd₁, _⟩ := LLBCSharp.State.update_lookup_self hlook_step (.sym (symOf σ_new p) τ_in)
    have hstep := LLBCSharp.StateRelITree.toSymbolic (E := E) (R := R)
      hlook_step (by rfl) hfs_step hupd₁
      (holeOrValITree_holeOrFallback_ef hlook_step hna_step rfl) rfl rfl huniq_step (k_r := k_r)
    have hupd_c : Ω_s.update h_c (expandSymBVal loanOf symOf σ_new p (.refMut ρ τ_in)) = some Ω₁ := by
      dsimp only [LLBCSharp.State.update] at hupd₁
      simp only [hlook] at hupd₁
      simpa [expandSymBVal, hflat] using hupd₁
    exact ⟨Ω₁, hupd_c, hstep⟩
  | .bool, Ω_s, h_c, p, k_r, hflat, hna, huniq, hlook, hfs0, hfs
  | .int, Ω_s, h_c, p, k_r, hflat, hna, huniq, hlook, hfs0, hfs
  | .unit, Ω_s, h_c, p, k_r, hflat, hna, huniq, hlook, hfs0, hfs
  | .rawPtr _, Ω_s, h_c, p, k_r, hflat, hna, huniq, hlook, hfs0, hfs
  | .sum _ _, Ω_s, h_c, p, k_r, hflat, hna, huniq, hlook, hfs0, hfs
  | .ref _ _, Ω_s, h_c, p, k_r, hflat, hna, huniq, hlook, hfs0, hfs
  | .unsafeCell _, Ω_s, h_c, p, k_r, hflat, hna, huniq, hlook, hfs0, hfs
  | .adt _, Ω_s, h_c, p, k_r, hflat, hna, huniq, hlook, hfs0, hfs => by
    simp only [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] at hflat
    dsimp only [expandSymBValLoanNewEF] at hlook
    rw [hflat] at hlook
    dsimp only [expandSymBVal, Bool.false_eq_true, ↓reduceIte] at hlook ⊢
    rw [hflat]
    cases hp : p.isEmpty
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hlook ⊢
      dsimp only [synthSubstSymBToSymITreeEF]
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hfs_p : Ω_s.FreshSym (symOf σ_new p) := by simpa using hfs [] trivial
      obtain ⟨Ω₁, hupd₁, _⟩ := LLBCSharp.State.update_lookup_self hlook (.sym (symOf σ_new p) _)
      refine ⟨Ω₁, hupd₁, ?_⟩
      exact LLBCSharp.StateRelITree.toSymbolic hlook (by rfl) hfs_p hupd₁
        (holeOrValITree_holeOrFallback_ef hlook hna rfl) rfl rfl huniq
    · have hp_nil : p = [] := List.isEmpty_iff.mp hp
      subst hp_nil
      simp only [Bool.false_eq_true, List.isEmpty_nil, ↓reduceIte] at hlook ⊢
      dsimp only [synthSubstSymBToSymITreeEF]
      simp only [List.isEmpty_nil, ↓reduceIte]
      have hfs_n : Ω_s.FreshSym σ_new := hfs0 rfl
      obtain ⟨Ω₁, hupd₁, _⟩ := LLBCSharp.State.update_lookup_self hlook (.sym σ_new _)
      refine ⟨Ω₁, hupd₁, ?_⟩
      exact LLBCSharp.StateRelITree.toSymbolic hlook (by rfl) hfs_n hupd₁
        (holeOrValITree_holeOrFallback_ef hlook hna rfl) rfl rfl huniq

private theorem val_substLoan_containsSym_top (ℓ_new ℓ_old : LLBC.Loan) (σ : LLBCSharp.SymId) :
    ∀ v : LLBCSharp.Val, (v.substLoan ℓ_new ℓ_old).containsSym σ = v.containsSym σ
  | .lit _ | .bot _ | .ignored _ | .rawPtr _ _ _ | .loanMut _ _
  | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ => rfl
  | .pair v₀ v₁ => by
    simp [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsSym,
      val_substLoan_containsSym_top ℓ_new ℓ_old σ v₀,
      val_substLoan_containsSym_top ℓ_new ℓ_old σ v₁]
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => by
    simp [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsSym,
      val_substLoan_containsSym_top ℓ_new ℓ_old σ v]

private theorem absProj_substLoan_containsSym_top (ℓ_new ℓ_old : LLBC.Loan) (σ : LLBCSharp.SymId) :
    ∀ p : LLBCSharp.AbsProj, (p.substLoan ℓ_new ℓ_old).containsSym σ = p.containsSym σ
  | .projLoans _ _ _ | .projBorrows _ _ _ => rfl
  | .pendingProjLoans _ _ _ | .pendingProjBorrows _ _ _ => by
    dsimp only [LLBCSharp.AbsProj.substLoan]; split <;> rfl

private theorem freshSym_substLoan_top {Ω : LLBCSharp.State} {ℓ_new ℓ_old : LLBC.Loan}
    {σ : LLBCSharp.SymId} (hfresh : Ω.FreshSym σ) :
    (Ω.substLoan ℓ_new ℓ_old).FreshSym σ := by
  intro hmem
  rcases hmem with ⟨id, v, hget, hv⟩ | ⟨A, hA, hA_cs⟩
  · rw [LLBCSharp.State.substLoan_apply] at hget
    cases hget₀ : Ω id with
    | none => rw [hget₀] at hget; cases hget
    | some v₀ =>
      rw [hget₀] at hget; cases hget
      rw [val_substLoan_containsSym_top] at hv
      exact hfresh (Or.inl ⟨id, v₀, hget₀, hv⟩)
  · simp only [LLBCSharp.State.substLoan, List.mem_map] at hA
    obtain ⟨A₀, hA₀, rfl⟩ := hA
    simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.substLoan,
      Bool.or_eq_true] at hA_cs
    rcases hA_cs with hvals | hprojs
    · simp only [LLBCSharp.RegionAbs.containsValsSym, List.any_eq_true, List.mem_map] at hvals
      rcases hvals with ⟨v, ⟨v₀, hv₀, rfl⟩, hv⟩
      rw [val_substLoan_containsSym_top] at hv
      exact hfresh (Or.inr ⟨A₀, hA₀, by simp [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym]; exact Or.inl ⟨v₀, hv₀, hv⟩⟩)
    · simp only [LLBCSharp.RegionAbs.containsProjsSym, List.any_eq_true, List.mem_map] at hprojs
      rcases hprojs with ⟨p, ⟨p₀, hp₀, rfl⟩, hp⟩
      rw [absProj_substLoan_containsSym_top] at hp
      exact hfresh (Or.inr ⟨A₀, hA₀, by
        simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsProjsSym,
          Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨p₀, hp₀, hp⟩⟩)

private theorem freshSym_applySubstSymBLoanFoldEF (loanOf : PathLoanFn)
    (σ_new σ_old σ : LLBCSharp.SymId) :
    ∀ {Ω : LLBCSharp.State} {ps : List (List Bool)},
      Ω.FreshSym σ → (applySubstSymBLoanFoldEF loanOf σ_new σ_old Ω ps).FreshSym σ
  | _, [], h => h
  | Ω, p :: ps, h =>
    freshSym_applySubstSymBLoanFoldEF loanOf σ_new σ_old σ
      (Ω := Ω.substLoan (loanOf σ_new p) (loanOf σ_old p)) (ps := ps) (freshSym_substLoan_top h)

private theorem lookup_map_snd_top {α β γ : Type} [BEq α] [LawfulBEq α] (f : β → γ) (q : α) :
    ∀ xs : List (α × β), (xs.map fun (k, v) => (k, f v)).lookup q = (xs.lookup q).map f
  | [] => rfl
  | (k, v) :: rest => by
    simp only [List.map_cons, List.lookup]
    cases q == k
    · exact lookup_map_snd_top f q rest
    · rfl

private theorem mkFanoutMeta_map_eq_self_top (tps : List TyParamDecl) (θ : TySubst)
    (f : GRegionAbs → GRegionAbs)
    (hf : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ) :
    ∀ xs : List GRegionAbs, mkFanoutMeta tps θ (xs.map f) = mkFanoutMeta tps θ xs
  | [] => rfl
  | B :: Bs => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf B
    simp only [mkFanoutMeta, List.map_cons, List.filterMap_cons, h1, h2, h3, h4, h5]
    split
    · exact mkFanoutMeta_map_eq_self_top tps θ f hf Bs
    · exact congrArg (_ :: ·) (mkFanoutMeta_map_eq_self_top tps θ f hf Bs)

private theorem substGAbsListExpandFanoutAux_fold_top (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta)
    (f : GRegionAbs → GRegionAbs) (g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs) :
    ∀ xs : List GRegionAbs,
      (∀ B ∈ xs, substGRegionAbsExpandFanout? loanOf symOf tps θ metaList (f B) =
        (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList B).map g) →
      (∀ B₁ ∈ xs, ∀ B₂ ∈ xs, isFanoutPipeMainPair (f B₁) (f B₂) = isFanoutPipeMainPair B₁ B₂) →
      substGAbsListExpandFanoutAux loanOf symOf tps θ metaList (xs.map f) =
        (substGAbsListExpandFanoutAux loanOf symOf tps θ metaList xs).map g
  | [], _, _ => rfl
  | [B], hsub, _ => hsub B List.mem_cons_self
  | B₁ :: B₂ :: rest, hsub, hpm => by
    simp only [List.map_cons, substGAbsListExpandFanoutAux]
    rw [hpm B₁ List.mem_cons_self B₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
    split
    · rw [List.map_append, interleavePairs_map_top,
        hsub B₁ List.mem_cons_self, hsub B₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        substGAbsListExpandFanoutAux_fold_top loanOf symOf tps θ metaList f g rest
          (fun C hC => hsub C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))
          (fun C₁ hC₁ C₂ hC₂ => hpm C₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₁))
            C₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₂)))]
    · rw [List.map_append, hsub B₁ List.mem_cons_self]
      exact congrArg (_ ++ ·)
        (substGAbsListExpandFanoutAux_fold_top loanOf symOf tps θ metaList f g (B₂ :: rest)
          (fun C hC => hsub C (List.mem_cons_of_mem _ hC))
          (fun C₁ hC₁ C₂ hC₂ => hpm C₁ (List.mem_cons_of_mem _ hC₁) C₂ (List.mem_cons_of_mem _ hC₂)))
termination_by xs => xs.length
where
  interleavePairs_map_top {α β : Type} (g : α → β) :
      ∀ xs ys : List α, (interleavePairs xs ys).map g = interleavePairs (xs.map g) (ys.map g)
    | [], ys => by simp [interleavePairs]
    | x :: xs, [] => by simp [interleavePairs]
    | x :: xs, y :: ys => by
      simp only [List.map_cons, interleavePairs, interleavePairs_map_top g xs ys]

private theorem gval_substSymB_of_noSym_top (σ_new σ_old : LLBCSharp.SymId) :
    ∀ (u : GVal), u.containsSym σ_old = false → u.substSymB σ_new σ_old = u
  | .lit _, _ | .unit, _ | .bot _, _ | .ignored _, _ | .loanMut _ _, _
  | .borrowShr _ _, _ | .resBorrowMut _ _, _ | .sym _ _, _ => rfl
  | .symB σ' _, h => by
    dsimp only [GVal.containsSym] at h
    cases hc : σ' == σ_old
    · simp [GVal.substSymB, hc]
    · have : σ' = σ_old := beq_iff_eq.mp hc; subst this; simp at h
  | .left v _, h | .right _ v, h | .borrowMut _ v, h | .loanShr _ v, h => by
    simp only [GVal.containsSym] at h
    simp [GVal.substSymB, gval_substSymB_of_noSym_top σ_new σ_old v h]
  | .pair v₀ v₁, h => by
    simp only [GVal.containsSym, Bool.or_eq_false_iff] at h
    simp [GVal.substSymB, gval_substSymB_of_noSym_top σ_new σ_old v₀ h.1,
      gval_substSymB_of_noSym_top σ_new σ_old v₁ h.2]

private theorem gval_foldLoan_lookup_update_top (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) (σ_new σ_old : LLBCSharp.SymId) (τ : GTy)
    (hinjL : PathFnInjective loanOf) (hne : σ_new ≠ σ_old) :
    ∀ (vh : GHole) (h_base : LLBCSharp.Hole) (Ω_s : LLBCSharp.State) (v₀ v₀_bot : GVal),
      vh.lookupVal? v₀ = some (.symB σ_old τ) →
      vh.updateVal? v₀ (.bot τ) = some v₀_bot →
      v₀_bot.containsSym σ_old = false →
      (∀ p, v₀.containsLoan (loanOf σ_old p) = false) →
      Ω_s.lookup h_base = some (foldValSubstLoanEF loanOf σ_new σ_old
        (substGValExpandPath loanOf symOf θ v₀) (refMutPathsEF [] (substGTySym θ τ))) →
      ∃ v₀_new : GVal,
        vh.updateVal? v₀ (.symB σ_new τ) = some v₀_new ∧
        v₀_new = v₀.substSymB σ_new σ_old ∧
        Ω_s.lookup (substGValHole h_base vh) =
          some (expandSymBValLoanNewEF loanOf symOf σ_new σ_old [] (substGTySym θ τ)) ∧
        Ω_s.update (substGValHole h_base vh) (expandSymBVal loanOf symOf σ_new [] (substGTySym θ τ)) =
          Ω_s.update h_base (substGValExpandPath loanOf symOf θ v₀_new)
  | .hole, h_base, Ω_s, v₀, v₀_bot, hvh, hbot, _, _, hbase => by
    simp only [GHole.lookupVal?, Option.some.injEq] at hvh
    subst hvh
    refine ⟨.symB σ_new τ, rfl, by simp [GVal.substSymB], ?_, rfl⟩
    dsimp only [substGValHole, substGValExpandPath]
    rw [hbase]
    exact congrArg some (expandSymBVal_foldLoan loanOf symOf hinjL hne [] (substGTySym θ τ))
  | .pairL vh' _, h_base, Ω_s, .pair a b, v₀_bot, hvh, hbot, hbot_ns, hfl, hbase => by
    simp only [GHole.lookupVal?] at hvh
    simp only [GHole.updateVal?, Option.map_eq_some_iff] at hbot
    rcases hbot with ⟨a', ha', rfl⟩
    simp only [GVal.containsSym, Bool.or_eq_false_iff] at hbot_ns
    have hfl_a : ∀ p, a.containsLoan (loanOf σ_old p) = false := fun p => by
      have := hfl p; simp only [GVal.containsLoan, Bool.or_eq_false_iff] at this; exact this.1
    have hfl_b : ∀ p, b.containsLoan (loanOf σ_old p) = false := fun p => by
      have := hfl p; simp only [GVal.containsLoan, Bool.or_eq_false_iff] at this; exact this.2
    have hpair_fold : ∀ (ps : List (List Bool)) (u₀ u₁ : LLBCSharp.Val),
        foldValSubstLoanEF loanOf σ_new σ_old (.pair u₀ u₁) ps =
          .pair (foldValSubstLoanEF loanOf σ_new σ_old u₀ ps)
                (foldValSubstLoanEF loanOf σ_new σ_old u₁ ps) := by
      intro ps
      induction ps with
      | nil => intro _ _; rfl
      | cons p ps' ih =>
        intro u₀ u₁
        dsimp only [foldValSubstLoanEF, List.foldl_cons, LLBCSharp.Val.substLoan] at ih ⊢
        exact ih _ _
    dsimp only [substGValExpandPath] at hbase
    rw [hpair_fold] at hbase
    have hb_fold : foldValSubstLoanEF loanOf σ_new σ_old (substGValExpandPath loanOf symOf θ b)
        (refMutPathsEF [] (substGTySym θ τ)) = substGValExpandPath loanOf symOf θ b := by
      apply foldValSubstLoanEF_of_containsLoan_false
      intro p _
      by_cases hcl : (substGValExpandPath loanOf symOf θ b).containsLoan (loanOf σ_old p) = true
      · rcases substGValExpandPath_containsLoan_imp loanOf symOf θ _ hcl with hb_c | ⟨σ₀, q, hb_s, heq⟩
        · rw [hfl_b p] at hb_c; cases hb_c
        · have hσeq := (hinjL _ _ _ _ heq).1; subst hσeq
          rw [hbot_ns.2] at hb_s; cases hb_s
      · exact Bool.eq_false_iff.mpr hcl
    rw [hb_fold] at hbase
    have hbase_l : Ω_s.lookup (.step h_base .fst) =
        some (foldValSubstLoanEF loanOf σ_new σ_old (substGValExpandPath loanOf symOf θ a)
          (refMutPathsEF [] (substGTySym θ τ))) := by
      simp [LLBCSharp.State.lookup, hbase]
    obtain ⟨a_new, ha_new, hsa, hlook_ih, hupd_ih⟩ :=
      gval_foldLoan_lookup_update_top loanOf symOf θ σ_new σ_old τ hinjL hne
        vh' (.step h_base .fst) Ω_s a a' hvh ha' hbot_ns.1 hfl_a hbase_l
    have hb_sb := gval_substSymB_of_noSym_top σ_new σ_old b hbot_ns.2
    refine ⟨.pair a_new b, by simp [GHole.updateVal?, ha_new],
      by simp [GVal.substSymB, hsa, hb_sb], hlook_ih, ?_⟩
    dsimp only [substGValHole, LLBCSharp.State.update] at hupd_ih ⊢
    rw [hbase] at hupd_ih
    exact hupd_ih
  | .pairR _ vh', h_base, Ω_s, .pair a b, v₀_bot, hvh, hbot, hbot_ns, hfl, hbase => by
    simp only [GHole.lookupVal?] at hvh
    simp only [GHole.updateVal?, Option.map_eq_some_iff] at hbot
    rcases hbot with ⟨b', hb', rfl⟩
    simp only [GVal.containsSym, Bool.or_eq_false_iff] at hbot_ns
    have hfl_a : ∀ p, a.containsLoan (loanOf σ_old p) = false := fun p => by
      have := hfl p; simp only [GVal.containsLoan, Bool.or_eq_false_iff] at this; exact this.1
    have hfl_b : ∀ p, b.containsLoan (loanOf σ_old p) = false := fun p => by
      have := hfl p; simp only [GVal.containsLoan, Bool.or_eq_false_iff] at this; exact this.2
    have hpair_fold : ∀ (ps : List (List Bool)) (u₀ u₁ : LLBCSharp.Val),
        foldValSubstLoanEF loanOf σ_new σ_old (.pair u₀ u₁) ps =
          .pair (foldValSubstLoanEF loanOf σ_new σ_old u₀ ps)
                (foldValSubstLoanEF loanOf σ_new σ_old u₁ ps) := by
      intro ps
      induction ps with
      | nil => intro _ _; rfl
      | cons p ps' ih =>
        intro u₀ u₁
        dsimp only [foldValSubstLoanEF, List.foldl_cons, LLBCSharp.Val.substLoan] at ih ⊢
        exact ih _ _
    dsimp only [substGValExpandPath] at hbase
    rw [hpair_fold] at hbase
    have ha_fold : foldValSubstLoanEF loanOf σ_new σ_old (substGValExpandPath loanOf symOf θ a)
        (refMutPathsEF [] (substGTySym θ τ)) = substGValExpandPath loanOf symOf θ a := by
      apply foldValSubstLoanEF_of_containsLoan_false
      intro p _
      by_cases hcl : (substGValExpandPath loanOf symOf θ a).containsLoan (loanOf σ_old p) = true
      · rcases substGValExpandPath_containsLoan_imp loanOf symOf θ _ hcl with ha_c | ⟨σ₀, q, ha_s, heq⟩
        · rw [hfl_a p] at ha_c; cases ha_c
        · have hσeq := (hinjL _ _ _ _ heq).1; subst hσeq
          rw [hbot_ns.1] at ha_s; cases ha_s
      · exact Bool.eq_false_iff.mpr hcl
    rw [ha_fold] at hbase
    have hbase_r : Ω_s.lookup (.step h_base .snd) =
        some (foldValSubstLoanEF loanOf σ_new σ_old (substGValExpandPath loanOf symOf θ b)
          (refMutPathsEF [] (substGTySym θ τ))) := by
      simp [LLBCSharp.State.lookup, hbase]
    obtain ⟨b_new, hb_new, hsb, hlook_ih, hupd_ih⟩ :=
      gval_foldLoan_lookup_update_top loanOf symOf θ σ_new σ_old τ hinjL hne
        vh' (.step h_base .snd) Ω_s b b' hvh hb' hbot_ns.2 hfl_b hbase_r
    have ha_sb := gval_substSymB_of_noSym_top σ_new σ_old a hbot_ns.1
    refine ⟨.pair a b_new, by simp [GHole.updateVal?, hb_new],
      by simp [GVal.substSymB, ha_sb, hsb], hlook_ih, ?_⟩
    dsimp only [substGValHole, LLBCSharp.State.update] at hupd_ih ⊢
    rw [hbase] at hupd_ih
    exact hupd_ih
  | .sumLeft vh' _, h_base, Ω_s, .left a τ₁, v₀_bot, hvh, hbot, hbot_ns, hfl, hbase => by
    simp only [GHole.lookupVal?] at hvh
    simp only [GHole.updateVal?, Option.map_eq_some_iff] at hbot
    rcases hbot with ⟨a', ha', rfl⟩
    simp only [GVal.containsSym] at hbot_ns
    have hfl_a : ∀ p, a.containsLoan (loanOf σ_old p) = false := fun p => by simpa [GVal.containsLoan] using hfl p
    have hsum_fold : ∀ (ps : List (List Bool)) (u : LLBCSharp.Val) (τc : LLBCSharp.Ty),
        foldValSubstLoanEF loanOf σ_new σ_old (.left u τc) ps =
          .left (foldValSubstLoanEF loanOf σ_new σ_old u ps) τc := by
      intro ps; induction ps <;> simp_all [foldValSubstLoanEF, LLBCSharp.Val.substLoan]
    dsimp only [substGValExpandPath] at hbase; rw [hsum_fold] at hbase
    have hbase_l : Ω_s.lookup (.step h_base .left) =
        some (foldValSubstLoanEF loanOf σ_new σ_old (substGValExpandPath loanOf symOf θ a)
          (refMutPathsEF [] (substGTySym θ τ))) := by
      simp [LLBCSharp.State.lookup, hbase]
    obtain ⟨a_new, ha_new, hsa, hlook_ih, hupd_ih⟩ :=
      gval_foldLoan_lookup_update_top loanOf symOf θ σ_new σ_old τ hinjL hne
        vh' (.step h_base .left) Ω_s a a' hvh ha' hbot_ns hfl_a hbase_l
    refine ⟨.left a_new τ₁, by simp [GHole.updateVal?, ha_new], by simp [GVal.substSymB, hsa], hlook_ih, ?_⟩
    dsimp only [substGValHole, LLBCSharp.State.update] at hupd_ih ⊢
    rw [hbase] at hupd_ih; exact hupd_ih
  | .sumRight _ vh', h_base, Ω_s, .right τ₀ b, v₀_bot, hvh, hbot, hbot_ns, hfl, hbase => by
    simp only [GHole.lookupVal?] at hvh
    simp only [GHole.updateVal?, Option.map_eq_some_iff] at hbot
    rcases hbot with ⟨b', hb', rfl⟩
    simp only [GVal.containsSym] at hbot_ns
    have hfl_b : ∀ p, b.containsLoan (loanOf σ_old p) = false := fun p => by simpa [GVal.containsLoan] using hfl p
    have hsum_fold : ∀ (ps : List (List Bool)) (u : LLBCSharp.Val) (τc : LLBCSharp.Ty),
        foldValSubstLoanEF loanOf σ_new σ_old (.right u τc) ps =
          .right (foldValSubstLoanEF loanOf σ_new σ_old u ps) τc := by
      intro ps; induction ps <;> simp_all [foldValSubstLoanEF, LLBCSharp.Val.substLoan]
    dsimp only [substGValExpandPath] at hbase; rw [hsum_fold] at hbase
    have hbase_r : Ω_s.lookup (.step h_base .right) =
        some (foldValSubstLoanEF loanOf σ_new σ_old (substGValExpandPath loanOf symOf θ b)
          (refMutPathsEF [] (substGTySym θ τ))) := by
      simp [LLBCSharp.State.lookup, hbase]
    obtain ⟨b_new, hb_new, hsb, hlook_ih, hupd_ih⟩ :=
      gval_foldLoan_lookup_update_top loanOf symOf θ σ_new σ_old τ hinjL hne
        vh' (.step h_base .right) Ω_s b b' hvh hb' hbot_ns hfl_b hbase_r
    refine ⟨.right τ₀ b_new, by simp [GHole.updateVal?, hb_new], by simp [GVal.substSymB, hsb], hlook_ih, ?_⟩
    dsimp only [substGValHole, LLBCSharp.State.update] at hupd_ih ⊢
    rw [hbase] at hupd_ih; exact hupd_ih
  | .borrowMut _ vh', h_base, Ω_s, .borrowMut ℓ a, v₀_bot, hvh, hbot, hbot_ns, hfl, hbase => by
    simp only [GHole.lookupVal?] at hvh
    simp only [GHole.updateVal?, Option.map_eq_some_iff] at hbot
    rcases hbot with ⟨a', ha', rfl⟩
    simp only [GVal.containsSym] at hbot_ns
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hfl
    have hℓ_ne : ∀ p, ℓ ≠ loanOf σ_old p := fun p he => by
      have := (hfl p).1; simp [he] at this
    have hfl_a : ∀ p, a.containsLoan (loanOf σ_old p) = false := fun p => (hfl p).2
    have hbor_fold : ∀ (ps : List (List Bool)) (u : LLBCSharp.Val),
        (∀ p ∈ ps, ℓ ≠ loanOf σ_old p) →
        foldValSubstLoanEF loanOf σ_new σ_old (.borrowMut ℓ u) ps =
          .borrowMut ℓ (foldValSubstLoanEF loanOf σ_new σ_old u ps) := by
      intro ps
      induction ps with
      | nil => intro _ _; rfl
      | cons p ps' ih =>
        intro u hp
        dsimp only [foldValSubstLoanEF, List.foldl_cons, LLBCSharp.Val.substLoan] at ih ⊢
        rw [beq_false_of_ne (hp p List.mem_cons_self)]
        exact ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    dsimp only [substGValExpandPath] at hbase
    rw [hbor_fold _ _ (fun p _ => hℓ_ne p)] at hbase
    have hbase_b : Ω_s.lookup (.step h_base .borrowMut) =
        some (foldValSubstLoanEF loanOf σ_new σ_old (substGValExpandPath loanOf symOf θ a)
          (refMutPathsEF [] (substGTySym θ τ))) := by
      simp [LLBCSharp.State.lookup, hbase]
    obtain ⟨a_new, ha_new, hsa, hlook_ih, hupd_ih⟩ :=
      gval_foldLoan_lookup_update_top loanOf symOf θ σ_new σ_old τ hinjL hne
        vh' (.step h_base .borrowMut) Ω_s a a' hvh ha' hbot_ns hfl_a hbase_b
    refine ⟨.borrowMut ℓ a_new, by simp [GHole.updateVal?, ha_new], by simp [GVal.substSymB, hsa], hlook_ih, ?_⟩
    dsimp only [substGValHole, LLBCSharp.State.update] at hupd_ih ⊢
    rw [hbase] at hupd_ih; exact hupd_ih
  | .loanShr _ vh', h_base, Ω_s, .loanShr ℓ a, v₀_bot, hvh, hbot, hbot_ns, hfl, hbase => by
    simp only [GHole.lookupVal?] at hvh
    simp only [GHole.updateVal?, Option.map_eq_some_iff] at hbot
    rcases hbot with ⟨a', ha', rfl⟩
    simp only [GVal.containsSym] at hbot_ns
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hfl
    have hℓ_ne : ∀ p, ℓ ≠ loanOf σ_old p := fun p he => by
      have := (hfl p).1; simp [he] at this
    have hfl_a : ∀ p, a.containsLoan (loanOf σ_old p) = false := fun p => (hfl p).2
    have hls_fold : ∀ (ps : List (List Bool)) (u : LLBCSharp.Val),
        (∀ p ∈ ps, ℓ ≠ loanOf σ_old p) →
        foldValSubstLoanEF loanOf σ_new σ_old (.loanShr ℓ u) ps =
          .loanShr ℓ (foldValSubstLoanEF loanOf σ_new σ_old u ps) := by
      intro ps
      induction ps with
      | nil => intro _ _; rfl
      | cons p ps' ih =>
        intro u hp
        dsimp only [foldValSubstLoanEF, List.foldl_cons, LLBCSharp.Val.substLoan] at ih ⊢
        rw [beq_false_of_ne (hp p List.mem_cons_self)]
        exact ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    dsimp only [substGValExpandPath] at hbase
    rw [hls_fold _ _ (fun p _ => hℓ_ne p)] at hbase
    have hbase_l : Ω_s.lookup (.step h_base .loanShr) =
        some (foldValSubstLoanEF loanOf σ_new σ_old (substGValExpandPath loanOf symOf θ a)
          (refMutPathsEF [] (substGTySym θ τ))) := by
      simp [LLBCSharp.State.lookup, hbase]
    obtain ⟨a_new, ha_new, hsa, hlook_ih, hupd_ih⟩ :=
      gval_foldLoan_lookup_update_top loanOf symOf θ σ_new σ_old τ hinjL hne
        vh' (.step h_base .loanShr) Ω_s a a' hvh ha' hbot_ns hfl_a hbase_l
    refine ⟨.loanShr ℓ a_new, by simp [GHole.updateVal?, ha_new], by simp [GVal.substSymB, hsa], hlook_ih, ?_⟩
    dsimp only [substGValHole, LLBCSharp.State.update] at hupd_ih ⊢
    rw [hbase] at hupd_ih; exact hupd_ih
  | .pairL _ _, _, _, .lit _, _, hvh, _, _, _, _ | .pairL _ _, _, _, .unit, _, hvh, _, _, _, _
  | .pairL _ _, _, _, .bot _, _, hvh, _, _, _, _ | .pairL _ _, _, _, .ignored _, _, hvh, _, _, _, _
  | .pairL _ _, _, _, .left _ _, _, hvh, _, _, _, _ | .pairL _ _, _, _, .right _ _, _, hvh, _, _, _, _
  | .pairL _ _, _, _, .sym _ _, _, hvh, _, _, _, _ | .pairL _ _, _, _, .symB _ _, _, hvh, _, _, _, _
  | .pairL _ _, _, _, .borrowMut _ _, _, hvh, _, _, _, _ | .pairL _ _, _, _, .loanMut _ _, _, hvh, _, _, _, _
  | .pairL _ _, _, _, .borrowShr _ _, _, hvh, _, _, _, _ | .pairL _ _, _, _, .loanShr _ _, _, hvh, _, _, _, _
  | .pairL _ _, _, _, .resBorrowMut _ _, _, hvh, _, _, _, _
  | .pairR _ _, _, _, .lit _, _, hvh, _, _, _, _ | .pairR _ _, _, _, .unit, _, hvh, _, _, _, _
  | .pairR _ _, _, _, .bot _, _, hvh, _, _, _, _ | .pairR _ _, _, _, .ignored _, _, hvh, _, _, _, _
  | .pairR _ _, _, _, .left _ _, _, hvh, _, _, _, _ | .pairR _ _, _, _, .right _ _, _, hvh, _, _, _, _
  | .pairR _ _, _, _, .sym _ _, _, hvh, _, _, _, _ | .pairR _ _, _, _, .symB _ _, _, hvh, _, _, _, _
  | .pairR _ _, _, _, .borrowMut _ _, _, hvh, _, _, _, _ | .pairR _ _, _, _, .loanMut _ _, _, hvh, _, _, _, _
  | .pairR _ _, _, _, .borrowShr _ _, _, hvh, _, _, _, _ | .pairR _ _, _, _, .loanShr _ _, _, hvh, _, _, _, _
  | .pairR _ _, _, _, .resBorrowMut _ _, _, hvh, _, _, _, _
  | .sumLeft _ _, _, _, .lit _, _, hvh, _, _, _, _ | .sumLeft _ _, _, _, .unit, _, hvh, _, _, _, _
  | .sumLeft _ _, _, _, .bot _, _, hvh, _, _, _, _ | .sumLeft _ _, _, _, .ignored _, _, hvh, _, _, _, _
  | .sumLeft _ _, _, _, .pair _ _, _, hvh, _, _, _, _ | .sumLeft _ _, _, _, .right _ _, _, hvh, _, _, _, _
  | .sumLeft _ _, _, _, .sym _ _, _, hvh, _, _, _, _ | .sumLeft _ _, _, _, .symB _ _, _, hvh, _, _, _, _
  | .sumLeft _ _, _, _, .borrowMut _ _, _, hvh, _, _, _, _ | .sumLeft _ _, _, _, .loanMut _ _, _, hvh, _, _, _, _
  | .sumLeft _ _, _, _, .borrowShr _ _, _, hvh, _, _, _, _ | .sumLeft _ _, _, _, .loanShr _ _, _, hvh, _, _, _, _
  | .sumLeft _ _, _, _, .resBorrowMut _ _, _, hvh, _, _, _, _
  | .sumRight _ _, _, _, .lit _, _, hvh, _, _, _, _ | .sumRight _ _, _, _, .unit, _, hvh, _, _, _, _
  | .sumRight _ _, _, _, .bot _, _, hvh, _, _, _, _ | .sumRight _ _, _, _, .ignored _, _, hvh, _, _, _, _
  | .sumRight _ _, _, _, .pair _ _, _, hvh, _, _, _, _ | .sumRight _ _, _, _, .left _ _, _, hvh, _, _, _, _
  | .sumRight _ _, _, _, .sym _ _, _, hvh, _, _, _, _ | .sumRight _ _, _, _, .symB _ _, _, hvh, _, _, _, _
  | .sumRight _ _, _, _, .borrowMut _ _, _, hvh, _, _, _, _ | .sumRight _ _, _, _, .loanMut _ _, _, hvh, _, _, _, _
  | .sumRight _ _, _, _, .borrowShr _ _, _, hvh, _, _, _, _ | .sumRight _ _, _, _, .loanShr _ _, _, hvh, _, _, _, _
  | .sumRight _ _, _, _, .resBorrowMut _ _, _, hvh, _, _, _, _
  | .borrowMut _ _, _, _, .lit _, _, hvh, _, _, _, _ | .borrowMut _ _, _, _, .unit, _, hvh, _, _, _, _
  | .borrowMut _ _, _, _, .bot _, _, hvh, _, _, _, _ | .borrowMut _ _, _, _, .ignored _, _, hvh, _, _, _, _
  | .borrowMut _ _, _, _, .pair _ _, _, hvh, _, _, _, _ | .borrowMut _ _, _, _, .left _ _, _, hvh, _, _, _, _
  | .borrowMut _ _, _, _, .right _ _, _, hvh, _, _, _, _ | .borrowMut _ _, _, _, .sym _ _, _, hvh, _, _, _, _
  | .borrowMut _ _, _, _, .symB _ _, _, hvh, _, _, _, _ | .borrowMut _ _, _, _, .loanMut _ _, _, hvh, _, _, _, _
  | .borrowMut _ _, _, _, .borrowShr _ _, _, hvh, _, _, _, _ | .borrowMut _ _, _, _, .loanShr _ _, _, hvh, _, _, _, _
  | .borrowMut _ _, _, _, .resBorrowMut _ _, _, hvh, _, _, _, _
  | .loanShr _ _, _, _, .lit _, _, hvh, _, _, _, _ | .loanShr _ _, _, _, .unit, _, hvh, _, _, _, _
  | .loanShr _ _, _, _, .bot _, _, hvh, _, _, _, _ | .loanShr _ _, _, _, .ignored _, _, hvh, _, _, _, _
  | .loanShr _ _, _, _, .pair _ _, _, hvh, _, _, _, _ | .loanShr _ _, _, _, .left _ _, _, hvh, _, _, _, _
  | .loanShr _ _, _, _, .right _ _, _, hvh, _, _, _, _ | .loanShr _ _, _, _, .sym _ _, _, hvh, _, _, _, _
  | .loanShr _ _, _, _, .symB _ _, _, hvh, _, _, _, _ | .loanShr _ _, _, _, .borrowMut _ _, _, hvh, _, _, _, _
  | .loanShr _ _, _, _, .loanMut _ _, _, hvh, _, _, _, _ | .loanShr _ _, _, _, .borrowShr _ _, _, hvh, _, _, _, _
  | .loanShr _ _, _, _, .resBorrowMut _ _, _, hvh, _, _, _, _
  | .inVar _ _, _, _, _, _, hvh, _, _, _, _ | .inAbs _ _ _, _, _, _, _, hvh, _, _, _, _ => by
    simp [GHole.lookupVal?] at hvh

private theorem mem_of_lookup_eq_some_top {k : LLBCSharp.Ident} {v : GVal} :
    ∀ xs : List (LLBCSharp.Ident × GVal), xs.lookup k = some v → (k, v) ∈ xs
  | [], h => by simp at h
  | (k', v') :: rest, h => by
    simp only [List.lookup] at h
    by_cases heq : k == k'
    · simp only [heq, Option.some.injEq] at h
      have : k = k' := beq_iff_eq.mp heq
      subst this h; exact List.mem_cons_self
    · simp only [heq] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_top rest h)

private theorem gState_unpack_substSymBAt_top {Ω : GState}
    {h : GHole} {σ_old : LLBCSharp.SymId} {τ : GTy}
    (hlook : Ω.lookupHole? h = some (.symB σ_old τ)) (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true) :
    ∃ (id : LLBCSharp.Ident) (vh : GHole) (v₀ v₀_bot : GVal),
      h = .inVar id vh ∧
      Ω.lookupIdent? id = some v₀ ∧
      vh.lookupVal? v₀ = some (.symB σ_old τ) ∧
      vh.updateVal? v₀ (.bot τ) = some v₀_bot ∧
      v₀_bot.containsSym σ_old = false ∧
      (∀ id' w, id' ≠ id → Ω.lookupIdent? id' = some w → w.containsSym σ_old = false) ∧
      (∀ A ∈ Ω.abs, ∀ v ∈ A.vals, v.containsSym σ_old = false) := by
  cases h with
  | inAbs _ _ _ => simp [GHole.insideAbs] at hnotInAbs
  | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ | hole =>
    simp [GState.lookupHole?] at hlook
  | inVar id vh =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨v₀, hid, hvh⟩ := hlook
    cases hupd : Ω.updateHole? (.inVar id vh) (.bot τ) with
    | none => rw [hupd] at hunique; cases hunique
    | some Ω_bot =>
      rw [hupd] at hunique
      simp only [Option.map_some, Option.some.injEq] at hunique
      simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
      obtain ⟨v₁, hid₁, v₀_bot, hvh_upd, rfl⟩ := hupd
      rw [hid] at hid₁; cases hid₁
      simp only [GState.hasNoEnvOrValsSym, Bool.and_eq_true, List.all_eq_true, Prod.forall] at hunique
      have hbot_mem : (id, v₀_bot) ∈ (Ω.setIdent id v₀_bot).env := by
        have hlk : (Ω.setIdent id v₀_bot).lookupIdent? id = some v₀_bot := by
          dsimp only [GState.setIdent, GState.lookupIdent?]
          rw [assocSet_lookup]; simp
        exact mem_of_lookup_eq_some_top _ hlk
      refine ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, ?_, ?_, ?_⟩
      · have hno := hunique.1 id v₀_bot hbot_mem
        exact Bool.eq_false_iff.mpr fun h => by simp [h] at hno
      · intro id' w hne hid'
        have hnef : (id' == id) = false := beq_false_of_ne hne
        have hlk' : (Ω.setIdent id v₀_bot).lookupIdent? id' = some w := by
          dsimp only [GState.setIdent, GState.lookupIdent?]
          rw [assocSet_lookup, hnef]
          exact hid'
        have hno := hunique.1 id' w (mem_of_lookup_eq_some_top _ hlk')
        exact Bool.eq_false_iff.mpr fun h => by simp [h] at hno
      · intro A hA v hv
        have hno := hunique.2 A hA v hv
        exact Bool.eq_false_iff.mpr fun h => by simp [h] at hno

private theorem substSymBAt_path_sound_top {E : Effect} {R : Type}
    (loanOf : PathLoanFn) (symOf : PathSymFn) {tps : List TyParamDecl} {θ : TySubst}
    {Ω_l : GState} {h : GHole} {σ_new σ_old : LLBCSharp.SymId} {τ : GTy}
    (hlook : Ω_l.lookupHole? h = some (.symB σ_old τ)) (hnotInAbs : h.insideAbs = false)
    (hfresh : Ω_l.FreshSym σ_new)
    (hunique : (Ω_l.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hprojsTy : ∀ A ∈ Ω_l.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps)
    (hflat : flatTvarShapeOkExpandFanout (substGTySym θ τ) = true)
    (hinjL : PathFnInjective loanOf) (hinjS : PathFnInjective symOf)
    (hflOld : ∀ p, Ω_l.FreshLoan (loanOf σ_old p))
    (_hflNew : ∀ p, Ω_l.FreshLoan (loanOf σ_new p))
    (_hfsOld : ∀ p, Ω_l.FreshSym (symOf σ_old p))
    (hfsNew : ∀ p, Ω_l.FreshSym (symOf σ_new p))
    (hneSymNew : ∀ σ₀ p,
      ((∃ id v₀, Ω_l.lookupIdent? id = some v₀ ∧ v₀.containsSym σ₀ = true) ∨
       (∃ B ∈ Ω_l.abs, B.isErased tps θ = false ∧ ∃ v₀ ∈ B.vals, v₀.containsSym σ₀ = true)) →
      symOf σ₀ p ≠ σ_new)
    (hfold : validSubstSymBLoanFoldEF loanOf σ_new σ_old
      (substGStateExpandFanout loanOf symOf tps θ Ω_l) (refMutPathsEF [] (substGTySym θ τ)))
    (k_r : LLBCSharp.ContITree E R) :
    let Ω_c := substGStateExpandFanout loanOf symOf tps θ Ω_l
    let τc := substGTySym θ τ
    let Ω_mid := applySubstSymBLoanFoldEF loanOf σ_new σ_old Ω_c (refMutPathsEF [] τc)
    LLBCSharp.StateRelITree Ω_c
      (substGStateExpandFanout loanOf symOf tps θ (Ω_l.substSymB σ_new σ_old))
      k_r
      (synthSubstSymBToSymITreeEF loanOf symOf σ_new σ_old Ω_mid (substGHoleFanout h) [] τc k_r) := by
  intro Ω_c τc Ω_mid
  obtain ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hupd_bot, hbot_ns, hother_ns, habs_ns⟩ :=
    gState_unpack_substSymBAt_top hlook hnotInAbs hunique
  have hne_σ : σ_new ≠ σ_old := fun he => by
    subst he
    have hcs : v₀.containsSym σ_new = true := by
      have : ∀ (vh : GHole) (v₀ : GVal), vh.lookupVal? v₀ = some (.symB σ_new τ) → v₀.containsSym σ_new = true := by
        intro vh
        induction vh with
        | hole => intro v₀ hv; simp [GHole.lookupVal?] at hv; subst hv; simp [GVal.containsSym]
        | pairL vh' _ ih =>
          intro v₀ hv; cases v₀ <;> simp [GHole.lookupVal?] at hv
          simp [GVal.containsSym, ih _ hv]
        | pairR _ vh' ih =>
          intro v₀ hv; cases v₀ <;> simp [GHole.lookupVal?] at hv
          simp [GVal.containsSym, ih _ hv]
        | sumLeft vh' _ ih =>
          intro v₀ hv; cases v₀ <;> simp [GHole.lookupVal?] at hv
          simp [GVal.containsSym, ih _ hv]
        | sumRight _ vh' ih =>
          intro v₀ hv; cases v₀ <;> simp [GHole.lookupVal?] at hv
          simp [GVal.containsSym, ih _ hv]
        | borrowMut _ vh' ih =>
          intro v₀ hv; cases v₀ <;> simp [GHole.lookupVal?] at hv
          simp [GVal.containsSym, ih _ hv]
        | loanShr _ vh' ih =>
          intro v₀ hv; cases v₀ <;> simp [GHole.lookupVal?] at hv
          simp [GVal.containsSym, ih _ hv]
        | inVar _ _ | inAbs _ _ _ => intro _ hv; simp [GHole.lookupVal?] at hv
      exact this vh v₀ hvh
    have hc : Ω_l.containsSym σ_new = true := by
      simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨(id, v₀), mem_of_lookup_eq_some_top _ hid, hcs⟩
    rw [hfresh] at hc; cases hc
  have hfl_id : ∀ p, v₀.containsLoan (loanOf σ_old p) = false := fun p => by
    by_cases hc : v₀.containsLoan (loanOf σ_old p) = true
    · have hc_l : Ω_l.containsLoan (loanOf σ_old p) = true := by
        simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl ⟨(id, v₀), mem_of_lookup_eq_some_top _ hid, hc⟩
      rw [hflOld p] at hc_l; cases hc_l
    · exact Bool.eq_false_iff.mpr hc
  have hbase_mid : Ω_mid.lookup (.id id) = some (foldValSubstLoanEF loanOf σ_new σ_old
      (substGValExpandPath loanOf symOf θ v₀) (refMutPathsEF [] τc)) := by
    simp only [LLBCSharp.State.lookup, Ω_mid, applySubstSymBLoanFoldEF_lookupIdent?,
      Ω_c, substGStateExpandFanout_lookupIdent?, hid, Option.map_some]
  obtain ⟨v₀_new, hv₀_new, hsb_v₀, hlook_mid, hupd_mid⟩ :=
    gval_foldLoan_lookup_update_top loanOf symOf θ σ_new σ_old τ hinjL hne_σ
      vh (.id id) Ω_mid v₀ v₀_bot hvh hupd_bot hbot_ns hfl_id hbase_mid
  change LLBCSharp.StateRelITree Ω_c _ k_r
    (synthSubstSymBToSymITreeEF loanOf symOf σ_new σ_old Ω_mid (substGValHole (.id id) vh) [] τc k_r)
  have hna_c : (substGValHole (.id id) vh).insideAbs = false :=
    (substGHoleFanout_insideAbs (lookupHole?_some_isRootedClean hlook)).trans hnotInAbs
  have huniq_c : (substGValHole (.id id) vh).UniqueAbsIn Ω_mid := by
    simp [LLBCSharp.Hole.UniqueAbsIn, LLBCSharp.Hole.absId?_eq_none_of_insideAbs_false hna_c]
  have hfs_c0 : Ω_mid.FreshSym σ_new :=
    freshSym_applySubstSymBLoanFoldEF loanOf σ_new σ_old σ_new
      (substGStateExpandFanout_freshSym loanOf symOf tps θ hneSymNew hfresh)
  have hfs_cq : ∀ q, Ω_mid.FreshSym (symOf σ_new q) := fun q => by
    apply freshSym_applySubstSymBLoanFoldEF
    apply substGStateExpandFanout_freshSym loanOf symOf tps θ
    · intro σ₀ p₀ hm heq
      have hσ : σ₀ = σ_new := (hinjS _ _ _ _ heq).1
      rw [hσ] at hm
      have hc : Ω_l.containsSym σ_new = true := by
        simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
        rcases hm with ⟨id', w, hid', hw⟩ | ⟨B, hB, _, w, hw_mem, hw⟩
        · exact Or.inl ⟨(id', w), mem_of_lookup_eq_some_top _ hid', hw⟩
        · exact Or.inr ⟨B, hB, by
            simp only [GRegionAbs.containsSym, Bool.or_eq_true, List.any_eq_true]
            exact Or.inl ⟨w, hw_mem, hw⟩⟩
      rw [hfresh] at hc; cases hc
    · exact hfsNew q
  obtain ⟨Ω_out, hupd_out, hrel_sym⟩ := synthSubstSymBToSymITreeEF_sound loanOf symOf σ_new σ_old hinjS
    τc Ω_mid (substGValHole (.id id) vh) [] k_r hflat hna_c huniq_c hlook_mid
    (fun _ => by cases τc <;> first | exact trivial | exact hfs_c0)
    (fun q _ => by simpa using hfs_cq q)
  have hstep1 : LLBCSharp.StateRelITree Ω_c Ω_mid
      (synthSubstSymBToSymITreeEF loanOf symOf σ_new σ_old Ω_mid (substGValHole (.id id) vh) [] τc k_r)
      (synthSubstSymBToSymITreeEF loanOf symOf σ_new σ_old Ω_mid (substGValHole (.id id) vh) [] τc k_r) :=
    applySubstSymBLoanFoldEF_rel loanOf σ_new σ_old _ hfold
  have hΩ_out_eq : Ω_out = substGStateExpandFanout loanOf symOf tps θ (Ω_l.substSymB σ_new σ_old) := by
    rw [hupd_mid] at hupd_out
    dsimp only [LLBCSharp.State.update] at hupd_out
    cases hupd_out
    apply LLBCSharp.State.ext
    · intro k'
      rw [LLBCSharp.State.set_apply, substGStateExpandFanout_lookupIdent?]
      dsimp only [GState.substSymB, GState.lookupIdent?]
      rw [lookup_map_snd_top (GVal.substSymB σ_new σ_old) k' Ω_l.env]
      by_cases hk : k' = id
      · subst hk
        dsimp only [GState.lookupIdent?] at hid
        simp [hid, hsb_v₀]
      · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte,
          Ω_mid, applySubstSymBLoanFoldEF_lookupIdent?, Ω_c, substGStateExpandFanout_lookupIdent?,
          GState.lookupIdent?]
        cases hlk : Ω_l.env.lookup k' with
        | none => rfl
        | some w =>
          simp only [Option.map_some, Option.some.injEq]
          have hns_w := hother_ns k' w hk hlk
          have hw_sb := gval_substSymB_of_noSym_top σ_new σ_old w hns_w
          rw [hw_sb]
          apply foldValSubstLoanEF_of_containsLoan_false
          intro p _
          by_cases hcl : (substGValExpandPath loanOf symOf θ w).containsLoan (loanOf σ_old p) = true
          · rcases substGValExpandPath_containsLoan_imp loanOf symOf θ _ hcl with hw_l | ⟨σ₀, q, hw_s, heq⟩
            · have hc_l : Ω_l.containsLoan (loanOf σ_old p) = true := by
                simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
                exact Or.inl ⟨(k', w), mem_of_lookup_eq_some_top _ hlk, hw_l⟩
              rw [hflOld p] at hc_l; cases hc_l
            · have hσeq := (hinjL _ _ _ _ heq).1; subst hσeq
              rw [hns_w] at hw_s; cases hw_s
          · exact Bool.eq_false_iff.mpr hcl
    · have hfold_abs : ∀ (ps : List (List Bool)) (xs : List LLBCSharp.RegionAbs),
          ps.foldl (fun absList p => absList.map (LLBCSharp.RegionAbs.substLoan (loanOf σ_new p) (loanOf σ_old p))) xs =
            xs.map (fun Ac =>
              { Ac with
                vals := Ac.vals.map (fun v => foldValSubstLoanEF loanOf σ_new σ_old v ps),
                projs := Ac.projs.map (fun pr => ps.foldl (fun q p => q.substLoan (loanOf σ_new p) (loanOf σ_old p)) pr) }) := by
        intro ps
        induction ps with
        | nil =>
          intro xs
          simp [foldValSubstLoanEF]
        | cons p ps' ih =>
          intro xs
          dsimp only [List.foldl_cons] at ih ⊢
          rw [ih, List.map_map]
          apply List.map_congr_left
          intro Ac _
          cases Ac
          simp only [Function.comp_def, LLBCSharp.RegionAbs.substLoan, List.map_map,
            foldValSubstLoanEF, List.foldl_cons]
      dsimp only [LLBCSharp.State.set_abs, Ω_mid, Ω_c, substGStateExpandFanout, GState.substSymB]
      rw [applySubstSymBLoanFoldEF_abs, hfold_abs]
      let f : GRegionAbs → GRegionAbs := GRegionAbs.substSymB σ_new σ_old
      let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun Ac =>
        { Ac with
          vals := Ac.vals.map (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (refMutPathsEF [] τc)),
          projs := Ac.projs.map (fun pr => (refMutPathsEF [] τc).foldl
            (fun q p => q.substLoan (loanOf σ_new p) (loanOf σ_old p)) pr) }
      have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
          (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
          (f B).fanoutCount tps θ = B.fanoutCount tps θ := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [show Ω_l.abs.map (GRegionAbs.substSymB σ_new σ_old) = Ω_l.abs.map f from rfl,
        mkFanoutMeta_map_eq_self_top tps θ f hmeta Ω_l.abs]
      symm
      apply substGAbsListExpandFanoutAux_fold_top loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) f g Ω_l.abs
      · intro B hB
        dsimp only [substGRegionAbsExpandFanout?]
        have hEr : (f B).isErased tps θ = B.isErased tps θ := rfl
        have hFan : (f B).isFannedOut = B.isFannedOut := rfl
        have hReg : (f B).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
        rw [hEr, hFan, hReg]
        by_cases her : B.isErased tps θ
        · simp [her]
        · have herf : B.isErased tps θ = false := Bool.eq_false_iff.mpr her
          simp only [herf, Bool.false_eq_true, ↓reduceIte]
          have hvals : (B.vals.map (GVal.substSymB σ_new σ_old)).map (substGValExpandPath loanOf symOf θ) =
              (B.vals.map (substGValExpandPath loanOf symOf θ)).map
                (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (refMutPathsEF [] τc)) := by
            simp only [List.map_map, Function.comp_def]
            apply List.map_congr_left
            intro v hv
            have hns_v := habs_ns B hB v hv
            rw [gval_substSymB_of_noSym_top σ_new σ_old v hns_v]
            symm
            apply foldValSubstLoanEF_of_containsLoan_false
            intro p _
            by_cases hcl : (substGValExpandPath loanOf symOf θ v).containsLoan (loanOf σ_old p) = true
            · rcases substGValExpandPath_containsLoan_imp loanOf symOf θ _ hcl with hv_l | ⟨σ₀, q, hv_s, heq⟩
              · have hc_l : Ω_l.containsLoan (loanOf σ_old p) = true := by
                  simp only [GState.containsLoan, GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
                  exact Or.inr ⟨B, hB, Or.inl ⟨v, hv, hv_l⟩⟩
                rw [hflOld p] at hc_l; cases hc_l
              · have hσeq := (hinjL _ _ _ _ heq).1; subst hσeq
                rw [hns_v] at hv_s; cases hv_s
            · exact Bool.eq_false_iff.mpr hcl
          have hextra : ∀ cOpt,
              fanoutExtraValsExpandPath loanOf tps θ cOpt (B.projs.map (GAbsProj.substSymB σ_new σ_old)) =
                (fanoutExtraValsExpandPath loanOf tps θ cOpt B.projs).map
                  (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (refMutPathsEF [] τc)) := by
            intro cOpt
            dsimp only [fanoutExtraValsExpandPath]
            rw [List.flatMap_map]
            have hmap_fm : ∀ (l : List GAbsProj) (f₁ : GAbsProj → List LLBCSharp.Val) (h_m : LLBCSharp.Val → LLBCSharp.Val),
                (l.flatMap f₁).map h_m = l.flatMap (fun pr => (f₁ pr).map h_m) := by
              intro l f₁ h_m
              induction l <;> simp_all
            rw [hmap_fm]
            have hcongr : ∀ {l : List GAbsProj} {f₁ f₂ : GAbsProj → List LLBCSharp.Val},
                (∀ pr ∈ l, f₁ pr = f₂ pr) → l.flatMap f₁ = l.flatMap f₂ := by
              intro l f₁ f₂ hpr
              induction l with
              | nil => rfl
              | cons x xs ih =>
                simp only [List.flatMap_cons]
                rw [hpr x List.mem_cons_self, ih (fun y hy => hpr y (List.mem_cons_of_mem _ hy))]
            apply hcongr
            intro pr hpr
            by_cases hcs : pr.containsSym σ_old = true
            · obtain ⟨_, hpty, _⟩ := hprojsTy B hB pr hpr hcs
              cases pr with
              | projBorrows σ' τ' R =>
                dsimp only [GAbsProj.containsSym] at hcs
                have hσeq : σ' = σ_old := (beq_iff_eq.mp hcs).symm
                rcases hσeq with rfl
                dsimp only [GAbsProj.ty] at hpty
                rcases hpty with rfl
                dsimp only [GAbsProj.substSymB, beq_self_eq_true, ↓reduceIte]
                cases hcOpt : cOpt with
                | some c =>
                  dsimp only
                  split
                  · exact (expandSymProjBorrowsVals_foldLoan loanOf hinjL hne_σ (some c) [] τc).symm
                  · rfl
                | none =>
                  dsimp only
                  split
                  · exact (expandSymProjBorrowsVals_foldLoan loanOf hinjL hne_σ none [] τc).symm
                  · rfl
              | projLoans σ' τ' R =>
                dsimp only [GAbsProj.containsSym] at hcs
                have hσeq : σ' = σ_old := (beq_iff_eq.mp hcs).symm
                rcases hσeq with rfl
                dsimp only [GAbsProj.ty] at hpty
                rcases hpty with rfl
                dsimp only [GAbsProj.substSymB, beq_self_eq_true, ↓reduceIte]
                cases hcOpt : cOpt with
                | some c =>
                  dsimp only
                  split
                  · exact (expandSymProjLoansVals_foldLoan loanOf hinjL hne_σ (some c) [] τc).symm
                  · rfl
                | none =>
                  dsimp only
                  split
                  · exact (expandSymProjLoansVals_foldLoan loanOf hinjL hne_σ none [] τc).symm
                  · rfl
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp [GAbsProj.containsSym] at hcs
            · have hcs_f : pr.containsSym σ_old = false := Bool.eq_false_iff.mpr hcs
              have hkeep_v : ∀ vs : List LLBCSharp.Val,
                  (∀ v ∈ vs, ∀ p, v.containsLoan (loanOf σ_old p) = false) →
                  vs.map (fun v => foldValSubstLoanEF loanOf σ_new σ_old v (refMutPathsEF [] τc)) = vs := by
                intro vs hvs
                apply list_map_eq_self_of_top
                intro v hv
                exact foldValSubstLoanEF_of_containsLoan_false _ _ _ fun p _ => hvs v hv p
              cases pr with
              | projBorrows σ' τ' R =>
                dsimp only [GAbsProj.containsSym] at hcs_f
                have hne' : σ' ≠ σ_old := fun he => by simp [he] at hcs_f
                simp only [GAbsProj.substSymB, beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte]
                cases hcOpt : cOpt with
                | some c =>
                  by_cases hcond : ∃ a, a ∈ R ∧ c ∈ mapRegion tps θ a
                  · simp only [List.contains_iff_mem, List.mem_flatMap, hcond, ↓reduceIte]
                    symm; apply hkeep_v; intro v hv p
                    by_cases hcl : v.containsLoan (loanOf σ_old p) = true
                    · have hany : (expandSymProjBorrowsVals loanOf σ' (some c) [] (substGTySym θ τ')).any
                          (·.containsLoan (loanOf σ_old p)) = true := List.any_eq_true.mpr ⟨v, hv, hcl⟩
                      obtain ⟨_, heq⟩ := expandSymProjBorrowsVals_containsLoan_imp loanOf σ' (some c) _ [] _ hany
                      exact absurd (hinjL _ _ _ _ heq).1 hne'
                    · exact Bool.eq_false_iff.mpr hcl
                  · simp [hcond]
                | none =>
                  by_cases hcond : (R.flatMap (mapRegion tps θ)).isEmpty = true
                  · simp [hcond]
                  · simp only [hcond, Bool.not_false, ↓reduceIte]
                    symm; apply hkeep_v; intro v hv p
                    by_cases hcl : v.containsLoan (loanOf σ_old p) = true
                    · have hany : (expandSymProjBorrowsVals loanOf σ' none [] (substGTySym θ τ')).any
                          (·.containsLoan (loanOf σ_old p)) = true := List.any_eq_true.mpr ⟨v, hv, hcl⟩
                      obtain ⟨_, heq⟩ := expandSymProjBorrowsVals_containsLoan_imp loanOf σ' none _ [] _ hany
                      exact absurd (hinjL _ _ _ _ heq).1 hne'
                    · exact Bool.eq_false_iff.mpr hcl
              | projLoans σ' τ' R =>
                dsimp only [GAbsProj.containsSym] at hcs_f
                have hne' : σ' ≠ σ_old := fun he => by simp [he] at hcs_f
                simp only [GAbsProj.substSymB, beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte]
                cases hcOpt : cOpt with
                | some c =>
                  by_cases hcond : ∃ a, a ∈ R ∧ c ∈ mapRegion tps θ a
                  · simp only [List.contains_iff_mem, List.mem_flatMap, hcond, ↓reduceIte]
                    symm; apply hkeep_v; intro v hv p
                    by_cases hcl : v.containsLoan (loanOf σ_old p) = true
                    · have hany : (expandSymProjLoansVals loanOf σ' (some c) [] (substGTySym θ τ')).any
                          (·.containsLoan (loanOf σ_old p)) = true := List.any_eq_true.mpr ⟨v, hv, hcl⟩
                      obtain ⟨_, heq⟩ := expandSymProjLoansVals_containsLoan_imp loanOf σ' (some c) _ [] _ hany
                      exact absurd (hinjL _ _ _ _ heq).1 hne'
                    · exact Bool.eq_false_iff.mpr hcl
                  · simp [hcond]
                | none =>
                  by_cases hcond : (R.flatMap (mapRegion tps θ)).isEmpty = true
                  · simp [hcond]
                  · simp only [hcond, Bool.not_false, ↓reduceIte]
                    symm; apply hkeep_v; intro v hv p
                    by_cases hcl : v.containsLoan (loanOf σ_old p) = true
                    · have hany : (expandSymProjLoansVals loanOf σ' none [] (substGTySym θ τ')).any
                          (·.containsLoan (loanOf σ_old p)) = true := List.any_eq_true.mpr ⟨v, hv, hcl⟩
                      obtain ⟨_, heq⟩ := expandSymProjLoansVals_containsLoan_imp loanOf σ' none _ [] _ hany
                      exact absurd (hinjL _ _ _ _ heq).1 hne'
                    · exact Bool.eq_false_iff.mpr hcl
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
          have hprojs : ∀ cOpt,
              fanoutMappedProjsExpandPath tps θ cOpt (B.projs.map (GAbsProj.substSymB σ_new σ_old)) =
                (fanoutMappedProjsExpandPath tps θ cOpt B.projs).map
                  (fun pr => (refMutPathsEF [] τc).foldl
                    (fun q p => q.substLoan (loanOf σ_new p) (loanOf σ_old p)) pr) := by
            intro cOpt
            have hkeep_pr : ∀ ps : List LLBCSharp.AbsProj,
                (∀ pr_c ∈ ps, ∀ p, pr_c.containsLoan (loanOf σ_old p) = false) →
                ps.map (fun pr => (refMutPathsEF [] τc).foldl
                  (fun q p => q.substLoan (loanOf σ_new p) (loanOf σ_old p)) pr) = ps := by
              intro ps hps
              apply list_map_eq_self_of_top
              intro pr_c hpr_c
              have hfold_keep : ∀ qs : List (List Bool),
                  (∀ p ∈ qs, pr_c.containsLoan (loanOf σ_old p) = false) →
                  qs.foldl (fun q p => q.substLoan (loanOf σ_new p) (loanOf σ_old p)) pr_c = pr_c := by
                intro qs hqs
                induction qs generalizing pr_c with
                | nil => rfl
                | cons p qs' ih =>
                  dsimp only [List.foldl_cons]
                  have h1 : pr_c.substLoan (loanOf σ_new p) (loanOf σ_old p) = pr_c := by
                    have hcl := hqs p List.mem_cons_self
                    cases pr_c with
                    | projLoans _ _ _ | projBorrows _ _ _ => rfl
                    | pendingProjLoans ℓ _ _ | pendingProjBorrows ℓ _ _ =>
                      dsimp only [LLBCSharp.AbsProj.containsLoan] at hcl
                      have hne_l : (ℓ == loanOf σ_old p) = false := by
                        by_cases he : ℓ = loanOf σ_old p
                        · subst he; simp at hcl
                        · exact beq_false_of_ne he
                      simp [LLBCSharp.AbsProj.substLoan, hne_l]
                  rw [h1]
                  exact ih pr_c hpr_c (fun q hq => hqs q (List.mem_cons_of_mem _ hq))
              exact hfold_keep (refMutPathsEF [] τc) (fun p _ => hps pr_c hpr_c p)
            have hprojs_eq : fanoutMappedProjsExpandPath tps θ cOpt (B.projs.map (GAbsProj.substSymB σ_new σ_old)) =
                fanoutMappedProjsExpandPath tps θ cOpt B.projs := by
              dsimp only [fanoutMappedProjsExpandPath]
              rw [List.filterMap_map]
              have hfm_congr : ∀ {α' β' : Type} (l : List α') (f₁ f₂ : α' → Option β'),
                  (∀ x ∈ l, f₁ x = f₂ x) → l.filterMap f₁ = l.filterMap f₂ := by
                intro _ _ l f₁ f₂ hx
                induction l with
                | nil => rfl
                | cons a rest ih =>
                  simp only [List.filterMap_cons, hx a List.mem_cons_self]
                  cases f₂ a <;> simp [ih (fun b hb => hx b (List.mem_cons_of_mem _ hb))]
              apply hfm_congr
              intro pr hpr
              dsimp only [Function.comp_def]
              by_cases hcs : pr.containsSym σ_old = true
              · obtain ⟨_, hpty, _⟩ := hprojsTy B hB pr hpr hcs
                cases pr with
                | projBorrows σ' τ' R =>
                  dsimp only [GAbsProj.containsSym] at hcs
                  have hσeq : σ' = σ_old := (beq_iff_eq.mp hcs).symm
                  rcases hσeq with rfl; dsimp only [GAbsProj.ty] at hpty; rcases hpty with rfl
                  dsimp only [GAbsProj.substSymB, beq_self_eq_true, ↓reduceIte]
                  cases hcOpt : cOpt with
                  | some c =>
                    dsimp only
                    rw [hflat, Bool.and_true]
                    by_cases hcond : ∃ a, a ∈ R ∧ c ∈ mapRegion tps θ a
                    · simp [hcond]
                    · simp [hcond, substGAbsProjAt?]
                  | none =>
                    dsimp only
                    rw [hflat, Bool.and_true]
                    by_cases hcond : (!(R.flatMap (mapRegion tps θ)).isEmpty) = true
                    · simp [hcond]
                    · have hcf : (R.flatMap (mapRegion tps θ)).isEmpty = true := by
                        simpa using Bool.eq_false_iff.mpr hcond
                      have hcf' : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = true := by
                        rw [flatMap_mapRegionDedup_eraseDups_isEmpty, hcf]
                      simp [hcf, hcf', substGAbsProjDedup?]
                | projLoans σ' τ' R =>
                  dsimp only [GAbsProj.containsSym] at hcs
                  have hσeq : σ' = σ_old := (beq_iff_eq.mp hcs).symm
                  rcases hσeq with rfl; dsimp only [GAbsProj.ty] at hpty; rcases hpty with rfl
                  dsimp only [GAbsProj.substSymB, beq_self_eq_true, ↓reduceIte]
                  cases hcOpt : cOpt with
                  | some c =>
                    dsimp only
                    rw [hflat, Bool.and_true]
                    by_cases hcond : ∃ a, a ∈ R ∧ c ∈ mapRegion tps θ a
                    · simp [hcond]
                    · simp [hcond, substGAbsProjAt?]
                  | none =>
                    dsimp only
                    rw [hflat, Bool.and_true]
                    by_cases hcond : (!(R.flatMap (mapRegion tps θ)).isEmpty) = true
                    · simp [hcond]
                    · have hcf : (R.flatMap (mapRegion tps θ)).isEmpty = true := by
                        simpa using Bool.eq_false_iff.mpr hcond
                      have hcf' : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = true := by
                        rw [flatMap_mapRegionDedup_eraseDups_isEmpty, hcf]
                      simp [hcf, hcf', substGAbsProjDedup?]
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [GAbsProj.containsSym] at hcs
              · have hcs_f : pr.containsSym σ_old = false := Bool.eq_false_iff.mpr hcs
                cases pr with
                | projBorrows σ' τ' R =>
                  dsimp only [GAbsProj.containsSym] at hcs_f
                  have hne' : σ' ≠ σ_old := fun he => by simp [he] at hcs_f
                  simp only [GAbsProj.substSymB, beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte]
                | projLoans σ' τ' R =>
                  dsimp only [GAbsProj.containsSym] at hcs_f
                  have hne' : σ' ≠ σ_old := fun he => by simp [he] at hcs_f
                  simp only [GAbsProj.substSymB, beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte]
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
            rw [hprojs_eq]
            symm
            apply hkeep_pr
            intro pr_c hpr_c p
            dsimp only [fanoutMappedProjsExpandPath] at hpr_c
            rw [List.mem_filterMap] at hpr_c
            obtain ⟨pr, hpr, hmap⟩ := hpr_c
            cases pr with
            | projBorrows _ τp Rp | projLoans _ τp Rp =>
              dsimp only at hmap
              cases hcOpt : cOpt with
              | none =>
                simp only [hcOpt] at hmap
                by_cases hnone : (!(Rp.flatMap (mapRegion tps θ)).isEmpty && flatTvarShapeOkExpandFanout (substGTySym θ τp)) = true
                · rw [hnone] at hmap; cases hmap
                · simp only [hnone, Bool.false_eq_true, ↓reduceIte, substGAbsProjDedup?] at hmap
                  split at hmap <;> cases hmap <;> rfl
              | some c =>
                simp only [hcOpt] at hmap
                by_cases hnone : ((Rp.flatMap (mapRegion tps θ)).contains c && flatTvarShapeOkExpandFanout (substGTySym θ τp)) = true
                · rw [hnone] at hmap; cases hmap
                · simp only [hnone, Bool.false_eq_true, ↓reduceIte, substGAbsProjAt?] at hmap
                  split at hmap <;> cases hmap <;> rfl
            | pendingProjLoans ℓ _ _ | pendingProjBorrows ℓ _ _ =>
              have hℓ_ne : ℓ ≠ loanOf σ_old p := fun he => by
                have hc_l : Ω_l.containsLoan (loanOf σ_old p) = true := by
                  simp only [GState.containsLoan, GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
                  exact Or.inr ⟨B, hB, Or.inr ⟨_, hpr, by simp [GAbsProj.containsLoan, he]⟩⟩
                rw [hflOld p] at hc_l; cases hc_l
              cases hcOpt : cOpt <;> simp only [hcOpt] at hmap
              · dsimp only [substGAbsProjDedup?] at hmap
                split at hmap <;> cases hmap <;>
                  simp [LLBCSharp.AbsProj.containsLoan, Ne.symm hℓ_ne]
              · dsimp only [substGAbsProjAt?] at hmap
                split at hmap <;> cases hmap <;>
                  simp [LLBCSharp.AbsProj.containsLoan, Ne.symm hℓ_ne]
          cases hf : B.isFannedOut
          · simp only [Bool.false_eq_true, ↓reduceIte, List.map_singleton]
            dsimp only [f, g, substGRegionAbsOneExpandPath, GRegionAbs.substSymB]
            simp only [List.map_append, hvals, hextra none, hprojs none]
            rfl
          · simp only [↓reduceIte, List.map_map]
            apply List.map_congr_left
            intro c _
            dsimp only [Function.comp_def, f, g, substGRegionAbsOneExpandPath, GRegionAbs.substSymB]
            cases hz : c.2 == 0
            · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, hextra (some c.1), hprojs (some c.1)]
              rfl
            · simp only [↓reduceIte, List.map_append, hvals, hextra (some c.1), hprojs (some c.1)]
              rfl
      · intro _ _ _ _; rfl
  rw [← hΩ_out_eq]
  exact .trans hstep1 hrel_sym

theorem stateRelGen_subst_expandFanout {E : Effect} {R : Type}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {Ω_l Ω_r : GState} (d : StateRelGen tps Ω_l Ω_r),
      d.validTopExpandFanout loanOf symOf tps fnRegs θ →
      ErasedAbsEmptyVals tps θ Ω_l →
      (∀ aid, Ω_l.UniqueAbsAt aid) →
      ∀ (k_r : LLBCSharp.ContITree E R),
        LLBCSharp.StateRelITree
          (substGStateExpandFanout loanOf symOf tps θ Ω_l)
          (substGStateExpandFanout loanOf symOf tps θ Ω_r)
          k_r (synthStateRelGenITreeExpandFanout loanOf symOf tps θ d k_r)
  | _, _, .refl _, _, _, _, k_r => .refl _ k_r
  | _, _, .trans h₀₁ h₁₂, htop, her, huniq, k_r => by
    rcases htop with ⟨hnm, hvalid, hnn⟩
    unfold StateRelGen.validToAbsNonNestedExpandFanout at hnn
    exact .trans
      (stateRelGen_subst_expandFanout loanOf symOf hval himp_uniq
        h₀₁ ⟨hnm.1, hvalid.1, hnn.1⟩ her huniq
        (synthStateRelGenITreeExpandFanout loanOf symOf tps θ h₁₂ k_r))
      (stateRelGen_subst_expandFanout loanOf symOf hval himp_uniq
        h₁₂ ⟨hnm.2, hvalid.2, hnn.2⟩
        (stateRelGen_erasedAbsEmptyVals_ef h₀₁ hnm.1 huniq her)
        (stateRelGen_uniqueAbsAt_ef h₀₁ hnm.1 huniq) k_r)
  | Ω_l, _, .toSymbolic (h := h) (v := v) (σ := σ) (τ := τ)
      hlook hnotInAbs hplain hfresh hupd _ hty huniq, htop, her, _, k_r => by
    dsimp only [synthStateRelGenITreeExpandFanout, StateRelGen.validTopExpandFanout,
      StateRelGen.validForConcreteExpandFanout] at htop ⊢
    rcases htop with ⟨_, hvalid, _⟩
    have hclean := lookupHole?_some_isRootedClean hlook
    have hlook_c := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her huniq hlook
    have hplain_c := substGValExpandPath_isPlainVal_of_isPlain loanOf symOf hval hplain
    have hfresh_c := substGStateExpandFanout_freshSym loanOf symOf tps θ hvalid hfresh
    have hupd_c := substGStateExpandFanout_updateHole? loanOf symOf tps θ her huniq hupd
    have hna_c : (substGHoleFanout h).insideAbs = false :=
      (substGHoleFanout_insideAbs hclean).trans hnotInAbs
    have hno_c : (substGValExpandPath loanOf symOf θ v).hasOuterLoan = false :=
      isPlainVal_hasOuterLoan_false_top hplain_c
    have he := holeOrValITree_holeOrFallback_ef (E := E) hlook_c hna_c hno_c
    have hty_c : (substGValExpandPath loanOf symOf θ v).ty = substGTySym θ τ := by
      rw [← hty]; exact substGValExpandPath_ty_of_isPlain loanOf symOf θ hplain
    have hsize_c : (substGValExpandPath loanOf symOf θ v).sizeof = (substGTySym θ τ).sizeof := by
      rw [substGValExpandPath_sizeof, hty]
    have huniq_c := substGStateExpandFanout_uniqueAbsIn loanOf symOf tps θ hclean huniq
    exact .toSymbolic hlook_c hplain_c hfresh_c hupd_c he hsize_c hty_c huniq_c
  | Ω_l, _, .moveValue (h := h) (v := v) (u := u) (τ := τ) (Ω₁ := Ω₁)
      hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty, _, her, _, k_r => by
    dsimp only [synthStateRelGenITreeExpandFanout]
    have huniq_h := GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs
    have hlook_c := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her huniq_h hlook
    have hnoOuter_c : (substGValExpandPath loanOf symOf θ v).hasOuterLoan = false := by
      rw [substGValExpandPath_hasOuterLoan]; exact hnoOuter
    have hclean := lookupHole?_some_isRootedClean hlook
    have hnotInBor_c := (substGHoleFanout_insideBorrowedValue hclean).trans hnotInBor
    have hnotInAbs_c := (substGHoleFanout_insideAbs hclean).trans hnotInAbs
    have hupd_c := substGStateExpandFanout_updateHole? loanOf symOf tps θ her huniq_h hupd
    have hfresh_c : (substGStateExpandFanout loanOf symOf tps θ Ω₁).get? (.unnamed u) = none := by
      rw [substGStateExpandFanout_lookupIdent?]; simp [hfresh]
    have he := holeOrValITree_holeOrFallback_ef (E := E) hlook_c hnotInAbs_c hnoOuter_c
    have hsize_c : (substGValExpandPath loanOf symOf θ v).sizeof = (substGTySym θ τ).sizeof :=
      substGValExpandPath_sizeof_of_sizeEq loanOf symOf θ (sizeEqBool_sound hsize)
    have hnotBot_c : (substGValExpandPath loanOf symOf θ v).isBot = false := by
      rw [substGValExpandPath_isBot]; exact hnotBot
    have hty_c : LLBCSharp.EqUpToRegions
        (LLBCSharp.stateValTy (substGStateExpandFanout loanOf symOf tps θ Ω_l)
          (substGValExpandPath loanOf symOf θ v)) (substGTySym θ τ) := by
      rw [LLBCSharp.stateValTy_eq, LLBCSharp.eqUpToRegions_eraseRegions_left_iff]
      exact .trans (substGValExpandPath_ty loanOf symOf θ v)
        (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ)
    have hstep := LLBCSharp.StateRelITree.moveValue (k_r := k_r) hlook_c hnoOuter_c hnotInBor_c hnotInAbs_c
      hupd_c hfresh_c he hsize_c hnotBot_c hty_c
    rw [← substGStateExpandFanout_setIdent] at hstep
    exact hstep
  | Ω_l, _, .toAbs (u := u) (v := v) (As := As) hlook htoAbs hnodup hfresh, htop, _, _, k_r => by
    dsimp only [synthStateRelGenITreeExpandFanout, StateRelGen.validTopExpandFanout,
      StateRelGen.validForConcreteExpandFanout, StateRelGen.validToAbsNonNestedExpandFanout] at htop ⊢
    rcases htop with ⟨_, ⟨hnoSymB, hallNotEr, hnoEdge⟩, hnn⟩
    have hlook_c : (substGStateExpandFanout loanOf symOf tps θ Ω_l).get? (.unnamed u) =
        some (substGValExpandPath loanOf symOf θ v) := by
      rw [substGStateExpandFanout_lookupIdent?]; simp [hlook]
    have htoAbs_c := toAbsGen_toITree_noSymB_ef loanOf symOf hval
      (fun ρ => match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub)
      htoAbs hnoSymB hallNotEr k_r
    have hnodup_c : ((As.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ [])).map
        LLBCSharp.RegionAbs.absId).Nodup := by
      have hflat : ∀ A ∈ As, (substGRegionAbsExpandFanout? loanOf symOf tps θ [] A).map
          LLBCSharp.RegionAbs.absId = A.fanoutIds tps θ :=
        fun A _ => substGRegionAbsExpandFanout?_map_absId loanOf symOf tps θ [] A
      have hsub : ∀ xs : List GRegionAbs, (xs.map GRegionAbs.absId).Nodup →
          (∀ A ∈ xs, (substGRegionAbsExpandFanout? loanOf symOf tps θ [] A).map
            LLBCSharp.RegionAbs.absId = A.fanoutIds tps θ) →
          ((xs.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ [])).map
            LLBCSharp.RegionAbs.absId).Nodup := by
        intro xs
        induction xs with
        | nil => intro _ _; simp
        | cons A As ih =>
          intro hnd hfl
          simp only [List.map_cons, List.nodup_cons] at hnd
          simp only [List.flatMap_cons, List.map_append, List.nodup_append,
            hfl A List.mem_cons_self]
          refine ⟨fanoutIds_nodup tps θ A, ih hnd.2 (fun B hB => hfl B (List.mem_cons_of_mem _ hB)), ?_⟩
          intro a ha b hb heq
          rw [mem_fanoutIds_iff] at ha
          rw [List.mem_map] at hb
          obtain ⟨j₁, _, rfl⟩ := ha
          obtain ⟨Bc, hBc, rfl⟩ := hb
          rw [List.mem_flatMap] at hBc
          obtain ⟨B, hB, hBc⟩ := hBc
          obtain ⟨j₂, _, hBid⟩ := mem_substGRegionAbsExpandFanout?_absId loanOf symOf hBc
          have ha_eq := (fanoutAbsId_inj (heq.trans hBid)).1
          exact hnd.1 (ha_eq ▸ List.mem_map_of_mem hB)
      exact hsub As hnodup hflat
    have hfresh_c : ∀ Ac ∈ As.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ []),
        (substGStateExpandFanout loanOf symOf tps θ Ω_l).FreshAbsId Ac.absId := by
      intro Ac hAc
      rw [List.mem_flatMap] at hAc
      obtain ⟨A, hA, hAc⟩ := hAc
      obtain ⟨idx, _, hAid⟩ := mem_substGRegionAbsExpandFanout?_absId loanOf symOf hAc
      rw [hAid]
      exact substGStateExpandFanout_freshAbsId loanOf symOf tps θ (hfresh A hA) idx
    have hnoSelf := toAbsGen_noSymB_props_top htoAbs hnoSymB
    have hpush := substGStateExpandFanout_pushAbsList loanOf symOf tps θ
      (Ω := Ω_l.eraseIdent (.unnamed u)) (As := As) hnoSelf hnoEdge
    rw [substGStateExpandFanout_eraseIdent] at hpush
    rw [hpush]
    exact .toAbs hlook_c htoAbs_c hnodup_c hfresh_c
      (toAbsITree_noNestedMutSlots_of_val_top htoAbs_c hnn)
  | Ω_l, _, .toAbsSymB (u := u) (σ := σ) (τ := τ) (absId := absId) (regions := regions)
      hlook hfresh hreg hflat hforget hregs _hnoStaticReg hnoStaticTy, htop, _, huniq, k_r => by
    dsimp only [synthStateRelGenITreeExpandFanout, StateRelGen.validTopExpandFanout,
      StateRelGen.validForConcreteExpandFanout] at htop ⊢
    rcases htop with ⟨_, ⟨hnoEdge, hfalse_r, htrue_r⟩, _⟩
    have hlook_c : (substGStateExpandFanout loanOf symOf tps θ Ω_l).get? (.unnamed u) =
        some (substGValExpandPath loanOf symOf θ (.symB σ τ)) := by
      rw [substGStateExpandFanout_lookupIdent?]; simp [hlook]
    let A : GRegionAbs :=
      { absId := absId, regions := regions, isImplicit := true,
        projs := regions.map (fun r => .projBorrows σ τ [r]) }
    have hpush := substGStateExpandFanout_pushAbsList loanOf symOf tps θ
      (Ω := Ω_l.eraseIdent (.unnamed u)) (As := [A])
      (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨rfl, rfl, rfl⟩)
      (fun B hB C hC => by simp only [List.mem_singleton] at hB; subst hB; exact hnoEdge C hC)
    rw [substGStateExpandFanout_eraseIdent, List.flatMap_singleton] at hpush
    change substGStateExpandFanout loanOf symOf tps θ ((Ω_l.eraseIdent (.unnamed u)).pushAbs A) = _ at hpush
    cases hb : (substGTySym θ τ).hasBorrows
    · simp only [↓reduceIte]
      have hr_nil := hfalse_r hb
      have hAer : A.isErased tps θ = true := by
        simp [A, GRegionAbs.isErased, hr_nil]
      have hsub_nil : substGRegionAbsExpandFanout? loanOf symOf tps θ [] A = [] := by
        simp [substGRegionAbsExpandFanout?, hAer]
      rw [hsub_nil] at hpush
      rw [hpush]
      have hnoL : (substGValExpandPath loanOf symOf θ (.symB σ τ)).hasNoLoansOrBorrows = true := by
        dsimp only [substGValExpandPath]
        exact expandSymBVal_hasNoLoansOrBorrows_of_false_top loanOf symOf σ [] _ hb
      exact .toAbs hlook_c (.empty hnoL) .nil (fun _ h => by cases h) (fun _ h => by cases h)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨⟨r, rfl⟩, hok, hne_r, hmap_r⟩ := htrue_r hb
      have hmap_r' : mapRegion tps θ r = tyRefMutRegionsEF (substGTySym θ τ) := by
        simpa using hmap_r
      have hns : (substGTySym θ τ).containsRegion LLBCSharp.staticRegion = false := by
        rcases hnoStaticTy with hmc | ⟨tp, htp, rfl⟩
        · exact substGTySym_containsStatic_false_of_tp tps θ
            (fun tp htp => (hval tp htp).2.2.2.2.2.2.2.2.1)
            (fun _ htp _ => hval.not_containsStatic htp) τ hmc
        · exact hval.not_containsStatic htp
      have hstep := expandSymBVal_toAbs_grouped_itree loanOf symOf tps θ
        hlook hfresh huniq hnoEdge hok hns hne_r hmap_r' k_r
      dsimp only [A] at hpush ⊢
      rw [List.map_singleton] at hpush ⊢
      rw [hpush]
      exact hstep
  | Ω_l, _, .substSymBAt h σ_new σ_old τ hlook hnotInAbs hfresh hunique hprojsTy _,
      htop, her, _, k_r => by
    dsimp only [synthStateRelGenITreeExpandFanout, StateRelGen.validTopExpandFanout,
      StateRelGen.validForConcreteExpandFanout] at htop ⊢
    rcases htop with ⟨_, hvalid, _⟩
    rcases hvalid with ⟨hbor, hreg0, hnpair, hfreshSym⟩ |
        ⟨hflat, hinjL, hinjS, hflOld, hflNew, hfsOld, hfsNew, hneSymNew, hfold⟩
    · have hclean := lookupHole?_some_isRootedClean hlook
      have huniq_h := GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs
      have hlook_c := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her huniq_h hlook
      have hsym_eq : substGValExpandPath loanOf symOf θ (.symB σ_old τ) = .sym σ_old (substGTySym θ τ) := by
        dsimp only [substGValExpandPath]
        cases htc : substGTySym θ τ with
        | pair _ _ => rw [htc] at hnpair; exact False.elim hnpair
        | refMut _ _ => rw [htc] at hbor; simp [LLBCSharp.Ty.hasBorrows] at hbor
        | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | unsafeCell _ | adt _ =>
          rw [htc] at hbor; simp [expandSymBVal, hbor]
      rw [hsym_eq] at hlook_c
      obtain ⟨Ω_c', hupd_c, _⟩ := LLBCSharp.State.update_lookup_self hlook_c (.sym σ_new (substGTySym θ τ))
      have hsub_eq := state_substSymB_toSymbolic_ef loanOf symOf himp_uniq (σ_new := σ_new)
        her hlook hnotInAbs hunique hprojsTy hbor hreg0 hnpair
      dsimp only at hsub_eq
      rw [hupd_c, Option.getD_some] at hsub_eq
      rw [hsub_eq]
      have hna_c : (substGHoleFanout h).insideAbs = false :=
        (substGHoleFanout_insideAbs hclean).trans hnotInAbs
      have huniq_c := substGStateExpandFanout_uniqueAbsIn loanOf symOf tps θ hclean huniq_h
      have hfresh_c := substGStateExpandFanout_freshSym loanOf symOf tps θ hfreshSym hfresh
      have href_nil : refMutPathsEF [] (substGTySym θ τ) = [] := by
        cases htc : substGTySym θ τ with
        | pair _ _ => rw [htc] at hnpair; exact False.elim hnpair
        | refMut _ _ => rw [htc] at hbor; simp [LLBCSharp.Ty.hasBorrows] at hbor
        | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | unsafeCell _ | adt _ => rfl
      have hk_eq : synthSubstSymBToSymITreeEF loanOf symOf σ_new σ_old
          (applySubstSymBLoanFoldEF loanOf σ_new σ_old (substGStateExpandFanout loanOf symOf tps θ Ω_l)
            (refMutPathsEF [] (substGTySym θ τ)))
          (substGHoleFanout h) [] (substGTySym θ τ) k_r =
          fun ρ => ITree.bind
            (holeOrFallbackReaderITreeEF (substGStateExpandFanout loanOf symOf tps θ Ω_l)
              (substGHoleFanout h) (.sym σ_old (substGTySym θ τ)) ρ)
            (fun dv => k_r (ρ.setVar (.sym σ_new) dv)) := by
        rw [href_nil]
        dsimp only [applySubstSymBLoanFoldEF]
        cases htc : substGTySym θ τ with
        | pair _ _ => rw [htc] at hnpair; exact False.elim hnpair
        | refMut _ _ => rw [htc] at hbor; simp [LLBCSharp.Ty.hasBorrows] at hbor
        | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | unsafeCell _ | adt _ => rfl
      rw [hk_eq]
      exact .toSymbolic hlook_c rfl hfresh_c hupd_c
        (holeOrValITree_holeOrFallback_ef hlook_c hna_c rfl) rfl rfl huniq_c
    · exact substSymBAt_path_sound_top loanOf symOf hlook hnotInAbs hfresh hunique hprojsTy
        hflat hinjL hinjS hflOld hflNew hfsOld hfsNew hneSymNew hfold k_r
  | Ω_l, _, .substLoan ℓ_new ℓ_old hfresh hvalid_l, htop, _, _, k_r => by
    dsimp only [synthStateRelGenITreeExpandFanout, StateRelGen.validTopExpandFanout,
      StateRelGen.validForConcreteExpandFanout] at htop ⊢
    rcases htop with ⟨_, ⟨hfresh_l, hne_old, hvalid_c⟩, _⟩
    have hfresh_c := substGStateExpandFanout_freshLoan loanOf symOf tps θ hfresh_l hfresh
    have hstep := LLBCSharp.StateRelITree.substLoan (E := E) (R := R) hfresh_c hvalid_c (k_r := k_r)
    rw [← substGStateExpandFanout_substLoan loanOf symOf tps θ Ω_l ℓ_new ℓ_old hne_old] at hstep
    exact hstep
  | Ω_l, _, .reborrowMutBorrow (h := h) (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (v := v) (τ := τ) (u := u) (Ω₁ := Ω₁)
      hlook hfreshLoan hupd hfreshAnon hsize hty huniq hnotInShr hnotInAbs,
      htop, her, _, k_r => by
    dsimp only [synthStateRelGenITreeExpandFanout, StateRelGen.validTopExpandFanout,
      StateRelGen.validForConcreteExpandFanout] at htop ⊢
    rcases htop with ⟨_, hvalid, _⟩
    have hclean := lookupHole?_some_isRootedClean hlook
    have hna_c : (substGHoleFanout h).insideAbs = false := by
      simpa [substGHoleFanout_insideAbs hclean] using hnotInAbs
    have hns_c : (substGHoleFanout h).insideSharedValue = false := by
      simpa [substGHoleFanout_insideSharedValue hclean] using hnotInShr
    have hlook_c := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her huniq hlook
    dsimp only [substGValExpandPath] at hlook_c
    have hfreshLoan_c := substGStateExpandFanout_freshLoan loanOf symOf tps θ hvalid hfreshLoan
    have hupd_c := substGStateExpandFanout_updateHole? loanOf symOf tps θ her huniq hupd
    dsimp only [substGValExpandPath] at hupd_c
    have hfreshAnon_c : (substGStateExpandFanout loanOf symOf tps θ Ω₁).get? (.unnamed u) = none := by
      rw [substGStateExpandFanout_lookupIdent?]; simp [hfreshAnon]
    obtain ⟨f_v, hf_v⟩ := holeToITreeState_borrowMut_top (E := E) _ hlook_c hna_c
    have he : LLBCSharp.HoleOrValITree (E := E)
        (substGStateExpandFanout loanOf symOf tps θ Ω_l) (substGHoleFanout h)
        (substGValExpandPath loanOf symOf θ v)
        (holeOrFallbackReaderITreeEF (substGStateExpandFanout loanOf symOf tps θ Ω_l)
          (substGHoleFanout h) (substGValExpandPath loanOf symOf θ v)) := by
      dsimp only [holeOrFallbackReaderITreeEF]; rw [hf_v]; exact .someHole hf_v
    have hsz_c : (substGValExpandPath loanOf symOf θ v).sizeof = (substGTySym θ τ).sizeof :=
      substGValExpandPath_sizeof_of_sizeEq loanOf symOf θ (sizeEqBool_sound hsize)
    have huniq_c := substGStateExpandFanout_uniqueAbsIn loanOf symOf tps θ hclean huniq
    have hty_c : LLBCSharp.EqUpToRegions
        (LLBCSharp.stateValTy (substGStateExpandFanout loanOf symOf tps θ Ω_l)
          (substGValExpandPath loanOf symOf θ v)) (substGTySym θ τ) := by
      rw [LLBCSharp.stateValTy_eq, LLBCSharp.eqUpToRegions_eraseRegions_left_iff]
      exact .trans (substGValExpandPath_ty loanOf symOf θ v)
        (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ)
    rw [substGStateExpandFanout_setIdent]
    exact .reborrowMutBorrow hlook_c hfreshLoan_c hupd_c hfreshAnon_c he hsz_c huniq_c hty_c hns_c hna_c
  | _, _, .mergeAbs .., htop, _, _, _ => False.elim htop.1
  | _, _, .mergeAbsWaits .., htop, _, _, _ => False.elim htop.1
  | _, _, .mergeParentChildWaits .., htop, _, _, _ => False.elim htop.1
  | Ω_l, _, .absPerm (A := A) (vals' := vals') hA hperm huniq, _, _, _, k_r => by
    dsimp only [synthStateRelGenITreeExpandFanout]
    by_cases herA : A.isErased tps θ
    · have hfind_none := substGStateExpandFanout_findAbs?_of_erased loanOf symOf tps θ huniq hA herA 0
      rw [hfind_none]
      have hupd_eq := substGStateExpandFanout_mapAbs_erased_top loanOf symOf tps θ hA huniq herA
        (fun B => if (B.absId == A.absId) = true then { B with vals := vals' } else B)
        (fun B => by split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun B _ hne => by simp [beq_false_of_ne hne])
      dsimp only [GState.updateAbsVals]
      rw [hupd_eq]
      exact .refl _ k_r
    · have herAf : A.isErased tps θ = false := Bool.eq_false_iff.mpr herA
      obtain ⟨Ac, hfind, hupd_eq⟩ :=
        substGStateExpandFanout_updateAbsVals loanOf symOf tps θ hA huniq herAf vals'
      obtain ⟨Ac', hfind', _, extra, hAc'_vals⟩ :=
        substGRegionAbsExpandFanout?_zero_of_not_erased loanOf symOf tps θ hA huniq herAf
      rw [hfind] at hfind'
      cases Option.some.inj hfind'
      have hAc_id : Ac.absId = fanoutAbsId A.absId 0 :=
        beq_iff_eq.mp (List.find?_some (p := fun X : LLBCSharp.RegionAbs => X.absId == fanoutAbsId A.absId 0) hfind)
      rw [hfind, hupd_eq]
      have hperm_c : Ac.vals.Perm (vals'.map (substGValExpandPath loanOf symOf θ) ++
          Ac.vals.drop (A.vals.map (substGValExpandPath loanOf symOf θ)).length) := by
        rw [hAc'_vals, List.length_map, List.drop_left' (List.length_map _)]
        exact List.Perm.append (List.Perm.map _ hperm) (.refl _)
      have huniq_c := substGStateExpandFanout_uniqueAbsAt_fanout loanOf symOf tps θ huniq 0
      have hstep := LLBCSharp.StateRelITree.absPerm (E := E) (R := R)
        (by rw [hAc_id]; exact hfind) hperm_c (by rw [hAc_id]; exact huniq_c) (k_r := k_r)
      simpa [hAc_id] using hstep
  | Ω_l, _, .absPermProjs (A := A) (projs' := projs') hA hperm hpendNodup huniq, htop, _, _, k_r => by
    dsimp only [synthStateRelGenITreeExpandFanout, StateRelGen.validTopExpandFanout,
      StateRelGen.validForConcreteExpandFanout] at htop ⊢
    rcases htop with ⟨_, hvalid, _⟩
    by_cases herA : A.isErased tps θ
    · simp only [herA, ↓reduceIte]
      have hupd_eq := substGStateExpandFanout_mapAbs_erased_top loanOf symOf tps θ hA huniq herA
        (fun B => if (B.absId == A.absId) = true then { B with projs := projs' } else B)
        (fun B => by split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun B _ hne => by simp [beq_false_of_ne hne])
      dsimp only [GState.updateAbsProjs]
      rw [hupd_eq]
      exact .refl _ k_r
    · have herAf : A.isErased tps θ = false := Bool.eq_false_iff.mpr herA
      simp only [herAf, Bool.false_eq_true, ↓reduceIte]
      rw [substGStateExpandFanout_updateAbsProjs_of_not_erased loanOf symOf tps θ hA huniq herAf]
      have hpos : 0 < A.fanoutCount tps θ := GRegionAbs.fanoutCount_pos_of_not_erased herAf
      have hfind0 := substGStateExpandFanout_findAbs?_of_not_erased loanOf symOf tps θ hA huniq herAf hpos
      cases hfan : A.isFannedOut
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hregs_eq : substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) A =
            [substGRegionAbsOneExpandPath loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) A 0
              (A.fanoutRegions tps θ) none] := by
          simp [substGRegionAbsExpandFanout?, herAf, hfan]
        rw [hregs_eq] at hfind0
        dsimp only [List.getElem?_cons_zero] at hfind0
        let Ac := substGRegionAbsOneExpandPath loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) A 0
          (A.fanoutRegions tps θ) none
        change (substGStateExpandFanout loanOf symOf tps θ Ω_l).findAbs? (fanoutAbsId A.absId 0) = some Ac at hfind0
        have hAc_id : Ac.absId = fanoutAbsId A.absId 0 := rfl
        have huniq0 := substGStateExpandFanout_uniqueAbsAt_fanout loanOf symOf tps θ huniq 0
        have hperm_extra : (fanoutExtraValsExpandPath loanOf tps θ none A.projs).Perm
            (fanoutExtraValsExpandPath loanOf tps θ none projs') :=
          list_perm_flatMap_ef _ hperm
        have hperm_vals : Ac.vals.Perm (A.vals.map (substGValExpandPath loanOf symOf θ) ++
            fanoutExtraValsExpandPath loanOf tps θ none projs') := by
          dsimp only [Ac, substGRegionAbsOneExpandPath]
          exact List.Perm.append (.refl _) hperm_extra
        have hperm_projs : Ac.projs.Perm (fanoutMappedProjsExpandPath tps θ none projs') := by
          dsimp only [Ac, substGRegionAbsOneExpandPath, fanoutMappedProjsExpandPath]
          exact List.Perm.filterMap _ hperm
        obtain ⟨hpl_nd, hpb_nd⟩ := hvalid 0 Ac hfind0
        let newVals := A.vals.map (substGValExpandPath loanOf symOf θ) ++
          fanoutExtraValsExpandPath loanOf tps θ none projs'
        let newProjs := fanoutMappedProjsExpandPath tps θ none projs'
        have hstep1 := LLBCSharp.StateRelITree.absPerm (E := E) (R := R)
          (by rw [hAc_id]; exact hfind0) hperm_vals (by rw [hAc_id]; exact huniq0)
          (k_r := LLBCSharp.synthesizeAbsPermProjsITree { Ac with vals := newVals } newProjs k_r)
        have hfind_ac : (substGStateExpandFanout loanOf symOf tps θ Ω_l).findAbs? Ac.absId = some Ac := by
          rw [hAc_id]; exact hfind0
        have hS₁_find := LLBCSharp.State.findAbs?_updateAbsVals_self (vals' := newVals) hfind_ac
        have huniq_mid : ((substGStateExpandFanout loanOf symOf tps θ Ω_l).updateAbsVals (fanoutAbsId A.absId 0) newVals).UniqueAbsAt
            (fanoutAbsId A.absId 0) := by
          dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.updateAbsVals] at huniq0 ⊢
          rw [List.countP_map]
          have hpr : ((fun B : LLBCSharp.RegionAbs => B.absId == fanoutAbsId A.absId 0) ∘
              (fun B => if (B.absId == fanoutAbsId A.absId 0) = true then { B with vals := newVals } else B)) =
              (fun B => B.absId == fanoutAbsId A.absId 0) := by
            funext B; dsimp only [Function.comp_def]; split <;> rfl
          rw [hpr]; exact huniq0
        have hstep2 := LLBCSharp.StateRelITree.absPermProjs (E := E) (R := R)
          (Ω_l := (substGStateExpandFanout loanOf symOf tps θ Ω_l).updateAbsVals (fanoutAbsId A.absId 0) newVals)
          (A := { Ac with vals := newVals }) (projs' := newProjs)
          (hA := hS₁_find)
          (hperm := by simpa using hperm_projs)
          (hpendNodup := ⟨hpl_nd, hpb_nd⟩)
          (huniq := by dsimp only; rw [hAc_id]; exact huniq_mid)
          (k_r := k_r)
        rw [hfind0]
        exact .trans (by simpa [hAc_id] using hstep1) (by simpa [hAc_id] using hstep2)
      · simp only [↓reduceIte]
        have hnd_ps : ((A.fanoutRegions tps θ).zipIdx.map Prod.snd).Nodup := by
          rw [map_snd_zipIdx_top]
          exact nodup_map_inj_top (fun _ _ h => by omega) List.nodup_range
        refine foldl_updateAbsProjs_expandFanout loanOf symOf tps θ A.absId
          (A.vals.map (substGValExpandPath loanOf symOf θ)) A.projs projs' hperm
          (A.fanoutRegions tps θ).zipIdx (substGStateExpandFanout loanOf symOf tps θ Ω_l) k_r hnd_ps ?_ ?_
        · intro ⟨c, idx⟩ hp
          have hmem_range : idx < (A.fanoutRegions tps θ).length := by
            have := List.mem_zipIdx hp; omega
          have hidx_fc : idx < A.fanoutCount tps θ := by
            dsimp only [GRegionAbs.fanoutCount]; rw [herAf, hfan]; simpa using hmem_range
          have hfind_idx := substGStateExpandFanout_findAbs?_of_not_erased loanOf symOf tps θ hA huniq herAf hidx_fc
          have hget_zip : (A.fanoutRegions tps θ).zipIdx[idx]? = some (c, idx) := by
            have := List.mem_zipIdx hp
            rcases this with ⟨_, _, h2⟩
            rw [getElem?_zipIdx_top, List.getElem?_eq_getElem hmem_range]
            simp only [Nat.sub_zero] at h2
            simp [← h2]
          have hsub_idx : (substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) A)[idx]? =
              some (substGRegionAbsOneExpandPath loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) A idx [c] (some c)) := by
            simp only [substGRegionAbsExpandFanout?, herAf, Bool.false_eq_true, ↓reduceIte, hfan]
            rw [List.getElem?_map, hget_zip]; rfl
          rw [hsub_idx] at hfind_idx
          let A_c := substGRegionAbsOneExpandPath loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) A idx [c] (some c)
          obtain ⟨hpl, hpb⟩ := hvalid idx A_c hfind_idx
          exact ⟨A_c, hfind_idx, rfl, rfl, hpl, hpb⟩
        · intro ⟨c, idx⟩ _
          exact substGStateExpandFanout_uniqueAbsAt_fanout loanOf symOf tps θ huniq idx
  | Ω_l, _, .absClearValue (A := A) (v := v) (pre := pre) (suf := suf) hA hclear hvals huniq, _, her, _, k_r => by
    dsimp only [synthStateRelGenITreeExpandFanout]
    have herAf : A.isErased tps θ = false := by
      cases herA : A.isErased tps θ
      · rfl
      · have hmemA := List.mem_of_find?_eq_some hA
        have hemp := (her A hmemA herA).1
        rw [hvals] at hemp
        cases pre <;> simp at hemp
    obtain ⟨Ac, hfind, hupd_eq⟩ :=
      substGStateExpandFanout_updateAbsVals loanOf symOf tps θ hA huniq herAf (pre ++ suf)
    obtain ⟨Ac', hfind', _, extra, hAc'_vals⟩ :=
      substGRegionAbsExpandFanout?_zero_of_not_erased loanOf symOf tps θ hA huniq herAf
    rw [hfind] at hfind'
    cases Option.some.inj hfind'
    have hAc_id : Ac.absId = fanoutAbsId A.absId 0 :=
      beq_iff_eq.mp (List.find?_some (p := fun X : LLBCSharp.RegionAbs => X.absId == fanoutAbsId A.absId 0) hfind)
    rw [hupd_eq]
    have hvals_split : Ac.vals = (pre.map (substGValExpandPath loanOf symOf θ)) ++
        [substGValExpandPath loanOf symOf θ v] ++
        (suf.map (substGValExpandPath loanOf symOf θ) ++ extra) := by
      rw [hAc'_vals, hvals]
      simp [List.map_append, List.append_assoc]
    have hplain_c := substGValExpandPath_hasNoLoansOrBorrows loanOf symOf θ hclear
    have huniq_c := substGStateExpandFanout_uniqueAbsAt_fanout loanOf symOf tps θ huniq 0
    have hstep := LLBCSharp.StateRelITree.absClearValue (E := E) (R := R) (k_r := k_r)
      (by rw [hAc_id]; exact hfind) hplain_c hvals_split (by rw [hAc_id]; exact huniq_c)
    have hres_eq : pre.map (substGValExpandPath loanOf symOf θ) ++
        (suf.map (substGValExpandPath loanOf symOf θ) ++ extra) =
        (pre ++ suf).map (substGValExpandPath loanOf symOf θ) ++
          Ac.vals.drop (A.vals.map (substGValExpandPath loanOf symOf θ)).length := by
      rw [hAc'_vals, List.length_map, List.drop_left' (List.length_map _), List.map_append, List.append_assoc]
    rw [← hres_eq]
    simpa [hAc_id] using hstep
  | Ω_l, _, .absTaintNoPureShr (A := A) hA hfalse hnoPureWaiter huniq hnotStatic, _, _, _, k_r => by
    dsimp only [synthStateRelGenITreeExpandFanout]
    rw [substGStateExpandFanout_updateAbsNoPureShr loanOf symOf tps θ hA huniq true]
    refine foldl_updateAbsNoPureShr_stateRel_top (A.fanoutIds tps θ) _ k_r
      (nodup_map_fanoutAbsId_top A.absId _ List.nodup_range) ?_
    intro cid hcid
    simp only [GRegionAbs.fanoutIds, List.mem_map, List.mem_range] at hcid
    obtain ⟨idx, hidx, rfl⟩ := hcid
    have hAer : A.isErased tps θ = false := by
      cases he : A.isErased tps θ
      · rfl
      · simp [GRegionAbs.fanoutCount, he] at hidx
    have hfind := substGStateExpandFanout_findAbs?_of_not_erased loanOf symOf tps θ hA huniq hAer hidx
    cases hget : (substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) A)[idx]? with
    | none =>
      have hlen := substGRegionAbsExpandFanout?_length_top loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) A
      have : idx < (substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) A).length := by omega
      rw [List.getElem?_eq_none_iff] at hget; omega
    | some A_c =>
      rw [hget] at hfind
      have hmem : A_c ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) A :=
        List.mem_of_getElem? hget
      obtain ⟨idx', cOpt', regs', hEq⟩ := mem_substGRegionAbsExpandFanout?_unpack_top loanOf symOf hmem
      have hnp_c : A_c.noPureShr = false := by rw [hEq]; exact hfalse
      have huniq_c := substGStateExpandFanout_uniqueAbsAt_fanout loanOf symOf tps θ huniq (idx := idx)
      have hfr_ns := fanoutRegions_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnotStatic
      have hAc_ns : A_c.isStatic = false := by
        dsimp only [substGRegionAbsExpandFanout?] at hmem
        simp only [hAer, Bool.false_eq_true, ↓reduceIte] at hmem
        dsimp only [LLBCSharp.RegionAbs.isStatic]
        rw [beq_eq_false_iff_ne]
        intro heq_st
        split at hmem
        · obtain ⟨⟨c, i⟩, hci, rfl⟩ := List.mem_map.mp hmem
          dsimp only [substGRegionAbsOneExpandPath] at heq_st
          injection heq_st with hc_eq _
          have hcm : c ∈ A.fanoutRegions tps θ := by
            obtain ⟨k, hk, hEqZ⟩ := List.mem_iff_getElem.mp hci
            rw [List.getElem_zipIdx] at hEqZ
            exact (Prod.mk.inj hEqZ).1 ▸ List.getElem_mem (by simpa using hk)
          rw [hc_eq] at hcm
          rw [List.contains_iff_mem.mpr hcm] at hfr_ns
          cases hfr_ns
        · simp only [List.mem_singleton] at hmem
          subst hmem
          dsimp only [substGRegionAbsOneExpandPath] at heq_st
          rw [heq_st] at hfr_ns
          cases hfr_ns
      refine ⟨A_c, hfind, hnp_c, ?_, huniq_c, hAc_ns⟩
      intro C_c hC_c hw
      dsimp only [substGStateExpandFanout] at hC_c
      rw [mem_substGAbsListExpandFanoutAux_iff] at hC_c
      obtain ⟨C, hC, hsC⟩ := hC_c
      obtain ⟨_, _, _, hCEq⟩ := mem_substGRegionAbsExpandFanout?_unpack_top loanOf symOf hsC
      rw [hCEq] at hw ⊢
      dsimp only [substGRegionAbsOneExpandPath] at hw ⊢
      obtain ⟨w, hwC, hwm⟩ := List.mem_flatMap.mp hw
      have ⟨j, hEqF⟩ := mem_mapFanoutTargetIds_fst_top (mkFanoutMeta tps θ Ω_l.abs) C.isFannedOut C.regions _
        w (fanoutAbsId A.absId idx) hwm
      have hwa : w = A.absId := (fanoutAbsId_inj hEqF).1.symm
      exact hnoPureWaiter C hC (hwa ▸ hwC)
  | _, _, .dropStaticMut .., htop, _, _, _
  | _, _, .dropStaticLoanMut .., htop, _, _, _
  | _, _, .dropStaticShr .., htop, _, _, _
  | _, _, .introEmptyAbs .., htop, _, _, _ => False.elim htop.1

/-! ## Section 3: Flat Stage 1a `InitSymGen` & `FinalSymGen` Lowering (`expandRefMut = true` Fan-Out) -/

mutual
def tvarInListEF (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => tvarInEF tps τ && tvarInListEF tps τs
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

def tvarInEF (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => tvarInEF tps τ₀ && tvarInEF tps τ₁
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => tvarInEF tps τ
  | .adt s => match s with | .mk _ args _ _ _ _ _ _ _ _ => tvarInListEF tps args
  | .tvar α => tps.any (fun tp => tp.id == α)
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

mutual
def explicitRegsInListEF (regions : List LLBC.RegionVar) : GTyList → Bool
  | .nil => true
  | .cons τ τs => explicitRegsInEF regions τ && explicitRegsInListEF regions τs
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

def explicitRegsInEF (regions : List LLBC.RegionVar) : GTy → Bool
  | .bool | .int | .unit | .tvar _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => explicitRegsInEF regions τ₀ && explicitRegsInEF regions τ₁
  | .ref ρ τ | .refMut ρ τ => regions.contains ρ && explicitRegsInEF regions τ
  | .rawPtr τ | .unsafeCell τ => explicitRegsInEF regions τ
  | .adt s => match s with
    | .mk _ args _ _ _ _ _ _ rs _ => rs.all (regions.contains ·) && explicitRegsInListEF regions args
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

def noMutAroundBorrowsEF (tps : List TyParamDecl) (θ : TySubst) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ | .tvar _ | .adt _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noMutAroundBorrowsEF tps θ τ₀ && noMutAroundBorrowsEF tps θ τ₁
  | .ref _ τ => noMutAroundBorrowsEF tps θ τ
  | .unsafeCell τ =>
    tvarInEF tps τ && (τ.hasBorrowsOf tps == false || (substGTySym θ τ).hasBorrows == false)
  | .refMut _ τ =>
    tvarInEF tps τ &&
    (τ.hasBorrowsOf tps == false ||
      ((substGTySym θ τ).hasBorrows == false &&
       match substGTySym θ τ with | .pair _ _ => false | _ => true))

mutual
def adtTyArgsNoBorrowsListEF (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => !τ.hasBorrowsOf tps && adtTyArgsNoBorrowsEF tps τ && adtTyArgsNoBorrowsListEF tps τs
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

def adtTyArgsNoBorrowsEF (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .tvar _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => adtTyArgsNoBorrowsEF tps τ₀ && adtTyArgsNoBorrowsEF tps τ₁
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => adtTyArgsNoBorrowsEF tps τ
  | .adt s => match s with | .mk _ args _ _ _ _ _ _ _ _ => adtTyArgsNoBorrowsListEF tps args
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

/-- Concrete flat fan-out `AbsId` list matching `(substGFunDecl θ gfd rem remE).toSymbolicFunDecl.regions`. -/
def flatExpandFanoutAbsIds (gfd : GFunDecl) (θ : TySubst)
    (absIds mainImpIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  absIds.map (fun aid => fanoutAbsId aid 0) ++
  (mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).flatMap fun (aid, r_tp) =>
    match gfd.tyParams.find? (fun tp => tp.implicitRegion == some r_tp) with
    | some tp => (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map (fanoutAbsId aid)
    | none => []

/-- Concrete region-abstraction map for flat `InitSym`/`FinalSym` lowering under path-indexed
    `expandRefMut = true` fan-out. -/
def lowerFlatAbsMapExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (M_imp : LLBC.RegionVar → List GAbsProj) :
    LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj := fun r =>
  if fnRegs.contains r then
    ((A_main r).1.map (substGValExpandPath loanOf symOf θ) ++
      fanoutExtraValsExpandPath loanOf tps θ none (A_main r).2,
     fanoutMappedProjsExpandPath tps θ none (A_main r).2)
  else
    match tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
    | some tp =>
      match tp.implicitRegion with
      | some r_tp =>
        (fanoutExtraValsExpandPath loanOf tps θ (some r) (M_imp r_tp),
         fanoutMappedProjsExpandPath tps θ (some r) (M_imp r_tp))
      | none => ([], [])
    | none => ([], [])

private theorem tvarInListEF_eq_toList (tps : List TyParamDecl) :
    ∀ xs : GTyList, tvarInListEF tps xs = xs.toList.all (tvarInEF tps)
  | .nil => by simp [tvarInListEF, GTyList.toList]
  | .cons τ τs => by simp [tvarInListEF, GTyList.toList, tvarInListEF_eq_toList tps τs]

private theorem explicitRegsInListEF_eq_toList (regs : List LLBC.RegionVar) :
    ∀ xs : GTyList, explicitRegsInListEF regs xs = xs.toList.all (explicitRegsInEF regs)
  | .nil => by simp [explicitRegsInListEF, GTyList.toList]
  | .cons τ τs => by simp [explicitRegsInListEF, GTyList.toList, explicitRegsInListEF_eq_toList regs τs]

private theorem adtTyArgsNoBorrowsListEF_eq_toList (tps : List TyParamDecl) :
    ∀ xs : GTyList, adtTyArgsNoBorrowsListEF tps xs =
      xs.toList.all (fun τ => !τ.hasBorrowsOf tps && adtTyArgsNoBorrowsEF tps τ)
  | .nil => by simp [adtTyArgsNoBorrowsListEF, GTyList.toList]
  | .cons τ τs => by
    simp [adtTyArgsNoBorrowsListEF, GTyList.toList, adtTyArgsNoBorrowsListEF_eq_toList tps τs, Bool.and_assoc]

mutual
private theorem hasBorrows_false_imp_allRegions_nil_llbc_list_top :
    ∀ (xs : LLBC.TyList), xs.hasBorrows = false → xs.allRegions = []
  | .nil => fun _ => rfl
  | .cons τ τs => fun h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.allRegions, hasBorrows_false_imp_allRegions_nil_llbc_top τ h.1,
      hasBorrows_false_imp_allRegions_nil_llbc_list_top τs h.2]

private theorem hasBorrows_false_imp_allRegions_nil_llbc_top :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = false → τ.allRegions = []
  | .bool | .int | .unit | .rawPtr _ => fun _ => rfl
  | .pair τ₀ τ₁ => fun h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.allRegions, hasBorrows_false_imp_allRegions_nil_llbc_top τ₀ h.1,
      hasBorrows_false_imp_allRegions_nil_llbc_top τ₁ h.2]
  | .sum τ₀ τ₁ => fun h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.allRegions, hasBorrows_false_imp_allRegions_nil_llbc_top τ₀ h.1,
      hasBorrows_false_imp_allRegions_nil_llbc_top τ₁ h.2]
  | .ref _ _ => fun h => by simp [LLBC.Ty.hasBorrows] at h
  | .refMut _ _ => fun h => by simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ => fun h => by
    simp only [LLBC.Ty.hasBorrows] at h
    exact hasBorrows_false_imp_allRegions_nil_llbc_top τ h
  | .adt s => fun h => by
    cases s with | mk n args szm1 m f rs bms =>
    simp only [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, Bool.or_eq_false_iff] at h
    have hrs : rs = [] := by
      cases rs with | nil => rfl | cons _ _ => simp at h
    simp [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, hrs, hasBorrows_false_imp_allRegions_nil_llbc_list_top args h.2]
end

theorem hasBorrows_false_imp_allRegions_nil_top :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.allRegions = []
  | .bool | .int | .unit | .rawPtr _ => fun _ => rfl
  | .pair τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.allRegions, hasBorrows_false_imp_allRegions_nil_top τ₀ h.1,
      hasBorrows_false_imp_allRegions_nil_top τ₁ h.2]
  | .sum τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.allRegions, hasBorrows_false_imp_allRegions_nil_top τ₀ h.1,
      hasBorrows_false_imp_allRegions_nil_top τ₁ h.2]
  | .ref _ _ => fun h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .refMut _ _ => fun h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell τ => fun h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact hasBorrows_false_imp_allRegions_nil_top τ h
  | .adt s => fun h => by
    cases s with | mk n args szm1 m f rs bms =>
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, Bool.or_eq_false_iff] at h
    have hrs : rs = [] := by
      cases rs with | nil => rfl | cons _ _ => simp at h
    simp [LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, hrs, hasBorrows_false_imp_allRegions_nil_llbc_list_top args h.2]

theorem toSymbolicTy_hasBorrows_top :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows
  | .bool | .int | .unit | .rawPtr _ | .ref _ _ | .refMut _ _ | .adt _ => rfl
  | .pair τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
      toSymbolicTy_hasBorrows_top τ₀, toSymbolicTy_hasBorrows_top τ₁]
  | .sum τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
      toSymbolicTy_hasBorrows_top τ₀, toSymbolicTy_hasBorrows_top τ₁]
  | .unsafeCell τ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
      toSymbolicTy_hasBorrows_top τ]

theorem hasBorrows_false_imp_noRefInRef_top :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.noRefInRef = true
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .adt _ => fun _ => rfl
  | .pair τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noRefInRef, hasBorrows_false_imp_noRefInRef_top τ₀ h.1,
      hasBorrows_false_imp_noRefInRef_top τ₁ h.2]
  | .sum τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noRefInRef, hasBorrows_false_imp_noRefInRef_top τ₀ h.1,
      hasBorrows_false_imp_noRefInRef_top τ₁ h.2]
  | .ref _ _ => fun h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .refMut _ _ => fun h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell τ => fun h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact hasBorrows_false_imp_noRefInRef_top τ h

theorem flatMut_of_hasBorrows_false_top :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.flatMut = true
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .pair τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatMut, flatMut_of_hasBorrows_false_top τ₀ h.1,
      flatMut_of_hasBorrows_false_top τ₁ h.2]
  | .sum τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatMut, flatMut_of_hasBorrows_false_top τ₀ h.1,
      flatMut_of_hasBorrows_false_top τ₁ h.2]
  | .ref _ _ => fun h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .refMut _ _ => fun h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell _ => fun h => by simpa [LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.flatMut] using h
  | .adt _ => fun h => by
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2]

theorem flatTvarShapeOkExpandFanout_allRegions_eq_top :
    ∀ (τ : LLBCSharp.Ty), flatTvarShapeOkExpandFanout τ = true →
      τ.allRegions = tyRefMutRegionsEF τ
  | .pair τ₀ τ₁ => fun h => by
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.allRegions, tyRefMutRegionsEF,
      flatTvarShapeOkExpandFanout_allRegions_eq_top τ₀ h.1,
      flatTvarShapeOkExpandFanout_allRegions_eq_top τ₁ h.2]
  | .refMut _ τ_in => fun h => by
    simp only [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.allRegions, tyRefMutRegionsEF, hasBorrows_false_imp_allRegions_nil_top τ_in h]
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .ref _ _ => fun h => by simp [flatTvarShapeOkExpandFanout, LLBCSharp.Ty.hasBorrows] at h
  | .sum _ _ => fun h => by
    dsimp only [flatTvarShapeOkExpandFanout] at h; simp only [Bool.not_eq_true'] at h
    simp [hasBorrows_false_imp_allRegions_nil_top _ h, tyRefMutRegionsEF]
  | .unsafeCell _ => fun h => by
    dsimp only [flatTvarShapeOkExpandFanout] at h; simp only [Bool.not_eq_true'] at h
    simp [hasBorrows_false_imp_allRegions_nil_top _ h, tyRefMutRegionsEF]
  | .adt _ => fun h => by
    dsimp only [flatTvarShapeOkExpandFanout] at h; simp only [Bool.not_eq_true'] at h
    simp [hasBorrows_false_imp_allRegions_nil_top _ h, tyRefMutRegionsEF]

theorem flatTvarShapeOkExpandFanout_flatMut_top :
    ∀ (τ : LLBCSharp.Ty), flatTvarShapeOkExpandFanout τ = true → τ.flatMut = true
  | .pair τ₀ τ₁ => fun h => by
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.flatMut, flatTvarShapeOkExpandFanout_flatMut_top τ₀ h.1,
      flatTvarShapeOkExpandFanout_flatMut_top τ₁ h.2]
  | .refMut _ τ_in => fun h => by
    simp only [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.flatMut, h]
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .ref _ _ => fun h => by simp [flatTvarShapeOkExpandFanout, LLBCSharp.Ty.hasBorrows] at h
  | .sum _ _ => fun h => by
    dsimp only [flatTvarShapeOkExpandFanout] at h; simp only [Bool.not_eq_true'] at h
    exact flatMut_of_hasBorrows_false_top _ h
  | .unsafeCell _ => fun h => by
    dsimp only [flatTvarShapeOkExpandFanout] at h; simp only [Bool.not_eq_true'] at h
    exact flatMut_of_hasBorrows_false_top _ h
  | .adt _ => fun h => by
    dsimp only [flatTvarShapeOkExpandFanout] at h; simp only [Bool.not_eq_true'] at h
    exact flatMut_of_hasBorrows_false_top _ h

theorem flatTvarShapeOkExpandFanout_noRefInRef_top :
    ∀ (τ : LLBCSharp.Ty), flatTvarShapeOkExpandFanout τ = true → τ.noRefInRef = true
  | .pair τ₀ τ₁ => fun h => by
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.noRefInRef, flatTvarShapeOkExpandFanout_noRefInRef_top τ₀ h.1,
      flatTvarShapeOkExpandFanout_noRefInRef_top τ₁ h.2]
  | .refMut _ τ_in => fun h => by
    simp only [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.noRefInRef, hasBorrows_false_imp_noRefInRef_top τ_in h]
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .ref _ _ => fun h => by simp [flatTvarShapeOkExpandFanout, LLBCSharp.Ty.hasBorrows] at h
  | .sum _ _ => fun h => by
    dsimp only [flatTvarShapeOkExpandFanout] at h; simp only [Bool.not_eq_true'] at h
    exact hasBorrows_false_imp_noRefInRef_top _ h
  | .unsafeCell _ => fun h => by
    dsimp only [flatTvarShapeOkExpandFanout] at h; simp only [Bool.not_eq_true'] at h
    exact hasBorrows_false_imp_noRefInRef_top _ h
  | .adt _ => fun h => by
    dsimp only [flatTvarShapeOkExpandFanout] at h; simp only [Bool.not_eq_true'] at h
    exact hasBorrows_false_imp_noRefInRef_top _ h

theorem collectNestedOuterRegions_eq_nil_of_flatMut_top (ρ : LLBC.RegionVar) :
    ∀ (τ : LLBCSharp.Ty), τ.flatMut = true → τ.collectNestedOuterRegions ρ = []
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .adt _ => fun _ => rfl
  | .pair τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions,
      collectNestedOuterRegions_eq_nil_of_flatMut_top ρ τ₀ h.1,
      collectNestedOuterRegions_eq_nil_of_flatMut_top ρ τ₁ h.2]
  | .sum τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions,
      collectNestedOuterRegions_eq_nil_of_flatMut_top ρ τ₀ h.1,
      collectNestedOuterRegions_eq_nil_of_flatMut_top ρ τ₁ h.2]
  | .ref _ τ => fun h => by
    simp only [LLBCSharp.Ty.flatMut] at h
    simpa [LLBCSharp.Ty.collectNestedOuterRegions] using
      collectNestedOuterRegions_eq_nil_of_flatMut_top ρ τ h
  | .unsafeCell τ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simpa [LLBCSharp.Ty.collectNestedOuterRegions] using
      collectNestedOuterRegions_eq_nil_of_flatMut_top ρ τ (flatMut_of_hasBorrows_false_top τ h)
  | .refMut _ τ_in => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    have hsub := collectNestedOuterRegions_eq_nil_of_flatMut_top ρ τ_in (flatMut_of_hasBorrows_false_top τ_in h)
    simp [LLBCSharp.Ty.collectNestedOuterRegions, h, hsub]

theorem hasSelfNestedMut_eq_false_of_flatMut_top :
    ∀ (τ : LLBCSharp.Ty), τ.flatMut = true → τ.hasSelfNestedMut = false
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .adt _ => fun _ => rfl
  | .pair τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, hasSelfNestedMut_eq_false_of_flatMut_top τ₀ h.1,
      hasSelfNestedMut_eq_false_of_flatMut_top τ₁ h.2]
  | .sum τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, hasSelfNestedMut_eq_false_of_flatMut_top τ₀ h.1,
      hasSelfNestedMut_eq_false_of_flatMut_top τ₁ h.2]
  | .ref _ τ => fun h => by
    simp only [LLBCSharp.Ty.flatMut] at h
    exact hasSelfNestedMut_eq_false_of_flatMut_top τ h
  | .unsafeCell τ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    exact hasSelfNestedMut_eq_false_of_flatMut_top τ (flatMut_of_hasBorrows_false_top τ h)
  | .refMut _ τ_in => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, h,
      hasSelfNestedMut_eq_false_of_flatMut_top τ_in (flatMut_of_hasBorrows_false_top τ_in h)]

private theorem substGTyList_hasBorrows_false_top {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ (args : GTyList), (∀ x ∈ args.toList, x.hasBorrowsOf tps = false) →
      (substGTyList θ args).hasBorrows = false
  | .nil => fun _ => rfl
  | .cons τ τs => fun h => by
    simp only [substGTyList, LLBC.TyList.hasBorrows, Bool.or_eq_false_iff]
    have h1 := substGTySym_hasBorrows_false_multi hval (h τ (by simp [GTyList.toList]))
    rw [substGTySym, toSymbolicTy_hasBorrows_top] at h1
    exact ⟨h1, substGTyList_hasBorrows_false_top hval τs
      (fun x hx => h x (by simp [GTyList.toList] at hx ⊢; exact .inr hx))⟩

theorem substGTySym_flatMut_of_noMutAroundBorrowsEF {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {τ : GTy}, tvarInEF tps τ = true → noMutAroundBorrowsEF tps θ τ = true →
      adtTyArgsNoBorrowsEF tps τ = true → (substGTySym θ τ).flatMut = true
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ => rfl
  | .pair τ₀ τ₁, ht, hn, ha => by
    simp only [tvarInEF, noMutAroundBorrowsEF, adtTyArgsNoBorrowsEF, Bool.and_eq_true] at ht hn ha
    simp [substGTySym_pair, LLBCSharp.Ty.flatMut,
      substGTySym_flatMut_of_noMutAroundBorrowsEF hval ht.1 hn.1 ha.1,
      substGTySym_flatMut_of_noMutAroundBorrowsEF hval ht.2 hn.2 ha.2]
  | .sum τ₀ τ₁, ht, hn, ha => by
    simp only [tvarInEF, noMutAroundBorrowsEF, adtTyArgsNoBorrowsEF, Bool.and_eq_true] at ht hn ha
    simp [substGTySym_sum, LLBCSharp.Ty.flatMut,
      substGTySym_flatMut_of_noMutAroundBorrowsEF hval ht.1 hn.1 ha.1,
      substGTySym_flatMut_of_noMutAroundBorrowsEF hval ht.2 hn.2 ha.2]
  | .ref _ τ, ht, hn, ha => by
    simp only [tvarInEF, noMutAroundBorrowsEF, adtTyArgsNoBorrowsEF] at ht hn ha
    simpa [substGTySym_ref, LLBCSharp.Ty.flatMut] using
      substGTySym_flatMut_of_noMutAroundBorrowsEF hval ht hn ha
  | .refMut _ τ_in, _, hn, _ => by
    simp only [noMutAroundBorrowsEF, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hn
    simp only [substGTySym_refMut, LLBCSharp.Ty.flatMut, Bool.not_eq_true']
    rcases hn.2 with hb | hb
    · exact substGTySym_hasBorrows_false_multi hval hb
    · exact hb.1
  | .unsafeCell τ, _, hn, _ => by
    simp only [noMutAroundBorrowsEF, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hn
    simp only [substGTySym_unsafeCell, LLBCSharp.Ty.flatMut, Bool.not_eq_true']
    rcases hn.2 with hb | hb
    · exact substGTySym_hasBorrows_false_multi hval hb
    · exact hb
  | .adt s, _, _, ha => by
    cases s with | mk nm args szm1 m fr se sy cp rs bms =>
    simp only [adtTyArgsNoBorrowsEF, adtTyArgsNoBorrowsListEF_eq_toList, List.all_eq_true,
      Bool.and_eq_true, Bool.not_eq_true'] at ha
    dsimp only [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.flatMut]
    rw [LLBC.AdtSpec.flatMut_eq]
    have hta : (substGTyList θ args).hasBorrows = false :=
      substGTyList_hasBorrows_false_top hval args (fun x hx => (ha x hx).1)
    exact Bool.or_eq_true_iff.mpr (Or.inl (by simp [LLBC.AdtSpec.typeArgs, hta]))
  | .tvar α, ht, _, _ => by
    simp only [tvarInEF, List.any_eq_true] at ht
    obtain ⟨tp, htp, hEq⟩ := ht
    have hα : tp.id = α := beq_iff_eq.mp hEq
    subst hα
    exact (hval tp htp).2.1

theorem hasBorrows_false_imp_hasTopRef_false_top :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.hasTopRef = false
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .unsafeCell _ => fun _ => rfl
  | .adt _ => fun _ => rfl
  | .pair τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasTopRef, hasBorrows_false_imp_hasTopRef_false_top τ₀ h.1,
      hasBorrows_false_imp_hasTopRef_false_top τ₁ h.2]
  | .sum τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasTopRef, hasBorrows_false_imp_hasTopRef_false_top τ₀ h.1,
      hasBorrows_false_imp_hasTopRef_false_top τ₁ h.2]
  | .ref _ _ => fun h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .refMut _ _ => fun h => by simp [LLBCSharp.Ty.hasBorrows] at h

/-! ### Path-Prefix Freshness & Disjointness Helpers -/

private theorem path_false_ne_true (p s₁ s₂ : List Bool) :
    p ++ [false] ++ s₁ ≠ p ++ [true] ++ s₂ := by
  intro h
  have hget : (p ++ [false] ++ s₁)[p.length]? = (p ++ [true] ++ s₂)[p.length]? :=
    congrArg (·[p.length]?) h
  simp only [List.append_assoc, List.getElem?_append_right (Nat.le_refl p.length), Nat.sub_self] at hget
  cases hget

private theorem expandSymBVal_containsSym_prefix_imp (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ₀ σ : LLBCSharp.SymId) :
    ∀ (path : List Bool) (τ : LLBCSharp.Ty),
      path ≠ [] →
      flatTvarShapeOkExpandFanout τ = true →
      (expandSymBVal loanOf symOf σ₀ path τ).containsSym σ = true →
      ∃ suf, symOf σ₀ (path ++ suf) = σ
  | path, .pair τ₀ τ₁, _, hsh, hc => by
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hsh
    simp only [expandSymBVal, LLBCSharp.Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · obtain ⟨suf, hs⟩ := expandSymBVal_containsSym_prefix_imp loanOf symOf σ₀ σ
        (path ++ [false]) τ₀ (by simp) hsh.1 hc
      exact ⟨false :: suf, by simpa [List.append_assoc] using hs⟩
    · obtain ⟨suf, hs⟩ := expandSymBVal_containsSym_prefix_imp loanOf symOf σ₀ σ
        (path ++ [true]) τ₁ (by simp) hsh.2 hc
      exact ⟨true :: suf, by simpa [List.append_assoc] using hs⟩
  | path, .refMut _ τ_in, _, hsh, hc => by
    simp only [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] at hsh
    simp only [expandSymBVal, hsh, Bool.not_false, ↓reduceIte,
      LLBCSharp.Val.containsSym, beq_iff_eq] at hc
    exact ⟨[], by simpa using hc.symm⟩
  | path, .bool, hne, _, hc | path, .int, hne, _, hc
  | path, .unit, hne, _, hc | path, .rawPtr _, hne, _, hc => by
    have he : path.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    simp only [expandSymBVal, LLBCSharp.Ty.hasBorrows, Bool.false_eq_true, ↓reduceIte, he,
      LLBCSharp.Val.containsSym, beq_iff_eq] at hc
    exact ⟨[], by simpa using hc.symm⟩
  | _, .ref _ _, _, hsh, _ => by
    simp [flatTvarShapeOkExpandFanout, LLBCSharp.Ty.hasBorrows] at hsh
  | path, .sum τ₀ τ₁, hne, hsh, hc => by
    dsimp only [flatTvarShapeOkExpandFanout] at hsh
    have hb : (τ₀.sum τ₁).hasBorrows = false := by
      revert hsh; cases (τ₀.sum τ₁).hasBorrows <;> simp
    have he : path.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    dsimp only [expandSymBVal] at hc
    rw [hb] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, he,
      LLBCSharp.Val.containsSym, beq_iff_eq] at hc
    exact ⟨[], by simpa using hc.symm⟩
  | path, .unsafeCell τ, hne, hsh, hc => by
    dsimp only [flatTvarShapeOkExpandFanout] at hsh
    have hb : τ.unsafeCell.hasBorrows = false := by
      revert hsh; cases τ.unsafeCell.hasBorrows <;> simp
    have he : path.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    dsimp only [expandSymBVal] at hc
    rw [hb] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, he,
      LLBCSharp.Val.containsSym, beq_iff_eq] at hc
    exact ⟨[], by simpa using hc.symm⟩
  | path, .adt s, hne, hsh, hc => by
    dsimp only [flatTvarShapeOkExpandFanout] at hsh
    have hb : (LLBCSharp.Ty.adt s).hasBorrows = false := by
      revert hsh; cases (LLBCSharp.Ty.adt s).hasBorrows <;> simp
    have he : path.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    dsimp only [expandSymBVal] at hc
    rw [hb] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, he,
      LLBCSharp.Val.containsSym, beq_iff_eq] at hc
    exact ⟨[], by simpa using hc.symm⟩

private theorem expandSymBVal_containsLoan_prefix_imp (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ₀ : LLBCSharp.SymId) (ℓ : LLBC.Loan) :
    ∀ (path : List Bool) (τ : LLBCSharp.Ty),
      (expandSymBVal loanOf symOf σ₀ path τ).containsLoan ℓ = true →
      ∃ suf, loanOf σ₀ (path ++ suf) = ℓ
  | path, .pair τ₀ τ₁, hc => by
    simp only [expandSymBVal, LLBCSharp.Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · obtain ⟨suf, hs⟩ := expandSymBVal_containsLoan_prefix_imp loanOf symOf σ₀ ℓ
        (path ++ [false]) τ₀ hc
      exact ⟨false :: suf, by simpa [List.append_assoc] using hs⟩
    · obtain ⟨suf, hs⟩ := expandSymBVal_containsLoan_prefix_imp loanOf symOf σ₀ ℓ
        (path ++ [true]) τ₁ hc
      exact ⟨true :: suf, by simpa [List.append_assoc] using hs⟩
  | path, .refMut _ τ_in, hc => by
    dsimp only [expandSymBVal] at hc
    cases hb : !τ_in.hasBorrows
    · simp [hb, LLBCSharp.Val.containsLoan] at hc
    · simp only [hb, ↓reduceIte, LLBCSharp.Val.containsLoan, Bool.or_false, beq_iff_eq] at hc
      exact ⟨[], by simpa using hc.symm⟩
  | path, .bool, hc | path, .int, hc | path, .unit, hc | path, .rawPtr _, hc => by
    dsimp only [expandSymBVal, LLBCSharp.Ty.hasBorrows] at hc
    cases he : path.isEmpty <;> simp [he, LLBCSharp.Val.containsLoan] at hc
  | path, .sum τ₀ τ₁, hc => by
    dsimp only [expandSymBVal] at hc
    cases hb : (τ₀.sum τ₁).hasBorrows
    · cases he : path.isEmpty <;> simp [hb, he, LLBCSharp.Val.containsLoan] at hc
    · simp [hb, LLBCSharp.Val.containsLoan] at hc
  | path, .ref ρ τ, hc => by
    dsimp only [expandSymBVal] at hc
    cases hb : (LLBCSharp.Ty.ref ρ τ).hasBorrows
    · cases he : path.isEmpty <;> simp [hb, he, LLBCSharp.Val.containsLoan] at hc
    · simp [hb, LLBCSharp.Val.containsLoan] at hc
  | path, .unsafeCell τ, hc => by
    dsimp only [expandSymBVal] at hc
    cases hb : τ.unsafeCell.hasBorrows
    · cases he : path.isEmpty <;> simp [hb, he, LLBCSharp.Val.containsLoan] at hc
    · simp [hb, LLBCSharp.Val.containsLoan] at hc
  | path, .adt s, hc => by
    dsimp only [expandSymBVal] at hc
    cases hb : (LLBCSharp.Ty.adt s).hasBorrows
    · cases he : path.isEmpty <;> simp [hb, he, LLBCSharp.Val.containsLoan] at hc
    · simp [hb, LLBCSharp.Val.containsLoan] at hc

private theorem expandSymProjBorrowsVals_containsLoan_prefix_imp (loanOf : PathLoanFn)
    (σ₀ : LLBCSharp.SymId) (cOpt : Option LLBC.RegionVar) (ℓ : LLBC.Loan) :
    ∀ (path : List Bool) (τ : LLBCSharp.Ty),
      (expandSymProjBorrowsVals loanOf σ₀ cOpt path τ).any (·.containsLoan ℓ) = true →
      ∃ suf, loanOf σ₀ (path ++ suf) = ℓ
  | path, .pair τ₀ τ₁, h => by
    simp only [expandSymProjBorrowsVals, List.any_append, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨suf, hs⟩ := expandSymProjBorrowsVals_containsLoan_prefix_imp loanOf σ₀ cOpt ℓ
        (path ++ [false]) τ₀ h
      exact ⟨false :: suf, by simpa [List.append_assoc] using hs⟩
    · obtain ⟨suf, hs⟩ := expandSymProjBorrowsVals_containsLoan_prefix_imp loanOf σ₀ cOpt ℓ
        (path ++ [true]) τ₁ h
      exact ⟨true :: suf, by simpa [List.append_assoc] using hs⟩
  | path, .refMut ρ τ_in, h => by
    rcases List.any_eq_true.mp h with ⟨v, hv, hvl⟩
    cases cOpt with
    | some c =>
      dsimp only [expandSymProjBorrowsVals] at hv
      cases hc : ((ρ == c) && !τ_in.hasBorrows)
      · rw [hc] at hv; cases hv
      · rw [hc] at hv; simp only [↓reduceIte, List.mem_singleton] at hv; subst hv
        simp only [LLBCSharp.Val.containsLoan, Bool.or_false, beq_iff_eq] at hvl
        exact ⟨[], by simpa using hvl.symm⟩
    | none =>
      dsimp only [expandSymProjBorrowsVals] at hv
      cases hc : (!τ_in.hasBorrows)
      · simp [hc] at hv
      · simp only [hc, Bool.true_and, ↓reduceIte, List.mem_singleton] at hv; subst hv
        simp only [LLBCSharp.Val.containsLoan, Bool.or_false, beq_iff_eq] at hvl
        exact ⟨[], by simpa using hvl.symm⟩
  | _, .bool, h | _, .int, h | _, .unit, h | _, .rawPtr _, h
  | _, .sum _ _, h | _, .ref _ _, h | _, .unsafeCell _, h | _, .adt _, h => by
    simp [expandSymProjBorrowsVals] at h

private theorem expandSymProjLoansVals_containsLoan_prefix_imp (loanOf : PathLoanFn)
    (σ₀ : LLBCSharp.SymId) (cOpt : Option LLBC.RegionVar) (ℓ : LLBC.Loan) :
    ∀ (path : List Bool) (τ : LLBCSharp.Ty),
      (expandSymProjLoansVals loanOf σ₀ cOpt path τ).any (·.containsLoan ℓ) = true →
      ∃ suf, loanOf σ₀ (path ++ suf) = ℓ
  | path, .pair τ₀ τ₁, h => by
    simp only [expandSymProjLoansVals, List.any_append, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨suf, hs⟩ := expandSymProjLoansVals_containsLoan_prefix_imp loanOf σ₀ cOpt ℓ
        (path ++ [false]) τ₀ h
      exact ⟨false :: suf, by simpa [List.append_assoc] using hs⟩
    · obtain ⟨suf, hs⟩ := expandSymProjLoansVals_containsLoan_prefix_imp loanOf σ₀ cOpt ℓ
        (path ++ [true]) τ₁ h
      exact ⟨true :: suf, by simpa [List.append_assoc] using hs⟩
  | path, .refMut ρ τ_in, h => by
    rcases List.any_eq_true.mp h with ⟨v, hv, hvl⟩
    cases cOpt with
    | some c =>
      dsimp only [expandSymProjLoansVals] at hv
      cases hc : ((ρ == c) && !τ_in.hasBorrows)
      · rw [hc] at hv; cases hv
      · rw [hc] at hv; simp only [↓reduceIte, List.mem_singleton] at hv; subst hv
        simp only [LLBCSharp.Val.containsLoan, beq_iff_eq] at hvl
        exact ⟨[], by simpa using hvl.symm⟩
    | none =>
      dsimp only [expandSymProjLoansVals] at hv
      cases hc : (!τ_in.hasBorrows)
      · simp [hc] at hv
      · simp only [hc, Bool.true_and, ↓reduceIte, List.mem_singleton] at hv; subst hv
        simp only [LLBCSharp.Val.containsLoan, beq_iff_eq] at hvl
        exact ⟨[], by simpa using hvl.symm⟩
  | _, .bool, h | _, .int, h | _, .unit, h | _, .rawPtr _, h
  | _, .sum _ _, h | _, .ref _ _, h | _, .unsafeCell _, h | _, .adt _, h => by
    simp [expandSymProjLoansVals] at h

/-! ### Recursive `InitExtern` & `ProjOutput` Lowering for `flatTvarShapeOkExpandFanout` -/

private theorem initExtern_expandSymB_of_flatTvarShapeOk (loanOf : PathLoanFn)
    (hinjLoan : PathFnInjective loanOf) (Ω : LLBCSharp.State) (σ_ext : LLBCSharp.SymId)
    (hfreshLoan : ∀ p, Ω.FreshLoan (loanOf σ_ext p)) :
    ∀ (path : List Bool) (τ : LLBCSharp.Ty),
      flatTvarShapeOkExpandFanout τ = true →
      LLBCSharp.InitExtern Ω τ
        (fun r => (expandSymProjBorrowsVals loanOf σ_ext (some r) path τ, []))
  | path, .pair τ₀ τ₁, hsh => by
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hsh
    have h₀ := initExtern_expandSymB_of_flatTvarShapeOk loanOf hinjLoan Ω σ_ext hfreshLoan
      (path ++ [false]) τ₀ hsh.1
    have h₁ := initExtern_expandSymB_of_flatTvarShapeOk loanOf hinjLoan Ω σ_ext hfreshLoan
      (path ++ [true]) τ₁ hsh.2
    have hdisjLoan : LLBCSharp.DisjAbsLoan
        (fun r => (expandSymProjBorrowsVals loanOf σ_ext (some r) (path ++ [false]) τ₀, []))
        (fun r => (expandSymProjBorrowsVals loanOf σ_ext (some r) (path ++ [true]) τ₁, [])) := by
      intro ℓ h₀ h₁
      rcases h₀ with ⟨r₀, ⟨w₀, hw₀, hwl₀⟩ | ⟨p₀, hp₀, _⟩⟩
      · rcases h₁ with ⟨r₁, ⟨w₁, hw₁, hwl₁⟩ | ⟨p₁, hp₁, _⟩⟩
        · obtain ⟨s₀, hs₀⟩ := expandSymProjBorrowsVals_containsLoan_prefix_imp loanOf σ_ext (some r₀) ℓ
            (path ++ [false]) τ₀ (List.any_eq_true.mpr ⟨w₀, hw₀, hwl₀⟩)
          obtain ⟨s₁, hs₁⟩ := expandSymProjBorrowsVals_containsLoan_prefix_imp loanOf σ_ext (some r₁) ℓ
            (path ++ [true]) τ₁ (List.any_eq_true.mpr ⟨w₁, hw₁, hwl₁⟩)
          have heq := (hinjLoan _ _ _ _ (hs₀.trans hs₁.symm)).2
          simp [List.append_assoc] at heq
        · cases hp₁
      · cases hp₀
    have hdisjSym : LLBCSharp.DisjAbsSym
        (fun r => (expandSymProjBorrowsVals loanOf σ_ext (some r) (path ++ [false]) τ₀, []))
        (fun r => (expandSymProjBorrowsVals loanOf σ_ext (some r) (path ++ [true]) τ₁, [])) := by
      intro σ' h _
      rcases h with ⟨r', ⟨w, hw, hws⟩ | ⟨p, hp, _⟩⟩
      · have hf := expandSymProjBorrowsVals_containsSym_false loanOf σ_ext (some r') σ'
          (path ++ [false]) τ₀
        rw [Bool.eq_false_iff] at hf; exact hf (List.any_eq_true.mpr ⟨w, hw, hws⟩)
      · cases hp
    simpa [expandSymProjBorrowsVals] using LLBCSharp.InitExtern.pair h₀ h₁ hdisjLoan hdisjSym
  | path, .refMut ρ τ_in, hsh => by
    simp only [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] at hsh
    have hstep := LLBCSharp.InitExtern.mut (Ω := Ω) (ρ := ρ) hsh (hfreshLoan path)
    have hfun :
        (fun ρ' => if ρ' == ρ then ([LLBCSharp.Val.borrowMut (loanOf σ_ext path) (.ignored τ_in)], ([] : List LLBCSharp.AbsProj))
          else ([], [])) =
        (fun r => (expandSymProjBorrowsVals loanOf σ_ext (some r) path (.refMut ρ τ_in), ([] : List LLBCSharp.AbsProj))) := by
      funext r
      dsimp only [expandSymProjBorrowsVals]
      rw [hsh]
      cases hr : (r == ρ)
      · have hr' : (ρ == r) = false := by rw [Bool.beq_comm] at hr; exact hr
        simp [hr']
      · have hr' : (ρ == r) = true := by rw [Bool.beq_comm] at hr; exact hr
        simp [hr']
    exact hfun ▸ hstep
  | path, .bool, _ | path, .int, _ | path, .unit, _ | path, .rawPtr _, _ => by
    exact LLBCSharp.InitExtern.symbolic rfl
  | _, .ref _ _, hsh => by
    simp [flatTvarShapeOkExpandFanout, LLBCSharp.Ty.hasBorrows] at hsh
  | path, .sum τ₀ τ₁, hsh => by
    dsimp only [flatTvarShapeOkExpandFanout] at hsh
    have hb : (τ₀.sum τ₁).hasBorrows = false := by
      revert hsh; cases (τ₀.sum τ₁).hasBorrows <;> simp
    have hstep := LLBCSharp.InitExtern.symbolic (Ω := Ω) hb
    simpa [expandSymProjBorrowsVals] using hstep
  | path, .unsafeCell τ, hsh => by
    dsimp only [flatTvarShapeOkExpandFanout] at hsh
    have hb : τ.unsafeCell.hasBorrows = false := by
      revert hsh; cases τ.unsafeCell.hasBorrows <;> simp
    have hstep := LLBCSharp.InitExtern.symbolic (Ω := Ω) hb
    simpa [expandSymProjBorrowsVals] using hstep
  | path, .adt s, hsh => by
    dsimp only [flatTvarShapeOkExpandFanout] at hsh
    have hb : (LLBCSharp.Ty.adt s).hasBorrows = false := by
      revert hsh; cases (LLBCSharp.Ty.adt s).hasBorrows <;> simp
    have hstep := LLBCSharp.InitExtern.symbolic (Ω := Ω) hb
    simpa [expandSymProjBorrowsVals] using hstep

theorem projOutput_expandSymB_of_flatTvarShapeOk (loanOf : PathLoanFn) (symOf : PathSymFn)
    (hinjLoan : PathFnInjective loanOf) (hinjSym : PathFnInjective symOf)
    (Ω : LLBCSharp.State) (σ : LLBCSharp.SymId)
    (hfresh : Ω.FreshSym σ) (hfreshSym : ∀ p, Ω.FreshSym (symOf σ p))
    (hfreshLoan : ∀ p, Ω.FreshLoan (loanOf σ p)) :
    ∀ (path : List Bool) (τ : LLBCSharp.Ty),
      flatTvarShapeOkExpandFanout τ = true →
      LLBCSharp.ProjOutput Ω τ (expandSymBVal loanOf symOf σ path τ)
        (fun r => (expandSymProjLoansVals loanOf σ (some r) path τ, []))
  | path, .pair τ₀ τ₁, hsh => by
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hsh
    have h₀ := projOutput_expandSymB_of_flatTvarShapeOk loanOf symOf hinjLoan hinjSym
      Ω σ hfresh hfreshSym hfreshLoan (path ++ [false]) τ₀ hsh.1
    have h₁ := projOutput_expandSymB_of_flatTvarShapeOk loanOf symOf hinjLoan hinjSym
      Ω σ hfresh hfreshSym hfreshLoan (path ++ [true]) τ₁ hsh.2
    have hdisj : LLBCSharp.DisjProjOutput
        (expandSymBVal loanOf symOf σ (path ++ [false]) τ₀)
        (fun r => (expandSymProjLoansVals loanOf σ (some r) (path ++ [false]) τ₀, []))
        (expandSymBVal loanOf symOf σ (path ++ [true]) τ₁)
        (fun r => (expandSymProjLoansVals loanOf σ (some r) (path ++ [true]) τ₁, [])) := by
      refine ⟨?_, ?_⟩
      · intro σ' h0
        have hs₀ : (expandSymBVal loanOf symOf σ (path ++ [false]) τ₀).containsSym σ' = true := by
          rcases h0 with hv | ⟨r, ⟨w, hw, hws⟩ | ⟨p, hp, _⟩⟩
          · exact hv
          · have hf := expandSymProjLoansVals_containsSym_false loanOf σ (some r) σ' (path ++ [false]) τ₀
            rw [Bool.eq_false_iff] at hf; exact absurd (List.any_eq_true.mpr ⟨w, hw, hws⟩) hf
          · cases hp
        refine ⟨?_, ?_⟩
        · cases h1 : (expandSymBVal loanOf symOf σ (path ++ [true]) τ₁).containsSym σ'
          · rfl
          · obtain ⟨s₀, h₀'⟩ := expandSymBVal_containsSym_prefix_imp loanOf symOf σ σ'
              (path ++ [false]) τ₀ (by simp) hsh.1 hs₀
            obtain ⟨s₁, h₁'⟩ := expandSymBVal_containsSym_prefix_imp loanOf symOf σ σ'
              (path ++ [true]) τ₁ (by simp) hsh.2 h1
            have heq := (hinjSym _ _ _ _ (h₀'.trans h₁'.symm)).2
            simp [List.append_assoc] at heq
        · rintro ⟨r, ⟨w, hw, hws⟩ | ⟨p, hp, _⟩⟩
          · have hf := expandSymProjLoansVals_containsSym_false loanOf σ (some r) σ' (path ++ [true]) τ₁
            rw [Bool.eq_false_iff] at hf; exact hf (List.any_eq_true.mpr ⟨w, hw, hws⟩)
          · cases hp
      · intro ℓ h0
        have hl₀' : ∃ s₀, loanOf σ ((path ++ [false]) ++ s₀) = ℓ := by
          rcases h0 with hv | ⟨r, ⟨w, hw, hwl⟩ | ⟨p, hp, _⟩⟩
          · exact expandSymBVal_containsLoan_prefix_imp loanOf symOf σ ℓ (path ++ [false]) τ₀ hv
          · exact expandSymProjLoansVals_containsLoan_prefix_imp loanOf σ (some r) ℓ (path ++ [false]) τ₀
              (List.any_eq_true.mpr ⟨w, hw, hwl⟩)
          · cases hp
        obtain ⟨s₀, hs₀⟩ := hl₀'
        refine ⟨?_, ?_⟩
        · cases h1 : (expandSymBVal loanOf symOf σ (path ++ [true]) τ₁).containsLoan ℓ
          · rfl
          · obtain ⟨s₁, hs₁⟩ := expandSymBVal_containsLoan_prefix_imp loanOf symOf σ ℓ
              (path ++ [true]) τ₁ h1
            have heq := (hinjLoan _ _ _ _ (hs₀.trans hs₁.symm)).2
            simp [List.append_assoc] at heq
        · rintro ⟨r, ⟨w, hw, hwl⟩ | ⟨p, hp, _⟩⟩
          · obtain ⟨s₁, hs₁⟩ := expandSymProjLoansVals_containsLoan_prefix_imp loanOf σ (some r) ℓ
              (path ++ [true]) τ₁ (List.any_eq_true.mpr ⟨w, hw, hwl⟩)
            have heq := (hinjLoan _ _ _ _ (hs₀.trans hs₁.symm)).2
            simp [List.append_assoc] at heq
          · cases hp
    simpa [expandSymBVal, expandSymProjLoansVals] using LLBCSharp.ProjOutput.pair h₀ h₁ hdisj
  | path, .refMut ρ τ_in, hsh => by
    simp only [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] at hsh
    have hstep := LLBCSharp.ProjOutput.mut (Ω := Ω) (ρ := ρ) hsh (hfreshSym path) (hfreshLoan path)
    have hfun :
        (fun ρ' => (if ρ' == ρ then [LLBCSharp.Val.loanMut (loanOf σ path) τ_in] else [], ([] : List LLBCSharp.AbsProj))) =
        (fun r => (expandSymProjLoansVals loanOf σ (some r) path (.refMut ρ τ_in), ([] : List LLBCSharp.AbsProj))) := by
      funext r
      dsimp only [expandSymProjLoansVals]
      rw [hsh]
      cases hr : (r == ρ)
      · have hr' : (ρ == r) = false := by rw [Bool.beq_comm] at hr; exact hr
        simp [hr']
      · have hr' : (ρ == r) = true := by rw [Bool.beq_comm] at hr; exact hr
        simp [hr']
    have hstep2 : LLBCSharp.ProjOutput Ω (.refMut ρ τ_in)
        (.borrowMut (loanOf σ path) (.sym (symOf σ path) τ_in))
        (fun r => (expandSymProjLoansVals loanOf σ (some r) path (.refMut ρ τ_in), [])) := hfun ▸ hstep
    simpa [expandSymBVal, hsh] using hstep2
  | path, .bool, _ | path, .int, _ | path, .unit, _ | path, .rawPtr _, _ => by
    dsimp only [expandSymBVal, LLBCSharp.Ty.hasBorrows]
    cases he : path.isEmpty
    · simpa [expandSymProjLoansVals] using LLBCSharp.ProjOutput.symbolic (Ω := Ω) rfl (hfreshSym path)
    · simpa [expandSymProjLoansVals] using LLBCSharp.ProjOutput.symbolic (Ω := Ω) rfl hfresh
  | _, .ref _ _, hsh => by
    simp [flatTvarShapeOkExpandFanout, LLBCSharp.Ty.hasBorrows] at hsh
  | path, .sum τ₀ τ₁, hsh => by
    dsimp only [flatTvarShapeOkExpandFanout] at hsh
    have hb : (τ₀.sum τ₁).hasBorrows = false := by
      revert hsh; cases (τ₀.sum τ₁).hasBorrows <;> simp
    dsimp only [expandSymBVal]
    rw [hb]
    cases he : path.isEmpty
    · simpa [expandSymProjLoansVals] using LLBCSharp.ProjOutput.symbolic (Ω := Ω) hb (hfreshSym path)
    · simpa [expandSymProjLoansVals] using LLBCSharp.ProjOutput.symbolic (Ω := Ω) hb hfresh
  | path, .unsafeCell τ, hsh => by
    dsimp only [flatTvarShapeOkExpandFanout] at hsh
    have hb : τ.unsafeCell.hasBorrows = false := by
      revert hsh; cases τ.unsafeCell.hasBorrows <;> simp
    dsimp only [expandSymBVal]
    rw [hb]
    cases he : path.isEmpty
    · simpa [expandSymProjLoansVals] using LLBCSharp.ProjOutput.symbolic (Ω := Ω) hb (hfreshSym path)
    · simpa [expandSymProjLoansVals] using LLBCSharp.ProjOutput.symbolic (Ω := Ω) hb hfresh
  | path, .adt s, hsh => by
    dsimp only [flatTvarShapeOkExpandFanout] at hsh
    have hb : (LLBCSharp.Ty.adt s).hasBorrows = false := by
      revert hsh; cases (LLBCSharp.Ty.adt s).hasBorrows <;> simp
    dsimp only [expandSymBVal]
    rw [hb]
    cases he : path.isEmpty
    · simpa [expandSymProjLoansVals] using LLBCSharp.ProjOutput.symbolic (Ω := Ω) hb (hfreshSym path)
    · simpa [expandSymProjLoansVals] using LLBCSharp.ProjOutput.symbolic (Ω := Ω) hb hfresh

/-! ### `lowerFlatAbsMapExpandFanout` Algebraic Helpers & `InitExternGen` / `ProjOutputGen` Lowering -/

private def AdtOnlyProjsInA (A : LLBC.RegionVar → List GVal × List GAbsProj) : Prop :=
  ∀ r p, p ∈ (A r).2 →
    match p with
    | .projBorrows _ (.adt _) _ | .projLoans _ (.adt _) _ => True
    | _ => False

theorem fanoutExtraValsExpandPath_eq_nil_of_adtOnly (loanOf : PathLoanFn)
    (tps : List TyParamDecl) (θ : TySubst) (cOpt : Option LLBC.RegionVar)
    (projs : List GAbsProj)
    (hadt : ∀ p ∈ projs, match p with | .projBorrows _ (.adt _) _ | .projLoans _ (.adt _) _ => True | _ => False) :
    fanoutExtraValsExpandPath loanOf tps θ cOpt projs = [] := by
  dsimp only [fanoutExtraValsExpandPath]
  rw [List.flatMap_eq_nil_iff]
  intro p hp
  have ha := hadt p hp
  cases p with
  | projBorrows σ τ R =>
    cases τ with
    | adt s =>
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, expandSymProjBorrowsVals]
      simp
    | _ => cases ha
  | projLoans σ τ R =>
    cases τ with
    | adt s =>
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, expandSymProjLoansVals]
      simp
    | _ => cases ha
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases ha

theorem lowerFlatAbsMapExpandFanout_append (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj)
    (M₀ M₁ : LLBC.RegionVar → List GAbsProj)
    (h₀ : AdtOnlyProjsInA A₀) (h₁ : AdtOnlyProjsInA A₁) :
    lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
      (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => M₀ r ++ M₁ r) =
    fun r =>
      let c₀ := lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A₀ M₀ r
      let c₁ := lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A₁ M₁ r
      (c₀.1 ++ c₁.1, c₀.2 ++ c₁.2) := by
  funext r
  dsimp only [lowerFlatAbsMapExpandFanout]
  split
  · have he₀ := fanoutExtraValsExpandPath_eq_nil_of_adtOnly loanOf tps θ none (A₀ r).2 (h₀ r)
    have he₁ := fanoutExtraValsExpandPath_eq_nil_of_adtOnly loanOf tps θ none (A₁ r).2 (h₁ r)
    have he₂ : fanoutExtraValsExpandPath loanOf tps θ none ((A₀ r).2 ++ (A₁ r).2) = [] :=
      fanoutExtraValsExpandPath_eq_nil_of_adtOnly loanOf tps θ none _ (fun p hp =>
        (List.mem_append.mp hp).elim (h₀ r p) (h₁ r p))
    simp only [List.map_append, he₀, he₁, he₂, List.append_nil,
      fanoutMappedProjsExpandPath, List.filterMap_append]
  · cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
    | none => rfl
    | some tp =>
      dsimp only
      cases tp.implicitRegion with
      | none => rfl
      | some r_tp =>
        simp only [fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath,
          List.flatMap_append, List.filterMap_append]

theorem nodup_find_eq_of_id_top {tps : List TyParamDecl}
    (hnd : (tps.map TyParamDecl.id).Nodup) {a b : TyParamDecl}
    (ha : a ∈ tps) (hb : b ∈ tps) (hid : a.id = b.id) : a = b := by
  induction tps with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd ⟨b, hb', hid.symm⟩ hnd.1
    · exact absurd ⟨a, ha', hid⟩ hnd.1
    · exact ih hnd.2 ha' hb'

theorem mapRegion_eq_allRegions_of_imp (tps : List TyParamDecl)
    (θ : TySubst) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp : tp ∈ tps) (hreg : tp.implicitRegion = some r_tp) :
    mapRegion tps θ r_tp = (substGTySym θ (.tvar tp.id)).allRegions := by
  dsimp only [mapRegion]
  cases hf : tps.find? (fun tp' => tp'.implicitRegion == some r_tp) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hf tp htp
    simp [hreg] at hnone
  | some tp' =>
    have hmem' := List.mem_of_find?_eq_some hf
    have hreg' : tp'.implicitRegion = some r_tp :=
      beq_iff_eq.mp (List.find?_some (p := fun tp' : TyParamDecl => tp'.implicitRegion == some r_tp) hf)
    have hid : tp'.id = tp.id :=
      Classical.byContradiction fun hne =>
        himp_uniq tp htp tp' hmem' hne (by simp [hreg]) (hreg'.trans hreg.symm)
    have heq := nodup_find_eq_of_id_top hnd_id hmem' htp hid
    subst heq
    rfl

theorem mapRegion_fnReg_eq (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar)
    (θ : TySubst)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    {ρ : LLBC.RegionVar} (hρ : ρ ∈ fnRegs) :
    mapRegion tps θ ρ = [ρ] := by
  dsimp only [mapRegion]
  cases hf : tps.find? (fun tp => tp.implicitRegion == some ρ) with
  | none => rfl
  | some tp =>
    exfalso
    have hmem := List.mem_of_find?_eq_some hf
    have hreg : tp.implicitRegion = some ρ :=
      beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.implicitRegion == some ρ) hf)
    exact himp_fn tp hmem ρ hreg hρ

private theorem fanoutExtraValsExpandPath_containsLoan_imp_top (loanOf : PathLoanFn)
    (tps : List TyParamDecl) (θ : TySubst) (cOpt : Option LLBC.RegionVar)
    (projs : List GAbsProj) {v : LLBCSharp.Val} {ℓ : LLBC.Loan}
    (hv : v ∈ fanoutExtraValsExpandPath loanOf tps θ cOpt projs)
    (hln : v.containsLoan ℓ = true) :
    ∃ pg ∈ projs, ∃ σ p, pg.containsSym σ = true ∧ loanOf σ p = ℓ := by
  dsimp only [fanoutExtraValsExpandPath] at hv
  rw [List.mem_flatMap] at hv
  rcases hv with ⟨pg, hpg, hv_pg⟩
  cases pg with
  | projBorrows σ τ R =>
    cases cOpt with
    | some c =>
      dsimp only at hv_pg
      split at hv_pg
      · obtain ⟨p, hp⟩ := expandSymProjBorrowsVals_containsLoan_imp loanOf σ (some c) ℓ []
          (substGTySym θ τ) (List.any_eq_true.mpr ⟨v, hv_pg, hln⟩)
        exact ⟨.projBorrows σ τ R, hpg, σ, p, by simp [GAbsProj.containsSym], hp⟩
      · cases hv_pg
    | none =>
      dsimp only at hv_pg
      split at hv_pg
      · obtain ⟨p, hp⟩ := expandSymProjBorrowsVals_containsLoan_imp loanOf σ none ℓ []
          (substGTySym θ τ) (List.any_eq_true.mpr ⟨v, hv_pg, hln⟩)
        exact ⟨.projBorrows σ τ R, hpg, σ, p, by simp [GAbsProj.containsSym], hp⟩
      · cases hv_pg
  | projLoans σ τ R =>
    cases cOpt with
    | some c =>
      dsimp only at hv_pg
      split at hv_pg
      · obtain ⟨p, hp⟩ := expandSymProjLoansVals_containsLoan_imp loanOf σ (some c) ℓ []
          (substGTySym θ τ) (List.any_eq_true.mpr ⟨v, hv_pg, hln⟩)
        exact ⟨.projLoans σ τ R, hpg, σ, p, by simp [GAbsProj.containsSym], hp⟩
      · cases hv_pg
    | none =>
      dsimp only at hv_pg
      split at hv_pg
      · obtain ⟨p, hp⟩ := expandSymProjLoansVals_containsLoan_imp loanOf σ none ℓ []
          (substGTySym θ τ) (List.any_eq_true.mpr ⟨v, hv_pg, hln⟩)
        exact ⟨.projLoans σ τ R, hpg, σ, p, by simp [GAbsProj.containsSym], hp⟩
      · cases hv_pg
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hv_pg

private theorem fanoutMappedProjsExpandPath_mem_unpack_top (tps : List TyParamDecl) (θ : TySubst)
    (cOpt : Option LLBC.RegionVar) (projs : List GAbsProj) {pc : LLBCSharp.AbsProj}
    (hpc : pc ∈ fanoutMappedProjsExpandPath tps θ cOpt projs) :
    ∃ pg ∈ projs,
      (match cOpt with
        | some c => substGAbsProjAt? tps θ c pg = some pc
        | none => substGAbsProjDedup? tps θ pg = some pc) := by
  cases cOpt with
  | some c =>
    dsimp only [fanoutMappedProjsExpandPath] at hpc
    rw [List.mem_filterMap] at hpc
    rcases hpc with ⟨pg, hpg, hp⟩
    refine ⟨pg, hpg, ?_⟩
    cases pg <;> dsimp only at hp
    · split at hp
      · cases hp
      · exact hp
    · split at hp
      · cases hp
      · exact hp
    · exact hp
    · exact hp
  | none =>
    dsimp only [fanoutMappedProjsExpandPath] at hpc
    rw [List.mem_filterMap] at hpc
    rcases hpc with ⟨pg, hpg, hp⟩
    refine ⟨pg, hpg, ?_⟩
    cases pg <;> dsimp only at hp
    · split at hp
      · cases hp
      · exact hp
    · split at hp
      · cases hp
      · exact hp
    · exact hp
    · exact hp

private theorem containsLoan_substGAbsProjDedup?_of_some_ef_top {tps : List TyParamDecl} {θ : TySubst}
    {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (h : substGAbsProjDedup? tps θ pg = some pc) (hc : pc.containsLoan ℓ = true) :
    pg.containsLoan ℓ = true := by
  cases pg <;> dsimp only [substGAbsProjDedup?] at h <;> split at h
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hc
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hc
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hc
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hc

private theorem containsLoan_substGAbsProjAt?_of_some_ef_top {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (h : substGAbsProjAt? tps θ c pg = some pc) (hc : pc.containsLoan ℓ = true) :
    pg.containsLoan ℓ = true := by
  cases pg <;> dsimp only [substGAbsProjAt?] at h <;> split at h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hc
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hc
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hc
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hc
  · cases h

theorem lowerFlatAbsMapExpandFanout_containsLoan_imp (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (A : LLBC.RegionVar → List GVal × List GAbsProj) (P M : LLBC.RegionVar → List GAbsProj)
    {ℓ : LLBC.Loan} :
    LLBCSharp.AbsMap.containsLoan (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A M) ℓ →
      GAbsMap.containsLoan A P M ℓ ∨ ∃ σ₀ p, GAbsMap.containsSym A P M σ₀ ∧ loanOf σ₀ p = ℓ := by
  rintro ⟨r, ⟨w, hw, hwl⟩ | ⟨pc, hpc, hpcl⟩⟩
  · dsimp only [lowerFlatAbsMapExpandFanout] at hw
    split at hw
    · rw [List.mem_append] at hw
      rcases hw with hw | hw
      · rw [List.mem_map] at hw
        obtain ⟨vg, hvg, rfl⟩ := hw
        rcases substGValExpandPath_containsLoan_imp loanOf symOf θ ℓ hwl with hl | ⟨σ₀, p, hs, hp⟩
        · exact Or.inl ⟨r, Or.inl (List.any_eq_true.mpr ⟨vg, hvg, hl⟩)⟩
        · exact Or.inr ⟨σ₀, p, ⟨r, Or.inl (List.any_eq_true.mpr ⟨vg, hvg, hs⟩)⟩, hp⟩
      · obtain ⟨pg, hpg, σ₀, p, hs, hp⟩ :=
          fanoutExtraValsExpandPath_containsLoan_imp_top loanOf tps θ none (A r).2 hw hwl
        exact Or.inr ⟨σ₀, p, ⟨r, Or.inr (Or.inl (List.any_eq_true.mpr ⟨pg, hpg, hs⟩))⟩, hp⟩
    · cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
      | none => rw [hf] at hw; cases hw
      | some tp =>
        rw [hf] at hw; dsimp only at hw
        cases hreg : tp.implicitRegion with
        | none => rw [hreg] at hw; cases hw
        | some r_tp =>
          rw [hreg] at hw; dsimp only at hw
          obtain ⟨pg, hpg, σ₀, p, hs, hp⟩ :=
            fanoutExtraValsExpandPath_containsLoan_imp_top loanOf tps θ (some r) (M r_tp) hw hwl
          exact Or.inr ⟨σ₀, p, ⟨r_tp, Or.inr (Or.inr (Or.inr (List.any_eq_true.mpr ⟨pg, hpg, hs⟩)))⟩, hp⟩
  · dsimp only [lowerFlatAbsMapExpandFanout] at hpc
    split at hpc
    · obtain ⟨pg, hpg, hpm⟩ := fanoutMappedProjsExpandPath_mem_unpack_top tps θ none (A r).2 hpc
      exact Or.inl ⟨r, Or.inr (Or.inl (List.any_eq_true.mpr ⟨pg, hpg,
        containsLoan_substGAbsProjDedup?_of_some_ef_top hpm hpcl⟩))⟩
    · cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
      | none => rw [hf] at hpc; cases hpc
      | some tp =>
        rw [hf] at hpc; dsimp only at hpc
        cases hreg : tp.implicitRegion with
        | none => rw [hreg] at hpc; cases hpc
        | some r_tp =>
          rw [hreg] at hpc; dsimp only at hpc
          obtain ⟨pg, hpg, hpm⟩ := fanoutMappedProjsExpandPath_mem_unpack_top tps θ (some r) (M r_tp) hpc
          exact Or.inl ⟨r_tp, Or.inr (Or.inr (Or.inr (List.any_eq_true.mpr ⟨pg, hpg,
            containsLoan_substGAbsProjAt?_of_some_ef_top hpm hpcl⟩)))⟩

private theorem containsSym_substGAbsProjDedup?_of_some_ef_top {tps : List TyParamDecl} {θ : TySubst}
    {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {σ : LLBCSharp.SymId}
    (h : substGAbsProjDedup? tps θ pg = some pc) (hc : pc.containsSym σ = true) :
    pg.containsSym σ = true := by
  cases pg <;> dsimp only [substGAbsProjDedup?] at h
  · split at h <;> cases h; exact hc
  · split at h <;> cases h; exact hc
  · split at h <;> cases h; simp [LLBCSharp.AbsProj.containsSym] at hc
  · split at h <;> cases h; simp [LLBCSharp.AbsProj.containsSym] at hc

private theorem containsSym_substGAbsProjAt?_of_some_ef_top {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {σ : LLBCSharp.SymId}
    (h : substGAbsProjAt? tps θ c pg = some pc) (hc : pc.containsSym σ = true) :
    pg.containsSym σ = true := by
  cases pg <;> dsimp only [substGAbsProjAt?] at h
  · split at h <;> cases h; exact hc
  · split at h <;> cases h; exact hc
  · split at h <;> cases h; simp [LLBCSharp.AbsProj.containsSym] at hc
  · split at h <;> cases h; simp [LLBCSharp.AbsProj.containsSym] at hc

private theorem fanoutExtraValsExpandPath_containsSym_false (loanOf : PathLoanFn)
    (tps : List TyParamDecl) (θ : TySubst) (cOpt : Option LLBC.RegionVar)
    (projs : List GAbsProj) (σ : LLBCSharp.SymId) :
    (fanoutExtraValsExpandPath loanOf tps θ cOpt projs).any (·.containsSym σ) = false := by
  dsimp only [fanoutExtraValsExpandPath]
  rw [Bool.eq_false_iff]
  intro h
  rw [List.any_eq_true] at h
  rcases h with ⟨v, hv, hvc⟩
  rw [List.mem_flatMap] at hv
  obtain ⟨pg, _, hvm⟩ := hv
  cases pg with
  | projBorrows σ₀ τ R =>
    cases cOpt with
    | some c =>
      dsimp only at hvm
      split at hvm
      · have hf := expandSymProjBorrowsVals_containsSym_false loanOf σ₀ (some c) σ [] (substGTySym θ τ)
        rw [Bool.eq_false_iff] at hf; exact hf (List.any_eq_true.mpr ⟨v, hvm, hvc⟩)
      · cases hvm
    | none =>
      dsimp only at hvm
      split at hvm
      · have hf := expandSymProjBorrowsVals_containsSym_false loanOf σ₀ none σ [] (substGTySym θ τ)
        rw [Bool.eq_false_iff] at hf; exact hf (List.any_eq_true.mpr ⟨v, hvm, hvc⟩)
      · cases hvm
  | projLoans σ₀ τ R =>
    cases cOpt with
    | some c =>
      dsimp only at hvm
      split at hvm
      · have hf := expandSymProjLoansVals_containsSym_false loanOf σ₀ (some c) σ [] (substGTySym θ τ)
        rw [Bool.eq_false_iff] at hf; exact hf (List.any_eq_true.mpr ⟨v, hvm, hvc⟩)
      · cases hvm
    | none =>
      dsimp only at hvm
      split at hvm
      · have hf := expandSymProjLoansVals_containsSym_false loanOf σ₀ none σ [] (substGTySym θ τ)
        rw [Bool.eq_false_iff] at hf; exact hf (List.any_eq_true.mpr ⟨v, hvm, hvc⟩)
      · cases hvm
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hvm

theorem lowerFlatAbsMapExpandFanout_containsSym_imp (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (A : LLBC.RegionVar → List GVal × List GAbsProj) (P M : LLBC.RegionVar → List GAbsProj)
    {σ : LLBCSharp.SymId} :
    LLBCSharp.AbsMap.containsSym (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A M) σ →
      GAbsMap.containsSym A P M σ ∨ ∃ σ₀ p, GAbsMap.containsSym A P M σ₀ ∧ symOf σ₀ p = σ := by
  rintro ⟨r, ⟨w, hw, hws⟩ | ⟨pc, hpc, hpcs⟩⟩
  · dsimp only [lowerFlatAbsMapExpandFanout] at hw
    split at hw
    · rw [List.mem_append] at hw
      rcases hw with hw | hw
      · rw [List.mem_map] at hw
        obtain ⟨vg, hvg, rfl⟩ := hw
        rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ hws with hs | ⟨σ₀, p, hs, hp⟩
        · exact Or.inl ⟨r, Or.inl (List.any_eq_true.mpr ⟨vg, hvg, hs⟩)⟩
        · exact Or.inr ⟨σ₀, p, ⟨r, Or.inl (List.any_eq_true.mpr ⟨vg, hvg, hs⟩)⟩, hp⟩
      · have hf := Bool.eq_false_iff.mp (fanoutExtraValsExpandPath_containsSym_false loanOf tps θ none (A r).2 σ)
        exact absurd (List.any_eq_true.mpr ⟨w, hw, hws⟩) hf
    · cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
      | none => rw [hf] at hw; cases hw
      | some tp =>
        rw [hf] at hw; dsimp only at hw
        cases hreg : tp.implicitRegion with
        | none => rw [hreg] at hw; cases hw
        | some r_tp =>
          rw [hreg] at hw; dsimp only at hw
          have hf2 := Bool.eq_false_iff.mp (fanoutExtraValsExpandPath_containsSym_false loanOf tps θ (some r) (M r_tp) σ)
          exact absurd (List.any_eq_true.mpr ⟨w, hw, hws⟩) hf2
  · dsimp only [lowerFlatAbsMapExpandFanout] at hpc
    split at hpc
    · obtain ⟨pg, hpg, hpm⟩ := fanoutMappedProjsExpandPath_mem_unpack_top tps θ none (A r).2 hpc
      exact Or.inl ⟨r, Or.inr (Or.inl (List.any_eq_true.mpr ⟨pg, hpg,
        containsSym_substGAbsProjDedup?_of_some_ef_top hpm hpcs⟩))⟩
    · cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
      | none => rw [hf] at hpc; cases hpc
      | some tp =>
        rw [hf] at hpc; dsimp only at hpc
        cases hreg : tp.implicitRegion with
        | none => rw [hreg] at hpc; cases hpc
        | some r_tp =>
          rw [hreg] at hpc; dsimp only at hpc
          obtain ⟨pg, hpg, hpm⟩ := fanoutMappedProjsExpandPath_mem_unpack_top tps θ (some r) (M r_tp) hpc
          exact Or.inl ⟨r_tp, Or.inr (Or.inr (Or.inr (List.any_eq_true.mpr ⟨pg, hpg,
            containsSym_substGAbsProjAt?_of_some_ef_top hpm hpcs⟩)))⟩

theorem tps_find_allRegions_unique_top {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    {tp : TyParamDecl} {r : LLBC.RegionVar}
    (htp : tp ∈ tps) (hnb : tp.noBorrows = false)
    (hr : r ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) :
    tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r) =
      some tp := by
  cases hf : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hf tp htp
    simp [hnb] at hnone
    exact hnone hr
  | some tp' =>
    have hmem' := List.mem_of_find?_eq_some hf
    have hsat := List.find?_some (p := fun tp' : TyParamDecl => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r) hf
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hsat
    have hid : tp'.id = tp.id :=
      Classical.byContradiction fun hne =>
        (hval tp htp).2.2.2.2.2.2.2.2.2.2.1 tp' hmem' hne r hr hsat.2
    rw [nodup_find_eq_of_id_top hnd_id hmem' htp hid]

private theorem expandSymProjBorrowsVals_eq_nil_of_not_mem (loanOf : PathLoanFn)
    (σ : LLBCSharp.SymId) (r : LLBC.RegionVar) :
    ∀ (path : List Bool) (τ : LLBCSharp.Ty),
      r ∉ τ.allRegions →
      expandSymProjBorrowsVals loanOf σ (some r) path τ = []
  | path, .pair τ₀ τ₁, hr => by
    simp only [LLBCSharp.Ty.allRegions, List.mem_append, not_or] at hr
    simp [expandSymProjBorrowsVals,
      expandSymProjBorrowsVals_eq_nil_of_not_mem loanOf σ r (path ++ [false]) τ₀ hr.1,
      expandSymProjBorrowsVals_eq_nil_of_not_mem loanOf σ r (path ++ [true]) τ₁ hr.2]
  | path, .refMut ρ τ_in, hr => by
    simp only [LLBCSharp.Ty.allRegions, List.mem_cons, not_or] at hr
    dsimp only [expandSymProjBorrowsVals]
    have hne : (ρ == r) = false := beq_false_of_ne (Ne.symm hr.1)
    simp [hne]
  | _, .bool, _ | _, .int, _ | _, .unit, _ | _, .rawPtr _, _
  | _, .sum _ _, _ | _, .ref _ _, _ | _, .unsafeCell _, _ | _, .adt _, _ => rfl

private theorem expandSymProjLoansVals_eq_nil_of_not_mem (loanOf : PathLoanFn)
    (σ : LLBCSharp.SymId) (r : LLBC.RegionVar) :
    ∀ (path : List Bool) (τ : LLBCSharp.Ty),
      r ∉ τ.allRegions →
      expandSymProjLoansVals loanOf σ (some r) path τ = []
  | path, .pair τ₀ τ₁, hr => by
    simp only [LLBCSharp.Ty.allRegions, List.mem_append, not_or] at hr
    simp [expandSymProjLoansVals,
      expandSymProjLoansVals_eq_nil_of_not_mem loanOf σ r (path ++ [false]) τ₀ hr.1,
      expandSymProjLoansVals_eq_nil_of_not_mem loanOf σ r (path ++ [true]) τ₁ hr.2]
  | path, .refMut ρ τ_in, hr => by
    simp only [LLBCSharp.Ty.allRegions, List.mem_cons, not_or] at hr
    dsimp only [expandSymProjLoansVals]
    have hne : (ρ == r) = false := beq_false_of_ne (Ne.symm hr.1)
    simp [hne]
  | _, .bool, _ | _, .int, _ | _, .unit, _ | _, .rawPtr _, _
  | _, .sum _ _, _ | _, .ref _ _, _ | _, .unsafeCell _, _ | _, .adt _, _ => rfl

private theorem lowerFlatAbsMapExpandFanout_symProjTvar_borrows (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar} (σ_ext : LLBCSharp.SymId)
    (htp : tp ∈ tps) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
    (hsh : flatTvarShapeOkExpandFanout (substGTySym θ (.tvar tp.id)) = true) :
    lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
      (fun _ => ([], []))
      (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
    fun r => (expandSymProjBorrowsVals loanOf σ_ext (some r) [] (substGTySym θ (.tvar tp.id)), []) := by
  funext r
  dsimp only [lowerFlatAbsMapExpandFanout]
  split
  · next hfn =>
    simp only [List.map_nil, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath,
      List.flatMap_nil, List.filterMap_nil, List.append_nil]
    have hnot : r ∉ (substGTySym θ (.tvar tp.id)).allRegions := by
      intro hm
      exact (hval tp htp).2.2.2.2.2.2.2.2.2.1 r hm (List.contains_iff_mem.mp hfn)
    rw [expandSymProjBorrowsVals_eq_nil_of_not_mem loanOf σ_ext r [] _ hnot]
  · cases hf : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r) with
    | none =>
      dsimp only
      have hnot : r ∉ (substGTySym θ (.tvar tp.id)).allRegions := by
        intro hm
        have hnone := List.find?_eq_none.mp hf tp htp
        simp [hnb] at hnone
        exact hnone hm
      rw [expandSymProjBorrowsVals_eq_nil_of_not_mem loanOf σ_ext r [] _ hnot]
    | some tp' =>
      dsimp only
      have hmem' := List.mem_of_find?_eq_some hf
      have hsat := List.find?_some (p := fun tp' : TyParamDecl => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r) hf
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hsat
      cases hreg' : tp'.implicitRegion with
      | none =>
        dsimp only
        have hnot : r ∉ (substGTySym θ (.tvar tp.id)).allRegions := by
          intro hm
          have heq := tps_find_allRegions_unique_top hval hnd_id htp hnb hm
          rw [hf, Option.some.injEq] at heq
          rw [heq, hreg] at hreg'; cases hreg'
        rw [expandSymProjBorrowsVals_eq_nil_of_not_mem loanOf σ_ext r [] _ hnot]
      | some r_tp' =>
        dsimp only
        by_cases hid : tp'.id = tp.id
        · have heq := nodup_find_eq_of_id_top hnd_id hmem' htp hid
          subst heq
          have hr_eq : r_tp' = r_tp := Option.some.inj (hreg'.symm.trans hreg)
          subst hr_eq
          have hmap := mapRegion_eq_allRegions_of_imp tps θ hnd_id himp_uniq htp hreg
          simp only [beq_self_eq_true, ↓reduceIte, fanoutExtraValsExpandPath,
            fanoutMappedProjsExpandPath, List.flatMap_cons, List.flatMap_nil,
            List.filterMap_cons, List.filterMap_nil, List.append_nil]
          rw [hmap]
          have hrm : r ∈ (substGTySym θ (.tvar tp'.id)).allRegions := hsat.2
          simp [hrm, hsh]
        · have hne_imp : r_tp' ≠ r_tp := fun heq =>
            himp_uniq tp htp tp' hmem' hid (by simp [hreg]) (by simp [hreg', heq, hreg])
          have hbf : (r_tp' == r_tp) = false := beq_false_of_ne hne_imp
          have hnot : r ∉ (substGTySym θ (.tvar tp.id)).allRegions := fun hm =>
            (hval tp htp).2.2.2.2.2.2.2.2.2.2.1 tp' hmem' hid r hm hsat.2
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, fanoutExtraValsExpandPath,
            fanoutMappedProjsExpandPath, List.flatMap_nil, List.filterMap_nil]
          rw [expandSymProjBorrowsVals_eq_nil_of_not_mem loanOf σ_ext r [] _ hnot]

theorem lowerFlatAbsMapExpandFanout_symProjTvar_loans (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar} (σ : LLBCSharp.SymId)
    (htp : tp ∈ tps) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
    (hsh : flatTvarShapeOkExpandFanout (substGTySym θ (.tvar tp.id)) = true) :
    lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
      (fun _ => ([], []))
      (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
    fun r => (expandSymProjLoansVals loanOf σ (some r) [] (substGTySym θ (.tvar tp.id)), []) := by
  funext r
  dsimp only [lowerFlatAbsMapExpandFanout]
  split
  · next hfn =>
    simp only [List.map_nil, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath,
      List.flatMap_nil, List.filterMap_nil, List.append_nil]
    have hnot : r ∉ (substGTySym θ (.tvar tp.id)).allRegions := by
      intro hm
      exact (hval tp htp).2.2.2.2.2.2.2.2.2.1 r hm (List.contains_iff_mem.mp hfn)
    rw [expandSymProjLoansVals_eq_nil_of_not_mem loanOf σ r [] _ hnot]
  · cases hf : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r) with
    | none =>
      dsimp only
      have hnot : r ∉ (substGTySym θ (.tvar tp.id)).allRegions := by
        intro hm
        have hnone := List.find?_eq_none.mp hf tp htp
        simp [hnb] at hnone
        exact hnone hm
      rw [expandSymProjLoansVals_eq_nil_of_not_mem loanOf σ r [] _ hnot]
    | some tp' =>
      dsimp only
      have hmem' := List.mem_of_find?_eq_some hf
      have hsat := List.find?_some (p := fun tp' : TyParamDecl => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r) hf
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hsat
      cases hreg' : tp'.implicitRegion with
      | none =>
        dsimp only
        have hnot : r ∉ (substGTySym θ (.tvar tp.id)).allRegions := by
          intro hm
          have heq := tps_find_allRegions_unique_top hval hnd_id htp hnb hm
          rw [hf, Option.some.injEq] at heq
          rw [heq, hreg] at hreg'; cases hreg'
        rw [expandSymProjLoansVals_eq_nil_of_not_mem loanOf σ r [] _ hnot]
      | some r_tp' =>
        dsimp only
        by_cases hid : tp'.id = tp.id
        · have heq := nodup_find_eq_of_id_top hnd_id hmem' htp hid
          subst heq
          have hr_eq : r_tp' = r_tp := Option.some.inj (hreg'.symm.trans hreg)
          subst hr_eq
          have hmap := mapRegion_eq_allRegions_of_imp tps θ hnd_id himp_uniq htp hreg
          simp only [beq_self_eq_true, ↓reduceIte, fanoutExtraValsExpandPath,
            fanoutMappedProjsExpandPath, List.flatMap_cons, List.flatMap_nil,
            List.filterMap_cons, List.filterMap_nil, List.append_nil]
          rw [hmap]
          have hrm : r ∈ (substGTySym θ (.tvar tp'.id)).allRegions := hsat.2
          simp [hrm, hsh]
        · have hne_imp : r_tp' ≠ r_tp := fun heq =>
            himp_uniq tp htp tp' hmem' hid (by simp [hreg]) (by simp [hreg', heq, hreg])
          have hbf : (r_tp' == r_tp) = false := beq_false_of_ne hne_imp
          have hnot : r ∉ (substGTySym θ (.tvar tp.id)).allRegions := fun hm =>
            (hval tp htp).2.2.2.2.2.2.2.2.2.2.1 tp' hmem' hid r hm hsat.2
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, fanoutExtraValsExpandPath,
            fanoutMappedProjsExpandPath, List.flatMap_nil, List.filterMap_nil]
          rw [expandSymProjLoansVals_eq_nil_of_not_mem loanOf σ r [] _ hnot]

/-! ### `InitExternGen` & `ProjOutputGen` Lowering -/

theorem gabsMap_containsLoan_merge_top {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {ℓ : LLBC.Loan} :
    (GAbsMap.containsLoan A₀ P₀ M₀ ℓ ∨ GAbsMap.containsLoan A₁ P₁ M₁ ℓ) →
    GAbsMap.containsLoan (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) ℓ := by
  rintro (⟨r, hr⟩ | ⟨r, hr⟩) <;> refine ⟨r, ?_⟩
  · rcases hr with hr | hr | hr | hr
    · exact Or.inl (by simp [List.any_append, hr])
    · exact Or.inr (Or.inl (by simp [List.any_append, hr]))
    · exact Or.inr (Or.inr (Or.inl (by simp [List.any_append, hr])))
    · exact Or.inr (Or.inr (Or.inr (by simp [List.any_append, hr])))
  · rcases hr with hr | hr | hr | hr
    · exact Or.inl (by simp [List.any_append, hr])
    · exact Or.inr (Or.inl (by simp [List.any_append, hr]))
    · exact Or.inr (Or.inr (Or.inl (by simp [List.any_append, hr])))
    · exact Or.inr (Or.inr (Or.inr (by simp [List.any_append, hr])))

theorem gabsMap_containsSym_merge_top {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {σ : LLBCSharp.SymId} :
    (GAbsMap.containsSym A₀ P₀ M₀ σ ∨ GAbsMap.containsSym A₁ P₁ M₁ σ) →
    GAbsMap.containsSym (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) σ := by
  rintro (⟨r, hr⟩ | ⟨r, hr⟩) <;> refine ⟨r, ?_⟩
  · rcases hr with hr | hr | hr | hr
    · exact Or.inl (by simp [List.any_append, hr])
    · exact Or.inr (Or.inl (by simp [List.any_append, hr]))
    · exact Or.inr (Or.inr (Or.inl (by simp [List.any_append, hr])))
    · exact Or.inr (Or.inr (Or.inr (by simp [List.any_append, hr])))
  · rcases hr with hr | hr | hr | hr
    · exact Or.inl (by simp [List.any_append, hr])
    · exact Or.inr (Or.inl (by simp [List.any_append, hr]))
    · exact Or.inr (Or.inr (Or.inl (by simp [List.any_append, hr])))
    · exact Or.inr (Or.inr (Or.inr (by simp [List.any_append, hr])))

private theorem initExternGen_vals_noSym {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy} {A P M}, InitExternGen tps Ω τ A P M →
      ∀ r v σ, v ∈ (A r).1 → v.containsSym σ = false
  | _, _, _, _, .symbolic _ => fun _ _ _ hv => by cases hv
  | _, _, _, _, .pair h₀ h₁ _ _ => fun r v σ hv =>
    (List.mem_append.mp hv).elim (initExternGen_vals_noSym h₀ r v σ) (initExternGen_vals_noSym h₁ r v σ)
  | _, _, _, _, .shared _ _ => fun _ _ _ hv => by
    dsimp only at hv
    split at hv
    · simp only [List.mem_singleton] at hv; subst hv; rfl
    · cases hv
  | _, _, _, _, .mutPlain _ _ => fun _ _ _ hv => by
    dsimp only at hv
    split at hv
    · simp only [List.mem_singleton] at hv; subst hv; rfl
    · cases hv
  | _, _, _, _, .mutNestedTvar _ _ _ _ _ _ => fun _ _ _ hv => by
    dsimp only at hv
    split at hv
    · simp only [List.mem_singleton] at hv; subst hv; rfl
    · cases hv
  | _, _, _, _, .symProjTvar _ _ _ _ => fun _ _ _ hv => by cases hv
  | _, _, _, _, .symProjAdt _ _ _ => fun _ _ _ hv => by cases hv

private theorem initExternGenList_vals_noSym {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τs : List GTy} {A P M}, InitExternGenList tps Ω τs A P M →
      ∀ r v σ, v ∈ (A r).1 → v.containsSym σ = false
  | _, _, _, _, .nil => fun _ _ _ hv => by cases hv
  | _, _, _, _, .cons hh ht _ _ => fun r v σ hv =>
    (List.mem_append.mp hv).elim (initExternGen_vals_noSym hh r v σ) (initExternGenList_vals_noSym ht r v σ)

theorem lowerFlatAbsMapExpandFanout_containsSym_of_noSymVals (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hno : ∀ r v σ, v ∈ (A r).1 → v.containsSym σ = false) {σ : LLBCSharp.SymId} :
    LLBCSharp.AbsMap.containsSym (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A M) σ →
      GAbsMap.containsSym A P M σ := by
  rintro ⟨r, ⟨w, hw, hws⟩ | ⟨pc, hpc, hpcs⟩⟩
  · dsimp only [lowerFlatAbsMapExpandFanout] at hw
    split at hw
    · rw [List.mem_append] at hw
      rcases hw with hw | hw
      · rw [List.mem_map] at hw
        obtain ⟨vg, hvg, rfl⟩ := hw
        rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ hws with hs | ⟨σ₀, _, hs, _⟩
        · rw [hno r vg σ hvg] at hs; cases hs
        · rw [hno r vg σ₀ hvg] at hs; cases hs
      · have hf := fanoutExtraValsExpandPath_containsSym_false loanOf tps θ none (A r).2 σ
        rw [Bool.eq_false_iff] at hf; exact absurd (List.any_eq_true.mpr ⟨w, hw, hws⟩) hf
    · cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
      | none => rw [hf] at hw; cases hw
      | some tp =>
        cases hreg : tp.implicitRegion with
        | none => rw [hf] at hw; dsimp only at hw; rw [hreg] at hw; cases hw
        | some r_tp =>
          rw [hf] at hw; dsimp only at hw; rw [hreg] at hw
          have hf2 := fanoutExtraValsExpandPath_containsSym_false loanOf tps θ (some r) (M r_tp) σ
          rw [Bool.eq_false_iff] at hf2; exact absurd (List.any_eq_true.mpr ⟨w, hw, hws⟩) hf2
  · dsimp only [lowerFlatAbsMapExpandFanout] at hpc
    split at hpc
    · obtain ⟨pg, hpg, hpm⟩ := fanoutMappedProjsExpandPath_mem_unpack_top tps θ none (A r).2 hpc
      exact ⟨r, Or.inr (Or.inl (List.any_eq_true.mpr ⟨pg, hpg,
        containsSym_substGAbsProjDedup?_of_some_ef_top hpm hpcs⟩))⟩
    · cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
      | none => rw [hf] at hpc; cases hpc
      | some tp =>
        cases hreg : tp.implicitRegion with
        | none => rw [hf] at hpc; dsimp only at hpc; rw [hreg] at hpc; cases hpc
        | some r_tp =>
          rw [hf] at hpc; dsimp only at hpc; rw [hreg] at hpc
          obtain ⟨pg, hpg, hpm⟩ := fanoutMappedProjsExpandPath_mem_unpack_top tps θ (some r) (M r_tp) hpc
          exact ⟨r_tp, Or.inr (Or.inr (Or.inr (List.any_eq_true.mpr ⟨pg, hpg,
            containsSym_substGAbsProjAt?_of_some_ef_top hpm hpcs⟩)))⟩

theorem initExternGen_adtOnly_ef {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy} {A P M}, InitExternGen tps Ω τ A P M → AdtOnlyProjsInA A
  | _, _, _, _, .symbolic _ => fun _ _ hp => by cases hp
  | _, _, _, _, .pair h₀ h₁ _ _ => fun r p hp =>
    (List.mem_append.mp hp).elim (initExternGen_adtOnly_ef h₀ r p) (initExternGen_adtOnly_ef h₁ r p)
  | _, _, _, _, .shared _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, .mutPlain _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, .mutNestedTvar _ _ _ _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, .symProjTvar _ _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, .symProjAdt (s := s) _ _ _ => fun r p hp => by
    dsimp only at hp
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; trivial
    · cases hp

theorem initExternGenList_adtOnly_ef {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τs : List GTy} {A P M}, InitExternGenList tps Ω τs A P M → AdtOnlyProjsInA A
  | _, _, _, _, .nil => fun _ _ hp => by cases hp
  | _, _, _, _, .cons hh ht _ _ => fun r p hp =>
    (List.mem_append.mp hp).elim (initExternGen_adtOnly_ef hh r p) (initExternGenList_adtOnly_ef ht r p)

theorem projOutputGen_adtOnly_ef {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A P M}, ProjOutputGen tps Ω τ v A P M → AdtOnlyProjsInA A
  | _, _, _, _, _, .symbolic _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, _, .pair h₀ h₁ _ => fun r p hp =>
    (List.mem_append.mp hp).elim (projOutputGen_adtOnly_ef h₀ r p) (projOutputGen_adtOnly_ef h₁ r p)
  | _, _, _, _, _, .shared _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, _, .mutPlain _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, _, .mutNestedTvar _ _ _ _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, _, .symProjTvar _ _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, _, .symProjAdt (s := s) _ _ _ => fun r p hp => by
    dsimp only at hp
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; trivial
    · cases hp

theorem projOutputGenList_adtOnly_ef {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τs : List GTy} {vs : List GVal} {A P M},
      ProjOutputGenList tps Ω τs vs A P M → AdtOnlyProjsInA A
  | _, _, _, _, _, .nil => fun _ _ hp => by cases hp
  | _, _, _, _, _, .cons hh ht _ => fun r p hp =>
    (List.mem_append.mp hp).elim (projOutputGen_adtOnly_ef hh r p) (projOutputGenList_adtOnly_ef ht r p)

theorem stateEmpty_freshLoan_top (ℓ : LLBC.Loan) :
    LLBCSharp.State.empty.FreshLoan ℓ := by
  intro h
  simp only [LLBCSharp.State.containsLoan, LLBCSharp.State.empty] at h
  rcases h with ⟨_, _, hg, _⟩ | h
  · change Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) ∅ _ = some _ at hg
    rw [Iris.Std.LawfulPartialMap.get?_empty (M := LLBCSharp.StateF)] at hg
    cases hg
  · simp at h

theorem stateEmpty_freshSym_top (σ : LLBCSharp.SymId) :
    LLBCSharp.State.empty.FreshSym σ := by
  intro h
  simp only [LLBCSharp.State.containsSym, LLBCSharp.State.empty] at h
  rcases h with ⟨_, _, hg, _⟩ | h
  · change Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) ∅ _ = some _ at hg
    rw [Iris.Std.LawfulPartialMap.get?_empty (M := LLBCSharp.StateF)] at hg
    cases hg
  · simp at h

theorem noMutAroundBorrowsEF_refMut_not_pair {tps : List TyParamDecl} {θ : TySubst}
    {ρ : LLBC.RegionVar} {tp : TyParamDecl}
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hn : noMutAroundBorrowsEF tps θ (.refMut ρ (.tvar tp.id)) = true)
    (htp : tp ∈ tps) (hnb : tp.noBorrows = false) :
    (substGTySym θ (.tvar tp.id)).hasBorrows = false ∧
    (match substGTySym θ (.tvar tp.id) with | .pair _ _ => false | _ => true) = true := by
  simp only [noMutAroundBorrowsEF, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hn
  rcases hn.2 with hb | ⟨hb, hnp⟩
  · exfalso
    have hfind : tps.find? (·.id == tp.id) = some tp := by
      cases hf : tps.find? (·.id == tp.id) with
      | none =>
        have hfalse := List.find?_eq_none.mp hf tp htp
        simp at hfalse
      | some tp' =>
        have hid : tp'.id = tp.id := by
          have hs := List.find?_some (p := fun x : TyParamDecl => x.id == tp.id) hf
          simpa using hs
        rw [nodup_find_eq_of_id_top hnd_id (List.mem_of_find?_eq_some hf) htp hid]
    have htrue : (GTy.tvar tp.id).hasBorrowsOf tps = true := by
      dsimp only [GTy.hasBorrowsOf]
      rw [hfind]; simp [hnb]
    rw [htrue] at hb; cases hb
  · exact ⟨hb, hnp⟩

theorem expandSymBVal_eq_sym_of_not_pair {loanOf : PathLoanFn} {symOf : PathSymFn}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}
    (hb : τ.hasBorrows = false)
    (hnp : (match τ with | .pair _ _ => false | _ => true) = true) :
    expandSymBVal loanOf symOf σ [] τ = .sym σ τ := by
  cases τ with
  | pair _ _ => simp at hnp
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hb
  | bool | int | unit | rawPtr _ => rfl
  | sum _ _ | unsafeCell _ | adt _ => simp [expandSymBVal, hb]

theorem substGTySym_adt_hasBorrows_of_regs {θ : TySubst} {s : GAdtSpec}
    (hregs : s.regionArgs ≠ []) :
    (substGTySym θ (.adt s)).hasBorrows = true := by
  cases s with | mk nm args szm1 m fr se sy cp rs bms =>
  dsimp only [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs]
  cases rs with
  | nil => exact absurd rfl hregs
  | cons _ _ => simp [LLBC.AdtSpec.regionArgs]

mutual
theorem tyList_hasBorrows_false_containsRegion_false_top (r : LLBC.RegionVar) :
    ∀ (xs : LLBC.TyList), xs.hasBorrows = false → xs.containsRegion r = false
  | .nil, _ => rfl
  | .cons x xs', h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.containsRegion,
      ty_hasBorrows_false_containsRegion_false_top r x h.1,
      tyList_hasBorrows_false_containsRegion_false_top r xs' h.2]

theorem ty_hasBorrows_false_containsRegion_false_top (r : LLBC.RegionVar) :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = false → τ.containsRegion r = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.containsRegion,
      ty_hasBorrows_false_containsRegion_false_top r τ₀ h.1,
      ty_hasBorrows_false_containsRegion_false_top r τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ, h => ty_hasBorrows_false_containsRegion_false_top r τ h
  | .adt s, h => by
    cases s with | mk _ args _ _ _ rs _ =>
    simp only [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, Bool.or_eq_false_iff] at h
    have hrs : rs = [] := by cases rs <;> simp_all
    simp [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, hrs,
      tyList_hasBorrows_false_containsRegion_false_top r args h.2]
end

theorem initExternGen_subst_flat_expand_fanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hflatTvar : ∀ tp ∈ tps, tp.noBorrows = false →
      flatTvarShapeOkExpandFanout (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hinjLoan : PathFnInjective loanOf) :
    ∀ {τ : GTy} {A P M},
      InitExternGen tps (GState.mk [] [] 0 0 0) τ A P M →
      explicitRegsInEF fnRegs τ = true →
      noMutAroundBorrowsEF tps θ τ = true →
      adtTyArgsNoBorrowsEF tps τ = true →
      (∀ σ p, ¬ GAbsMap.containsLoan A P M (loanOf σ p)) →
      LLBCSharp.InitExtern LLBCSharp.State.empty (substGTySym θ τ)
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A M) := by
  intro τ A P M hexp
  induction hexp with
  | symbolic hnoBor =>
    intro _ _ _ _
    have hb := substGTySym_hasBorrows_false_multi hval hnoBor
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun _ => ([], [])) (fun _ => []) = fun _ => ([], []) := by
      funext r; dsimp only [lowerFlatAbsMapExpandFanout]
      split
      · rfl
      · cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
        | none => rfl
        | some tp =>
          simp [fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
          split <;> rfl
    rw [hmap]
    exact LLBCSharp.InitExtern.symbolic hb
  | @pair τ₀ τ₁ A₀ A₁ P₀ P₁ M₀ M₁ h₀ h₁ hdisjLoan hdisjSym ih₀ ih₁ =>
    intro hexp_reg hnoMut hadt hnoLoanOf
    simp only [explicitRegsInEF, noMutAroundBorrowsEF, adtTyArgsNoBorrowsEF, Bool.and_eq_true] at hexp_reg hnoMut hadt
    have ih₀' := ih₀ hexp_reg.1 hnoMut.1 hadt.1
      (fun σ p hc => hnoLoanOf σ p (gabsMap_containsLoan_merge_top (.inl hc)))
    have ih₁' := ih₁ hexp_reg.2 hnoMut.2 hadt.2
      (fun σ p hc => hnoLoanOf σ p (gabsMap_containsLoan_merge_top (.inr hc)))
    have hdisjL : LLBCSharp.DisjAbsLoan
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A₀ M₀)
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A₁ M₁) := by
      intro ℓ hc₀ hc₁
      rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A₀ P₀ M₀ hc₀ with
        hl₀ | ⟨σ₀, p₀, hs₀, rfl⟩
      · rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ hc₁ with
          hl₁ | ⟨σ₁, p₁, hs₁, heq⟩
        · exact hdisjLoan ℓ hl₀ hl₁
        · exact hnoLoanOf σ₁ p₁ (heq ▸ gabsMap_containsLoan_merge_top (.inl hl₀))
      · rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ hc₁ with
          hl₁ | ⟨σ₁, p₁, hs₁, heq⟩
        · exact hnoLoanOf σ₀ p₀ (gabsMap_containsLoan_merge_top (.inr hl₁))
        · have := (hinjLoan _ _ _ _ heq.symm).1; subst this
          exact hdisjSym _ hs₀ hs₁
    have hdisjS : LLBCSharp.DisjAbsSym
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A₀ M₀)
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A₁ M₁) := by
      intro σ hc₀ hc₁
      exact hdisjSym σ
        (lowerFlatAbsMapExpandFanout_containsSym_of_noSymVals loanOf symOf tps fnRegs θ
          (initExternGen_vals_noSym h₀) hc₀)
        (lowerFlatAbsMapExpandFanout_containsSym_of_noSymVals loanOf symOf tps fnRegs θ
          (initExternGen_vals_noSym h₁) hc₁)
    rw [lowerFlatAbsMapExpandFanout_append loanOf symOf tps fnRegs θ _ _ _ _
      (initExternGen_adtOnly_ef h₀) (initExternGen_adtOnly_ef h₁)]
    exact LLBCSharp.InitExtern.pair ih₀' ih₁' hdisjL hdisjS
  | @shared ρ τ ℓ hnoBor _ =>
    intro hexp_reg _ _ _
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp_reg
    have hb := substGTySym_hasBorrows_false_multi hval hnoBor
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun r => (if r == ρ then [.borrowShr ℓ τ] else [], [])) (fun _ => []) =
        fun r => if r == ρ then ([.borrowShr ℓ (substGTySym θ τ)], []) else ([], []) := by
      funext r; dsimp only [lowerFlatAbsMapExpandFanout]
      split
      · by_cases hr : r = ρ
        · subst hr; simp [substGValExpandPath, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
        · simp [beq_false_of_ne hr, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
      · next hnot =>
        have hne : r ≠ ρ := fun heq => hnot (List.contains_iff_mem.mpr (heq ▸ hexp_reg.1))
        cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
        | none => simp [beq_false_of_ne hne]
        | some tp =>
          simp [beq_false_of_ne hne, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
          split <;> rfl
    rw [hmap]
    exact LLBCSharp.InitExtern.shared hb (stateEmpty_freshLoan_top ℓ)
  | @mutPlain ρ τ ℓ hnoBor _ =>
    intro hexp_reg _ _ _
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp_reg
    have hb := substGTySym_hasBorrows_false_multi hval hnoBor
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun r => (if r == ρ then [.borrowMut ℓ (.ignored τ)] else [], [])) (fun _ => []) =
        fun r => if r == ρ then ([.borrowMut ℓ (.ignored (substGTySym θ τ))], []) else ([], []) := by
      funext r; dsimp only [lowerFlatAbsMapExpandFanout]
      split
      · by_cases hr : r = ρ
        · subst hr; simp [substGValExpandPath, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
        · simp [beq_false_of_ne hr, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
      · next hnot =>
        have hne : r ≠ ρ := fun heq => hnot (List.contains_iff_mem.mpr (heq ▸ hexp_reg.1))
        cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
        | none => simp [beq_false_of_ne hne]
        | some tp =>
          simp [beq_false_of_ne hne, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
          split <;> rfl
    rw [hmap]
    exact LLBCSharp.InitExtern.mut hb (stateEmpty_freshLoan_top ℓ)
  | @mutNestedTvar ρ tp r_tp ℓ_ext σ_ext htp hnb hreg _ _ _ =>
    intro hexp_reg hnoMut _ _
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp_reg
    have hnp := noMutAroundBorrowsEF_refMut_not_pair hnd_id hnoMut htp hnb
    have hallNil : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
      hasBorrows_false_imp_allRegions_nil_top _ hnp.1
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun r => (if r == ρ then [.borrowMut ℓ_ext (.ignored (.tvar tp.id))] else [], []))
        (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
        fun r => if r == ρ then ([.borrowMut ℓ_ext (.ignored (substGTySym θ (.tvar tp.id)))], []) else ([], []) := by
      funext r; dsimp only [lowerFlatAbsMapExpandFanout]
      split
      · by_cases hr : r = ρ
        · subst hr; simp [substGValExpandPath, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
        · simp [beq_false_of_ne hr, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
      · next hnot =>
        have hne : r ≠ ρ := fun heq => hnot (List.contains_iff_mem.mpr (heq ▸ hexp_reg.1))
        cases hf : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r) with
        | none => simp [beq_false_of_ne hne]
        | some tp' =>
          have hmem' := List.mem_of_find?_eq_some hf
          have hsat := List.find?_some (p := fun tp' : TyParamDecl => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r) hf
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hsat
          cases hreg' : tp'.implicitRegion with
          | none => simp [beq_false_of_ne hne, hreg']
          | some r_tp' =>
            have hid : tp'.id ≠ tp.id := fun heq => by
              have := nodup_find_eq_of_id_top hnd_id hmem' htp heq
              subst this; rw [hallNil] at hsat; cases hsat.2
            have hne_imp : r_tp' ≠ r_tp := fun heq =>
              himp_uniq tp htp tp' hmem' hid (by simp [hreg]) (by simp [hreg', heq, hreg])
            simp [beq_false_of_ne hne, hreg', beq_false_of_ne hne_imp,
              fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
    rw [hmap]
    exact LLBCSharp.InitExtern.mut hnp.1 (stateEmpty_freshLoan_top ℓ_ext)
  | @symProjTvar tp r_tp σ_ext htp hnb hreg _ =>
    intro _ _ _ _
    have hsh := hflatTvar tp htp hnb
    rw [lowerFlatAbsMapExpandFanout_symProjTvar_borrows loanOf symOf tps fnRegs θ
      hval hnd_id himp_uniq σ_ext htp hnb hreg hsh]
    exact initExtern_expandSymB_of_flatTvarShapeOk loanOf hinjLoan LLBCSharp.State.empty
      σ_ext (fun p => stateEmpty_freshLoan_top (loanOf σ_ext p)) [] _ hsh
  | @symProjAdt s σ_ext _ hregs _ =>
    intro hexp_reg _ hadt _
    cases s with | mk nm args szm1 m fr se sy cp rs bms =>
    simp only [explicitRegsInEF, List.all_eq_true, List.contains_iff_mem, Bool.and_eq_true] at hexp_reg
    simp only [adtTyArgsNoBorrowsEF, adtTyArgsNoBorrowsListEF_eq_toList, List.all_eq_true,
      Bool.and_eq_true, Bool.not_eq_true'] at hadt
    have hta : (substGTyList θ args).hasBorrows = false :=
      substGTyList_hasBorrows_false_top hval args (fun x hx => (hadt x hx).1)
    have hb_adt : (substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms))).hasBorrows = true :=
      substGTySym_adt_hasBorrows_of_regs hregs
    have hflat_adt : (substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms))).flatMut = true := by
      dsimp only [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.flatMut]
      rw [LLBC.AdtSpec.flatMut_eq]
      exact Bool.or_eq_true_iff.mpr (Or.inl (by simp [LLBC.AdtSpec.typeArgs, hta]))
    have hnone_cr : ∀ r, (substGTyList θ args).containsRegion r = false :=
      fun r => tyList_hasBorrows_false_containsRegion_false_top r _ hta
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun r => ([], if (GAdtSpec.mk nm args szm1 m fr se sy cp rs bms).regionArgs.contains r then
          [.projBorrows σ_ext (.adt (.mk nm args szm1 m fr se sy cp rs bms)) [r]] else []))
        (fun _ => []) =
        fun r => if (substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms))).containsRegion r then
          ([], [.projBorrows σ_ext (substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms))) [r]])
        else ([], []) := by
      funext r
      have hcr : (substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms))).containsRegion r =
          rs.contains r := by
        dsimp only [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.containsRegion]
        rw [LLBC.AdtSpec.containsRegion_eq]
        simp [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, hnone_cr r]
      rw [hcr]
      dsimp only [lowerFlatAbsMapExpandFanout, GAdtSpec.regionArgs]
      split
      · by_cases hmem : r ∈ rs
        · have hcon : rs.contains r = true := List.contains_iff_mem.mpr hmem
          have hm1 : mapRegion tps θ r = [r] := mapRegion_fnReg_eq tps fnRegs θ himp_fn (hexp_reg.1 r hmem)
          simp only [hcon, ↓reduceIte]
          cases rs with
          | nil => cases hmem
          | cons hd tl =>
            have h_er1 : ([r] : List LLBC.RegionVar).eraseDups = [r] := rfl
            simp [hm1, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath,
              List.filterMap_nil, expandSymProjBorrowsVals,
              substGTySym, substGTy, LLBCSharp.toSymbolicTy, substGAdtSpec,
              substGAbsProjDedup?, mapRegionDedup, h_er1,
              flatTvarShapeOkExpandFanout, LLBCSharp.Ty.hasBorrows,
              LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs]
        · have hcon : rs.contains r = false := Bool.eq_false_iff.mpr (fun h => hmem (List.contains_iff_mem.mp h))
          simp only [hcon, Bool.false_eq_true, ↓reduceIte,
            fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath, List.map_nil]
          rfl
      · next hnot =>
        have hmem_f : r ∉ rs := fun h => hnot (List.contains_iff_mem.mpr (hexp_reg.1 r h))
        have hcon : rs.contains r = false := Bool.eq_false_iff.mpr (fun h => hmem_f (List.contains_iff_mem.mp h))
        simp only [hcon, Bool.false_eq_true, ↓reduceIte]
        cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
        | none => simp
        | some tp =>
          simp [fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
          split <;> rfl
    rw [hmap]
    exact LLBCSharp.InitExtern.symProj hb_adt hflat_adt (stateEmpty_freshSym_top σ_ext) rfl rfl

theorem initExternGenList_subst_flat_expand_fanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hflatTvar : ∀ tp ∈ tps, tp.noBorrows = false →
      flatTvarShapeOkExpandFanout (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hinjLoan : PathFnInjective loanOf) :
    ∀ {τs : List GTy} {A P M},
      InitExternGenList tps (GState.mk [] [] 0 0 0) τs A P M →
      (∀ τ ∈ τs, explicitRegsInEF fnRegs τ = true) →
      (∀ τ ∈ τs, noMutAroundBorrowsEF tps θ τ = true) →
      (∀ τ ∈ τs, adtTyArgsNoBorrowsEF tps τ = true) →
      (∀ σ p, ¬ GAbsMap.containsLoan A P M (loanOf σ p)) →
      LLBCSharp.InitExternList LLBCSharp.State.empty (τs.map (substGTySym θ))
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A M) := by
  intro τs A P M hlist
  induction hlist with
  | nil =>
    intro _ _ _ _
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun _ => ([], [])) (fun _ => []) = fun _ => ([], []) := by
      funext r; dsimp only [lowerFlatAbsMapExpandFanout]
      split
      · rfl
      · cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
        | none => rfl
        | some tp =>
          simp [fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
          split <;> rfl
    rw [hmap]
    exact LLBCSharp.InitExternList.nil
  | @cons τ τs A_h A_t P_h P_t M_h M_t hh ht hdisjLoan hdisjSym iht =>
    intro hexp_reg hnoMut hadt hnoLoanOf
    have hh_c := initExternGen_subst_flat_expand_fanout loanOf symOf tps fnRegs θ
      hval hnd_id himp_fn himp_uniq hflatTvar hinjLoan hh
      (hexp_reg _ List.mem_cons_self) (hnoMut _ List.mem_cons_self)
      (hadt _ List.mem_cons_self)
      (fun σ p hc => hnoLoanOf σ p (gabsMap_containsLoan_merge_top (.inl hc)))
    have ht_c := iht
      (fun τ h => hexp_reg τ (List.mem_cons_of_mem _ h))
      (fun τ h => hnoMut τ (List.mem_cons_of_mem _ h))
      (fun τ h => hadt τ (List.mem_cons_of_mem _ h))
      (fun σ p hc => hnoLoanOf σ p (gabsMap_containsLoan_merge_top (.inr hc)))
    have hdisjL : LLBCSharp.DisjAbsLoan
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A_h M_h)
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A_t M_t) := by
      intro ℓ hc₀ hc₁
      rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A_h P_h M_h hc₀ with
        hl₀ | ⟨σ₀, p₀, hs₀, rfl⟩
      · rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A_t P_t M_t hc₁ with
          hl₁ | ⟨σ₁, p₁, hs₁, heq⟩
        · exact hdisjLoan ℓ hl₀ hl₁
        · exact hnoLoanOf σ₁ p₁ (heq ▸ gabsMap_containsLoan_merge_top (.inl hl₀))
      · rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A_t P_t M_t hc₁ with
          hl₁ | ⟨σ₁, p₁, hs₁, heq⟩
        · exact hnoLoanOf σ₀ p₀ (gabsMap_containsLoan_merge_top (.inr hl₁))
        · have := (hinjLoan _ _ _ _ heq.symm).1; subst this
          exact hdisjSym _ hs₀ hs₁
    have hdisjS : LLBCSharp.DisjAbsSym
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A_h M_h)
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A_t M_t) := by
      intro σ hc₀ hc₁
      exact hdisjSym σ
        (lowerFlatAbsMapExpandFanout_containsSym_of_noSymVals loanOf symOf tps fnRegs θ
          (initExternGen_vals_noSym hh) hc₀)
        (lowerFlatAbsMapExpandFanout_containsSym_of_noSymVals loanOf symOf tps fnRegs θ
          (initExternGenList_vals_noSym ht) hc₁)
    rw [lowerFlatAbsMapExpandFanout_append loanOf symOf tps fnRegs θ _ _ _ _
      (initExternGen_adtOnly_ef hh) (initExternGenList_adtOnly_ef ht)]
    exact LLBCSharp.InitExternList.cons hh_c ht_c hdisjL hdisjS

end LeanDev.LLBCSharp.Generic
