import LeanDev.LLBCSharp.Generic.SubstInitFinal
import LeanDev.LLBCSharp.Generic.SubstInitFinalDag
import LeanDev.LLBCSharp.Generic.SubstStmtHelpers
import LeanDev.LLBCSharp.Generic.SubstStateRelMain

/-!
# Top-Level Generic Borrow-Checking Substitution (`SubstTop.lean`)

Assembles end-to-end instantiation (`expandRefMut = false`) of generic borrow-checking
derivations (`GenDeriv` / `BorrowChecksGen`) into concrete `LLBCSharp.BorrowChecksSem`
and `LLBCSharp.BorrowChecksSafeNested`:
1. Hint-with-fallback pickers (`ReorgHint`, `RelHint`, `FinalHint`, `findReorgIdx?`,
   `findRelIdx?`) keeping `Classical.choose` off concrete derivation branches while
   retaining hint-free completeness for arbitrary `GenDeriv`s.
2. Mutual statement lowering (`synthSymEvalStmtGenITree` / `synthSymEvalContGenITree`,
   `symEvalStmtGen_valid`, `symEvalStmtGen_erasedAbsEmptyVals`, `symEvalStmtGen_subst`).
3. Top-level flat Stage 1a (`borrowChecksSem_of_genDeriv_flat_with`,
   `borrowChecksSafeNested_of_genDeriv_flat_with`, `borrowChecksSafeNested_of_borrowChecksGen_flat`)
   and Stage 2b DAG (`borrowChecksSafeNested_of_genDeriv_dag_with`,
   `borrowChecksSafeNested_of_borrowChecksGen_dag`) theorems.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.ITree

/-! ## Section 1: Hint-with-Fallback Pickers & Initial State Helpers -/

abbrev ReorgHint (tps : List TyParamDecl) :=
  ∀ Ω₀ Ω₁ : GState, Option (ReorgGen tps Ω₀ Ω₁)

abbrev RelHint (tps : List TyParamDecl) :=
  ∀ Ω₀ Ω₁ : GState, Option (StateRelGen tps Ω₀ Ω₁)

abbrev FinalHint (gfd : GFunDecl) (absIds : List LLBCSharp.AbsId)
    (A_ext : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_ext M_ext : LLBC.RegionVar → List GAbsProj) (Ω₀ : GState) :=
  ∀ Ω' : GState, Option (PSigma fun Ω₁ => FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)

noncomputable def pickReorg {tps : List TyParamDecl} (reorgHint : ReorgHint tps)
    {Ω₀ Ω₁ : GState} (hne : Nonempty (ReorgGen tps Ω₀ Ω₁)) : ReorgGen tps Ω₀ Ω₁ :=
  match reorgHint Ω₀ Ω₁ with
  | some h => h
  | none => Classical.choice hne

@[simp] theorem pickReorg_some {tps : List TyParamDecl} {reorgHint : ReorgHint tps}
    {Ω₀ Ω₁ : GState} {h : ReorgGen tps Ω₀ Ω₁} (hopt : reorgHint Ω₀ Ω₁ = some h)
    (hne : Nonempty (ReorgGen tps Ω₀ Ω₁)) :
    pickReorg reorgHint hne = h := by
  dsimp only [pickReorg]
  rw [hopt]

noncomputable def pickRel {tps : List TyParamDecl} (relHint : RelHint tps)
    {Ω₀ Ω₁ : GState} (hne : Nonempty (StateRelGen tps Ω₀ Ω₁)) : StateRelGen tps Ω₀ Ω₁ :=
  match relHint Ω₀ Ω₁ with
  | some h => h
  | none => Classical.choice hne

@[simp] theorem pickRel_some {tps : List TyParamDecl} {relHint : RelHint tps}
    {Ω₀ Ω₁ : GState} {h : StateRelGen tps Ω₀ Ω₁} (hopt : relHint Ω₀ Ω₁ = some h)
    (hne : Nonempty (StateRelGen tps Ω₀ Ω₁)) :
    pickRel relHint hne = h := by
  dsimp only [pickRel]
  rw [hopt]

noncomputable def pickFinal {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    {Ω' : GState} (hex : ∃ Ω₁, Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)) :
    PSigma fun Ω₁ => FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ :=
  match finalHint Ω' with
  | some x => x
  | none => ⟨Classical.choose hex, Classical.choice (Classical.choose_spec hex)⟩

@[simp] theorem pickFinal_some {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    {finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀}
    {Ω' Ω₁ : GState} {hf : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁}
    (hopt : finalHint Ω' = some ⟨Ω₁, hf⟩)
    (hex : ∃ Ω₁', Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁')) :
    pickFinal finalHint hex = ⟨Ω₁, hf⟩ := by
  dsimp only [pickFinal]
  rw [hopt]

def findReorgIdx? {tps : List TyParamDecl} (reorgHint : ReorgHint tps)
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
        (findReorgIdx? reorgHint p qs).map fun ⟨⟨j, hj⟩, ⟨heq'⟩, h⟩ =>
          ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, ⟨heq'⟩, h⟩
    else
      (findReorgIdx? reorgHint p qs).map fun ⟨⟨j, hj⟩, ⟨heq'⟩, h⟩ =>
        ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, ⟨heq'⟩, h⟩

noncomputable def pickReorgBranch {tps : List TyParamDecl} (reorgHint : ReorgHint tps)
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    (hex : ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2)) :
    Σ' j : { j : Nat // j < S.length },
      PLift (p.1 = (S[j.1]'j.2).1) × ReorgGen tps p.2 (S[j.1]'j.2).2 :=
  match findReorgIdx? reorgHint p S with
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
      pickReorg reorgHint (hget ▸ hq.2.2)⟩

@[simp] theorem findReorgIdx?_cons_hit {tps : List TyParamDecl} {reorgHint : ReorgHint tps}
    {p q : LLBCSharp.Outcome × GState} {qs : List (LLBCSharp.Outcome × GState)}
    (heq : p.1 = q.1) {h : ReorgGen tps p.2 q.2} (hopt : reorgHint p.2 q.2 = some h) :
    findReorgIdx? reorgHint p (q :: qs) =
      some ⟨⟨0, Nat.succ_pos _⟩, ⟨heq⟩, h⟩ := by
  simp [findReorgIdx?, heq, hopt]

@[simp] theorem pickReorgBranch_of_find_some {tps : List TyParamDecl} {reorgHint : ReorgHint tps}
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    {res : Σ' j : { j : Nat // j < S.length },
      PLift (p.1 = (S[j.1]'j.2).1) × ReorgGen tps p.2 (S[j.1]'j.2).2}
    (hfind : findReorgIdx? reorgHint p S = some res)
    (hex : ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2)) :
    pickReorgBranch reorgHint hex = res := by
  dsimp only [pickReorgBranch]
  rw [hfind]

def findReorgBack? {tps : List TyParamDecl} (reorgHint : ReorgHint tps)
    (q : LLBCSharp.Outcome × GState) :
    List (LLBCSharp.Outcome × GState) →
    Option (Σ' p : LLBCSharp.Outcome × GState,
      PLift (p.1 = q.1) × ReorgGen tps p.2 q.2)
  | [] => none
  | p :: ps =>
    if heq : p.1 = q.1 then
      match reorgHint p.2 q.2 with
      | some h => some ⟨p, ⟨heq⟩, h⟩
      | none => findReorgBack? reorgHint q ps
    else
      findReorgBack? reorgHint q ps

theorem findReorgBack?_mem {tps : List TyParamDecl} {reorgHint : ReorgHint tps}
    {q : LLBCSharp.Outcome × GState} :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {res},
      findReorgBack? reorgHint q S₀ = some res → res.1 ∈ S₀
  | [], _, h => by simp [findReorgBack?] at h
  | p :: ps, res, h => by
    dsimp only [findReorgBack?] at h
    split at h
    · split at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (findReorgBack?_mem h)
    · exact List.mem_cons_of_mem _ (findReorgBack?_mem h)

noncomputable def pickReorgBack {tps : List TyParamDecl} (reorgHint : ReorgHint tps)
    {q : LLBCSharp.Outcome × GState} {S₀ : List (LLBCSharp.Outcome × GState)}
    (hex : ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2)) :
    Σ' p : LLBCSharp.Outcome × GState,
      PLift (p ∈ S₀) × PLift (p.1 = q.1) × ReorgGen tps p.2 q.2 :=
  match hfind : findReorgBack? reorgHint q S₀ with
  | some ⟨p, heq, h⟩ => ⟨p, ⟨findReorgBack?_mem hfind⟩, heq, h⟩
  | none =>
    let p := Classical.choose hex
    let hp := Classical.choose_spec hex
    ⟨p, ⟨hp.1⟩, ⟨hp.2.1⟩, pickReorg reorgHint hp.2.2⟩

def findRelIdx? {tps : List TyParamDecl} (relHint : RelHint tps)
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
        (findRelIdx? relHint p qs).map fun ⟨⟨j, hj⟩, ⟨heq'⟩, h⟩ =>
          ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, ⟨heq'⟩, h⟩
    else
      (findRelIdx? relHint p qs).map fun ⟨⟨j, hj⟩, ⟨heq'⟩, h⟩ =>
        ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, ⟨heq'⟩, h⟩

noncomputable def pickRelBranch {tps : List TyParamDecl} (relHint : RelHint tps)
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    (hex : ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2)) :
    Σ' j : { j : Nat // j < S.length },
      PLift (p.1 = (S[j.1]'j.2).1) × StateRelGen tps p.2 (S[j.1]'j.2).2 :=
  match findRelIdx? relHint p S with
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
      pickRel relHint (hget ▸ hq.2.2)⟩

@[simp] theorem findRelIdx?_cons_hit {tps : List TyParamDecl} {relHint : RelHint tps}
    {p q : LLBCSharp.Outcome × GState} {qs : List (LLBCSharp.Outcome × GState)}
    (heq : p.1 = q.1) {h : StateRelGen tps p.2 q.2} (hopt : relHint p.2 q.2 = some h) :
    findRelIdx? relHint p (q :: qs) =
      some ⟨⟨0, Nat.succ_pos _⟩, ⟨heq⟩, h⟩ := by
  simp [findRelIdx?, heq, hopt]

@[simp] theorem pickRelBranch_of_find_some {tps : List TyParamDecl} {relHint : RelHint tps}
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    {res : Σ' j : { j : Nat // j < S.length },
      PLift (p.1 = (S[j.1]'j.2).1) × StateRelGen tps p.2 (S[j.1]'j.2).2}
    (hfind : findRelIdx? relHint p S = some res)
    (hex : ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2)) :
    pickRelBranch relHint hex = res := by
  dsimp only [pickRelBranch]
  rw [hfind]

def findRelBack? {tps : List TyParamDecl} (relHint : RelHint tps)
    (q : LLBCSharp.Outcome × GState) :
    List (LLBCSharp.Outcome × GState) →
    Option (Σ' p : LLBCSharp.Outcome × GState,
      PLift (p.1 = q.1) × StateRelGen tps p.2 q.2)
  | [] => none
  | p :: ps =>
    if heq : p.1 = q.1 then
      match relHint p.2 q.2 with
      | some h => some ⟨p, ⟨heq⟩, h⟩
      | none => findRelBack? relHint q ps
    else
      findRelBack? relHint q ps

theorem findRelBack?_mem {tps : List TyParamDecl} {relHint : RelHint tps}
    {q : LLBCSharp.Outcome × GState} :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {res},
      findRelBack? relHint q S₀ = some res → res.1 ∈ S₀
  | [], _, h => by simp [findRelBack?] at h
  | p :: ps, res, h => by
    dsimp only [findRelBack?] at h
    split at h
    · split at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (findRelBack?_mem h)
    · exact List.mem_cons_of_mem _ (findRelBack?_mem h)

noncomputable def pickRelBack {tps : List TyParamDecl} (relHint : RelHint tps)
    {q : LLBCSharp.Outcome × GState} {S₀ : List (LLBCSharp.Outcome × GState)}
    (hex : ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2)) :
    Σ' p : LLBCSharp.Outcome × GState,
      PLift (p ∈ S₀) × PLift (p.1 = q.1) × StateRelGen tps p.2 q.2 :=
  match hfind : findRelBack? relHint q S₀ with
  | some ⟨p, heq, h⟩ => ⟨p, ⟨findRelBack?_mem hfind⟩, heq, h⟩
  | none =>
    let p := Classical.choose hex
    let hp := Classical.choose_spec hex
    ⟨p, ⟨hp.1⟩, ⟨hp.2.1⟩, pickRel relHint hp.2.2⟩

private theorem list_eq_singleton_headD {α : Type _} :
    ∀ (xs : List α) (d : α), xs.length = 1 → [xs.headD d] = xs
  | [_], _, _ => rfl

private theorem eq_of_id_eq_of_nodup :
    ∀ {tps : List TyParamDecl}, (tps.map TyParamDecl.id).Nodup →
      ∀ {tp₁ tp₂ : TyParamDecl}, tp₁ ∈ tps → tp₂ ∈ tps → tp₁.id = tp₂.id → tp₁ = tp₂
  | [], _, _, _, h₁, _, _ => by cases h₁
  | _ :: _, hnd, tp₁, tp₂, h₁, h₂, heq => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact absurd ⟨tp₂, h₂', heq.symm⟩ hnd.1
    · exact absurd ⟨tp₁, h₁', heq⟩ hnd.1
    · exact eq_of_id_eq_of_nodup hnd.2 h₁' h₂' heq

private theorem himp_fn_of_nodupRegs {gfd : GFunDecl}
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup) :
    ∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions := by
  intro tp htp r_tp hreg hmem
  cases hnb : tp.noBorrows
  · have hmem_imp : r_tp ∈ gfd.implicitRegions.map Prod.snd :=
      List.mem_map.mpr ⟨(tp, r_tp),
        List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
    exact (List.nodup_append.mp hnodupRegs).2.2 r_tp hmem r_tp hmem_imp rfl
  · rw [hnone tp htp hnb] at hreg; cases hreg

private theorem himp_uniq_of_nodupRegs {gfd : GFunDecl}
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup) :
    ∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion := by
  intro tp htp tp' htp' hne hsome heq
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
  have hr' : tp'.implicitRegion = some r := heq.trans hr
  have hid := SubstInitFinal.imp_uniq_of_nodup_regs hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
    tp htp tp' htp' r hr hr'
  exact hne hid.symm

private theorem projOutputGen_erased_none {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      ∀ r, mapRegion tps θ r = [] →
        (∀ p ∈ P r, substGAbsProj? tps θ p = none) ∧
        (∀ p ∈ M r, substGAbsProj? tps θ p = none)
  | _, _, _, _, _, .symbolic _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, _, .shared _ _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, _, .mutPlain _ _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, _, .symProjAdt _ _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, _, .pair h₀ h₁ _, r, hnil => by
    have r₀ := projOutputGen_erased_none h₀ r hnil
    have r₁ := projOutputGen_erased_none h₁ r hnil
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.1 p h
      · exact r₁.1 p h
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.2 p h
      · exact r₁.2 p h
  | _, _, _, _, _, .mutNestedTvar (r_tp := r_tp) _ _ _ _ _ _, r, hnil => by
    constructor <;> intro p hp <;> dsimp only at hp
    · by_cases h : r == r_tp
      · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
        have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
      · simp [h] at hp
    · by_cases h : r == r_tp
      · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
        have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
      · simp [h] at hp
  | _, _, _, _, _, .symProjTvar (r_tp := r_tp) _ _ _ _, r, hnil => by
    refine ⟨fun _ h => by simp at h, fun p hp => ?_⟩
    dsimp only at hp
    by_cases h : r == r_tp
    · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
      have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
    · simp [h] at hp

private theorem projOutputGenList_erased_none {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} :
    ∀ {τs : List GTy} {vs : List GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGenList tps Ω τs vs A P M →
      ∀ r, mapRegion tps θ r = [] →
        (∀ p ∈ P r, substGAbsProj? tps θ p = none) ∧
        (∀ p ∈ M r, substGAbsProj? tps θ p = none)
  | _, _, _, _, _, .nil, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, _, .cons hh ht _, r, hnil => by
    have r₀ := projOutputGen_erased_none hh r hnil
    have r₁ := projOutputGenList_erased_none ht r hnil
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.1 p h
      · exact r₁.1 p h
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.2 p h
      · exact r₁.2 p h

private theorem initExternGen_erased_none {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} :
    ∀ {τ : GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGen tps Ω τ A P M →
      ∀ r, mapRegion tps θ r = [] →
        (∀ p ∈ P r, substGAbsProj? tps θ p = none) ∧
        (∀ p ∈ M r, substGAbsProj? tps θ p = none)
  | _, _, _, _, .symbolic _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, .shared _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, .mutPlain _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, .pair h₀ h₁ _ _, r, hnil => by
    have r₀ := initExternGen_erased_none h₀ r hnil
    have r₁ := initExternGen_erased_none h₁ r hnil
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.1 p h
      · exact r₁.1 p h
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.2 p h
      · exact r₁.2 p h
  | _, _, _, _, .mutNestedTvar (r_tp := r_tp) _ _ _ _ _ _, r, hnil => by
    constructor <;> intro p hp <;> dsimp only at hp
    · by_cases h : r == r_tp
      · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
        have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
      · simp [h] at hp
    · by_cases h : r == r_tp
      · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
        have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
      · simp [h] at hp
  | _, _, _, _, .symProjTvar (r_tp := r_tp) _ _ _ _, r, hnil => by
    refine ⟨fun _ h => by simp at h, fun p hp => ?_⟩
    dsimp only at hp
    by_cases h : r == r_tp
    · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
      have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
    · simp [h] at hp
  | _, _, _, _, .symProjAdt (s := s) _ _ _, r, hnil => by
    refine ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

private theorem initExternGenList_erased_none {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} :
    ∀ {τs : List GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGenList tps Ω τs A P M →
      ∀ r, mapRegion tps θ r = [] →
        (∀ p ∈ P r, substGAbsProj? tps θ p = none) ∧
        (∀ p ∈ M r, substGAbsProj? tps θ p = none)
  | _, _, _, _, .nil, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, .cons hh ht _ _, r, hnil => by
    have r₀ := initExternGen_erased_none hh r hnil
    have r₁ := initExternGenList_erased_none ht r hnil
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.1 p h
      · exact r₁.1 p h
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.2 p h
      · exact r₁.2 p h

theorem initSymGen_erasedAbsEmptyVals {gfd : GFunDecl} {θ : TySubst}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀) :
    ErasedAbsEmptyVals gfd.tyParams θ Ω₀ := by
  rcases hinit with ⟨_, _, _, _, _, _, hext, hparams, _, _, hA_in, hΩ⟩
  rename_i pipeIds mainImpIds A_out P_out M_out A_in
  have habs_nil_bind : ∀ (ps : List (LLBC.Var × GVal)) (Ω : GState),
      Ω.abs = [] → (Ω.bindVars ps).abs = [] := by
    intro ps; induction ps with
    | nil => exact fun _ h => h
    | cons _ _ ih => intro _ h; exact ih _ h
  have habs_nil_bot : ∀ (ps : List (LLBC.Var × GTy)) (Ω : GState),
      Ω.abs = [] → (Ω.bindBotVars ps).abs = [] := by
    intro ps; induction ps with
    | nil => exact fun _ h => h
    | cons _ _ ih => intro _ h; exact ih _ h
  have hbase : ((({ } : GState).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
      gfd.locals).abs = [] :=
    habs_nil_bot _ _ (habs_nil_bind _ _ rfl)
  intro B hB hBer
  rw [hΩ] at hB
  dsimp only [GState.pushAbsList, GState.setIdent] at hB
  rw [hbase, List.nil_append, hA_in] at hB
  dsimp only [buildGenAbsList] at hB
  rw [List.mem_append] at hB
  rcases hB with hB | hB
  · rw [List.mem_map] at hB
    rcases hB with ⟨⟨_, _⟩, _, rfl⟩
    simp [GRegionAbs.isErased] at hBer
  · rw [List.mem_flatMap] at hB
    rcases hB with ⟨r_tp, _, hmem⟩
    have hnil_of_er : ∀ B' : GRegionAbs, B'.regions = [r_tp] →
        B'.isErased gfd.tyParams θ = true → mapRegion gfd.tyParams θ r_tp = [] := by
      intro B' hreg her
      dsimp only [GRegionAbs.isErased] at her
      rw [Bool.and_eq_true, hreg, List.flatMap_cons, List.flatMap_nil, List.append_nil] at her
      cases hmr : mapRegion gfd.tyParams θ r_tp
      · rfl
      · rw [hmr] at her; cases her.2
    split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    · subst hmem
      have hnil := hnil_of_er _ rfl hBer
      have he1 := (initExternGenList_erased_none hext r_tp hnil).2
      have ho1 := (projOutputGenList_erased_none hparams r_tp hnil).2
      refine ⟨rfl, fun p hp => ?_⟩
      simp only [List.flatMap_nil, List.append_nil] at hp
      rcases List.mem_append.mp hp with h | h
      · exact he1 p h
      · exact ho1 p h
    · rcases hmem with rfl | rfl
      · have hnil := hnil_of_er _ rfl hBer
        have he1 := (initExternGenList_erased_none hext r_tp hnil).1
        have ho1 := (projOutputGenList_erased_none hparams r_tp hnil).1
        refine ⟨rfl, fun p hp => ?_⟩
        simp only [List.flatMap_nil, List.append_nil] at hp
        rcases List.mem_append.mp hp with h | h
        · exact he1 p h
        · exact ho1 p h
      · have hnil := hnil_of_er _ rfl hBer
        have he1 := (initExternGenList_erased_none hext r_tp hnil).2
        have ho1 := (projOutputGenList_erased_none hparams r_tp hnil).2
        refine ⟨rfl, fun p hp => ?_⟩
        simp only [List.flatMap_nil, List.append_nil] at hp
        rcases List.mem_append.mp hp with h | h
        · exact he1 p h
        · exact ho1 p h

/-! ## Section 2: Mutual Statement Lowering (`SymEvalStmtGen` / `SymEvalContGen`) -/

mutual

noncomputable def synthSymEvalStmtGenITree {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S →
      List (LLBCSharp.ContITree E R) → LLBCSharp.ContITree E R
  | _, _, _, .reorg hreorg heval, ks =>
    lowerReorgGenCont tps θ hreorg
      (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval ks)
  | _, _, _, .skip _, ks => ks.headD (fun _ => ITree.panic)
  | _, _, _, .seq heval₀ hcont, ks =>
    let K₀ := synthSymEvalContGenITree reorgHint relHint prog fnEnv θ hcont ks
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval₀ K₀
  | _, _, _, .ifTrue _ heval, ks =>
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifFalse _ heval, ks =>
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifSymbolic (Ω := Ω) (op := op) (S₀ := S₀) _ _ heval₀ heval₁, ks =>
    let k₀ := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval₀ (ks.take S₀.length)
    let k₁ := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval₁ (ks.drop S₀.length)
    fun ρ => ITree.bind
      (LLBCSharp.translateOperandITree (substGState tps θ Ω) (substGOperandSym θ op) ρ) fun
        | .lit (.bool true) => k₀ ρ
        | .lit (.bool false) => k₁ ρ
        | _ => ITree.ub
  | _, _, _, .matchSumLeft _ _ heval, ks =>
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .matchSumRight _ _ heval, ks =>
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .output _ _, ks => ks.headD (fun _ => ITree.panic)
  | Ω, _, _, .assign (p := p) (rv := rv) (v := v) (v_p := v_p) (u := u) _ _ _, ks =>
    LLBCSharp.applyAssignITree (substGState tps θ Ω) (substGPlaceSym θ p)
      (substGRvalSym θ rv) (substGVal θ v) (substGVal θ v_p) u
      (ks.headD (fun _ => ITree.panic))
  | _, _, _, .ret _, ks => ks.headD (fun _ => ITree.panic)
  | _, _, _, .panic _, _ => fun _ => ITree.panic
  | _, _, _, .brk _ _, ks => ks.headD (fun _ => ITree.panic)
  | _, _, _, .cont _ _, ks => ks.headD (fun _ => ITree.panic)
  | _, _, _, .callSymbolic (Ω₀ := Ω₀) (dest := dest) (fnName := fnName) (args := args)
      (newAbs := newAbs) (v_out := v_out) (v_p := v_p) (u := u) .., ks =>
    let k := ks.headD (fun _ => ITree.panic)
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    match prog.findFun? fnName with
    | none => fun _ => ITree.panic
    | some fd =>
      LLBCSharp.applyCallSymbolicITree fnEnv (substGState tps θ Ω₀) (substGPlaceSym θ dest)
        fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u k
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenCont tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.panic))
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITree false (fun _ => 0) tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.panic))
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .postSplitPendingAndClear (Ω := Ω) (aid := aid) (pre := pre) (h_borrow := h_borrow)
      (ℓ := ℓ) (τ_in := τ_in) (targets := targets) heval .., ks =>
    let k_r := ks.headD (fun _ => ITree.panic)
    let k_mid := synthPostSplitPendingClearITree tps θ Ω aid pre.length h_borrow ℓ τ_in targets k_r
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval [k_mid]

noncomputable def synthSymEvalContGenITree {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S →
      List (LLBCSharp.ContITree E R) → List (LLBCSharp.ContITree E R)
  | _, _, _, .nil _, _ => []
  | _, _, _, .consUnit (S₁ := S₁) heval₁ hrest, ks =>
    let k_unit := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval₁ (ks.take S₁.length)
    let K₀_rest := synthSymEvalContGenITree reorgHint relHint prog fnEnv θ hrest (ks.drop S₁.length)
    k_unit :: K₀_rest
  | _, _, _, .consOther _ hrest, ks =>
    let k := ks.headD (fun _ => ITree.panic)
    let K₀_rest := synthSymEvalContGenITree reorgHint relHint prog fnEnv θ hrest (ks.drop 1)
    k :: K₀_rest

end

mutual

def symEvalStmtGen_valid {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg hreorg heval =>
    hreorg.noSplitPending ∧ hreorg.shrReleasesOk tps θ ∧
    symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval
  | _, _, _, .skip _ => True
  | _, _, _, .seq heval₀ hcont =>
    symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval₀ ∧
    symEvalContGen_valid reorgHint relHint prog fnRegs θ hcont
  | _, _, _, .ifTrue hcond heval =>
    hcond.MoveTyEq ∧ symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval
  | _, _, _, .ifFalse hcond heval =>
    hcond.MoveTyEq ∧ symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval
  | _, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) hcond _ heval₀ heval₁ =>
    hcond.MoveTyEq ∧ Ω'.noSymB σ ∧
    Ω'.symSizeMatchesAt θ σ (.lit (.bool true)) ∧
    Ω'.symSizeMatchesAt θ σ (.lit (.bool false)) ∧
    symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval₀ ∧
    symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval₁
  | _, _, _, .matchSumLeft _ _ heval =>
    symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval
  | _, _, _, .matchSumRight _ _ heval =>
    symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval
  | _, _, _, .output _ _ => True
  | _, _, _, .assign hrv _ _ => hrv.MoveTyEq
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .callSymbolic (Ω_n := Ω_n) (fnName := fnName) (sig := sig) (tyInst := tyInst)
      (regMap := regMap) (argVals := argVals) (hargs := hargs) .. =>
    hargs.MoveTyEq ∧
    (∀ tp ∈ tps, tp.noBorrows = false →
      SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true) ∧
    (∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true) ∧
    ∃ fd, prog.findFun? fnName = some fd ∧
      fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ) ∧
      fd.params.map Prod.snd =
        (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ) ∧
      fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) ∧
      fd.outlives = [] ∧
      fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack) ∧
      (∀ r ∈ sig.regions.map regMap, SubstInstSig.ExplicitRegScoped tps θ r) ∧
      (∀ v ∈ argVals, v.noRawPtrRegionsOf tps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        τ.noRawPtrRegionsOf tps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        τ.nestedMutShapeOkGen tps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        ∀ r, τ.containsRegion tps r = true → r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
      (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
        SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
        r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
      (∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
        ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
        ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
          LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
            some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id)))) ∧
      (∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
        τ.nestedMutShapeOkGen tps = true ∧
        (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
        (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧
        (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true)) ∧
      (∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id) ∧
      LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback =>
    symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))
      w.2.2.noSplitPending ∧ w.2.2.shrReleasesOk tps θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      let w := pickReorgBack reorgHint (hback q hq)
      w.2.2.2.noSplitPending ∧ w.2.2.2.shrReleasesOk tps θ)
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback =>
    symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2.validForConcrete
        false (fun _ => 0) tps fnRegs θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      (pickRelBack relHint (hback q hq)).2.2.2.validForConcrete
        false (fun _ => 0) tps fnRegs θ)
  | _, _, _, .postSplitPendingAndClear (Ω₂ := Ω₂) (aid := aid) (pre := pre) (ℓ := ℓ)
      (τ_in := τ_in) (v_gb := v_gb) (targets := targets) heval .. =>
    symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval ∧
    ((substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingValid tps θ Ω₂ (.inAbs aid pre.length .hole) ℓ τ_in v_gb targets)

def symEvalContGen_valid {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit heval₁ hrest =>
    symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval₁ ∧
    symEvalContGen_valid reorgHint relHint prog fnRegs θ hrest
  | _, _, _, .consOther _ hrest =>
    symEvalContGen_valid reorgHint relHint prog fnRegs θ hrest

end

mutual

theorem symEvalStmtGen_erasedAbsEmptyVals {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S),
      ErasedAbsEmptyVals tps θ Ω →
      symEvalStmtGen_valid reorgHint relHint prog fnRegs θ d →
      ∀ p ∈ S, ErasedAbsEmptyVals tps θ p.2
  | _, _, _, .reorg hreorg heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      heval (reorgGen_erasedAbsEmptyVals_of_noSplit tps θ hreorg her hvalid.1) hvalid.2.2 p hp
  | _, _, _, .skip _, her, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .seq heval₀ hcont, her, hvalid, p, hp =>
    symEvalContGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      hcont
      (symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
        heval₀ her hvalid.1)
      hvalid.2 p hp
  | _, _, _, .ifTrue hcond heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      heval (evalOpGen_erasedAbsEmptyVals tps θ her hcond) hvalid.2 p hp
  | _, _, _, .ifFalse hcond heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      heval (evalOpGen_erasedAbsEmptyVals tps θ her hcond) hvalid.2 p hp
  | _, _, _, .ifSymbolic hcond _ heval₀ heval₁, her, hvalid, p, hp => by
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
        heval₀ (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.1 p hp₀
    · exact symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
        heval₁ (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.2 p hp₁
  | _, _, _, .matchSumLeft _ _ heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      heval her hvalid p hp
  | _, _, _, .matchSumRight _ _ heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      heval her hvalid p hp
  | _, _, _, .output _ _, her, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .assign hrv hupd _, her, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp
    exact erasedAbsEmptyVals_assign tps θ her hrv hupd
  | _, _, _, .ret _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .panic _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .brk _ _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .cont _ _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .callSymbolic _ _ _ _ _ _ _ hargs hinst hupd _, her, hvalid, p, hp => by
    rw [List.mem_singleton] at hp; subst hp
    have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
      intro tp htp
      cases hnb : tp.noBorrows
      · exact hvalid.2.1 tp htp hnb
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
        simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
    obtain ⟨_, _, _, _, _, _, _, hreg_disj, _, _, _, hp_exp, _, hr_sh, hr_exp, hr_regs, _, _, _, _⟩ :=
      hvalid.2.2.2
    have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
    have her_abs := SubstGInstSigMain.gInstSig_erasedAbsEmptyVals hval himp himp_none himp_uniq htp_uniq hft
      hinst her_n hreg_disj hp_exp hr_sh hr_exp hr_regs
    exact erasedAbsEmptyVals_setIdent tps θ (erasedAbsEmptyVals_updatePlaceGen tps θ her_abs hupd) _ _
  | _, _, _, .postReorg heval _ hback, her, hvalid, q, hq => by
    let w := pickReorgBack reorgHint (hback q hq)
    have her_p := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq
      htp_uniq heval her hvalid.1 w.1 w.2.1.down
    have hns := (hvalid.2.2 q hq).1
    exact reorgGen_erasedAbsEmptyVals_of_noSplit tps θ w.2.2.2 her_p hns
  | _, _, _, .join heval _ hback, her, hvalid, q, hq => by
    let w := pickRelBack relHint (hback q hq)
    have her_p := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq
      htp_uniq heval her hvalid.1 w.1 w.2.1.down
    exact stateRelGen_erasedAbsEmptyVals w.2.2.2 her_p
  | _, _, _, .postSplitPendingAndClear (heval := heval) (hpipe_ne := hpipe_ne) (hA := hA)
      (hA_vals := hA_vals) (huniqA := huniqA) (hnotInAbs := hnotInAbs) (hupd₁ := hupd₁)
      (hupd₂ := hupd₂) (hpipes := hpipes) (hfree_end := hfree_end) ..,
      her, hvalid, p, hp => by
    rw [List.mem_singleton] at hp; subst hp
    have her_mid := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
      himp_uniq htp_uniq heval her hvalid.1 _ List.mem_cons_self
    exact postSplitPendingAndClear_erasedAbsEmptyVals himp_uniq her_mid hpipe_ne hA hA_vals
      huniqA hnotInAbs hupd₁ hupd₂ hpipes hfree_end hvalid.2

theorem symEvalContGen_erasedAbsEmptyVals {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S),
      (∀ p ∈ S₀, ErasedAbsEmptyVals tps θ p.2) →
      symEvalContGen_valid reorgHint relHint prog fnRegs θ c →
      ∀ p ∈ S, ErasedAbsEmptyVals tps θ p.2
  | _, _, _, .nil _, _, _, _, hp => by cases hp
  | _, _, _, .consUnit heval₁ hrest, her₀, hvalid, p, hp => by
    rcases List.mem_append.mp hp with hp₁ | hp_rest
    · exact symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq
        htp_uniq heval₁ (her₀ _ List.mem_cons_self) hvalid.1 p hp₁
    · exact symEvalContGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq
        htp_uniq hrest (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid.2 p hp_rest
  | _, _, _, .consOther _ hrest, her₀, hvalid, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp_rest
    · exact her₀ _ List.mem_cons_self
    · exact symEvalContGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq
        htp_uniq hrest (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid p hp_rest

end

mutual

theorem symEvalStmtGen_subst {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      ErasedAbsEmptyVals tps θ Ω →
      symEvalStmtGen_valid reorgHint relHint prog fnRegs θ d →
      LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω) (substGStmtSym θ s)
        (S.map fun p => (p.1, substGState tps θ p.2)) ks
        (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ d ks)
  | _, _, _, .reorg hreorg heval, ks, hlen, her, hvalid => by
    have her₁ := reorgGen_erasedAbsEmptyVals_of_noSplit tps θ hreorg her hvalid.1
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval ks hlen her₁ hvalid.2.2
    exact symEvalStmtGen_reorg_lower hval hreorg her hvalid.1 hvalid.2.1 heval_c
  | Ω, _, _, .skip _, ks, hlen, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.panic) hlen]
    exact symEvalStmtGen_skip_lower tps θ Ω (ks.headD (fun _ => ITree.panic))
  | _, _, _, .seq (S₀ := S₀) heval₀ hcont, ks, hlen, her, hvalid => by
    have hcont_c := symEvalContGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup hcont ks hlen
      (symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq
        htp_uniq heval₀ her hvalid.1)
      hvalid.2
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₀
      (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ hcont ks) hcont_c.1 her hvalid.1
    exact LLBCSharp.SymEvalStmtITree.seq heval_c hcont_c.2
  | Ω, _, _, .ifTrue hcond heval, ks, hlen, her, hvalid => by
    have htys := evalOpGen_envTypesPreserved tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval ks hlen her' hvalid.2
    exact symEvalStmtGen_ifTrue_lower hval her hcond htys heval_c
  | Ω, _, _, .ifFalse hcond heval, ks, hlen, her, hvalid => by
    have htys := evalOpGen_envTypesPreserved tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval ks hlen her' hvalid.2
    exact symEvalStmtGen_ifFalse_lower hval her hcond htys heval_c
  | Ω, _, _, .ifSymbolic (S₀ := S₀) (S₁ := S₁) hcond hsym heval₀ heval₁, ks, hlen, her, hvalid => by
    simp only [List.length_append] at hlen
    have hlen₀ : (ks.take S₀.length).length = S₀.length := List.length_take_of_le (by omega)
    have hlen₁ : (ks.drop S₀.length).length = S₁.length := by rw [List.length_drop]; omega
    have htys := evalOpGen_envTypesPreserved tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval₀_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₀ (ks.take S₀.length) hlen₀
      (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.1
    have heval₁_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₁ (ks.drop S₀.length) hlen₁
      (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.2
    have hif := symEvalStmtGen_ifSymbolic_lower hval her hcond hsym
      hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2.1 htys heval₀_c heval₁_c
    rw [List.take_append_drop, ← List.map_append] at hif
    exact hif
  | Ω, _, _, .matchSumLeft hread hleft heval, ks, hlen, her, hvalid =>
    symEvalStmtGen_matchSumLeft_lower tps θ her hread hleft
      (symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
        himp_uniq htp_uniq htp_nodup heval ks hlen her hvalid)
  | Ω, _, _, .matchSumRight hread hright heval, ks, hlen, her, hvalid =>
    symEvalStmtGen_matchSumRight_lower tps θ her hread hright
      (symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
        himp_uniq htp_uniq htp_nodup heval ks hlen her hvalid)
  | Ω, _, _, .output hread hcopy, ks, hlen, her, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.panic) hlen]
    exact symEvalStmtGen_output_lower hval her hread hcopy (ks.headD (fun _ => ITree.panic))
  | Ω, _, _, .assign hrv hupd hfresh, ks, hlen, her, hvalid => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.panic) hlen]
    have htys := evalRvalGen_envTypesPreserved tps θ hrv her hvalid
    exact symEvalStmtGen_assign_lower hval her hrv hupd hfresh htys (ks.headD (fun _ => ITree.panic))
  | Ω, _, _, .ret _, ks, hlen, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.panic) hlen]
    exact symEvalStmtGen_ret_lower tps θ Ω (ks.headD (fun _ => ITree.panic))
  | Ω, _, _, .panic _, ks, hlen, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.panic) hlen]
    exact symEvalStmtGen_panic_lower tps θ Ω (ks.headD (fun _ => ITree.panic))
  | _, _, _, .brk Ω i, ks, hlen, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.panic) hlen]
    exact symEvalStmtGen_brk_lower tps θ Ω i (ks.headD (fun _ => ITree.panic))
  | _, _, _, .cont Ω i, ks, hlen, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.panic) hlen]
    exact symEvalStmtGen_cont_lower tps θ Ω i (ks.headD (fun _ => ITree.panic))
  | _, _, _, .callSymbolic _ _ _ _ _ _ _ hargs hinst hupd hfresh, ks, hlen, her, hvalid => by
    obtain ⟨hmt, hft', htvar_ns, fd, hfd, hfd_regs, hfd_params, hfd_retTy, hfd_outlives, hfd_pure,
      hreg_disj, hp_nv, hp_nt, hp_sh, hp_exp, hp_regs, hr_sh, hr_exp, hr_regs, htvar_er,
      habs_sc, hfreshEdges, hni⟩ := hvalid
    have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
      intro tp htp
      cases hnb : tp.noBorrows
      · exact hft' tp htp hnb
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
        simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
    have htys_args := evalArgsGen_envTypesPreserved tps θ hargs her hmt
    have hcall := symEvalStmtGen_callSymbolic_lower (fnEnv := fnEnv) hval himp himp_none himp_uniq htp_uniq
      htp_nodup hft htvar_ns her hfd hfd_regs hfd_params hfd_retTy hfd_outlives hfd_pure
      hargs htys_args hinst hupd hfresh hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs
      hr_sh hr_exp hr_regs htvar_er habs_sc hfreshEdges hni (ks.headD (fun _ => ITree.panic))
    rw [← list_eq_singleton_headD ks (fun _ => ITree.panic) hlen]
    dsimp only [synthSymEvalStmtGenITree]
    rw [hfd]
    exact hcall.1
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback, ks, hlen, her, hvalid => by
    let K₀ : List (LLBCSharp.ContITree E R) := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenCont tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.panic))
    have hlen₀ : S₀.length = K₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval K₀ hlen₀.symm her hvalid.1
    refine symEvalStmtGen_postReorg_lower hval heval_c hlen₀ hlen.symm ?_ ?_
    · intro i hi
      let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))
      have hw_lt : w.1.1 < S.length := w.1.2
      have hw_v := hvalid.2.1 i hi
      have her_i := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
        himp_uniq htp_uniq heval her hvalid.1 (S₀[i]'hi) (List.getElem_mem hi)
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.panic) = ks[w.1.1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      have hget_K₀ : K₀[i]'(by omega) = lowerReorgGenCont tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]
        rw [List.getElem_map, List.getElem_finRange]
        exact congrArg (lowerReorgGenCont tps θ w.2.2) hget_ks
      exact ⟨w.1.1, hw_lt, w.2.1.down, w.2.2, her_i, hw_v.1, hw_v.2, hget_K₀.symm⟩
    · intro r Ω₁ hr_mem
      let w := pickReorgBack reorgHint (hback (r, Ω₁) hr_mem)
      have hw_v := hvalid.2.2 (r, Ω₁) hr_mem
      have hp_eq : (r, w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      have hp_mem : (r, w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
      have her_p := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
        himp_uniq htp_uniq heval her hvalid.1 w.1 w.2.1.down
      exact ⟨w.1.2, w.2.2.2, hp_mem, her_p, hw_v.1, hw_v.2⟩
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback, ks, hlen, her, hvalid => by
    let K₀ : List (LLBCSharp.ContITree E R) := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITree false (fun _ => 0) tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.panic))
    have hlen₀ : S₀.length = K₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval K₀ hlen₀.symm her hvalid.1
    refine LLBCSharp.SymEvalStmtITree.join heval_c (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
    · intro i hi
      have hi₀ : i < S₀.length := by simpa using hi
      let w := pickRelBranch relHint (hjoin (S₀[i]'hi₀) (List.getElem_mem hi₀))
      have hw_lt : w.1.1 < S.length := w.1.2
      have her_i := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
        himp_uniq htp_uniq heval her hvalid.1 (S₀[i]'hi₀) (List.getElem_mem hi₀)
      have hsr := stateRelGen_subst hval himp_uniq
        (fun keptIds v' As' hta hexp hdist =>
          toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
        (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr =>
          mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
        w.2.2 her_i (hvalid.2.1 i hi₀) (ks[w.1.1]'(by omega))
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.panic) = ks[w.1.1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      have hget_K₀ : K₀[i]'(by omega) =
          synthStateRelGenITree false (fun _ => 0) tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]
        rw [List.getElem_map, List.getElem_finRange]
        exact congrArg (synthStateRelGenITree false (fun _ => 0) tps θ w.2.2) hget_ks
      refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
      simpa [hget_K₀] using hsr
    · intro r Ω₁_c hr_mem
      simp only [List.mem_map] at hr_mem
      rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩
      cases hEq
      let w := pickRelBack relHint (hback (r', Ω₁) hq_mem)
      have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
      have her_p := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
        himp_uniq htp_uniq heval her hvalid.1 w.1 w.2.1.down
      have hsr := stateRelGen_subst hval himp_uniq
        (fun keptIds v' As' hta hexp hdist =>
          toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
        (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr =>
          mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
        w.2.2.2 her_p (hvalid.2.2 (r', Ω₁) hq_mem) (fun _ => (ITree.panic : ITree (BaseE ⊕ₑ E) R))
      exact ⟨substGState tps θ w.1.2, _, _, List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hsr⟩
  | _, s, _, .postSplitPendingAndClear (Ω₀ := Ω₀) (Ω := Ω) (Ω₂ := Ω₂) (r := r) (aid := aid) (A := A) (pre := pre) (suf := suf)
      (h_borrow := h_borrow) (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb) (targets := targets)
      heval hne hnd _ hpipe_ne hA hA_vals huniqA hbor hnotInBor hnotInAbs _ _ _
      hsize hty_gb hsplit_ign hupd₁ hupd₂ hpipes hother_pend _ hfree_end, ks, hlen, her, hvalid => by
    let k_r := ks.headD (fun _ => ITree.panic)
    let k_mid := synthPostSplitPendingClearITree tps θ Ω aid pre.length h_borrow ℓ τ_in targets k_r
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval [k_mid] rfl her hvalid.1
    have her_mid := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
      himp_uniq htp_uniq heval her hvalid.1 _ List.mem_cons_self
    have hpsp := postSplitPendingAndClear_subst_itree himp_uniq her_mid hne hnd hpipe_ne hA hA_vals
      huniqA hbor hnotInBor hnotInAbs hsize hty_gb hsplit_ign hupd₁ hupd₂ hpipes hother_pend hfree_end
      hvalid.2 k_r
    have heval_mid : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω₀) (substGStmtSym θ s)
        [(r, postSplitPendingClearMidState tps θ Ω₂ aid pre suf τ_in v_gb targets)] [k_r]
        (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval [k_mid]) := by
      refine LLBCSharp.SymEvalStmtITree.postReorg heval_c rfl rfl ?_ ?_
      · intro i hi
        have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
        subst hi0
        exact ⟨0, Nat.zero_lt_one, rfl, hpsp.1⟩
      · intro r' Ω' hm
        rw [List.mem_singleton] at hm
        injection hm with hr' hΩ'
        subst hr' hΩ'
        exact ⟨substGState tps θ Ω, k_r, k_mid, List.mem_singleton.mpr rfl, hpsp.1⟩
    have heval_fin : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω₀) (substGStmtSym θ s)
        [(r, substGState tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf)))]
        [k_r] (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval [k_mid]) := by
      refine LLBCSharp.SymEvalStmtITree.join heval_mid rfl rfl ?_ ?_
      · intro i hi
        have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
        subst hi0
        exact ⟨0, Nat.zero_lt_one, rfl, hpsp.2⟩
      · intro r' Ω' hm
        rw [List.mem_singleton] at hm
        injection hm with hr' hΩ'
        subst hr' hΩ'
        exact ⟨postSplitPendingClearMidState tps θ Ω₂ aid pre suf τ_in v_gb targets, k_r, k_r,
          List.mem_singleton.mpr rfl, hpsp.2⟩
    rw [← list_eq_singleton_headD ks (fun _ => ITree.panic) hlen]
    exact heval_fin

theorem symEvalContGen_subst {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      (∀ p ∈ S₀, ErasedAbsEmptyVals tps θ p.2) →
      symEvalContGen_valid reorgHint relHint prog fnRegs θ c →
      (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ c ks).length = S₀.length ∧
      LLBCSharp.SymEvalContITree prog fnEnv
        (S₀.map fun p => (p.1, substGState tps θ p.2))
        (substGStmtSym θ s)
        (S.map fun p => (p.1, substGState tps θ p.2))
        ks
        (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ c ks)
  | _, _, _, .nil s₁, ks, hlen, _, _ => by
    cases ks with
    | nil => exact ⟨rfl, .nil (substGStmtSym θ s₁)⟩
    | cons _ _ => simp at hlen
  | _, _, _, .consUnit (Ω := Ω) (S₁ := S₁) (S := S_rest) heval₁ hrest, ks, hlen, her₀, hvalid => by
    simp only [List.length_append] at hlen
    have hlen₁ : (ks.take S₁.length).length = S₁.length := List.length_take_of_le (by omega)
    have hlen_rest : (ks.drop S₁.length).length = S_rest.length := by rw [List.length_drop]; omega
    have he₁ := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₁ (ks.take S₁.length) hlen₁
      (her₀ _ List.mem_cons_self) hvalid.1
    have hcr := symEvalContGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup hrest (ks.drop S₁.length) hlen_rest
      (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid.2
    refine ⟨by simp [synthSymEvalContGenITree, hcr.1], ?_⟩
    have hc := LLBCSharp.SymEvalContITree.consUnit he₁ hcr.2
    rw [List.take_append_drop, ← List.map_append] at hc
    exact hc
  | _, _, _, .consOther (S := S_rest) hne hrest, ks, hlen, her₀, hvalid => by
    cases ks with
    | nil => simp at hlen
    | cons k k_rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hcr := symEvalContGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
        himp_uniq htp_uniq htp_nodup hrest k_rest hlen
        (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid
      refine ⟨by simp [synthSymEvalContGenITree, hcr.1], ?_⟩
      exact LLBCSharp.SymEvalContITree.consNonUnit hne hcr.2

end

/-! ## Section 3: Top-Level Flat & DAG Assembly -/

def GenDeriv.absIdsOf {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → List LLBCSharp.AbsId
  | .mk (absIds := absIds) .. => absIds

def GenDeriv.A_extOf {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → LLBC.RegionVar → List GVal × List GAbsProj
  | .mk (A_ext := A_ext) .. => A_ext

def GenDeriv.P_extOf {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → LLBC.RegionVar → List GAbsProj
  | .mk (P_ext := P_ext) .. => P_ext

def GenDeriv.M_extOf {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → LLBC.RegionVar → List GAbsProj
  | .mk (M_ext := M_ext) .. => M_ext

def GenDeriv.paramValsOf {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → List GVal
  | .mk (paramVals := paramVals) .. => paramVals

def GenDeriv.Ω₀Of {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → GState
  | .mk (Ω₀ := Ω₀) .. => Ω₀

def GenDeriv.SOf {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → List (LLBCSharp.Outcome × GState)
  | .mk (S := S) .. => S

def GenDeriv.hinitOf {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (d : GenDeriv gprog gexterns gfd) :
    InitSymGen gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.paramValsOf d.Ω₀Of :=
  match d with
  | .mk hinit _ _ => hinit

def GenDeriv.hevalOf {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (d : GenDeriv gprog gexterns gfd) :
    SymEvalStmtGen gfd.tyParams gprog gexterns d.Ω₀Of gfd.body d.SOf :=
  match d with
  | .mk _ heval _ => heval

theorem GenDeriv.hexitOf {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (d : GenDeriv gprog gexterns gfd) :
    ∀ p ∈ d.SOf, p.1 = .panic ∨ ∃ Ω₁, p.1 = .ret ∧
      Nonempty (FinalSymGen gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of p.2 Ω₁) :=
  match d with
  | .mk _ _ hexit => hexit

def finalSymRelOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → StateRelGen gfd.tyParams Ω' Ω₁
  | .mk _ _ _ _ _ _ _ _ _ _ hrel => hrel

noncomputable def pickFinalRet {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    {S : List (LLBCSharp.Outcome × GState)}
    (hexit : ∀ p ∈ S, p.1 = .panic ∨ ∃ Ω₁, p.1 = .ret ∧
      Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))
    {p : LLBCSharp.Outcome × GState} (hp : p ∈ S) (hret : p.1 = .ret) :
    PSigma fun Ω₁ => FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁ :=
  pickFinal finalHint <| by
    rcases hexit p hp with hpan | ⟨Ω₁, _, hfin⟩
    · cases hret.symm.trans hpan
    · exact ⟨Ω₁, hfin⟩

private theorem implicitRegion_eq_of_id_nodup {tps : List TyParamDecl}
    (hnd : (tps.map TyParamDecl.id).Nodup) :
    ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion := by
  induction tps with
  | nil => intro _ h₁; cases h₁
  | cons hd tl ih =>
    intro tp₁ h₁ tp₂ h₂ hid
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact absurd ⟨tp₂, h₂', hid.symm⟩ hnd.1
    · exact absurd ⟨tp₁, h₁', hid⟩ hnd.1
    · exact ih hnd.2 tp₁ h₁' tp₂ h₂' hid

/-! ### Flat Stage 1a Assembly -/

def FunDeclFlatSubstWF (gfd : GFunDecl) (θ : TySubst) : Prop :=
  ValidTySubst gfd.tyParams gfd.regions θ ∧
  (gfd.tyParams.map TyParamDecl.id).Nodup ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none) ∧
  (∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions) ∧
  (∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
    tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
    SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true) ∧
  (∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true) ∧
  tvarIn gfd.tyParams gfd.retTy = true ∧
  (∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true) ∧
  explicitRegsIn gfd.regions gfd.retTy = true ∧
  (∀ p ∈ gfd.params, noMutAroundBorrows gfd.tyParams θ p.2 = true) ∧
  noMutAroundBorrows gfd.tyParams θ gfd.retTy = true ∧
  (∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true) ∧
  adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true ∧
  gfd.outlives = [] ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = [])

def GenDerivFlatExitValid {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S, p.1 = .panic ∨ ∃ Ω₁, p.1 = .ret ∧
      Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hret : p.1 = .ret),
    let w := pickFinalRet finalHint hexit hp hret
    SubstInitFinal.finalMainImpIdsOf w.2 = SubstInitFinal.initMainImpIdsOf hinit ∧
    StateRelGen.validForConcrete false (fun _ => 0) gfd.tyParams gfd.regions θ (finalSymRelOf w.2)

noncomputable def synthExitContsFlat {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S, p.1 = .panic ∨ ∃ Ω₁, p.1 = .ret ∧
      Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)) :
    List (LLBCSharp.ContITree E (LLBCSharp.FnRetData E)) :=
  let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
  let absIds_c := SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)
  S.attach.map fun ⟨p, hp⟩ =>
    match h : p.1 with
    | .ret =>
      let w := pickFinalRet finalHint hexit hp h
      synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
        (LLBCSharp.finalContITree fd absIds_c)
    | _ => fun _ => ITree.panic

noncomputable def synthGenFnSemFlat {E : Effect} {gprog : GProg} {gexterns : List GFunSig}
    {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of) :
    LLBCSharp.FnSem E :=
  let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
  let absIds_c :=
    SubstInitFinal.flatAbsIds gfd θ d.absIdsOf (SubstInitFinal.initMainImpIdsOf d.hinitOf)
  let K_exit := synthExitContsFlat finalHint θ rem remE d.hinitOf d.hexitOf
  let e_body := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ d.hevalOf K_exit
  LLBCSharp.initSymWrapITree fd absIds_c (d.paramValsOf.map (substGVal θ))
    (substGState gfd.tyParams θ d.Ω₀Of).abs e_body

theorem borrowChecksSem_of_genDeriv_flat_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hwf : FunDeclFlatSubstWF gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivFlatExitValid finalHint θ d.hinitOf d.hexitOf) :
    LLBCSharp.BorrowChecksSem prog fnEnv (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
      (synthGenFnSemFlat reorgHint relHint prog fnEnv θ rem remE d finalHint) := by
  obtain ⟨hval, hnd_id, himp, himp_none, himp_fn, himp_uniq, hflatTvar,
    hparamTvars, hretTvars, hparamExp, hretExp, hparamNoMut, hretNoMut,
    hparamAdt, hretAdt, hout, htpOut⟩ := hwf
  have himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true := by
    intro tp htp hnb
    obtain ⟨r_tp, hr⟩ := himp tp htp hnb
    simp [hr]
  have htp_uniq := implicitRegion_eq_of_id_nodup hnd_id
  rcases d with ⟨hinit, heval, hexit⟩
  rename_i absIds A_ext P_ext M_ext paramVals Ω₀ S
  dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf, GenDeriv.hinitOf,
    GenDeriv.hevalOf, GenDeriv.hexitOf] at finalHint hvalid hexit_v ⊢
  have hinit_extract := hinit
  rcases hinit_extract with ⟨hlenAbs, _, _, _, _, hnodupRegs, hext, _, _, _, _, _⟩
  let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
  let absIds_c := SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)
  let A_ext_c := lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext
  let paramVals_c := paramVals.map (substGVal θ)
  let Ω₀_c := substGState gfd.tyParams θ Ω₀
  let S_c := S.map fun p => (p.1, substGState gfd.tyParams θ p.2)
  let K_c : List (LLBCSharp.ContITree E (LLBCSharp.FnRetData E)) :=
    synthExitContsFlat finalHint θ rem remE hinit hexit
  let e_body := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K_c
  have hlenK : K_c.length = S.length := by simp [K_c, synthExitContsFlat]
  have hlen_c : S_c.length = K_c.length := by simp [S_c, hlenK]
  have hinit_c : LLBCSharp.InitSym fd absIds_c A_ext_c paramVals_c Ω₀_c :=
    initSymGen_subst_flat false (fun _ => 0) gfd θ rem remE hinit
      hval hnd_id himp_none himp_complete hflatTvar hparamTvars hretTvars hparamExp hretExp
      hparamNoMut hretNoMut hparamAdt hout htpOut (fun h => by cases h) (fun h => by cases h)
  have her₀ := initSymGen_erasedAbsEmptyVals (θ := θ) hinit
  have heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv Ω₀_c fd.body S_c K_c e_body :=
    symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq hnd_id heval K_c hlenK her₀ hvalid
  have hparam_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions :=
    SubstInitFinal.mem_allRegions_params_substGFunDecl gfd θ rem remE
      (fun p hp ρ hρ => (SubstInitFinal.explicitRegsIn_iff.mp (hparamExp p hp)) ρ hρ) hparamTvars
  have hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions :=
    SubstInitFinal.mem_allRegions_retTy_substGFunDecl gfd θ rem remE
      (fun ρ hρ => (SubstInitFinal.explicitRegsIn_iff.mp hretExp) ρ hρ) hretTvars
  have hni : fd.nestedInnerRegions = [] :=
    (SubstInitFinal.nestedInnerRegions_substGFunDecl_eq_nil gfd θ rem remE hval
      hparamTvars hretTvars hparamNoMut hretNoMut).1
  refine ⟨absIds_c, A_ext_c, paramVals_c, Ω₀_c, S_c, K_c, e_body,
    hinit_c, heval_c, hlen_c, hparam_regs, hret_regs, ?_, ?_, hni⟩
  · intro _; rfl
  · intro i hi
    have hi_S : i < S.length := by simpa [S_c] using hi
    have hS_get : S_c[i]'hi = ((S[i]'hi_S).1, substGState gfd.tyParams θ (S[i]'hi_S).2) := by
      simp [S_c]
    rcases hexit (S[i]'hi_S) (List.getElem_mem hi_S) with hpan | ⟨_, hret, _⟩
    · left
      refine ⟨substGState gfd.tyParams θ (S[i]'hi_S).2, ?_, ?_⟩
      · rw [hS_get, hpan]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContITree fd absIds_c)
            | _ => fun _ => ITree.panic)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        simp [hpan]
    · right
      let w := pickFinalRet finalHint hexit (List.getElem_mem hi_S) hret
      have hfin_c := finalSymGen_subst_flat false (fun _ => 0) gfd θ rem remE
        w.2 hlenAbs hnodupRegs hext hval hnd_id himp_none himp_complete hflatTvar
        hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hretAdt hout htpOut
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      have hv_ex := hexit_v (S[i]'hi_S) (List.getElem_mem hi_S) hret
      have habs_eq :
          SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.finalMainImpIdsOf w.2) = absIds_c :=
        congrArg (SubstInitFinal.flatAbsIds gfd θ absIds) hv_ex.1
      rw [habs_eq] at hfin_c
      have her_exit := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp
        himp_none himp_uniq htp_uniq heval her₀ hvalid (S[i]'hi_S) (List.getElem_mem hi_S)
      have hsr := stateRelGen_subst hval himp_uniq
        (fun keptIds v' As' hta hexp hdist =>
          toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
        (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr =>
          mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
        (finalSymRelOf w.2) her_exit hv_ex.2 (LLBCSharp.finalContITree (E := E) fd absIds_c)
      refine ⟨substGState gfd.tyParams θ (S[i]'hi_S).2, substGState gfd.tyParams θ w.1, ?_, hfin_c, ?_⟩
      · rw [hS_get, hret]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContITree fd absIds_c)
            | _ => fun _ => ITree.panic)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · exact hsr
        · next hne => exact absurd hret hne

theorem borrowChecksSafeNested_of_genDeriv_flat_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hwf : FunDeclFlatSubstWF gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivFlatExitValid finalHint θ d.hinitOf d.hexitOf) :
    BorrowChecksSafeNested prog fnEnv (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
      (synthGenFnSemFlat reorgHint relHint prog fnEnv θ rem remE d finalHint) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_genDeriv_flat_with reorgHint relHint prog fnEnv θ rem remE
      hwf d finalHint hvalid hexit_v)

theorem borrowChecksSafeNested_of_borrowChecksGen_flat {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hwf : FunDeclFlatSubstWF gfd θ)
    (hgen : BorrowChecksGen gprog gexterns gfd)
    (hderiv : ∀ d : GenDeriv gprog gexterns gfd,
      ∃ (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
        (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of),
        symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf ∧
        GenDerivFlatExitValid finalHint θ d.hinitOf d.hexitOf) :
    ∃ fnSem : LLBCSharp.FnSem E,
      BorrowChecksSafeNested prog fnEnv
        (substGFunDecl θ gfd rem remE).toSymbolicFunDecl fnSem := by
  rcases hgen with ⟨d⟩
  rcases hderiv d with ⟨reorgHint, relHint, finalHint, hvalid, hexit_v⟩
  exact ⟨_, borrowChecksSafeNested_of_genDeriv_flat_with reorgHint relHint prog fnEnv θ rem remE
    hwf d finalHint hvalid hexit_v⟩

/-! ### DAG Stage 2b Assembly -/

def FunDeclDagSubstWF (gfd : GFunDecl) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty)) : Prop :=
  ValidTySubst gfd.tyParams gfd.regions θ ∧
  (gfd.tyParams.map TyParamDecl.id).Nodup ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none) ∧
  (∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions) ∧
  (∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
    tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) ∧
  (∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true) ∧
  tvarIn gfd.tyParams gfd.retTy = true ∧
  (∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true) ∧
  explicitRegsIn gfd.regions gfd.retTy = true ∧
  (∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true) ∧
  SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true ∧
  (∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true) ∧
  adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true ∧
  SubstInitFinalDag.explicitNotNestedInMut gfd = true ∧
  (∀ p ∈ gfd.params, SubstInitFinalDag.tvarSymProjOk gfd.tyParams θ p.2 = true) ∧
  SubstInitFinalDag.tvarSymProjOk gfd.tyParams θ gfd.retTy = true ∧
  gfd.outlives = [] ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
    ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp) ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = true →
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasShrBorrows = false) ∧
  (let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl;
    ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = [])) ∧
  (let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl;
    LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true) ∧
  (let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl;
    fd.hasMutSignature = false → fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) ∧
  (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.isStage1bNested2Sig = false

def GenDerivDagExitValid {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S, p.1 = .panic ∨ ∃ Ω₁, p.1 = .ret ∧
      Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hret : p.1 = .ret),
    let w := pickFinalRet finalHint hexit hp hret
    SubstInitFinal.finalMainImpIdsOf w.2 = SubstInitFinal.initMainImpIdsOf hinit ∧
    StateRelGen.validForConcrete false (fun _ => 0) gfd.tyParams gfd.regions θ (finalSymRelOf w.2) ∧
    (∀ q ∈ gfd.implicitRegions, ∀ c,
      (LLBCSharp.toSymbolicTy (θ q.1.id)).allRegions = [c] →
      gfd.outerRegionsOfImplicit q.2 ≠ [] →
      ∀ l ∈ SubstInitFinalDag.finalImpLinksOf w.2 q.2,
        (SubstInitFinal.gLinkLLBCTy? θ c l).isSome = true) ∧
    (∀ q ∈ gfd.implicitRegions,
      ∀ l ∈ SubstInitFinalDag.finalImpLinksOf w.2 q.2,
        match l with | .mutLoan _ τ | .symProj _ τ => tvarIn gfd.tyParams τ = true) ∧
    (∀ c ∈ (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.nestedInnerRegionsDag,
      (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.remSlotTysFor c =
        ((SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ
          (SubstInitFinalDag.finalImpLinksOf w.2) c).filterMap (LLBCSharp.InternalLink.dataTy c)))

noncomputable def synthExitContsDag {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hexit : ∀ p ∈ S, p.1 = .panic ∨ ∃ Ω₁, p.1 = .ret ∧
      Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)) :
    List (LLBCSharp.ContITree E (LLBCSharp.FnRetData E)) :=
  let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
  let allAbsIds_c := (substGState gfd.tyParams θ Ω₀).abs.map LLBCSharp.RegionAbs.absId
  S.attach.map fun ⟨p, hp⟩ =>
    match h : p.1 with
    | .ret =>
      let w := pickFinalRet finalHint hexit hp h
      synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
        (LLBCSharp.finalContDagITree fd allAbsIds_c (substGState gfd.tyParams θ w.1))
    | _ => fun _ => ITree.panic

noncomputable def synthGenFnSemDag {E : Effect} {gprog : GProg} {gexterns : List GFunSig}
    {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of) :
    LLBCSharp.FnSem E :=
  let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
  let Ω₀_c := substGState gfd.tyParams θ d.Ω₀Of
  let K_exit := synthExitContsDag finalHint θ rem remE d.hexitOf
  let e_body := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ d.hevalOf K_exit
  LLBCSharp.initSymWrapITree fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId)
    (d.paramValsOf.map (substGVal θ)) Ω₀_c.abs e_body

theorem borrowChecksSemDag_of_genDeriv_dag_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hwf : FunDeclDagSubstWF gfd θ rem remE)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivDagExitValid finalHint θ rem remE d.hinitOf d.hexitOf) :
    LLBCSharp.BorrowChecksSemDag prog fnEnv (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
      (synthGenFnSemDag reorgHint relHint prog fnEnv θ rem remE d finalHint) := by
  obtain ⟨hval, hnd_id, himp, himp_none, himp_fn, himp_uniq,
    hparamTvars, hretTvars, hparamExp, hretExp, hparamDag, hretDag,
    hparamAdt, hretAdt, hexpNoNest, htvarSymParam, htvarSymRet,
    hout, htpOut, hnoBorShr, hdag, hwsDag, hnoMutRem, _⟩ := hwf
  have himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true := by
    intro tp htp hnb
    obtain ⟨r_tp, hr⟩ := himp tp htp hnb
    simp [hr]
  have htp_uniq := implicitRegion_eq_of_id_nodup hnd_id
  rcases d with ⟨hinit, heval, hexit⟩
  rename_i absIds A_ext P_ext M_ext paramVals Ω₀ S
  dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf, GenDeriv.hinitOf,
    GenDeriv.hevalOf, GenDeriv.hexitOf] at finalHint hvalid hexit_v ⊢
  have hinit_extract := hinit
  rcases hinit_extract with ⟨hlenAbs, _, _, _, _, hnodupRegs, _, _, _, _, _, _⟩
  let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
  let absIds_c := SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)
  let A_ext_c := lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext
  let paramVals_c := paramVals.map (substGVal θ)
  let Ω₀_c := substGState gfd.tyParams θ Ω₀
  let S_c := S.map fun p => (p.1, substGState gfd.tyParams θ p.2)
  let K_c : List (LLBCSharp.ContITree E (LLBCSharp.FnRetData E)) :=
    synthExitContsDag finalHint θ rem remE hexit
  let e_body := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K_c
  have hlenK : K_c.length = S.length := by simp [K_c, synthExitContsDag]
  have hlen_c : S_c.length = K_c.length := by simp [S_c, hlenK]
  have hinit_c : LLBCSharp.InitSymDag fd absIds_c A_ext_c paramVals_c Ω₀_c :=
    initSymGen_subst_dag gfd θ rem remE hinit
      hval hnd_id himp_none himp_complete hparamTvars hretTvars hparamExp hretExp
      hparamDag hretDag hparamAdt hretAdt hexpNoNest htvarSymParam hout htpOut hdag hwsDag
  have her₀ := initSymGen_erasedAbsEmptyVals (θ := θ) hinit
  have heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv Ω₀_c fd.body S_c K_c e_body :=
    symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq hnd_id heval K_c hlenK her₀ hvalid
  have hparam_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions :=
    SubstInitFinal.mem_allRegions_params_substGFunDecl gfd θ rem remE
      (fun p hp ρ hρ => (SubstInitFinal.explicitRegsIn_iff.mp (hparamExp p hp)) ρ hρ) hparamTvars
  have hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions :=
    SubstInitFinal.mem_allRegions_retTy_substGFunDecl gfd θ rem remE
      (fun ρ hρ => (SubstInitFinal.explicitRegsIn_iff.mp hretExp) ρ hρ) hretTvars
  refine ⟨absIds_c, A_ext_c, paramVals_c, Ω₀_c, S_c, K_c, e_body,
    hinit_c, heval_c, hlen_c, hparam_regs, hret_regs, ?_, ?_⟩
  · intro _; rfl
  · intro i hi
    have hi_S : i < S.length := by simpa [S_c] using hi
    have hS_get : S_c[i]'hi = ((S[i]'hi_S).1, substGState gfd.tyParams θ (S[i]'hi_S).2) := by
      simp [S_c]
    rcases hexit (S[i]'hi_S) (List.getElem_mem hi_S) with hpan | ⟨_, hret, _⟩
    · left
      refine ⟨substGState gfd.tyParams θ (S[i]'hi_S).2, ?_, ?_⟩
      · rw [hS_get, hpan]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId)
                  (substGState gfd.tyParams θ w.1))
            | _ => fun _ => ITree.panic)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        simp [hpan]
    · right
      let w := pickFinalRet finalHint hexit (List.getElem_mem hi_S) hret
      have hv_ex := hexit_v (S[i]'hi_S) (List.getElem_mem hi_S) hret
      have hfin_c := finalSymGen_subst_dag gfd θ rem remE w.2 hlenAbs hnodupRegs
        hval hnd_id himp_none himp_complete hparamTvars hretTvars hparamExp hretExp
        hparamDag hretDag hparamAdt hretAdt hexpNoNest htvarSymRet hout htpOut hdag hwsDag
        hv_ex.2.2.1 hv_ex.2.2.2.1 hnoBorShr hv_ex.2.2.2.2 hnoMutRem
      have habs_eq :
          SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.finalMainImpIdsOf w.2) = absIds_c :=
        congrArg (SubstInitFinal.flatAbsIds gfd θ absIds) hv_ex.1
      rw [habs_eq] at hfin_c
      have her_exit := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp
        himp_none himp_uniq htp_uniq heval her₀ hvalid (S[i]'hi_S) (List.getElem_mem hi_S)
      have hsr := stateRelGen_subst hval himp_uniq
        (fun keptIds v' As' hta hexp hdist =>
          toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
        (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr =>
          mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
        (finalSymRelOf w.2) her_exit hv_ex.2.1
        (LLBCSharp.finalContDagITree (E := E) fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId)
          (substGState gfd.tyParams θ w.1))
      refine ⟨substGState gfd.tyParams θ (S[i]'hi_S).2, substGState gfd.tyParams θ w.1, ?_, hfin_c, ?_⟩
      · rw [hS_get, hret]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId)
                  (substGState gfd.tyParams θ w.1))
            | _ => fun _ => ITree.panic)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · exact hsr
        · next hne => exact absurd hret hne

theorem borrowChecksSafeNested_of_genDeriv_dag_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hwf : FunDeclDagSubstWF gfd θ rem remE)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivDagExitValid finalHint θ rem remE d.hinitOf d.hexitOf) :
    BorrowChecksSafeNested prog fnEnv (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
      (synthGenFnSemDag reorgHint relHint prog fnEnv θ rem remE d finalHint) :=
  SubstInitFinalDag.borrowChecksSafeNested_of_subst_dag gfd θ rem remE hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (borrowChecksSemDag_of_genDeriv_dag_with reorgHint relHint prog fnEnv θ rem remE
      hwf d finalHint hvalid hexit_v)

theorem borrowChecksSafeNested_of_borrowChecksGen_dag {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hwf : FunDeclDagSubstWF gfd θ rem remE)
    (hgen : BorrowChecksGen gprog gexterns gfd)
    (hderiv : ∀ d : GenDeriv gprog gexterns gfd,
      ∃ (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
        (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of),
        symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf ∧
        GenDerivDagExitValid finalHint θ rem remE d.hinitOf d.hexitOf) :
    ∃ fnSem : LLBCSharp.FnSem E,
      BorrowChecksSafeNested prog fnEnv
        (substGFunDecl θ gfd rem remE).toSymbolicFunDecl fnSem := by
  rcases hgen with ⟨d⟩
  rcases hderiv d with ⟨reorgHint, relHint, finalHint, hvalid, hexit_v⟩
  exact ⟨_, borrowChecksSafeNested_of_genDeriv_dag_with reorgHint relHint prog fnEnv θ rem remE
    hwf d finalHint hvalid hexit_v⟩

end LeanDev.LLBCSharp.Generic
