import LeanDev.LLBCSharp.Generic.SubstInitFinal
import LeanDev.LLBCSharp.Generic.SubstInitFinalDag
import LeanDev.LLBCSharp.Generic.SubstStmtHelpers
import LeanDev.LLBCSharp.Generic.SubstStateRelMain
import LeanDev.LLBCSharp.Generic.TaintFloor
import LeanDev.LLBCSharp.Generic.SubstPanicCore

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

abbrev FinalPanicHint (gfd : GFunDecl) (absIds : List LLBCSharp.AbsId)
    (A_ext : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_ext M_ext : LLBC.RegionVar → List GAbsProj) (Ω₀ : GState) :=
  ∀ Ω' : GState, Option (PSigma fun Ω₁_p => FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p)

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

noncomputable def pickFinalPanicCore {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀)
    {Ω' : GState}
    (hex : ∃ Ω₁_p, Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p)) :
    PSigma fun Ω₁_p => FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p :=
  match finalPanicHint Ω' with
  | some x => x
  | none => ⟨Classical.choose hex, Classical.choice (Classical.choose_spec hex)⟩

@[simp] theorem pickFinalPanicCore_some {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    {finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀}
    {Ω' Ω₁_p : GState} {hf : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p}
    (hopt : finalPanicHint Ω' = some ⟨Ω₁_p, hf⟩)
    (hex : ∃ Ω₁_p', Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p')) :
    pickFinalPanicCore finalPanicHint hex = ⟨Ω₁_p, hf⟩ := by
  dsimp only [pickFinalPanicCore]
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
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId
      _ _ _ _ _ _ hext hparams _ _ hA_in hΩ _ _ _ _ _ =>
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
  rw [hbase, List.nil_append, hA_in, List.mem_append] at hB
  rcases hB with hB | hB_st
  · dsimp only [buildGenAbsList] at hB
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
  · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB_st
    simp [GRegionAbs.isErased] at hBer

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
  | _, _, _, .skip _, ks => ks.headD (fun _ => ITree.ub)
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
  | _, _, _, .output _ _, ks => ks.headD (fun _ => ITree.ub)
  | Ω, _, _, .assign (p := p) (rv := rv) (v := v) (v_p := v_p) (u := u) _ _ _, ks =>
    LLBCSharp.applyAssignITree (substGState tps θ Ω) (substGPlaceSym θ p)
      (substGRvalSym θ rv) (substGVal θ v) (substGVal θ v_p) u
      (ks.headD (fun _ => ITree.ub))
  | _, _, _, .ret _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .panic _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .abort _, _ => fun _ => ITree.abort
  | _, _, _, .brk _ _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .cont _ _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .callSymbolic (Ω₀ := Ω₀) (dest := dest) (fnName := fnName) (args := args)
      (newAbs := newAbs) (v_out := v_out) (v_p := v_p) (u := u) _ _ _ _ _ _ _ _ _ _ _ _, ks =>
    let k := ks.headD (fun _ => ITree.ub)
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    match prog.findFun? fnName with
    | none => fun _ => ITree.ub
    | some fd =>
      LLBCSharp.applyCallSymbolicITree fnEnv (substGState tps θ Ω₀) (substGPlaceSym θ dest)
        fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u k
  | _, _, _, .callSymbolicWithPanic (Ω₀ := Ω₀) (dest := dest) (fnName := fnName) (args := args)
      (newAbs := newAbs) (newAbs_panic := newAbs_panic) (v_out := v_out) (v_p := v_p) (u := u)
      _ _ _ _ _ _ _ _ _ _ _ _ hunw, ks =>
    let k_ok := ks.headD (fun _ => ITree.ub)
    let k_unw := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ hunw (ks.drop 1)
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    let keepIds_p := (newAbs_panic.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_p_c := newAbs_panic.filterMap (substGRegionAbs? tps θ keepIds_p)
    match prog.findFun? fnName with
    | none => fun _ => ITree.ub
    | some fd =>
      LLBCSharp.applyCallSymbolicWithPanicITree fnEnv (substGState tps θ Ω₀) (substGPlaceSym θ dest)
        fnName (args.map (substGOperandSym θ)) fd newAbs_c newAbs_p_c
        (substGVal θ v_out) (substGVal θ v_p) u k_ok k_unw
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenCont tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITree false (fun _ => 0) tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .postSplitPendingAndClear (Ω := Ω) (aid := aid) (pre := pre) (h_borrow := h_borrow)
      (ℓ := ℓ) (τ_in := τ_in) (targets := targets) heval .., ks =>
    let k_r := ks.headD (fun _ => ITree.ub)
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
    let k := ks.headD (fun _ => ITree.ub)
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
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .callSymbolic (Ω_n := Ω_n) (fnName := fnName) (sig := sig) (tyInst := tyInst)
      (regMap := regMap) (argVals := argVals) _ _ _ _ _ _ _ hargs _ _ _ _ =>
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
        ∀ r, τ.containsRegion tps r = true →
          r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
      (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
        SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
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
  | _, _, _, .callSymbolicWithPanic (Ω_n := Ω_n) (fnName := fnName) (sig := sig) (tyInst := tyInst)
      (regMap := regMap) (argVals := argVals) _ _ _ _ _ _ _ hargs _ _ _ _ hunw =>
    (hargs.MoveTyEq ∧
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
          ∀ r, τ.containsRegion tps r = true →
            r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
        (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true ∧
        (∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
          SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
        (∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
          r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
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
        LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) ∧
    symEvalStmtGen_valid reorgHint relHint prog fnRegs θ hunw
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
  | _, _, _, .abort _, _, _, _, hp => by cases hp
  | _, _, _, .brk _ _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .cont _ _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .callSymbolic _ _ _ _ _ _ _ hargs hinst hupd _ _, her, hvalid, p, hp => by
    rw [List.mem_singleton] at hp; subst hp
    have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
      intro tp htp
      cases hnb : tp.noBorrows
      · exact hvalid.2.1 tp htp hnb
      · obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
        simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
    obtain ⟨_, _, _, _, _, _, _, hreg_disj, _, _, _, hp_exp, _, hr_sh, hr_exp, hr_regs, _, _, _, _⟩ :=
      hvalid.2.2.2
    have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
    have her_abs := SubstGInstSigMain.gInstSig_erasedAbsEmptyVals hval himp himp_none himp_uniq htp_uniq hft
      hinst her_n hreg_disj hp_exp hr_sh hr_exp hr_regs
    exact erasedAbsEmptyVals_setIdent tps θ (erasedAbsEmptyVals_updatePlaceGen tps θ her_abs hupd) _ _
  | _, _, _, .callSymbolicWithPanic _ _ _ _ _ _ _ hargs hinst hupd _ hinst_panic hunw, her, hvalid, p, hp => by
    have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
    obtain ⟨_, _, _, _, _, _, _, hreg_disj, _, _, _, hp_exp, _, hr_sh, hr_exp, hr_regs, _, _, _, _⟩ :=
      hvalid.1.2.2.2
    rcases List.mem_cons.mp hp with rfl | hp_unw
    · have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
        intro tp htp
        cases hnb : tp.noBorrows
        · exact hvalid.1.2.1 tp htp hnb
        · obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
          simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
      have her_abs := SubstGInstSigMain.gInstSig_erasedAbsEmptyVals hval himp himp_none himp_uniq htp_uniq hft
        hinst her_n hreg_disj hp_exp hr_sh hr_exp hr_regs
      exact erasedAbsEmptyVals_setIdent tps θ (erasedAbsEmptyVals_updatePlaceGen tps θ her_abs hupd) _ _
    · have her_panic := SubstPanicCore.gInstSigPanic_erasedAbsEmptyVals hinst_panic her_n hp_exp
      exact symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
        hunw her_panic hvalid.2 p hp_unw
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
def SymEvalStmtGenSplitTaintOk {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (θ : TySubst) (ids : List LLBCSharp.AbsId) (b : Bool) :
    {Ω : GState} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg _ he => SymEvalStmtGenSplitTaintOk θ ids b he
  | _, _, _, .skip _ => True
  | _, _, _, .seq he₀ hc =>
    SymEvalStmtGenSplitTaintOk θ ids b he₀ ∧ SymEvalContGenSplitTaintOk θ ids b hc
  | _, _, _, .ifTrue _ he => SymEvalStmtGenSplitTaintOk θ ids b he
  | _, _, _, .ifFalse _ he => SymEvalStmtGenSplitTaintOk θ ids b he
  | _, _, _, .ifSymbolic _ _ he₀ he₁ =>
    SymEvalStmtGenSplitTaintOk θ ids b he₀ ∧ SymEvalStmtGenSplitTaintOk θ ids b he₁
  | _, _, _, .matchSumLeft _ _ he => SymEvalStmtGenSplitTaintOk θ ids b he
  | _, _, _, .matchSumRight _ _ he => SymEvalStmtGenSplitTaintOk θ ids b he
  | _, _, _, .output _ _ | _, _, _, .assign _ _ _
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _
  | _, _, _, .callSymbolic _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _, _, _, .callSymbolicWithPanic _ _ _ _ _ _ _ _ _ _ _ _ hunw =>
    SymEvalStmtGenSplitTaintOk θ ids b hunw
  | _, _, _, .postReorg he _ _ => SymEvalStmtGenSplitTaintOk θ ids b he
  | _, _, _, .join he _ _ => SymEvalStmtGenSplitTaintOk θ ids b he
  | _, _, _, .postSplitPendingAndClear (Ω₂ := Ω₂) (τ_in := τ_in) (v_gb := v_gb)
      (targets := targets) he .. =>
    SymEvalStmtGenSplitTaintOk θ ids b he ∧
    ((substGTySym θ τ_in).hasBorrows = true →
      (b = true → ∀ t ∈ targets, t.pipeId ∈ ids ∧
        ∀ A ∈ (substGState tps θ Ω₂).abs, A.absId = t.pipeId →
          A.regions.contains LLBCSharp.staticRegion = false) ∧
      (b = false → ReorgGen.splitPendingTaintOk tps θ Ω₂ v_gb targets))

def SymEvalContGenSplitTaintOk {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (θ : TySubst) (ids : List LLBCSharp.AbsId) (b : Bool) :
    {S₀ : List (LLBCSharp.Outcome × GState)} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit he₁ hr =>
    SymEvalStmtGenSplitTaintOk θ ids b he₁ ∧ SymEvalContGenSplitTaintOk θ ids b hr
  | _, _, _, .consOther _ hr => SymEvalContGenSplitTaintOk θ ids b hr
end

private theorem funDecl_nestedInnerRegions_eq_top (fd : LLBCSharp.FunDecl) :
    fd.nestedInnerRegions =
      LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
  have hfp : ∀ ρ,
      ((fd.params.map Prod.snd).map (fun τ => (("", τ) : LLBC.Var × LLBCSharp.Ty))).flatMap
        (fun (_, τ) => τ.collectNestedOuterRegions ρ) =
      fd.params.flatMap (fun (_, τ) => τ.collectNestedOuterRegions ρ) := by
    intro ρ
    induction fd.params with
    | nil => rfl
    | cons _ _ ih => exact congrArg (_ ++ ·) ih
  dsimp only [LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.nestedInnerRegionsOf]
  apply List.filter_congr
  intro ρ _
  simp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, hfp]

private theorem funDecl_callExpectedChildTys_of_nestedInner_nil_top (fd : LLBCSharp.FunDecl)
    (hni : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) :
    fd.callExpectedChildTys = List.replicate fd.regions.length [] := by
  dsimp only [LLBCSharp.FunDecl.callExpectedChildTys]
  rw [funDecl_nestedInnerRegions_eq_top, hni]
  have hflat : ∀ rs : List LLBC.RegionVar,
      (rs.flatMap fun ρ =>
        if ([] : List LLBC.RegionVar).contains ρ then [fd.remSlotTysFor ρ, []]
        else [fd.outerChildDataTysAt ρ]) =
      rs.map fd.outerChildDataTysAt := by
    intro rs
    induction rs with
    | nil => rfl
    | cons _ _ ih => exact congrArg (_ :: ·) ih
  rw [hflat]
  have hzero : ∀ ρ, fd.outerChildDataTysAt ρ = [] := by
    intro ρ; dsimp only [LLBCSharp.FunDecl.outerChildDataTysAt]; rw [hni]; rfl
  induction fd.regions with
  | nil => rfl
  | cons r rs ih => simp [hzero r, ih, List.replicate]

private theorem funDecl_callExpectedChildTysPanic_of_nestedInner_nil_top (fd : LLBCSharp.FunDecl)
    (hni : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) :
    fd.callExpectedChildTysPanic = List.replicate fd.regions.length [] := by
  dsimp only [LLBCSharp.FunDecl.callExpectedChildTysPanic]
  rw [funDecl_nestedInnerRegions_eq_top, hni]
  induction fd.regions with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [List.flatMap_cons, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
      List.singleton_append, List.length_cons, List.replicate]
    exact congrArg ([] :: ·) ih

theorem symEvalStmtGen_callSymbolicWithPanic_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true)
    {Ω₀ Ω_n Ω_abs Ω_panic_abs Ω' : GState} {dest : GPlace} {fnName : LLBC.FunName}
    {args : List GOperand} {onUnwind : GStmt} {sig : GFunSig} {tyInst : TyVar → GTy}
    {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {argVals : List GVal} {newAbs newAbs_panic : List GRegionAbs} {v_out v_p : GVal}
    {u : LLBCSharp.Unnamed} {fd : LLBCSharp.FunDecl}
    {S_unw_c : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K_unw : List (LLBCSharp.ContITree E R)} {k_ok k_unw : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω₀)
    (hfd : prog.findFun? fnName = some fd)
    (hfd_regs : fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
    (hfd_params : fd.params.map Prod.snd =
      (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
    (hfd_retTy : fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)))
    (hfd_outlives : fd.outlives = [])
    (hfd_pure : fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack))
    (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n)
    (htys_args : (substGState tps θ Ω₀).envTypesPreserved (substGState tps θ Ω_n) = Bool.true)
    (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs)
    (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω')
    (hfresh : Ω'.lookupIdent? (.unnamed u) = none)
    (hinst_panic : GInstSigPanic tps sig tyInst regMap Ω_n argVals newAbs_panic Ω_panic_abs)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, SubstInstSig.ExplicitRegScoped tps θ r)
    (hp_nv : ∀ v ∈ argVals, v.noRawPtrRegionsOf tps = true)
    (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.nestedMutShapeOkGen tps = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧
      (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
    (hfreshEdges : ∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id)
    (hni : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (hunw_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω_panic_abs)
      (substGStmtSym θ onUnwind) S_unw_c K_unw k_unw) :
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    let keepIds_p := (newAbs_panic.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_p_c := newAbs_panic.filterMap (substGRegionAbs? tps θ keepIds_p)
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω₀)
      (substGStmtSym θ (.call dest fnName args onUnwind))
      ((.unit, substGState tps θ (Ω'.setIdent (.unnamed u) v_p)) :: S_unw_c) (k_ok :: K_unw)
      (LLBCSharp.applyCallSymbolicWithPanicITree fnEnv (substGState tps θ Ω₀) (substGPlaceSym θ dest)
        fnName (args.map (substGOperandSym θ)) fd newAbs_c newAbs_p_c
        (substGVal θ v_out) (substGVal θ v_p) u k_ok k_unw) := by
  have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
  have hargs_c := evalArgsGen_substWith false (fun _ => 0) hval her hargs
  have hni_gen : LLBCSharp.nestedInnerRegionsOf
      ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
      (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))) = [] := by
    rw [← hfd_regs, ← hfd_params, ← hfd_retTy]; exact hni
  have hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsOf
      ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
      (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
      SubstInstSig.noNestBeforeDirList c
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true :=
    fun _ hc => by rw [hni_gen] at hc; cases hc
  obtain ⟨hinst_c, habs_eq, hmeta⟩ := gInstSig_subst hval himp himp_none himp_uniq htp_uniq
    htp_nodup hflat_tvar htvar_ns hinst her_n hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs
    hr_sh hr_exp hr_regs htvar_er habs_sc hfreshEdges hnbd
  have hchild_flat := gInstSig_childOutTys_flat hval himp himp_none himp_uniq htp_uniq htp_nodup
    hflat_tvar hinst hreg_disj hp_sh hr_sh hp_exp hr_exp hp_regs hr_regs hni_gen
  obtain ⟨hinst_p_c, habs_p_eq, hmeta_p⟩ := SubstPanicCore.substGInstSigPanic hval himp himp_none himp_uniq htp_uniq
    htp_nodup hflat_tvar htvar_ns hinst_panic her_n hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs
    hr_sh hr_exp hr_regs (fun hne => absurd hni_gen hne) htvar_er habs_sc hfreshEdges hnbd
  have hchild_p_flat := SubstPanicCore.gInstSigPanic_childOutTys_flat hval himp himp_none himp_uniq htp_uniq
    htp_nodup hinst_panic hreg_disj hp_sh hp_exp hp_regs hr_sh hr_exp hr_regs hni_gen
  have her_abs : ErasedAbsEmptyVals tps θ Ω_abs :=
    SubstGInstSigMain.gInstSig_erasedAbsEmptyVals hval himp himp_none himp_uniq htp_uniq hflat_tvar hinst her_n
      hreg_disj hp_exp hr_sh hr_exp hr_regs
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_out_eq⟩ :=
    updatePlaceGen_substWith false (fun _ => 0) tps θ her_abs hupd
  have hfresh_c : (substGState tps θ Ω') (.unnamed u) = none := by
    simp [substGState_lookupIdent?, hfresh]
  have hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by
    cases hinst; assumption
  have hret_regs_c : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions := by
    intro ρ hρ
    dsimp only [LLBCSharp.Ty.nonStaticRegions] at hρ
    obtain ⟨hρ_all, hρ_ne⟩ := List.mem_filter.mp hρ
    rw [bne_iff_ne] at hρ_ne
    rw [hfd_retTy] at hρ_all
    rw [SubstInstSig.substGTySym_allRegions_eq_flatMap hval himp himp_uniq _ hr_sh (fun r hr => (hr_exp r hr).1),
      List.mem_flatMap] at hρ_all
    rcases hρ_all with ⟨r, hr_mem, hρ_map⟩
    have hr_cont := (SubstInstSig.containsRegion_gen_iff_mem_allRegionsGen himp_none r _).mpr hr_mem
    rcases hr_regs r hr_cont with rfl | hr_in
    · rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic, List.mem_singleton] at hρ_map
      exact absurd hρ_map hρ_ne
    · rw [hfd_regs, List.mem_flatMap]; exact ⟨r, hr_in, hρ_map⟩
  have hty_out : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy (substGState tps θ Ω_abs) (substGVal θ v_out))
      (substGPlaceSym θ dest).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]; exact hty_out_eq
  have hty_p : ∀ _ : (substGVal θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData (LLBCSharp.stateValTy (substGState tps θ Ω_abs) (substGVal θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ dest).ty := by
    intro _
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGVal θ v_out).ty (substGVal θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_out_eq hty_p_eq.symm
  have hni_fd : fd.nestedInnerRegions = [] := (funDecl_nestedInnerRegions_eq_top fd).trans hni
  have hchild_call :
      ((newAbs.filterMap (substGRegionAbs? tps θ
        ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).filter (!·.isStatic)).map
        LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTys := by
    rw [funDecl_callExpectedChildTys_of_nestedInner_nil_top fd hni, hfd_regs]; exact hchild_flat
  have hnoPureShr_call : ∀ A ∈ newAbs.filterMap (substGRegionAbs? tps θ
      ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)),
      A.noPureShr = (if A.isStatic then Bool.false
        else if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
        else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
    intro A hA; simp only [List.isEmpty_iff.mpr hni_fd, ↓reduceIte, hfd_pure]; exact (hmeta A hA).1
  have hchild_panic :
      (newAbs_panic.filterMap (substGRegionAbs? tps θ
        ((newAbs_panic.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).map
        LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTysPanic := by
    dsimp only at hchild_p_flat
    rw [List.filter_eq_self.mpr (fun A hA => by simp [(hmeta_p A hA).2.2])] at hchild_p_flat
    rw [funDecl_callExpectedChildTysPanic_of_nestedInner_nil_top fd hni, hfd_regs]
    exact hchild_p_flat
  have hnoPureShr_panic : ∀ A ∈ newAbs_panic.filterMap (substGRegionAbs? tps θ
      ((newAbs_panic.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)),
      A.noPureShr = (if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
        else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
    intro A hA; simp only [List.isEmpty_iff.mpr hni_fd, ↓reduceIte, hfd_pure]; exact (hmeta_p A hA).1
  rw [← hfd_params, ← hfd_regs, ← hfd_retTy] at hinst_c hinst_p_c
  rw [habs_p_eq] at hunw_c
  have hcall_eq : substGStmtSym θ (.call dest fnName args onUnwind) =
      LLBCSharp.Stmt.call (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ))
        (substGStmtSym θ onUnwind) := by
    simp [substGStmtSym, substGStmt, LLBCSharp.toSymbolicStmt, Function.comp_def]
  rw [hcall_eq, substGState_setIdent]
  exact LLBCSharp.SymEvalStmtITree.callSymbolicWithPanic (fnEnv := fnEnv) (k_ok := k_ok) (k_unw := k_unw)
    hfd hargs_c hinst_c habs_eq
    hres_c hlook_c hover_c hupd_c hfresh_c hsize_p hsize_v htys_args
    hret_regs_c hty_out hty_p hty_bor hchild_call hnoPureShr_call hfd_outlives
    hinst_p_c hchild_panic hnoPureShr_panic hunw_c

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
      SymEvalStmtGenSplitTaintOk θ [] false d →
      LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω) (substGStmtSym θ s)
        (S.map fun p => (p.1, substGState tps θ p.2)) ks
        (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ d ks)
  | _, _, _, .reorg hreorg heval, ks, hlen, her, hvalid, hst => by
    have her₁ := reorgGen_erasedAbsEmptyVals_of_noSplit tps θ hreorg her hvalid.1
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval ks hlen her₁ hvalid.2.2 hst
    exact symEvalStmtGen_reorg_lower hval hreorg her hvalid.1 hvalid.2.1 heval_c
  | Ω, _, _, .skip _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_skip_lower tps θ Ω (ks.headD (fun _ => ITree.ub))
  | _, _, _, .seq (S₀ := S₀) heval₀ hcont, ks, hlen, her, hvalid, hst => by
    have hcont_c := symEvalContGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup hcont ks hlen
      (symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq
        htp_uniq heval₀ her hvalid.1)
      hvalid.2 hst.2
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₀
      (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ hcont ks) hcont_c.1 her hvalid.1 hst.1
    exact LLBCSharp.SymEvalStmtITree.seq heval_c hcont_c.2
  | Ω, _, _, .ifTrue hcond heval, ks, hlen, her, hvalid, hst => by
    have htys := evalOpGen_envTypesPreserved tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval ks hlen her' hvalid.2 hst
    exact symEvalStmtGen_ifTrue_lower hval her hcond htys heval_c
  | Ω, _, _, .ifFalse hcond heval, ks, hlen, her, hvalid, hst => by
    have htys := evalOpGen_envTypesPreserved tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval ks hlen her' hvalid.2 hst
    exact symEvalStmtGen_ifFalse_lower hval her hcond htys heval_c
  | Ω, _, _, .ifSymbolic (S₀ := S₀) (S₁ := S₁) hcond hsym heval₀ heval₁, ks, hlen, her, hvalid, hst => by
    simp only [List.length_append] at hlen
    have hlen₀ : (ks.take S₀.length).length = S₀.length := List.length_take_of_le (by omega)
    have hlen₁ : (ks.drop S₀.length).length = S₁.length := by rw [List.length_drop]; omega
    have htys := evalOpGen_envTypesPreserved tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval₀_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₀ (ks.take S₀.length) hlen₀
      (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.1 hst.1
    have heval₁_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₁ (ks.drop S₀.length) hlen₁
      (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.2 hst.2
    have hif := symEvalStmtGen_ifSymbolic_lower hval her hcond hsym
      hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2.1 htys heval₀_c heval₁_c
    rw [List.take_append_drop, ← List.map_append] at hif
    exact hif
  | Ω, _, _, .matchSumLeft hread hleft heval, ks, hlen, her, hvalid, hst =>
    symEvalStmtGen_matchSumLeft_lower tps θ her hread hleft
      (symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
        himp_uniq htp_uniq htp_nodup heval ks hlen her hvalid hst)
  | Ω, _, _, .matchSumRight hread hright heval, ks, hlen, her, hvalid, hst =>
    symEvalStmtGen_matchSumRight_lower tps θ her hread hright
      (symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
        himp_uniq htp_uniq htp_nodup heval ks hlen her hvalid hst)
  | Ω, _, _, .output hread hcopy, ks, hlen, her, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_output_lower hval her hread hcopy (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .assign hrv hupd hfresh, ks, hlen, her, hvalid, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    have htys := evalRvalGen_envTypesPreserved tps θ hrv her hvalid
    exact symEvalStmtGen_assign_lower hval her hrv hupd hfresh htys (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .ret _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_ret_lower tps θ Ω (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .panic _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_panic_lower tps θ Ω (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .abort _, ks, hlen, _, _, _ => by
    cases ks with
    | nil => exact symEvalStmtGen_abort_lower tps θ Ω
    | cons _ _ => simp at hlen
  | _, _, _, .brk Ω i, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_brk_lower tps θ Ω i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .cont Ω i, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_cont_lower tps θ Ω i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .callSymbolic (onUnwind := onUnwind) _ _ _ _ _ _ _ hargs hinst hupd hfresh _, ks, hlen, her, hvalid, _ => by
    obtain ⟨hmt, hft', htvar_ns, fd, hfd, hfd_regs, hfd_params, hfd_retTy, hfd_outlives, hfd_pure,
      hreg_disj, hp_nv, hp_nt, hp_sh, hp_exp, hp_regs, hr_sh, hr_exp, hr_regs, htvar_er,
      habs_sc, hfreshEdges, hni⟩ := hvalid
    have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
      intro tp htp
      cases hnb : tp.noBorrows
      · exact hft' tp htp hnb
      · obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
        simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
    have htys_args := evalArgsGen_envTypesPreserved tps θ hargs her hmt
    have hcall := symEvalStmtGen_callSymbolic_lower (fnEnv := fnEnv) (onUnwind := onUnwind)
      hval himp himp_none himp_uniq htp_uniq
      htp_nodup hft htvar_ns her hfd hfd_regs hfd_params hfd_retTy hfd_outlives hfd_pure
      hargs htys_args hinst hupd hfresh hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs
      hr_sh hr_exp hr_regs htvar_er habs_sc hfreshEdges hni (ks.headD (fun _ => ITree.ub))
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    dsimp only [synthSymEvalStmtGenITree]
    rw [hfd]
    exact hcall.1
  | _, _, _, .callSymbolicWithPanic _ _ _ _ _ _ _ hargs hinst hupd hfresh hinst_panic hunw,
      ks, hlen, her, hvalid, hst => by
    cases ks with
    | nil => simp at hlen
    | cons k_ok K_unw =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨⟨hmt, hft', htvar_ns, fd, hfd, hfd_regs, hfd_params, hfd_retTy, hfd_outlives, hfd_pure,
        hreg_disj, hp_nv, hp_nt, hp_sh, hp_exp, hp_regs, hr_sh, hr_exp, hr_regs, htvar_er,
        habs_sc, hfreshEdges, hni⟩, hv_unw⟩ := hvalid
      have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
        intro tp htp
        cases hnb : tp.noBorrows
        · exact hft' tp htp hnb
        · obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
          simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
      have htys_args := evalArgsGen_envTypesPreserved tps θ hargs her hmt
      have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
      have her_panic := SubstPanicCore.gInstSigPanic_erasedAbsEmptyVals hinst_panic her_n hp_exp
      have hunw_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
        himp_uniq htp_uniq htp_nodup hunw K_unw hlen her_panic hv_unw hst
      have hcall := symEvalStmtGen_callSymbolicWithPanic_lower (fnEnv := fnEnv) (k_ok := k_ok)
        hval himp himp_none himp_uniq htp_uniq htp_nodup hft htvar_ns her hfd hfd_regs hfd_params
        hfd_retTy hfd_outlives hfd_pure hargs htys_args hinst hupd hfresh hinst_panic
        hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs hr_sh hr_exp hr_regs htvar_er habs_sc hfreshEdges
        hni hunw_c
      dsimp only [synthSymEvalStmtGenITree, List.headD_cons, List.drop_succ_cons, List.drop_zero]
      rw [hfd]
      exact hcall
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback, ks, hlen, her, hvalid, hst => by
    let K₀ : List (LLBCSharp.ContITree E R) := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenCont tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have hlen₀ : S₀.length = K₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval K₀ hlen₀.symm her hvalid.1 hst
    refine symEvalStmtGen_postReorg_lower hval heval_c hlen₀ hlen.symm ?_ ?_
    · intro i hi
      let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))
      have hw_lt : w.1.1 < S.length := w.1.2
      have hw_v := hvalid.2.1 i hi
      have her_i := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
        himp_uniq htp_uniq heval her hvalid.1 (S₀[i]'hi) (List.getElem_mem hi)
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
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
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback, ks, hlen, her, hvalid, hst => by
    let K₀ : List (LLBCSharp.ContITree E R) := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITree false (fun _ => 0) tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have hlen₀ : S₀.length = K₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval K₀ hlen₀.symm her hvalid.1 hst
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
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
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
        w.2.2.2 her_p (hvalid.2.2 (r', Ω₁) hq_mem) (fun _ => (ITree.ub : ITree (BaseE ⊕ₑ E) R))
      exact ⟨substGState tps θ w.1.2, _, _, List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hsr⟩
  | _, s, _, .postSplitPendingAndClear (Ω₀ := Ω₀) (Ω := Ω) (Ω₂ := Ω₂) (r := r) (aid := aid) (A := A) (pre := pre) (suf := suf)
      (h_borrow := h_borrow) (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb) (targets := targets)
      heval hne hnd _ hpipe_ne hA hA_vals huniqA hbor hnotInBor hnotInAbs _ _ _
      hsize hty_gb hsplit_ign hupd₁ hupd₂ hpipes hother_pend hfree_end hnotStatic, ks, hlen, her, hvalid, hst => by
    let k_r := ks.headD (fun _ => ITree.ub)
    let k_mid := synthPostSplitPendingClearITree tps θ Ω aid pre.length h_borrow ℓ τ_in targets k_r
    have heval_c := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval [k_mid] rfl her hvalid.1 hst.1
    have her_mid := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
      himp_uniq htp_uniq heval her hvalid.1 _ List.mem_cons_self
    have hpsp := postSplitPendingAndClear_subst_itree himp_uniq (fun _ htp => hval.not_containsStatic htp)
      her_mid hne hnd hpipe_ne hA hA_vals
      huniqA hbor hnotInBor hnotInAbs hsize hty_gb hsplit_ign hupd₁ hupd₂ hpipes hother_pend hfree_end
      hnotStatic hvalid.2 (fun hb => (hst.2 hb).2 rfl) k_r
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
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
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
      SymEvalContGenSplitTaintOk θ [] false c →
      (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ c ks).length = S₀.length ∧
      LLBCSharp.SymEvalContITree prog fnEnv
        (S₀.map fun p => (p.1, substGState tps θ p.2))
        (substGStmtSym θ s)
        (S.map fun p => (p.1, substGState tps θ p.2))
        ks
        (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ c ks)
  | _, _, _, .nil s₁, ks, hlen, _, _, _ => by
    cases ks with
    | nil => exact ⟨rfl, .nil (substGStmtSym θ s₁)⟩
    | cons _ _ => simp at hlen
  | _, _, _, .consUnit (Ω := Ω) (S₁ := S₁) (S := S_rest) heval₁ hrest, ks, hlen, her₀, hvalid, hst => by
    simp only [List.length_append] at hlen
    have hlen₁ : (ks.take S₁.length).length = S₁.length := List.length_take_of_le (by omega)
    have hlen_rest : (ks.drop S₁.length).length = S_rest.length := by rw [List.length_drop]; omega
    have he₁ := symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₁ (ks.take S₁.length) hlen₁
      (her₀ _ List.mem_cons_self) hvalid.1 hst.1
    have hcr := symEvalContGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup hrest (ks.drop S₁.length) hlen_rest
      (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid.2 hst.2
    refine ⟨by simp [synthSymEvalContGenITree, hcr.1], ?_⟩
    have hc := LLBCSharp.SymEvalContITree.consUnit he₁ hcr.2
    rw [List.take_append_drop, ← List.map_append] at hc
    exact hc
  | _, _, _, .consOther (S := S_rest) hne hrest, ks, hlen, her₀, hvalid, hst => by
    cases ks with
    | nil => simp at hlen
    | cons k k_rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hcr := symEvalContGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
        himp_uniq htp_uniq htp_nodup hrest k_rest hlen
        (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid hst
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
    ∀ p ∈ d.SOf,
      (∃ Ω₁_p, p.1 = .panic ∧
        Nonempty (FinalSymGenPanic gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧
        Nonempty (FinalSymGen gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of p.2 Ω₁)) :=
  match d with
  | .mk _ _ hexit => hexit

def finalSymRelOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → StateRelGen gfd.tyParams Ω' Ω₁
  | .mk (hrel := hrel) .. => hrel

noncomputable def pickFinalRet {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    {S : List (LLBCSharp.Outcome × GState)}
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
    {p : LLBCSharp.Outcome × GState} (hp : p ∈ S) (hret : p.1 = .ret) :
    PSigma fun Ω₁ => FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁ :=
  pickFinal finalHint <| by
    rcases hexit p hp with ⟨_, hpan, _⟩ | ⟨Ω₁, _, hfin⟩
    · cases hret.symm.trans hpan
    · exact ⟨Ω₁, hfin⟩

noncomputable def pickFinalPanic {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀)
    {S : List (LLBCSharp.Outcome × GState)}
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
    {p : LLBCSharp.Outcome × GState} (hp : p ∈ S) (hpan : p.1 = .panic) :
    PSigma fun Ω₁_p => FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p :=
  pickFinalPanicCore finalPanicHint <| by
    rcases hexit p hp with ⟨Ω₁_p, _, hfin⟩ | ⟨_, hret, _⟩
    · exact ⟨Ω₁_p, hfin⟩
    · cases hpan.symm.trans hret

@[simp] theorem pickFinalPanic_some {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    {finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀}
    {S : List (LLBCSharp.Outcome × GState)}
    {hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))}
    {p : LLBCSharp.Outcome × GState} (hp : p ∈ S) (hpan : p.1 = .panic)
    {Ω₁_p : GState} {hf : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p}
    (hopt : finalPanicHint p.2 = some ⟨Ω₁_p, hf⟩) :
    pickFinalPanic finalPanicHint hexit hp hpan = ⟨Ω₁_p, hf⟩ :=
  pickFinalPanicCore_some hopt _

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
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = []) ∧
  gfd.regions.contains LLBCSharp.staticRegion = false ∧
  gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true ∧
  (∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  (∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  gfd.retTy.staticShapeOkOf gfd.tyParams = true ∧
  gfd.body.staticShapeOkOf gfd.tyParams = true

def GenDerivFlatExitValid {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hret : p.1 = .ret),
    let w := pickFinalRet finalHint hexit hp hret
    SubstInitFinal.finalMainImpIdsOf w.2 = SubstInitFinal.initMainImpIdsOf hinit ∧
    StateRelGen.validForConcrete false (fun _ => 0) gfd.tyParams gfd.regions θ (finalSymRelOf w.2)

def GenDerivFlatPanicExitValid {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hpan : p.1 = .panic),
    let wp := pickFinalPanic finalPanicHint hexit hp hpan
    finalPanicMainImpIdsOf wp.2 = SubstInitFinal.initMainImpIdsOf hinit ∧
    StateRelGen.validForConcrete false (fun _ => 0) gfd.tyParams gfd.regions θ (finalPanicSymRelOf wp.2)

noncomputable def synthExitContsFlat {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀ := fun _ => none) :
    List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let absIds_c := SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)
  S.attach.map fun ⟨p, hp⟩ =>
    match h : p.1 with
    | .ret =>
      let w := pickFinalRet finalHint hexit hp h
      synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
        (LLBCSharp.finalContITree fd absIds_c)
    | .panic =>
      let wp := pickFinalPanic finalPanicHint hexit hp h
      synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalPanicSymRelOf wp.2)
        (LLBCSharp.finalContPanicITree fd absIds_c)
    | _ => fun _ => ITree.ub

noncomputable def synthGenFnSemFlat {E : Effect} {gprog : GProg} {gexterns : List GFunSig}
    {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none) :
    LLBCSharp.FnSem E :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let Ω₀_c := substGState gfd.tyParams θ d.Ω₀Of
  let K_exit := synthExitContsFlat finalHint θ d.hinitOf d.hexitOf finalPanicHint
  let e_body := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ d.hevalOf K_exit
  LLBCSharp.initSymWrapITree fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId)
    (d.paramValsOf.map (substGVal θ)) Ω₀_c.abs e_body

theorem borrowChecksSem_of_genDeriv_flat_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclFlatSubstWF gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivFlatExitValid finalHint θ d.hinitOf d.hexitOf)
    (hsplit_taint : SymEvalStmtGenSplitTaintOk θ [] false d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, SymEvalStmtGenSplitTaintOk, SymEvalContGenSplitTaintOk]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (intro h; (conv at h => lhs; whnf); cases h)
        | (intro _; constructor
           · intro hf; cases hf
           · intro _ A hA t hfind; decide))
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivFlatPanicExitValid finalPanicHint θ d.hinitOf d.hexitOf := by
      intro p hp hpan
      dsimp only [GenDeriv.SOf] at hp hpan
      (conv at hp => arg 1; whnf)
      simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
      first | (subst hp; cases hpan) | (rcases hp with rfl | rfl <;> cases hpan)) :
    LLBCSharp.BorrowChecksSem prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemFlat reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) := by
  obtain ⟨hval, hnd_id, himp, himp_none, himp_fn, himp_uniq, hflatTvar,
    hparamTvars, hretTvars, hparamExp, hretExp, hparamNoMut, hretNoMut,
    hparamAdt, hretAdt, hout, htpOut, hnoStaticReg, htpOutlStatic,
    hparamShape, hlocalShape, hretShape, hbodyShape⟩ := hwf
  have himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true := by
    intro tp htp hnb
    obtain ⟨r_tp, hr⟩ := himp tp htp hnb
    simp [hr]
  have htp_uniq := implicitRegion_eq_of_id_nodup hnd_id
  have himp_uniq_r : ∀ tp₁ ∈ gfd.tyParams, ∀ tp₂ ∈ gfd.tyParams, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id := by
    intro tp₁ htp₁ tp₂ htp₂ r hr₁ hr₂
    exact Classical.byContradiction fun hne =>
      himp_uniq tp₂ htp₂ tp₁ htp₁ hne (by simp [hr₂]) (hr₁.trans hr₂.symm)
  rcases d with ⟨hinit, heval, hexit⟩
  rename_i absIds A_ext P_ext M_ext paramVals Ω₀ S
  dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf, GenDeriv.hinitOf,
    GenDeriv.hevalOf, GenDeriv.hexitOf] at finalHint finalPanicHint hvalid hexit_v hexit_panic_v hsplit_taint ⊢
  have hinit_extract := hinit
  cases hinit_extract with
  | @mk _ _ _ _ _ _ _ hlenAbs _ _ _ _ hnodupRegs hext _ _ _ _ _ _ _ hnoImpStatic _ _ =>
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let absIds_c := SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)
  let A_ext_c := _root_.LeanDev.LLBCSharp.Generic.lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext
  let paramVals_c := paramVals.map (substGVal θ)
  let Ω₀_c := substGState gfd.tyParams θ Ω₀
  let S_c := S.map fun p => (p.1, substGState gfd.tyParams θ p.2)
  let K_c : List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
    synthExitContsFlat finalHint θ hinit hexit finalPanicHint
  let e_body := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K_c
  have hlenK : K_c.length = S.length := by simp [K_c, synthExitContsFlat]
  have hlen_c : S_c.length = K_c.length := by simp [S_c, hlenK]
  have hinit_c : LLBCSharp.InitSym fd absIds_c A_ext_c paramVals_c Ω₀_c :=
    initSymGen_subst_flat false (fun _ => 0) gfd θ hinit
      hval hnd_id himp_none himp_complete hflatTvar hparamTvars hretTvars hparamExp hretExp
      hparamNoMut hretNoMut hparamAdt hout htpOut (fun h => by cases h) (fun h => by cases h)
  have her₀ := initSymGen_erasedAbsEmptyVals (θ := θ) hinit
  have heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv Ω₀_c fd.body S_c K_c e_body :=
    symEvalStmtGen_subst reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq hnd_id heval K_c hlenK her₀ hvalid hsplit_taint
  have hstaticWF : fd.regionsStaticWF = true :=
    SubstInitFinal.regionsStaticWF_substGFunDecl gfd θ hval hnoStaticReg (by simp [hout])
      htpOutlStatic hparamTvars hretTvars hparamExp hretExp
      hparamShape hlocalShape hretShape hbodyShape
  have hni : fd.nestedInnerRegions = [] :=
    (SubstInitFinal.nestedInnerRegions_substGFunDecl_eq_nil gfd θ hval
      hparamTvars hretTvars hparamNoMut hretNoMut).1
  have hout_c : fd.outlives = [] :=
    SubstInitFinal.outlives_substGFunDecl_eq_nil gfd θ hval hout htpOut
  have hno_active_outer : ∀ q ∈ gfd.implicitRegions,
      (LLBCSharp.toSymbolicTy (θ q.1.id)).hasBorrows = true → gfd.outerRegionsOfImplicit q.2 = [] := by
    intro ⟨tp, r_tp⟩ hq hbor
    obtain ⟨tp', htp', hmap⟩ := List.mem_filterMap.mp hq
    cases hnb : tp'.noBorrows
    · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hmap
      obtain ⟨r', hr', heq⟩ := hmap
      cases heq
      exact SubstInitFinal.outerRegionsOfImplicit_eq_nil_of_hasBorrows hval hnd_id himp_uniq_r
        himp_none hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp
        hparamNoMut hretNoMut htp' hr' hbor
    · simp [hnb] at hmap
  refine ⟨absIds_c, A_ext_c, paramVals_c, Ω₀_c, S_c, K_c, e_body,
    hinit_c, heval_c, hlen_c, hstaticWF, ?_, ?_, hni⟩
  · intro _; rfl
  · intro i hi
    have hi_S : i < S.length := by simpa [S_c] using hi
    have hS_get : S_c[i]'hi = ((S[i]'hi_S).1, substGState gfd.tyParams θ (S[i]'hi_S).2) := by
      simp [S_c]
    have her_exit := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp
      himp_none himp_uniq htp_uniq heval her₀ hvalid (S[i]'hi_S) (List.getElem_mem hi_S)
    rcases hexit (S[i]'hi_S) (List.getElem_mem hi_S) with ⟨_, hpan, _⟩ | ⟨_, hret, _⟩
    · left
      let wp := pickFinalPanic finalPanicHint hexit (List.getElem_mem hi_S) hpan
      have hfin_p := SubstPanicCore.substFinalSymPanic_flat gfd θ wp.2 hlenAbs hnodupRegs
        hval hnd_id himp_none himp_complete false (fun _ => 0) hext hni hout_c hno_active_outer
        Ω₀_c (substGState gfd.tyParams θ (S[i]'hi_S).2)
      have hv_pan := hexit_panic_v (S[i]'hi_S) (List.getElem_mem hi_S) hpan
      have habs_p_eq :
          SubstPanicCore.flatAbsIds gfd θ absIds (finalPanicMainImpIdsOf wp.2) = absIds_c :=
        congrArg (SubstInitFinal.flatAbsIds gfd θ absIds) hv_pan.1
      dsimp only at hfin_p
      rw [habs_p_eq] at hfin_p
      have hsr_p := stateRelGen_subst hval himp_uniq
        (fun keptIds v' As' hta hexp hdist =>
          toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
        (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr =>
          mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
        (finalPanicSymRelOf wp.2) her_exit hv_pan.2
        (LLBCSharp.finalContPanicITree (E := E) fd absIds_c)
      refine ⟨substGState gfd.tyParams θ (S[i]'hi_S).2, substGState gfd.tyParams θ wp.1, ?_, hfin_p, ?_⟩
      · rw [hS_get, hpan]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContITree fd absIds_c)
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContPanicITree fd absIds_c)
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · next hret' => cases hpan.symm.trans hret'
        · exact hsr_p
        · next _ hne => exact absurd hpan hne
    · right
      let w := pickFinalRet finalHint hexit (List.getElem_mem hi_S) hret
      have hfin_c := finalSymGen_subst_flat false (fun _ => 0) gfd θ
        w.2 hlenAbs hnodupRegs hext hval hnd_id himp_none himp_complete hflatTvar
        hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hretAdt hout htpOut
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      have hv_ex := hexit_v (S[i]'hi_S) (List.getElem_mem hi_S) hret
      have habs_eq :
          SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.finalMainImpIdsOf w.2) = absIds_c :=
        congrArg (SubstInitFinal.flatAbsIds gfd θ absIds) hv_ex.1
      rw [habs_eq] at hfin_c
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
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContPanicITree fd absIds_c)
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · exact hsr
        · next hpan' => cases hret.symm.trans hpan'
        · next hne _ => exact absurd hret hne

theorem borrowChecksSafeNested_of_genDeriv_flat_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclFlatSubstWF gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivFlatExitValid finalHint θ d.hinitOf d.hexitOf)
    (hsplit_taint : SymEvalStmtGenSplitTaintOk θ [] false d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, SymEvalStmtGenSplitTaintOk, SymEvalContGenSplitTaintOk]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (intro h; (conv at h => lhs; whnf); cases h)
        | (intro _; constructor
           · intro hf; cases hf
           · intro _ A hA t hfind; decide))
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivFlatPanicExitValid finalPanicHint θ d.hinitOf d.hexitOf := by
      intro p hp hpan
      dsimp only [GenDeriv.SOf] at hp hpan
      (conv at hp => arg 1; whnf)
      simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
      first | (subst hp; cases hpan) | (rcases hp with rfl | rfl <;> cases hpan)) :
    BorrowChecksSafeNested prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemFlat reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_genDeriv_flat_with reorgHint relHint prog fnEnv θ
      hwf d finalHint hvalid hexit_v hsplit_taint finalPanicHint hexit_panic_v)

theorem borrowChecksSafeNested_of_borrowChecksGen_flat {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclFlatSubstWF gfd θ)
    (hgen : BorrowChecksGen gprog gexterns gfd)
    (hderiv : ∀ d : GenDeriv gprog gexterns gfd,
      ∃ (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
        (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
        (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of),
        symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf ∧
        GenDerivFlatExitValid finalHint θ d.hinitOf d.hexitOf ∧
        GenDerivFlatPanicExitValid finalPanicHint θ d.hinitOf d.hexitOf ∧
        SymEvalStmtGenSplitTaintOk θ [] false d.hevalOf) :
    ∃ fnSem : LLBCSharp.FnSem E,
      BorrowChecksSafeNested prog fnEnv
        (substGFunDecl θ gfd).toSymbolicFunDecl fnSem := by
  rcases hgen with ⟨d⟩
  rcases hderiv d with ⟨reorgHint, relHint, finalHint, finalPanicHint, hvalid, hexit_v, hexit_panic_v, hsplit_taint⟩
  exact ⟨_, borrowChecksSafeNested_of_genDeriv_flat_with reorgHint relHint prog fnEnv θ
    hwf d finalHint hvalid hexit_v hsplit_taint finalPanicHint hexit_panic_v⟩

/-! ### TaintFloor Lifting on Generic Derivations (`taintGStateAbsIds`) -/

def taintGRegionAbsOf (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) : GRegionAbs :=
  if b && ids.contains A.absId && !A.regions.contains LLBCSharp.staticRegion then
    { A with noPureShr := true }
  else A

def taintGStateAbsIds (ids : List LLBCSharp.AbsId) (b : Bool) (Ω : GState) : GState :=
  if b then { Ω with abs := Ω.abs.map (taintGRegionAbsOf ids true) } else Ω

@[simp] theorem taintGStateAbsIds_false (ids : List LLBCSharp.AbsId) (Ω : GState) :
    taintGStateAbsIds ids false Ω = Ω := rfl

theorem taintGStateAbsIds_true (ids : List LLBCSharp.AbsId) (Ω : GState) :
    taintGStateAbsIds ids true Ω = { Ω with abs := Ω.abs.map (taintGRegionAbsOf ids true) } := rfl

@[simp] theorem taintGRegionAbsOf_absId (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).absId = A.absId := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

@[simp] theorem taintGRegionAbsOf_regions (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).regions = A.regions := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

@[simp] theorem taintGRegionAbsOf_vals (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).vals = A.vals := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

@[simp] theorem taintGRegionAbsOf_projs (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).projs = A.projs := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

@[simp] theorem taintGRegionAbsOf_waitsOn (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).waitsOn = A.waitsOn := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

@[simp] theorem taintGRegionAbsOf_edgeOutIds (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).edgeOutIds = A.edgeOutIds := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

@[simp] theorem taintGRegionAbsOf_isImplicit (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).isImplicit = A.isImplicit := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

@[simp] theorem taintGRegionAbsOf_isPipe (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).isPipe = A.isPipe := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

@[simp] theorem taintGRegionAbsOf_isErased (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).isErased tps θ = A.isErased tps θ := by
  simp [GRegionAbs.isErased]

@[simp] theorem taintGRegionAbsOf_containsLoan (ids : List LLBCSharp.AbsId) (b : Bool)
    (ℓ : LLBC.Loan) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).containsLoan ℓ = A.containsLoan ℓ := by
  simp [GRegionAbs.containsLoan]

@[simp] theorem taintGRegionAbsOf_containsLoanMut (ids : List LLBCSharp.AbsId) (b : Bool)
    (ℓ : LLBC.Loan) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).containsLoanMut ℓ = A.containsLoanMut ℓ := by
  simp [GRegionAbs.containsLoanMut]

@[simp] theorem taintGRegionAbsOf_containsBorrowMut (ids : List LLBCSharp.AbsId) (b : Bool)
    (ℓ : LLBC.Loan) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).containsBorrowMut ℓ = A.containsBorrowMut ℓ := by
  simp [GRegionAbs.containsBorrowMut]

@[simp] theorem taintGRegionAbsOf_containsBorrowShrRes (ids : List LLBCSharp.AbsId) (b : Bool)
    (ℓ : LLBC.Loan) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ := by
  simp [GRegionAbs.containsBorrowShrRes]

@[simp] theorem taintGRegionAbsOf_projBorrowsData (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).projBorrowsData = A.projBorrowsData := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

@[simp] theorem taintGRegionAbsOf_pendingProjLoansData (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).pendingProjLoansData = A.pendingProjLoansData := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

@[simp] theorem taintGRegionAbsOf_pendingProjBorrowsData (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).pendingProjBorrowsData = A.pendingProjBorrowsData := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

@[simp] theorem taintGRegionAbsOf_uniqProjCancelGen (ids : List LLBCSharp.AbsId) (b : Bool)
    (A₀ A₁ : GRegionAbs) :
    (taintGRegionAbsOf ids b A₀).uniqProjCancelGen (taintGRegionAbsOf ids b A₁) =
      A₀.uniqProjCancelGen A₁ := by
  dsimp only [taintGRegionAbsOf]; split <;> split <;> rfl

@[simp] theorem taintGRegionAbsOf_isStatic (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).isStatic = A.isStatic := by
  dsimp only [taintGRegionAbsOf, GRegionAbs.isStatic]; split <;> rfl

theorem taintGRegionAbsOf_of_containsStatic (ids : List LLBCSharp.AbsId) (b : Bool) {A : GRegionAbs}
    (h : A.regions.contains LLBCSharp.staticRegion = true) :
    taintGRegionAbsOf ids b A = A := by
  dsimp only [taintGRegionAbsOf]; rw [h]; simp

private theorem contains_staticRegion_flatMap_mapRegion
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (rs : List LLBC.RegionVar) :
    (rs.flatMap (mapRegion tps θ)).contains LLBCSharp.staticRegion =
      rs.contains LLBCSharp.staticRegion := by
  by_cases hst : rs.contains LLBCSharp.staticRegion = true
  · rw [hst, List.contains_iff_mem]
    exact List.mem_flatMap.mpr ⟨LLBCSharp.staticRegion, List.contains_iff_mem.mp hst, by
      rw [SubstInitFinal.mapRegion_static θ hnoImpStatic]; exact List.mem_cons_self⟩
  · have hstf : rs.contains LLBCSharp.staticRegion = false := Bool.eq_false_iff.mpr hst
    rw [hstf, Bool.eq_false_iff]
    intro hc
    obtain ⟨r, hr, hmr⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hc)
    have hr_ne : r ≠ LLBCSharp.staticRegion := fun heq => by
      subst heq; rw [List.contains_iff_mem.mpr hr] at hstf; cases hstf
    dsimp only [mapRegion] at hmr
    cases hf : tps.find? (fun tp => tp.implicitRegion == some r) with
    | none =>
      rw [hf, List.mem_singleton] at hmr
      exact hr_ne hmr.symm
    | some tp =>
      rw [hf] at hmr
      dsimp only [substGTySym, substGTy] at hmr
      have hcr := (LLBCSharp.Ty.mem_allRegions_iff_containsRegion LLBCSharp.staticRegion _).mp hmr
      rw [hnc tp (List.mem_of_find?_eq_some hf)] at hcr; cases hcr

theorem substGState_taintGStateAbsIds (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω : GState) :
    substGState tps θ (taintGStateAbsIds ids b Ω) =
      taintAbsIds ids b (substGState tps θ Ω) := by
  cases b
  · rfl
  · simp only [substGState, substGStateWith, taintGStateAbsIds_true, taintAbsIds_true]
    have hkept :
        ((Ω.abs.map (taintGRegionAbsOf ids true)).filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId =
          (Ω.abs.filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId := by
      rw [List.filter_map]
      have hfn : ((fun A => !A.isErased tps θ) ∘ taintGRegionAbsOf ids true) =
          fun A => !A.isErased tps θ := funext fun A => by simp
      rw [hfn, List.map_map]
      congr 1; funext A; simp
    congr 1
    rw [hkept]
    suffices hgen : ∀ (keptIds : List LLBCSharp.AbsId) (As : List GRegionAbs),
        (As.map (taintGRegionAbsOf ids true)).filterMap
          (substGRegionAbsWith? false (fun _ => 0) tps θ keptIds) =
          (As.filterMap (substGRegionAbsWith? false (fun _ => 0) tps θ keptIds)).map
            (taintAbsOf ids true) from hgen _ Ω.abs
    intro keptIds As
    induction As with
    | nil => rfl
    | cons A As ih =>
      simp only [List.map_cons, List.filterMap_cons]
      have hcell : substGRegionAbsWith? false (fun _ => 0) tps θ keptIds
          (taintGRegionAbsOf ids true A) =
          (substGRegionAbsWith? false (fun _ => 0) tps θ keptIds A).map
            (taintAbsOf ids true) := by
        dsimp only [substGRegionAbsWith?]
        rw [taintGRegionAbsOf_isErased]
        cases A.isErased tps θ
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
          have hst_eq := contains_staticRegion_flatMap_mapRegion tps θ hnc hnoImpStatic A.regions
          dsimp only [taintGRegionAbsOf, taintAbsOf, taintAbsNoPureShr]
          split <;> simp_all
        · rfl
      rw [hcell]
      cases substGRegionAbsWith? false (fun _ => 0) tps θ keptIds A <;> simpa using ih

@[simp] theorem taintGStateAbsIds_lookupIdent? (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (id : LLBCSharp.Ident) :
    (taintGStateAbsIds ids b Ω).lookupIdent? id = Ω.lookupIdent? id := by
  cases b <;> rfl

@[simp] theorem taintGStateAbsIds_lookupVar? (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (x : LLBC.Var) :
    (taintGStateAbsIds ids b Ω).lookupVar? x = Ω.lookupVar? x := by
  cases b <;> rfl

@[simp] theorem taintGStateAbsIds_inDom (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (x : LLBC.Var) :
    (taintGStateAbsIds ids b Ω).inDom x = Ω.inDom x := by
  cases b <;> rfl

theorem taintGStateAbsIds_setIdent (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (id : LLBCSharp.Ident) (v : GVal) :
    taintGStateAbsIds ids b (Ω.setIdent id v) = (taintGStateAbsIds ids b Ω).setIdent id v := by
  cases b <;> rfl

theorem taintGStateAbsIds_eraseIdent (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (id : LLBCSharp.Ident) :
    taintGStateAbsIds ids b (Ω.eraseIdent id) = (taintGStateAbsIds ids b Ω).eraseIdent id := by
  cases b <;> rfl

theorem taintGStateAbsIds_lookupAbs? (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (aid : LLBCSharp.AbsId) :
    (taintGStateAbsIds ids b Ω).lookupAbs? aid =
      (Ω.lookupAbs? aid).map (taintGRegionAbsOf ids b) := by
  cases b
  · have hm : taintGRegionAbsOf ids false = id := funext fun A => rfl
    rw [taintGStateAbsIds_false, hm]; simp
  · dsimp only [taintGStateAbsIds_true, GState.lookupAbs?]
    induction Ω.abs with
    | nil => rfl
    | cons A As ih =>
      simp only [List.map_cons, List.find?_cons, taintGRegionAbsOf_absId]
      cases A.absId == aid
      · exact ih
      · rfl

theorem taintGStateAbsIds_uniqueAbsAt (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (aid : LLBCSharp.AbsId) :
    (taintGStateAbsIds ids b Ω).UniqueAbsAt aid ↔ Ω.UniqueAbsAt aid := by
  cases b
  · rfl
  · dsimp only [taintGStateAbsIds_true, GState.UniqueAbsAt]
    rw [List.filter_map]
    have hfn : ((fun A => A.absId == aid) ∘ taintGRegionAbsOf ids true) =
        fun A => A.absId == aid := funext fun A => by simp
    rw [hfn, List.length_map]

theorem taintGStateAbsIds_lookupHole? (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (h : GHole) :
    (taintGStateAbsIds ids b Ω).lookupHole? h = Ω.lookupHole? h := by
  cases h with
  | inVar id h => simp [GState.lookupHole?]
  | inAbs aid idx h =>
    simp only [GState.lookupHole?, taintGStateAbsIds_lookupAbs?]
    cases Ω.lookupAbs? aid <;> simp
  | _ => rfl

theorem taintGStateAbsIds_updateAbsVals (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (aid : LLBCSharp.AbsId) (vals' : List GVal) :
    (taintGStateAbsIds ids b Ω).updateAbsVals aid vals' =
      taintGStateAbsIds ids b (Ω.updateAbsVals aid vals') := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.updateAbsVals]
    congr 1; simp only [List.map_map]; congr 1; funext A
    simp only [Function.comp_def, taintGRegionAbsOf]
    by_cases h1 : A.absId == aid <;> by_cases h2 : A.absId ∈ ids <;>
      by_cases h3 : LLBCSharp.staticRegion ∈ A.regions <;> simp [h1, h2, h3]

theorem taintGStateAbsIds_updateAbsProjs (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (aid : LLBCSharp.AbsId) (projs' : List GAbsProj) :
    (taintGStateAbsIds ids b Ω).updateAbsProjs aid projs' =
      taintGStateAbsIds ids b (Ω.updateAbsProjs aid projs') := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.updateAbsProjs]
    congr 1; simp only [List.map_map]; congr 1; funext A
    simp only [Function.comp_def, taintGRegionAbsOf]
    by_cases h1 : A.absId == aid <;> by_cases h2 : A.absId ∈ ids <;>
      by_cases h3 : LLBCSharp.staticRegion ∈ A.regions <;> simp [h1, h2, h3]

theorem taintGStateAbsIds_updateHole? (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (h : GHole) (w : GVal) :
    (taintGStateAbsIds ids b Ω).updateHole? h w =
      (Ω.updateHole? h w).map (taintGStateAbsIds ids b) := by
  cases b
  · rw [taintGStateAbsIds_false]
    cases Ω.updateHole? h w <;> rfl
  · cases h with
    | inVar id h =>
      simp only [GState.updateHole?, taintGStateAbsIds_lookupIdent?]
      cases Ω.lookupIdent? id with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases GHole.updateVal? v h w with
        | none => rfl
        | some v' => simp [taintGStateAbsIds_setIdent]
    | inAbs aid idx h =>
      simp only [GState.updateHole?, taintGStateAbsIds_lookupAbs?]
      cases Ω.lookupAbs? aid with
      | none => rfl
      | some A =>
        simp only [Option.map_some, Option.bind_some, taintGRegionAbsOf_vals]
        split
        · cases A.vals[idx]? with
          | none => rfl
          | some v =>
            simp only [Option.bind_some]
            cases GHole.updateVal? v h w with
            | none => rfl
            | some v' => simp [← taintGStateAbsIds_updateAbsVals]
        · rfl
    | _ => rfl

theorem taintGStateAbsIds_uniqueAbsIn (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (h : GHole) :
    h.UniqueAbsIn (taintGStateAbsIds ids b Ω) ↔ h.UniqueAbsIn Ω := by
  cases h <;> simp [GHole.UniqueAbsIn, GHole.absId?, taintGStateAbsIds_uniqueAbsAt]

theorem taintGStateAbsIds_pushAbs (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) {A : GRegionAbs} (h : b = true → A.absId ∉ ids) :
    taintGStateAbsIds ids b (Ω.pushAbs A) = (taintGStateAbsIds ids b Ω).pushAbs A := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.pushAbs, List.map_append, List.map_singleton]
    simp [taintGRegionAbsOf, h rfl]

theorem taintGStateAbsIds_pushAbsList (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) {As : List GRegionAbs} (h : b = true → ∀ A ∈ As, A.absId ∉ ids) :
    taintGStateAbsIds ids b (Ω.pushAbsList As) = (taintGStateAbsIds ids b Ω).pushAbsList As := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.pushAbsList, List.map_append]
    congr 2
    rw [List.map_congr_left (g := id) fun A hA => by simp [taintGRegionAbsOf, h rfl A hA], List.map_id]

theorem taintGStateAbsIds_removeAbs (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (aid : LLBCSharp.AbsId) :
    taintGStateAbsIds ids b (Ω.removeAbs aid) = (taintGStateAbsIds ids b Ω).removeAbs aid := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.removeAbs]
    congr 1
    induction Ω.abs with
    | nil => rfl
    | cons A As ih =>
      simp only [List.filter_cons, List.map_cons, taintGRegionAbsOf_absId]
      cases A.absId != aid <;> simp [ih]

theorem taintGStateAbsIds_rewriteWaitsOnAll (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (aid_new aid_old : LLBCSharp.AbsId) :
    taintGStateAbsIds ids b (Ω.rewriteWaitsOnAll aid_new aid_old) =
      (taintGStateAbsIds ids b Ω).rewriteWaitsOnAll aid_new aid_old := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.rewriteWaitsOnAll]
    congr 1; simp only [List.map_map]; congr 1; funext A
    simp only [Function.comp_def, taintGRegionAbsOf]
    by_cases h1 : A.absId ∈ ids <;> by_cases h2 : LLBCSharp.staticRegion ∈ A.regions <;> simp [h1, h2]

@[simp] theorem taintGStateAbsIds_abs (ids : List LLBCSharp.AbsId) (b : Bool) (Ω : GState) :
    (taintGStateAbsIds ids b Ω).abs = Ω.abs.map (taintGRegionAbsOf ids b) := by
  cases b
  · have hm : taintGRegionAbsOf ids false = id := funext fun _ => rfl
    rw [taintGStateAbsIds_false, hm, List.map_id]
  · rfl

@[simp] theorem taintGStateAbsIds_containsLoan (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (ℓ : LLBC.Loan) :
    (taintGStateAbsIds ids b Ω).containsLoan ℓ = Ω.containsLoan ℓ := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.containsLoan, List.any_map]
    congr 1; congr 1; funext A; simp [GRegionAbs.containsLoan]

@[simp] theorem taintGStateAbsIds_containsLoanMut (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (ℓ : LLBC.Loan) :
    (taintGStateAbsIds ids b Ω).containsLoanMut ℓ = Ω.containsLoanMut ℓ := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.containsLoanMut, List.any_map]
    congr 1; congr 1; funext A; simp [GRegionAbs.containsLoanMut]

@[simp] theorem taintGStateAbsIds_containsBorrowMut (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (ℓ : LLBC.Loan) :
    (taintGStateAbsIds ids b Ω).containsBorrowMut ℓ = Ω.containsBorrowMut ℓ := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.containsBorrowMut, List.any_map]
    congr 1; congr 1; funext A; simp [GRegionAbs.containsBorrowMut]

@[simp] theorem taintGStateAbsIds_containsLoanShr (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (ℓ : LLBC.Loan) :
    (taintGStateAbsIds ids b Ω).containsLoanShr ℓ = Ω.containsLoanShr ℓ := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.containsLoanShr, List.any_map]
    congr 1; congr 1; funext A; simp [GRegionAbs.containsLoanShr]

@[simp] theorem taintGStateAbsIds_containsBorrowShrRes (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (ℓ : LLBC.Loan) :
    (taintGStateAbsIds ids b Ω).containsBorrowShrRes ℓ = Ω.containsBorrowShrRes ℓ := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.containsBorrowShrRes, List.any_map]
    congr 1; congr 1; funext A; simp [GRegionAbs.containsBorrowShrRes]

@[simp] theorem taintGStateAbsIds_hasLiveLoanShr (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (ℓ : LLBC.Loan) :
    (taintGStateAbsIds ids b Ω).hasLiveLoanShr ℓ = Ω.hasLiveLoanShr ℓ := by
  cases b
  · rfl
  · simp only [GState.hasLiveLoanShr, taintGStateAbsIds_lookupIdent?]
    have henv : (taintGStateAbsIds ids true Ω).env = Ω.env := rfl
    have hfn : ((fun B : GRegionAbs => !B.isImplicit && B.containsLoanShr ℓ) ∘ taintGRegionAbsOf ids true) =
        (fun B => !B.isImplicit && B.containsLoanShr ℓ) :=
      funext fun B => by simp [GRegionAbs.containsLoanShr]
    rw [henv, taintGStateAbsIds_abs]
    simp only [List.any_map, hfn]

@[simp] theorem taintGStateAbsIds_containsSym (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (σ : LLBCSharp.SymId) :
    (taintGStateAbsIds ids b Ω).containsSym σ = Ω.containsSym σ := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.containsSym, List.any_map]
    congr 1; congr 1; funext A; simp [GRegionAbs.containsSym]

@[simp] theorem taintGStateAbsIds_hasAbsId (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (aid : LLBCSharp.AbsId) :
    (taintGStateAbsIds ids b Ω).hasAbsId aid = Ω.hasAbsId aid := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.hasAbsId, List.any_map]
    congr 1; funext A; simp

@[simp] theorem taintGStateAbsIds_freshLoan (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (ℓ : LLBC.Loan) :
    (taintGStateAbsIds ids b Ω).FreshLoan ℓ ↔ Ω.FreshLoan ℓ := by
  simp [GState.FreshLoan]

@[simp] theorem taintGStateAbsIds_freshSym (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (σ : LLBCSharp.SymId) :
    (taintGStateAbsIds ids b Ω).FreshSym σ ↔ Ω.FreshSym σ := by
  simp [GState.FreshSym]

@[simp] theorem taintGStateAbsIds_freshAbsId (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (aid : LLBCSharp.AbsId) :
    (taintGStateAbsIds ids b Ω).FreshAbsId aid ↔ Ω.FreshAbsId aid := by
  simp [GState.FreshAbsId]

@[simp] theorem taintGStateAbsIds_validSubstLoan (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (ℓ : LLBC.Loan) :
    (taintGStateAbsIds ids b Ω).ValidSubstLoan ℓ ↔ Ω.ValidSubstLoan ℓ := by
  cases b
  · rfl
  · have hcnt : (taintGStateAbsIds ids true Ω).absCountBorrowMut ℓ = Ω.absCountBorrowMut ℓ := by
      simp only [taintGStateAbsIds_true, GState.absCountBorrowMut, List.map_map]
      congr 1; congr 1; funext A; simp [GRegionAbs.countBorrowMut]
    simp only [GState.ValidSubstLoan, GState.AtMostOneBorrowMut,
      taintGStateAbsIds_containsLoanMut, taintGStateAbsIds_containsLoanShr,
      taintGStateAbsIds_containsBorrowShrRes, taintGStateAbsIds_containsBorrowMut,
      taintGStateAbsIds_lookupIdent?, hcnt]

@[simp] theorem taintGStateAbsIds_hasNoEnvOrValsSym (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (σ : LLBCSharp.SymId) :
    (taintGStateAbsIds ids b Ω).hasNoEnvOrValsSym σ = Ω.hasNoEnvOrValsSym σ := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.hasNoEnvOrValsSym, List.all_map]
    congr 1; congr 1; funext A; simp

theorem taintGStateAbsIds_substSym (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (σ : LLBCSharp.SymId) (w : GVal) :
    taintGStateAbsIds ids b (Ω.substSym σ w) = (taintGStateAbsIds ids b Ω).substSym σ w := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.substSym]
    congr 1; simp only [List.map_map]; congr 1; funext A
    simp only [Function.comp_def, taintGRegionAbsOf]
    by_cases h1 : A.absId ∈ ids <;> by_cases h2 : LLBCSharp.staticRegion ∈ A.regions <;> simp [h1, h2]

theorem taintGStateAbsIds_substSymB (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (σ_new σ_old : LLBCSharp.SymId) :
    taintGStateAbsIds ids b (Ω.substSymB σ_new σ_old) = (taintGStateAbsIds ids b Ω).substSymB σ_new σ_old := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.substSymB]
    congr 1; simp only [List.map_map]; congr 1; funext A
    simp only [Function.comp_def, GRegionAbs.substSymB, taintGRegionAbsOf]
    by_cases h1 : A.absId ∈ ids <;> by_cases h2 : LLBCSharp.staticRegion ∈ A.regions <;> simp [h1, h2]

theorem taintGStateAbsIds_substLoan (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : GState) (ℓ_new ℓ_old : LLBC.Loan) :
    taintGStateAbsIds ids b (Ω.substLoan ℓ_new ℓ_old) = (taintGStateAbsIds ids b Ω).substLoan ℓ_new ℓ_old := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, GState.substLoan]
    congr 1; simp only [List.map_map]; congr 1; funext A
    simp only [Function.comp_def, GRegionAbs.substLoan, taintGRegionAbsOf]
    by_cases h1 : A.absId ∈ ids <;> by_cases h2 : LLBCSharp.staticRegion ∈ A.regions <;> simp [h1, h2]

theorem taintGStateAbsIds_updateGAbsListMulti (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (Ω : GState) (targets : List GSplitPendingTarget)
    (v_gb : GVal) (τ_in : GTy) :
    taintGStateAbsIds ids b (updateGAbsListMulti tps Ω targets v_gb τ_in) =
      updateGAbsListMulti tps (taintGStateAbsIds ids b Ω) targets v_gb τ_in := by
  cases b
  · rfl
  · simp only [taintGStateAbsIds_true, updateGAbsListMulti]
    congr 1; simp only [List.map_map]; congr 1; funext A
    simp only [Function.comp_def, taintGRegionAbsOf_absId]
    cases targets.find? (fun t => t.pipeId == A.absId) <;> dsimp only [taintGRegionAbsOf] <;>
      by_cases h1 : A.absId ∈ ids <;> by_cases h2 : LLBCSharp.staticRegion ∈ A.regions <;> simp [h1, h2]

theorem taintGStateAbsIds_erasedAbsEmptyVals (ids : List LLBCSharp.AbsId) (b : Bool)
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (taintGStateAbsIds ids b Ω) := by
  intro B hB hBer
  simp only [taintGStateAbsIds_abs, List.mem_map] at hB
  rcases hB with ⟨B₀, hB₀, rfl⟩
  simp only [taintGRegionAbsOf_isErased] at hBer
  simpa using her B₀ hB₀ hBer

private theorem mem_uniqueAbsAt_eq_top {Ω : GState} {aid : LLBCSharp.AbsId} {A B : GRegionAbs}
    (hlook : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hB : B ∈ Ω.abs) (hid : B.absId = aid) : B = A := by
  dsimp only [GState.lookupAbs?, GState.UniqueAbsAt] at hlook huniq
  let rec go : ∀ (xs : List GRegionAbs), xs.find? (·.absId == aid) = some A →
      (xs.filter (·.absId == aid)).length ≤ 1 → B ∈ xs → B = A
    | [], hf, _, _ => by simp at hf
    | x :: xs, hf, hlen, hm => by
      dsimp only [List.find?, List.filter] at hf hlen
      by_cases hx : (x.absId == aid) = true
      · simp only [hx, Option.some.injEq, List.length_cons] at hf hlen
        subst hf
        rcases List.mem_cons.mp hm with rfl | hrest
        · rfl
        · have hnil : xs.filter (·.absId == aid) = [] :=
            List.length_eq_zero_iff.mp (by omega)
          exfalso
          have hmem_f : B ∈ xs.filter (·.absId == aid) :=
            List.mem_filter.mpr ⟨hrest, beq_iff_eq.mpr hid⟩
          rw [hnil] at hmem_f; cases hmem_f
      · have hxf : (x.absId == aid) = false := Bool.eq_false_iff.mpr hx
        simp only [hxf] at hf hlen
        rcases List.mem_cons.mp hm with rfl | hrest
        · exfalso; exact hx (beq_iff_eq.mpr hid)
        · exact go xs hf hlen hrest
  exact go Ω.abs hlook huniq hB

private theorem taintGRegionAbsOf_updateAbsNoPureShr_mem (ids : List LLBCSharp.AbsId)
    (Ω : GState) (aid : LLBCSharp.AbsId) {A₀ : GRegionAbs}
    (hlook : Ω.lookupAbs? aid = some A₀) (huniq : Ω.UniqueAbsAt aid)
    (hnotSt : A₀.regions.contains LLBCSharp.staticRegion = false) (h : aid ∈ ids) :
    taintGStateAbsIds ids true (Ω.updateAbsNoPureShr aid true) = taintGStateAbsIds ids true Ω := by
  simp only [taintGStateAbsIds_true, GState.updateAbsNoPureShr]
  congr 1; simp only [List.map_map]
  refine List.map_congr_left fun A hA => ?_
  simp only [Function.comp_def, taintGRegionAbsOf]
  by_cases h1 : A.absId == aid
  · have heq : A.absId = aid := beq_iff_eq.mp h1
    have hAA₀ := mem_uniqueAbsAt_eq_top hlook huniq hA heq
    subst hAA₀
    have hns : LLBCSharp.staticRegion ∉ A.regions := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hnotSt; cases hnotSt
    simp [heq, h, hns]
  · simp [h1]

private theorem taintGStateAbsIds_updateAbsNoPureShr_not_mem (ids : List LLBCSharp.AbsId)
    (Ω : GState) (aid : LLBCSharp.AbsId) (h : aid ∉ ids) :
    taintGStateAbsIds ids true (Ω.updateAbsNoPureShr aid true) =
      (taintGStateAbsIds ids true Ω).updateAbsNoPureShr aid true := by
  simp only [taintGStateAbsIds_true, GState.updateAbsNoPureShr]
  congr 1; simp only [List.map_map]; congr 1; funext A
  simp only [Function.comp_def, taintGRegionAbsOf]
  by_cases h1 : A.absId == aid
  · have heq : A.absId = aid := beq_iff_eq.mp h1
    simp [heq, h]
  · by_cases h2 : A.absId ∈ ids <;> by_cases h3 : LLBCSharp.staticRegion ∈ A.regions <;> simp [h1, h2, h3]

private theorem taintGRegionAbsOf_with_vals (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (vs : List GVal) :
    taintGRegionAbsOf ids b { A with vals := vs } =
      { taintGRegionAbsOf ids b A with vals := vs } := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

private theorem taintGRegionAbsOf_with_projs (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (ps : List GAbsProj) :
    taintGRegionAbsOf ids b { A with projs := ps } =
      { taintGRegionAbsOf ids b A with projs := ps } := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

private theorem taintGRegionAbsOf_with_waitsOn (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (ws : List LLBCSharp.AbsId) :
    taintGRegionAbsOf ids b { A with waitsOn := ws } =
      { taintGRegionAbsOf ids b A with waitsOn := ws } := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

private theorem taintGRegionAbsOf_with_edgeOutIds (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (es : List LLBCSharp.AbsId) :
    taintGRegionAbsOf ids b { A with edgeOutIds := es } =
      { taintGRegionAbsOf ids b A with edgeOutIds := es } := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

def taintMergeAbsGen (ids : List LLBCSharp.AbsId) :
    {A₀ A₁ A : GRegionAbs} → MergeAbsGen A₀ A₁ A →
      (A.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids) →
      MergeAbsGen (taintGRegionAbsOf ids true A₀) (taintGRegionAbsOf ids true A₁)
        (taintGRegionAbsOf ids true A)
  | A₀, A₁, _, .union _ _ absId hwaits hsame hstatic, hids => by
    have hu := MergeAbsGen.union (taintGRegionAbsOf ids true A₀) (taintGRegionAbsOf ids true A₁)
      absId (by simpa using hwaits) (by simpa using hsame) (by simpa using hstatic)
    have hreg_st : ((A₀.regions ++ A₁.regions).eraseDups).contains LLBCSharp.staticRegion =
        (A₀.regions.contains LLBCSharp.staticRegion || A₁.regions.contains LLBCSharp.staticRegion) := by
      cases h0 : (A₀.regions ++ A₁.regions).eraseDups.contains LLBCSharp.staticRegion <;>
        cases ha : A₀.regions.contains LLBCSharp.staticRegion <;>
        cases hb : A₁.regions.contains LLBCSharp.staticRegion <;> simp_all
    have hnps : ((taintGRegionAbsOf ids true A₀).noPureShr || (taintGRegionAbsOf ids true A₁).noPureShr) =
        (if absId ∈ ids && !((A₀.regions ++ A₁.regions).eraseDups).contains LLBCSharp.staticRegion then
          true else A₀.noPureShr || A₁.noPureShr) := by
      dsimp only [taintGRegionAbsOf]
      rw [hreg_st]
      rcases Bool.or_eq_true_iff.mp hstatic with hns | hst
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hns
        simp only [hns.1, hns.2, Bool.false_or, Bool.not_false, Bool.and_true]
        by_cases h0 : A₀.absId ∈ ids <;> by_cases h1 : A₁.absId ∈ ids <;>
          by_cases ha : absId ∈ ids <;>
          simp [h0, h1, ha] at hids ⊢ <;>
          (try contradiction) <;>
          cases A₀.noPureShr <;> cases A₁.noPureShr <;> rfl
      · dsimp only [GRegionAbs.isStatic] at hst
        simp only [Bool.and_eq_true] at hst
        have h0_st : A₀.regions.contains LLBCSharp.staticRegion = true := by
          rw [beq_iff_eq.mp hst.1.2]; exact List.contains_iff_mem.mpr List.mem_cons_self
        have h1_st : A₁.regions.contains LLBCSharp.staticRegion = true := by
          rw [beq_iff_eq.mp hst.2.2]; exact List.contains_iff_mem.mpr List.mem_cons_self
        rw [h0_st, h1_st]; simp
    have heq : { absId := absId
                 regions := ((taintGRegionAbsOf ids true A₀).regions ++ (taintGRegionAbsOf ids true A₁).regions).eraseDups
                 vals := (taintGRegionAbsOf ids true A₀).vals ++ (taintGRegionAbsOf ids true A₁).vals
                 projs := (taintGRegionAbsOf ids true A₀).projs ++ (taintGRegionAbsOf ids true A₁).projs
                 waitsOn := ((taintGRegionAbsOf ids true A₀).waitsOn ++ (taintGRegionAbsOf ids true A₁).waitsOn).eraseDups.filter
                   (fun id => id != (taintGRegionAbsOf ids true A₀).absId && id != (taintGRegionAbsOf ids true A₁).absId && id != absId)
                 edgeOutIds := (taintGRegionAbsOf ids true A₀).edgeOutIds ++ (taintGRegionAbsOf ids true A₁).edgeOutIds
                 isImplicit := (taintGRegionAbsOf ids true A₀).isImplicit
                 isPipe := (taintGRegionAbsOf ids true A₀).isPipe
                 noPureShr := (taintGRegionAbsOf ids true A₀).noPureShr || (taintGRegionAbsOf ids true A₁).noPureShr } =
        taintGRegionAbsOf ids true
          { absId := absId, regions := (A₀.regions ++ A₁.regions).eraseDups,
            vals := A₀.vals ++ A₁.vals, projs := A₀.projs ++ A₁.projs,
            waitsOn := (A₀.waitsOn ++ A₁.waitsOn).eraseDups.filter
              (fun id => id != A₀.absId && id != A₁.absId && id != absId),
            edgeOutIds := A₀.edgeOutIds ++ A₁.edgeOutIds,
            isImplicit := A₀.isImplicit, isPipe := A₀.isPipe, noPureShr := A₀.noPureShr || A₁.noPureShr } := by
      simp only [taintGRegionAbsOf_regions, taintGRegionAbsOf_vals, taintGRegionAbsOf_projs,
        taintGRegionAbsOf_waitsOn, taintGRegionAbsOf_edgeOutIds, taintGRegionAbsOf_absId,
        taintGRegionAbsOf_isImplicit, taintGRegionAbsOf_isPipe]
      rw [hnps]
      dsimp only [taintGRegionAbsOf]
      by_cases ha : absId ∈ ids <;>
        cases ((A₀.regions ++ A₁.regions).eraseDups).contains LLBCSharp.staticRegion <;>
        simp [ha, hsame.1, hsame.2]
    rw [heq] at hu
    exact hu
  | A₀, A₁, A, .mutCancel hv₀ hv₁ hsz hty hm, hids => by
    have hm' := taintMergeAbsGen ids hm (by simpa using hids)
    simp only [taintGRegionAbsOf_with_vals] at hm'
    exact MergeAbsGen.mutCancel (by simpa using hv₀) (by simpa using hv₁) hsz hty hm'
  | A₀, A₁, A, .sharedCancel hl hv₁ hm, hids => by
    have hm' := taintMergeAbsGen ids hm (by simpa using hids)
    simp only [taintGRegionAbsOf_with_vals] at hm'
    exact MergeAbsGen.sharedCancel (by simpa using hl) (by simpa using hv₁) hm'
  | A₀, A₁, A, .projCancel hp₀ hp₁ hsz hty hregs hnr hm, hids => by
    have hm' := taintMergeAbsGen ids hm (by simpa using hids)
    simp only [taintGRegionAbsOf_with_projs] at hm'
    exact MergeAbsGen.projCancel (by simpa using hp₀) (by simpa using hp₁) hsz hty hregs hnr hm'

def StateRelGenTaintOk {tps : List TyParamDecl} (ids : List LLBCSharp.AbsId) (b : Bool) :
    ∀ {Ω₀ Ω₁ : GState}, StateRelGen tps Ω₀ Ω₁ → Prop
  | _, _, .refl _ | _, _, .toSymbolic .. | _, _, .moveValue ..
  | _, _, .substSymBAt .. | _, _, .substLoan .. | _, _, .reborrowMutBorrow ..
  | _, _, .absPerm .. | _, _, .absPermProjs .. | _, _, .absClearValue ..
  | _, _, .absTaintNoPureShr ..
  | _, _, .dropStaticMut .. | _, _, .dropStaticLoanMut .. | _, _, .dropStaticShr ..
  | _, _, .dropStaticLoanShr .. | _, _, .clearStaticAbs .. => True
  | _, _, .trans h₀₁ h₁₂ => StateRelGenTaintOk ids b h₀₁ ∧ StateRelGenTaintOk ids b h₁₂
  | _, _, .toAbs (As := As) .. => b = true → ∀ A ∈ As, A.absId ∉ ids
  | _, _, .toAbsSymB (absId := aid) .. => b = true → aid ∉ ids
  | _, _, .introEmptyAbs (absId := aid) .. => b = true → aid ∉ ids
  | _, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A) .. =>
    b = true → (A.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids)
  | _, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A) .. =>
    b = true → (A.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids)
  | _, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A') .. =>
    b = true → (A'.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids)

@[simp] theorem stateRelGenTaintOk_eq_rec {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk ids b (h ▸ r) ↔ StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_rec_left {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₀' Ω₁ : GState}
    (h : Ω₀ = Ω₀') (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk ids b (h ▸ r) ↔ StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_mp_right {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk ids b (Eq.mp (congrArg (StateRelGen tps Ω₀) h) r) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_mpr_right {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₂) :
    StateRelGenTaintOk ids b (Eq.mpr (congrArg (StateRelGen tps Ω₀) h) r) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_mp_id_right {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk ids b (Eq.mp (id (congrArg (StateRelGen tps Ω₀) h)) r) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_mpr_id_right {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₂) :
    StateRelGenTaintOk ids b (Eq.mpr (id (congrArg (StateRelGen tps Ω₀) h)) r) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_rec_congr {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {α : Sort _} {a₁ a₂ : α}
    (f : α → GState) (h : a₁ = a₂) (Ω₀ : GState)
    (r : StateRelGen tps Ω₀ (f a₁)) :
    StateRelGenTaintOk ids b
        (@Eq.rec Type (StateRelGen tps Ω₀ (f a₁)) (fun x _ => x) r
          (StateRelGen tps Ω₀ (f a₂)) (congrArg (fun x => StateRelGen tps Ω₀ (f x)) h)) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_rec_symm_congr {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {α : Sort _} {a₁ a₂ : α}
    (f : α → GState) (h : a₁ = a₂) (Ω₀ : GState)
    (r : StateRelGen tps Ω₀ (f a₂)) :
    StateRelGenTaintOk ids b
        (@Eq.rec Type (StateRelGen tps Ω₀ (f a₂)) (fun x _ => x) r
          (StateRelGen tps Ω₀ (f a₁)) (Eq.symm (congrArg (fun x => StateRelGen tps Ω₀ (f x)) h))) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_rec_id_congr {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {α : Sort _} {a₁ a₂ : α}
    (f : α → GState) (h : a₁ = a₂) (Ω₀ : GState)
    (r : StateRelGen tps Ω₀ (f a₁)) :
    StateRelGenTaintOk ids b
        (@Eq.rec Type (StateRelGen tps Ω₀ (f a₁)) (fun x _ => x) r
          (StateRelGen tps Ω₀ (f a₂)) (id (congrArg (fun x => StateRelGen tps Ω₀ (f x)) h))) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_rec_symm_id_congr {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {α : Sort _} {a₁ a₂ : α}
    (f : α → GState) (h : a₁ = a₂) (Ω₀ : GState)
    (r : StateRelGen tps Ω₀ (f a₂)) :
    StateRelGenTaintOk ids b
        (@Eq.rec Type (StateRelGen tps Ω₀ (f a₂)) (fun x _ => x) r
          (StateRelGen tps Ω₀ (f a₁)) (Eq.symm (id (congrArg (fun x => StateRelGen tps Ω₀ (f x)) h)))) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_rec_right {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk ids b
        (@Eq.rec Type (StateRelGen tps Ω₀ Ω₁) (fun x _ => x) r
          (StateRelGen tps Ω₀ Ω₂) (congrArg (StateRelGen tps Ω₀) h)) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_rec_symm_right {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₂) :
    StateRelGenTaintOk ids b
        (@Eq.rec Type (StateRelGen tps Ω₀ Ω₂) (fun x _ => x) r
          (StateRelGen tps Ω₀ Ω₁) (Eq.symm (congrArg (StateRelGen tps Ω₀) h))) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_rec_id_right {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk ids b
        (@Eq.rec Type (StateRelGen tps Ω₀ Ω₁) (fun x _ => x) r
          (StateRelGen tps Ω₀ Ω₂) (id (congrArg (StateRelGen tps Ω₀) h))) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_rec_symm_id_right {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₂) :
    StateRelGenTaintOk ids b
        (@Eq.rec Type (StateRelGen tps Ω₀ Ω₂) (fun x _ => x) r
          (StateRelGen tps Ω₀ Ω₁) (Eq.symm (id (congrArg (StateRelGen tps Ω₀) h)))) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_eq_rec_gstate_right {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk ids b
        (@Eq.rec GState Ω₁ (fun x _ => StateRelGen tps Ω₀ x) r Ω₂ h) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

theorem stateRelGenTaintOk_eq_rec_of_state_eq {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₀' Ω₁ Ω₁' : GState}
    (h₀ : Ω₀ = Ω₀') (h₁ : Ω₁ = Ω₁')
    (hp : StateRelGen tps Ω₀ Ω₁ = StateRelGen tps Ω₀' Ω₁')
    (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk ids b
        (@Eq.rec Type (StateRelGen tps Ω₀ Ω₁) (fun x _ => x) r (StateRelGen tps Ω₀' Ω₁') hp) ↔
      StateRelGenTaintOk ids b r := by
  subst h₀; subst h₁
  rw [Subsingleton.elim hp rfl]

@[simp] theorem stateRelGenTaintOk_eq_rec_gstate_left {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₀' Ω₁ : GState}
    (h : Ω₀ = Ω₀') (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk ids b
        (@Eq.rec GState Ω₀ (fun x _ => StateRelGen tps x Ω₁) r Ω₀' h) ↔
      StateRelGenTaintOk ids b r := by
  subst h; rfl

theorem stateRelGenTaintOk_pickRelBranch_from_opt {tps : List TyParamDecl}
    {relHint : RelHint tps} (ids : List LLBCSharp.AbsId) (b : Bool)
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    (hex : ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (hok : match findRelIdx? relHint p S with
      | some res => StateRelGenTaintOk ids b res.2.2
      | none => False) :
    StateRelGenTaintOk ids b (pickRelBranch relHint hex).2.2 := by
  cases hfind : findRelIdx? relHint p S with
  | none => simp [hfind] at hok
  | some res =>
    let w := pickRelBranch relHint hex
    have hw : w = res := pickRelBranch_of_find_some hfind hex
    change StateRelGenTaintOk ids b w.2.2
    generalize hw' : w = w' at hw
    subst hw
    simpa [hfind] using hok

theorem stateRelGenTaintOk_pickRelBack_from_opt {tps : List TyParamDecl}
    {relHint : RelHint tps} (ids : List LLBCSharp.AbsId) (b : Bool)
    {q : LLBCSharp.Outcome × GState} {S₀ : List (LLBCSharp.Outcome × GState)}
    (hex : ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (hok : match findRelBack? relHint q S₀ with
      | some res => StateRelGenTaintOk ids b res.2.2
      | none => False) :
    StateRelGenTaintOk ids b (pickRelBack relHint hex).2.2.2 := by
  cases hfind : findRelBack? relHint q S₀ with
  | none => simp [hfind] at hok
  | some res =>
    rcases res with ⟨p, heq, h⟩
    have hw : pickRelBack relHint hex = ⟨p, ⟨findRelBack?_mem hfind⟩, heq, h⟩ := by
      dsimp only [pickRelBack]; split
      · rename_i hfind'; rw [hfind] at hfind'; cases hfind'; rfl
      · rename_i hfind'; rw [hfind] at hfind'; cases hfind'
    generalize hw' : pickRelBack relHint hex = w' at hw
    subst hw
    simpa [hfind] using hok

theorem stateRelGenTaintOk_pickFinal_from_opt {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    {finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀}
    (ids : List LLBCSharp.AbsId) (b : Bool)
    {Ω' : GState} (hex : ∃ Ω₁, Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁))
    (hok : match finalHint Ω' with
      | some w => StateRelGenTaintOk ids b (finalSymRelOf w.2)
      | none => False) :
    StateRelGenTaintOk ids b (finalSymRelOf (pickFinal finalHint hex).2) := by
  cases hfind : finalHint Ω' with
  | none => simp [hfind] at hok
  | some w =>
    rcases w with ⟨Ω₁, hf⟩
    rw [pickFinal_some hfind hex]
    simpa [hfind] using hok

theorem stateRelGenTaintOk_pickFinalPanicCore_from_opt {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    {finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀}
    (ids : List LLBCSharp.AbsId) (b : Bool)
    {Ω' : GState} (hex : ∃ Ω₁_p, Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p))
    (hok : match finalPanicHint Ω' with
      | some wp => StateRelGenTaintOk ids b (finalPanicSymRelOf wp.2)
      | none => False) :
    StateRelGenTaintOk ids b (finalPanicSymRelOf (pickFinalPanicCore finalPanicHint hex).2) := by
  cases hfind : finalPanicHint Ω' with
  | none => simp [hfind] at hok
  | some wp =>
    rcases wp with ⟨Ω₁_p, hf⟩
    rw [pickFinalPanicCore_some hfind hex]
    simpa [hfind] using hok

private theorem taintGStateAbsIds_pushAbs_taint (ids : List LLBCSharp.AbsId)
    (Ω : GState) (A : GRegionAbs) :
    taintGStateAbsIds ids true (Ω.pushAbs A) =
      (taintGStateAbsIds ids true Ω).pushAbs (taintGRegionAbsOf ids true A) := by
  simp [taintGStateAbsIds_true, GState.pushAbs]

private theorem taintGStateAbsIds_waitsReachable (ids : List LLBCSharp.AbsId)
    (Ω : GState) (src dst : LLBCSharp.AbsId) :
    (taintGStateAbsIds ids true Ω).waitsReachable src dst = Ω.waitsReachable src dst := by
  have hgen : ∀ n (As : List GRegionAbs) s d,
      GState.waitsReachableAux (As.map (taintGRegionAbsOf ids true)) n s d =
        GState.waitsReachableAux As n s d := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro As s d
      dsimp only [GState.waitsReachableAux]
      have hfind : (As.map (taintGRegionAbsOf ids true)).find? (fun C => C.absId == s) =
          (As.find? (fun C => C.absId == s)).map (taintGRegionAbsOf ids true) := by
        induction As with
        | nil => rfl
        | cons C Cs ihc =>
          simp only [List.map_cons, List.find?_cons, taintGRegionAbsOf_absId]
          cases C.absId == s
          · exact ihc
          · rfl
      rw [hfind]
      cases As.find? (fun C => C.absId == s) with
      | none => rfl
      | some C => simp [taintGRegionAbsOf_waitsOn, ih]
  dsimp only [GState.waitsReachable, taintGStateAbsIds_true]
  simpa using hgen Ω.abs.length Ω.abs src dst

private def castStateRelGen {tps : List TyParamDecl} {Ω₀ Ω₁ Ω₁' : GState}
    (h : Ω₁' = Ω₁) (d : StateRelGen tps Ω₀ Ω₁') : StateRelGen tps Ω₀ Ω₁ :=
  h ▸ d

def taintStateRelGen {tps : List TyParamDecl} (ids : List LLBCSharp.AbsId) :
    (b : Bool) → {Ω₀ Ω₁ : GState} → (d : StateRelGen tps Ω₀ Ω₁) → StateRelGenTaintOk ids b d →
      StateRelGen tps (taintGStateAbsIds ids b Ω₀) (taintGStateAbsIds ids b Ω₁)
  | false, _, _, d, _ => d
  | true, _, _, .refl Ω, _ => .refl _
  | true, _, _, .trans h₀₁ h₁₂, h =>
    .trans (taintStateRelGen ids true h₀₁ h.1) (taintStateRelGen ids true h₁₂ h.2)
  | true, _, _, .toSymbolic hlook hna hpl hfr hupd hsz hty huniq, _ =>
    .toSymbolic (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hna hpl
      (by simpa [taintGStateAbsIds_freshSym] using hfr)
      (by simp [taintGStateAbsIds_updateHole?, hupd]) hsz hty
      (by simpa [taintGStateAbsIds_uniqueAbsIn] using huniq)
  | true, Ω_l, _, .moveValue (u := u) (v := v) (Ω₁ := Ω₁) hlook hno hnb hna hupd hfr hsz hnbot hty, _ =>
    castStateRelGen (taintGStateAbsIds_setIdent ids true Ω₁ (.unnamed u) v).symm
      (.moveValue (Ω₁ := taintGStateAbsIds ids true Ω₁)
        (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hno hnb hna
        (by simp [taintGStateAbsIds_updateHole?, hupd]) (by simpa using hfr) hsz hnbot hty)
  | true, Ω_l, _, .toAbs (u := u) (As := As) hlook hta hnd hfr, hnin =>
    castStateRelGen
      (by rw [← taintGStateAbsIds_eraseIdent, taintGStateAbsIds_pushAbsList ids true _ (As := As) (fun _ => hnin rfl)])
      (.toAbs (u := u) (by simpa using hlook) hta hnd (fun A hA => by simpa using hfr A hA))
  | true, Ω_l, _, .toAbsSymB (u := u) (absId := aid) (regions := regs) (σ := σ) (τ := τ)
      hlook hfr hrg hfl hfg hregs hnoStaticReg hnoStaticTy, hnin =>
    castStateRelGen
      (by rw [← taintGStateAbsIds_eraseIdent,
              taintGStateAbsIds_pushAbs ids true (Ω_l.eraseIdent (.unnamed u))
                (A := { absId := aid, regions := regs, isImplicit := true,
                        projs := regs.map (fun r => .projBorrows σ τ [r]) }) (fun _ => hnin rfl)])
      (.toAbsSymB (absId := aid) (regions := regs) (by simpa using hlook)
        (by simpa using hfr) hrg hfl hfg hregs hnoStaticReg hnoStaticTy)
  | true, Ω_l, _, .substSymBAt h σ_new σ_old τ hlook hna hfr hunq hpty hnr, _ =>
    castStateRelGen (taintGStateAbsIds_substSymB ids true Ω_l σ_new σ_old).symm
      (.substSymBAt h σ_new σ_old τ (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hna
        (by simpa using hfr)
        (by simp only [taintGStateAbsIds_updateHole?]; cases hupd : Ω_l.updateHole? h (.bot τ) with
          | none => simp [hupd] at hunq
          | some Ωb => simp [hupd] at hunq ⊢; simpa using hunq)
        (fun B hB p hp hs => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hB
          rcases hB with ⟨B₀, hB₀, rfl⟩
          simpa using hpty B₀ hB₀ p (by simpa using hp) hs) hnr)
  | true, Ω_l, _, .substLoan ℓ_new ℓ_old hfr hval, _ =>
    castStateRelGen (taintGStateAbsIds_substLoan ids true Ω_l ℓ_new ℓ_old).symm
      (.substLoan ℓ_new ℓ_old (by simpa using hfr) (by simpa using hval))
  | true, Ω_l, _, .reborrowMutBorrow (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (τ := τ) (u := u) (Ω₁ := Ω₁) hlook hfrl hupd hfra hsz hty hunq hns hna, _ =>
    castStateRelGen (taintGStateAbsIds_setIdent ids true Ω₁ (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).symm
      (.reborrowMutBorrow (Ω₁ := taintGStateAbsIds ids true Ω₁)
        (by simpa [taintGStateAbsIds_lookupHole?] using hlook)
        (by simpa using hfrl) (by simp [taintGStateAbsIds_updateHole?, hupd])
        (by simpa using hfra) hsz hty (by simpa [taintGStateAbsIds_uniqueAbsIn] using hunq) hns hna)
  | true, Ω_l, _, .absPermProjs (A := A) (projs' := projs') hA hpm hnd hunq, _ =>
    castStateRelGen (by simp [taintGStateAbsIds_updateAbsProjs, taintGRegionAbsOf_absId])
      (.absPermProjs (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (projs' := projs')
        (by simp [taintGStateAbsIds_lookupAbs?, hA]) (by simpa using hpm) (by simpa using hnd)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq))
  | true, Ω_l, _, .absPerm (A := A) (vals' := vals') hA hpm hunq, _ =>
    castStateRelGen (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.absPerm (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (vals' := vals')
        (by simp [taintGStateAbsIds_lookupAbs?, hA]) (by simpa using hpm)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq))
  | true, Ω_l, _, .absClearValue (A := A) (pre := pre) (suf := suf) hA hcl hvs hunq, _ =>
    castStateRelGen (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.absClearValue (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (pre := pre) (suf := suf)
        (by simp [taintGStateAbsIds_lookupAbs?, hA])
        hcl (by simpa using hvs) (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq))
  | true, Ω_l, _, .absTaintNoPureShr (A := A) hA hfalse hnpw hunq hnotStatic, _ =>
    if hid : A.absId ∈ ids then
      castStateRelGen
        (taintGRegionAbsOf_updateAbsNoPureShr_mem ids Ω_l A.absId hA hunq hnotStatic hid).symm
        (.refl _)
    else
      castStateRelGen (by simp [taintGStateAbsIds_updateAbsNoPureShr_not_mem _ _ _ hid, taintGRegionAbsOf_absId])
        (.absTaintNoPureShr (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
          (A := taintGRegionAbsOf ids true A)
          (by simp [taintGStateAbsIds_lookupAbs?, hA])
          (by dsimp only [taintGRegionAbsOf]; simp [hid, hfalse])
          (fun C hC hw => by
            simp only [taintGStateAbsIds_abs, List.mem_map] at hC
            rcases hC with ⟨C₀, hC₀, rfl⟩
            have hc := hnpw C₀ hC₀ (by simpa using hw)
            dsimp only [taintGRegionAbsOf]
            by_cases hc_mem : C₀.absId ∈ ids <;>
              cases C₀.regions.contains LLBCSharp.staticRegion <;> simp [hc_mem, hc])
          (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq)
          (by simpa using hnotStatic))
  | true, Ω_l, _, .dropStaticMut (A := A) hlook hnb hna hpl hA hnotImp hregs hnoImpSt hloan hnoBor hnr hupd, _ =>
    .dropStaticMut (A := A) (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hnb hna hpl
      (List.mem_map.mpr ⟨A, hA, taintGRegionAbsOf_of_containsStatic ids true
        (by rw [hregs]; exact List.contains_iff_mem.mpr List.mem_cons_self)⟩)
      hnotImp hregs hnoImpSt hloan hnoBor hnr
      (by simp [taintGStateAbsIds_updateHole?, hupd])
  | true, Ω_l, _, .dropStaticLoanMut (A := A) (pre := pre) (suf := suf)
      hA hnotImp hregs hprojs hnoImpSt hvals hnoBor hfreshLoan huniq, _ =>
    castStateRelGen (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.dropStaticLoanMut (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (pre := pre) (suf := suf)
        (by simp [taintGStateAbsIds_lookupAbs?, hA])
        (by simpa using hnotImp) (by simpa using hregs) (by simpa using hprojs) hnoImpSt
        (by simpa using hvals) (by simpa using hnoBor)
        (by simpa [taintGStateAbsIds_updateAbsVals] using hfreshLoan)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniq))
  | true, Ω_l, _, .dropStaticShr (A := A) hlook hnb hna hA hnotImp hregs hnoImpSt hloan hupd, _ =>
    .dropStaticShr (A := A) (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hnb hna
      (List.mem_map.mpr ⟨A, hA, taintGRegionAbsOf_of_containsStatic ids true
        (by rw [hregs]; exact List.contains_iff_mem.mpr List.mem_cons_self)⟩)
      hnotImp hregs hnoImpSt hloan
      (by simp [taintGStateAbsIds_updateHole?, hupd])
  | true, Ω_l, _, .dropStaticLoanShr (A := A) (pre := pre) (suf := suf)
      hA hnotImp hregs hprojs hnoImpSt hvals hnoBor hdrop hfreshLoan huniq hborHasLoan, _ =>
    castStateRelGen (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.dropStaticLoanShr (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (pre := pre) (suf := suf)
        (by simp [taintGStateAbsIds_lookupAbs?, hA])
        (by simpa using hnotImp) (by simpa using hregs) (by simpa using hprojs) hnoImpSt
        (by simpa using hvals) (by simpa using hnoBor) hdrop
        (by simpa [taintGStateAbsIds_updateAbsVals] using hfreshLoan)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniq)
        (fun ℓ' hℓ' => by simpa [taintGStateAbsIds_hasLiveLoanShr] using hborHasLoan ℓ' hℓ'))
  | true, Ω_l, _, .clearStaticAbs (A := A)
      hA hnotImp hregs hnoImpSt hempty hwaits hnoWaiter hnoEdgeOut huniq, _ =>
    castStateRelGen (by simp [← taintGStateAbsIds_removeAbs, taintGRegionAbsOf_absId])
      (.clearStaticAbs (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A)
        (by simp [taintGStateAbsIds_lookupAbs?, hA])
        (by simpa using hnotImp) (by simpa using hregs) hnoImpSt
        ⟨by simpa using hempty.1, by simpa using hempty.2⟩
        (by simpa using hwaits)
        (fun C hC => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnoWaiter C₀ hC₀)
        (fun C hC hne => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnoEdgeOut C₀ hC₀ (by simpa using hne))
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniq))
  | true, Ω_l, _, .introEmptyAbs (absId := aid) (regions := regs) hfr hnoDang hstReg, hnin =>
    castStateRelGen
      (taintGStateAbsIds_pushAbs ids true Ω_l
        (A := { absId := aid, regions := regs, vals := [] }) (fun _ => hnin rfl)).symm
      (.introEmptyAbs (absId := aid) (regions := regs)
        (by simpa using hfr)
        (fun C hC => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC
          rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnoDang C₀ hC₀)
        hstReg)
  | true, Ω_l, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A)
      hA₀ hA₁ hne hm hu₀ hu₁ hfr hnds hndm hnum hnup hdjb huc hw₀ hw₁ hnw hncb hncl hnp₀ hnp₁ hc₀ hc₁ hnoImpSt, hids =>
    have heq_st :
        ((((taintGStateAbsIds ids true Ω_l).removeAbs (taintGRegionAbsOf ids true A₀).absId).removeAbs
            (taintGRegionAbsOf ids true A₁).absId).pushAbs (taintGRegionAbsOf ids true A)) =
          taintGStateAbsIds ids true (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := by
      simp only [taintGStateAbsIds_pushAbs_taint, taintGStateAbsIds_removeAbs, taintGRegionAbsOf_absId]
    castStateRelGen heq_st
      (StateRelGen.mergeAbs (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A₀ := taintGRegionAbsOf ids true A₀) (A₁ := taintGRegionAbsOf ids true A₁)
        (A := taintGRegionAbsOf ids true A)
        (by simp [taintGStateAbsIds_lookupAbs?, hA₀]) (by simp [taintGStateAbsIds_lookupAbs?, hA₁])
        (by simpa using hne) (taintMergeAbsGen ids hm (hids rfl))
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₀)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₁)
        (by simpa [← taintGStateAbsIds_removeAbs] using hfr)
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hnds ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hndm ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl hb => by simpa using hnum ℓ (by simpa using hl) (by simpa using hb))
        (fun σ τ₀ τ₁ R₀ R₁ h0 h1 => by simpa using hnup σ τ₀ τ₁ R₀ R₁ (by simpa using h0) (by simpa using h1))
        (by simpa using hdjb) (by simpa using huc) (by simpa using hw₀) (by simpa using hw₁)
        (fun C hC h0 h1 => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnw C₀ hC₀ (by simpa using h0) (by simpa using h1))
        (fun ℓ τ R hex hb => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncb ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hb))
        (fun ℓ τ R hex hl => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncl ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hl))
        (by simpa using hnp₀) (by simpa using hnp₁) (by simpa using hc₀) (by simpa using hc₁) hnoImpSt)
  | true, Ω_l, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A)
      hA₀ hA₁ hne hm hu₀ hu₁ hfr hnds hndm hnum hnup hdjb huc hnb hdw hdpl hdpb hnr hncb hncl hnoImpSt, hids =>
    have heq_st :
        ((((((taintGStateAbsIds ids true Ω_l).removeAbs (taintGRegionAbsOf ids true A₀).absId).removeAbs
              (taintGRegionAbsOf ids true A₁).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A).absId (taintGRegionAbsOf ids true A₀).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A).absId (taintGRegionAbsOf ids true A₁).absId).pushAbs
              (taintGRegionAbsOf ids true A)) =
          taintGStateAbsIds ids true (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
            A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId).pushAbs A) := by
      simp only [taintGStateAbsIds_pushAbs_taint, taintGStateAbsIds_rewriteWaitsOnAll,
        taintGStateAbsIds_removeAbs, taintGRegionAbsOf_absId]
    castStateRelGen heq_st
      (StateRelGen.mergeAbsWaits (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A₀ := taintGRegionAbsOf ids true A₀) (A₁ := taintGRegionAbsOf ids true A₁)
        (A := taintGRegionAbsOf ids true A)
        (by simp [taintGStateAbsIds_lookupAbs?, hA₀]) (by simp [taintGStateAbsIds_lookupAbs?, hA₁])
        (by simpa using hne) (taintMergeAbsGen ids hm (hids rfl))
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₀)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₁)
        (by simpa [← taintGStateAbsIds_removeAbs] using hfr)
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hnds ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hndm ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl hb => by simpa using hnum ℓ (by simpa using hl) (by simpa using hb))
        (fun σ τ₀ τ₁ R₀ R₁ h0 h1 => by simpa using hnup σ τ₀ τ₁ R₀ R₁ (by simpa using h0) (by simpa using h1))
        (by simpa using hdjb) (by simpa using huc)
        (fun C hC h0 h1 => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnb C₀ hC₀ (by simpa using h0) (by simpa using h1))
        (by simpa using hdw) (by simpa using hdpl) (by simpa using hdpb)
        (by simpa [taintGStateAbsIds_waitsReachable] using hnr)
        (fun ℓ τ R hex hb => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncb ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hb))
        (fun ℓ τ R hex hl => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncl ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hl))
        hnoImpSt)
  | true, Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A')
      hA₀ hA₁ hne hch huw hnp₀ hnp₁ hm hu₀ hu₁ hfr hnds hndm hnum hnup hdjb huc hnow hdw hnr hncb hncl hnoImpSt, hids =>
    have heq_st :
        ((((((taintGStateAbsIds ids true Ω_l).removeAbs (taintGRegionAbsOf ids true A₀).absId).removeAbs
              (taintGRegionAbsOf ids true A₁).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A').absId (taintGRegionAbsOf ids true A₀).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A').absId (taintGRegionAbsOf ids true A₁).absId).pushAbs
              { taintGRegionAbsOf ids true A' with edgeOutIds := (taintGRegionAbsOf ids true A₀).edgeOutIds }) =
          taintGStateAbsIds ids true (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
            A'.absId A₀.absId).rewriteWaitsOnAll A'.absId A₁.absId).pushAbs { A' with edgeOutIds := A₀.edgeOutIds }) := by
      simp only [taintGStateAbsIds_pushAbs_taint, taintGRegionAbsOf_with_edgeOutIds,
        taintGStateAbsIds_rewriteWaitsOnAll, taintGStateAbsIds_removeAbs,
        taintGRegionAbsOf_absId, taintGRegionAbsOf_edgeOutIds]
    have hmerge' : MergeAbsGen
        { taintGRegionAbsOf ids true A₀ with waitsOn := (taintGRegionAbsOf ids true A₀).waitsOn.erase (taintGRegionAbsOf ids true A₁).absId }
        (taintGRegionAbsOf ids true A₁) (taintGRegionAbsOf ids true A') := by
      have hm' := taintMergeAbsGen ids hm (by simpa using hids rfl)
      rw [taintGRegionAbsOf_with_waitsOn] at hm'
      simpa only [taintGRegionAbsOf_absId, taintGRegionAbsOf_waitsOn] using hm'
    castStateRelGen heq_st
      (StateRelGen.mergeParentChildWaits (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A₀ := taintGRegionAbsOf ids true A₀) (A₁ := taintGRegionAbsOf ids true A₁)
        (A' := taintGRegionAbsOf ids true A')
        (by simp [taintGStateAbsIds_lookupAbs?, hA₀]) (by simp [taintGStateAbsIds_lookupAbs?, hA₁])
        (by simpa using hne) (by simpa using hch) (by simpa using huw)
        (by simpa using hnp₀) (by simpa using hnp₁)
        hmerge'
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₀)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₁)
        (by simpa [← taintGStateAbsIds_removeAbs] using hfr)
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hnds ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hndm ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl hb => by simpa using hnum ℓ (by simpa using hl) (by simpa using hb))
        (fun σ τ₀ τ₁ R₀ R₁ h0 h1 => by simpa using hnup σ τ₀ τ₁ R₀ R₁ (by simpa using h0) (by simpa using h1))
        (by simpa using hdjb) (by simpa using huc)
        (fun C hC h0 h1 => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnow C₀ hC₀ (by simpa using h0) (by simpa using h1))
        (by simpa using hdw) (by simpa [taintGStateAbsIds_waitsReachable] using hnr)
        (fun ℓ τ R hex hb => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncb ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hb))
        (fun ℓ τ R hex hl => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncl ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hl))
        hnoImpSt)

private theorem holeOrFallbackReaderITree_taintAbsIds {E : Effect}
    (ids : List LLBCSharp.AbsId) (b : Bool) (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) (v : LLBCSharp.Val) :
    holeOrFallbackReaderITree (E := E) (taintAbsIds ids b Ω) h v =
      holeOrFallbackReaderITree (E := E) Ω h v := by
  simp only [holeOrFallbackReaderITree, LLBCSharp.holeToITreeState, taintAbsIds_lookup]

private theorem substGRegionAbsWith?_taintGRegionAbsOf
    (ids : List LLBCSharp.AbsId) (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (keptIds : List LLBCSharp.AbsId) (A : GRegionAbs) :
    substGRegionAbsWith? false (fun _ => 0) tps θ keptIds (taintGRegionAbsOf ids true A) =
      (substGRegionAbsWith? false (fun _ => 0) tps θ keptIds A).map (taintAbsOf ids true) := by
  dsimp only [substGRegionAbsWith?]
  rw [taintGRegionAbsOf_isErased]
  cases A.isErased tps θ
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
    have hst_eq := contains_staticRegion_flatMap_mapRegion tps θ hnc hnoImpStatic A.regions
    dsimp only [taintGRegionAbsOf, taintAbsOf, taintAbsNoPureShr]
    split <;> simp_all
  · rfl

private theorem substGStateWith_taintGStateAbsIds (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω : GState) :
    substGStateWith false (fun _ => 0) tps θ (taintGStateAbsIds ids b Ω) =
      taintAbsIds ids b (substGStateWith false (fun _ => 0) tps θ Ω) :=
  substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic Ω

private theorem holeOrFallbackReaderITree_subst_taint {E : Effect}
    (ids : List LLBCSharp.AbsId) (b : Bool) (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω : GState) (h : LLBCSharp.Hole) (v : LLBCSharp.Val) :
    holeOrFallbackReaderITree (E := E) (substGStateWith false (fun _ => 0) tps θ (taintGStateAbsIds ids b Ω)) h v =
      holeOrFallbackReaderITree (E := E) (substGStateWith false (fun _ => 0) tps θ Ω) h v := by
  rw [substGStateWith_taintGStateAbsIds ids b tps θ hnc hnoImpStatic, holeOrFallbackReaderITree_taintAbsIds]

private theorem synthStateRelGenITree_cast {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₁ Ω₁' : GState}
    (h : Ω₁' = Ω₁) (d : StateRelGen tps Ω₀ Ω₁') (k_r : LLBCSharp.ContITree E R) :
    synthStateRelGenITree false (fun _ => 0) tps θ (castStateRelGen h d) k_r =
      synthStateRelGenITree false (fun _ => 0) tps θ d k_r := by
  dsimp only [castStateRelGen]; subst h; rfl

private theorem synthStateRelGenITree_taint {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} (ids : List LLBCSharp.AbsId)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    (b : Bool) → {Ω₀ Ω₁ : GState} → (d : StateRelGen tps Ω₀ Ω₁) →
      (hok : StateRelGenTaintOk ids b d) → (k_r : LLBCSharp.ContITree E R) →
      synthStateRelGenITree false (fun _ => 0) tps θ (taintStateRelGen ids b d hok) k_r =
        synthStateRelGenITree false (fun _ => 0) tps θ d k_r
  | false, _, _, _, _, _ => by simp [taintStateRelGen]
  | true, _, _, .refl _, _, _ => rfl
  | true, _, _, .trans h₀₁ h₁₂, h, k_r => by
    dsimp only [taintStateRelGen, synthStateRelGenITree]
    rw [synthStateRelGenITree_taint ids hnc hnoImpStatic true h₁₂ h.2,
      synthStateRelGenITree_taint ids hnc hnoImpStatic true h₀₁ h.1]
  | true, _, _, .toSymbolic .., _, _ => by
    simp only [taintStateRelGen, synthStateRelGenITree,
      holeOrFallbackReaderITree_subst_taint ids true tps θ hnc hnoImpStatic]
  | true, _, _, .moveValue .., _, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]
    simp only [synthStateRelGenITree,
      holeOrFallbackReaderITree_subst_taint ids true tps θ hnc hnoImpStatic]
  | true, Ω_l, _, .toAbs .., hnin, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]
    dsimp only [synthStateRelGenITree]
    have hkept :
        ((Ω_l.abs.map (taintGRegionAbsOf ids true)).filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
          (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      rw [List.filter_map]
      have hfn : ((fun B => !B.isErased tps θ) ∘ taintGRegionAbsOf ids true) =
          fun B => !B.isErased tps θ := funext fun B => by simp
      rw [hfn, List.map_map]
      congr 1; funext B; simp
    simp [taintGStateAbsIds_abs, hkept]
  | true, _, _, .toAbsSymB .., hnin, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]; rfl
  | true, _, _, .substSymBAt .., _, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]
    dsimp only [synthStateRelGenITree]
    simp [holeOrFallbackReaderITree_subst_taint ids true tps θ hnc hnoImpStatic]
  | true, _, _, .substLoan .., _, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]; rfl
  | true, _, _, .reborrowMutBorrow .., _, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]
    simp only [synthStateRelGenITree,
      holeOrFallbackReaderITree_subst_taint ids true tps θ hnc hnoImpStatic]
  | true, Ω_l, _, .absPerm (A := A) .., _, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]
    dsimp only [synthStateRelGenITree]
    rw [taintGRegionAbsOf_absId,
      substGStateWith_taintGStateAbsIds ids true tps θ hnc hnoImpStatic, taintAbsIds_findAbs?]
    cases (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A.absId with
    | none => rfl
    | some A_c =>
      simp [LLBCSharp.synthesizeAbsPermITree, taintGRegionAbsOf_vals,
        LLBCSharp.RegionAbs.loansMutData, LLBCSharp.RegionAbs.projLoansData,
        LLBCSharp.RegionAbs.borrowsMutData, LLBCSharp.RegionAbs.projBorrowsData,
        LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.outSlotData]
  | true, Ω_l, _, .absPermProjs (A := A) .., _, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]
    dsimp only [synthStateRelGenITree]
    rw [taintGRegionAbsOf_absId,
      substGStateWith_taintGStateAbsIds ids true tps θ hnc hnoImpStatic, taintAbsIds_findAbs?]
    cases (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A.absId with
    | none => rfl
    | some A_c =>
      simp [LLBCSharp.synthesizeAbsPermProjsITree,
        LLBCSharp.RegionAbs.loansMutData, LLBCSharp.RegionAbs.projLoansData,
        LLBCSharp.RegionAbs.borrowsMutData, LLBCSharp.RegionAbs.projBorrowsData,
        LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.outSlotData,
        LLBCSharp.RegionAbs.pendingProjLoansData, LLBCSharp.RegionAbs.pendingProjBorrowsData]
  | true, _, _, .absClearValue .., _, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]; rfl
  | true, _, _, .absTaintNoPureShr (A := A) .., _, _ => by
    dsimp only [taintStateRelGen]
    by_cases hid : A.absId ∈ ids
    · simp only [hid, ↓reduceDIte]
      rw [synthStateRelGenITree_cast]; rfl
    · simp only [hid, ↓reduceDIte]
      rw [synthStateRelGenITree_cast]; rfl
  | true, _, _, .dropStaticMut .., _, _ => rfl
  | true, _, _, .dropStaticLoanMut .., _, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]; rfl
  | true, _, _, .dropStaticShr .., _, _ => rfl
  | true, _, _, .dropStaticLoanShr .., _, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]; rfl
  | true, _, _, .clearStaticAbs .., _, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]; rfl
  | true, _, _, .introEmptyAbs .., _, _ => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]; rfl
  | true, Ω_l, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A) .., hids, k_r => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]
    dsimp only [synthStateRelGenITree]
    simp only [taintGRegionAbsOf_isErased, taintGRegionAbsOf_absId]
    split
    · rfl
    · have hkept : ((((taintGStateAbsIds ids true Ω_l).removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId] =
        (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId] := by
        rw [← taintGStateAbsIds_removeAbs, ← taintGStateAbsIds_removeAbs, taintGStateAbsIds_abs, List.filter_map]
        have hfn : ((fun B => !B.isErased tps θ) ∘ taintGRegionAbsOf ids true) =
            fun B => !B.isErased tps θ := funext fun B => by simp
        rw [hfn, List.map_map]; congr 2; funext B; simp
      rw [substGStateWith_taintGStateAbsIds ids true tps θ hnc hnoImpStatic,
        taintAbsIds_findAbs?, taintAbsIds_findAbs?,
        hkept, substGRegionAbsWith?_taintGRegionAbsOf ids tps θ hnc hnoImpStatic]
      cases (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₀.absId with
      | none => simp
      | some A_c₀ =>
        cases (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₁.absId with
        | none => simp
        | some A_c₁ =>
          cases substGRegionAbsWith? false (fun _ => 0) tps θ
              ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
                (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]) A with
          | none => simp
          | some A_c =>
            simp only [Option.map_some]
            funext ρ
            simp only [LLBCSharp.synthesizeMergeAbsITree, taintAbsOf_absId, taintAbsOf_inSlotData,
              taintAbsOf_outSlotData, cancelProjOutTable_taintAbsOf]
  | true, Ω_l, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A) .., hids, k_r => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]
    dsimp only [synthStateRelGenITree]
    simp only [taintGRegionAbsOf_isErased, taintGRegionAbsOf_absId]
    split
    · rfl
    · have hkept : ((((taintGStateAbsIds ids true Ω_l).removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId] =
        (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId] := by
        rw [← taintGStateAbsIds_removeAbs, ← taintGStateAbsIds_removeAbs, taintGStateAbsIds_abs, List.filter_map]
        have hfn : ((fun B => !B.isErased tps θ) ∘ taintGRegionAbsOf ids true) =
            fun B => !B.isErased tps θ := funext fun B => by simp
        rw [hfn, List.map_map]; congr 2; funext B; simp
      rw [substGStateWith_taintGStateAbsIds ids true tps θ hnc hnoImpStatic,
        taintAbsIds_findAbs?, taintAbsIds_findAbs?,
        hkept, substGRegionAbsWith?_taintGRegionAbsOf ids tps θ hnc hnoImpStatic]
      cases (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₀.absId <;>
        cases (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₁.absId <;>
        cases substGRegionAbsWith? false (fun _ => 0) tps θ
          ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
            (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]) A <;>
        simp [taintAbsIds_synthesizeMergeAbsWaitsITree]
  | true, Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A') .., hids, k_r => by
    dsimp only [taintStateRelGen]
    rw [synthStateRelGenITree_cast]
    dsimp only [synthStateRelGenITree]
    simp only [taintGRegionAbsOf_isErased, taintGRegionAbsOf_absId]
    split
    · rfl
    · have hkept : ((((taintGStateAbsIds ids true Ω_l).removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A'.absId] =
        (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A'.absId] := by
        rw [← taintGStateAbsIds_removeAbs, ← taintGStateAbsIds_removeAbs, taintGStateAbsIds_abs, List.filter_map]
        have hfn : ((fun B => !B.isErased tps θ) ∘ taintGRegionAbsOf ids true) =
            fun B => !B.isErased tps θ := funext fun B => by simp
        rw [hfn, List.map_map]; congr 2; funext B; simp
      rw [substGStateWith_taintGStateAbsIds ids true tps θ hnc hnoImpStatic,
        taintAbsIds_findAbs?, taintAbsIds_findAbs?,
        hkept, substGRegionAbsWith?_taintGRegionAbsOf ids tps θ hnc hnoImpStatic]
      cases (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₀.absId with
      | none => simp
      | some A_c₀ =>
        cases (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₁.absId with
        | none => simp
        | some A_c₁ =>
          cases substGRegionAbsWith? false (fun _ => 0) tps θ
              ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
                (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A'.absId]) A' with
          | none => simp
          | some A_c' =>
            simp only [Option.map_some]
            have hwith :
                ({ taintAbsOf ids true A_c' with edgeOutTys := (taintAbsOf ids true A_c₀).edgeOutTys } :
                    LLBCSharp.RegionAbs) =
                  taintAbsOf ids true { A_c' with edgeOutTys := A_c₀.edgeOutTys } := by
              by_cases hmem : A_c'.absId ∈ ids <;> by_cases hmem₀ : A_c₀.absId ∈ ids <;>
                simp [taintAbsOf, taintAbsNoPureShr, hmem, hmem₀]
            rw [hwith, taintAbsIds_synthesizeMergeParentChildITree]

private theorem validForConcrete_cast (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    {Ω₀ Ω₁ Ω₁' : GState} (h : Ω₁' = Ω₁) (d : StateRelGen tps Ω₀ Ω₁') :
    (castStateRelGen h d).validForConcrete expandRefMut loanOf tps fnRegs θ =
      d.validForConcrete expandRefMut loanOf tps fnRegs θ := by
  dsimp only [castStateRelGen]; subst h; rfl

private theorem mergeConcreteValid_taint (ids : List LLBCSharp.AbsId)
    {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω_l : GState} {A₀ A₁ A_out : GRegionAbs}
    {isWaits isParentChild : Bool}
    (h : MergeConcreteValid false (fun _ => 0) tps θ Ω_l A₀ A₁ A_out isWaits isParentChild) :
    MergeConcreteValid false (fun _ => 0) tps θ (taintGStateAbsIds ids true Ω_l)
      (taintGRegionAbsOf ids true A₀) (taintGRegionAbsOf ids true A₁)
      (taintGRegionAbsOf ids true A_out) isWaits isParentChild := by
  rcases h with ⟨hnodup, hdisj⟩
  refine ⟨fun hwp B hB => ?_, ?_⟩
  · simp only [taintGStateAbsIds_abs, List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    simpa [taintGRegionAbsOf_waitsOn] using hnodup hwp B₀ hB₀
  · rcases hdisj with ⟨h0, h1⟩ | ⟨h0, h1, hno01, hfresh_w, hreg, hnr, hpc, hbody⟩
    · exact Or.inl ⟨by simpa using h0, by simpa using h1⟩
    · refine Or.inr ⟨by simpa using h0, by simpa using h1, ?_, ?_, by simpa using hreg,
        by simpa using hnr, ?_, ?_⟩
      · intro B hB hb0 hb1
        simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
        simpa [taintGRegionAbsOf_absId, taintGRegionAbsOf_edgeOutIds] using
          hno01 B₀ hB₀ (by simpa using hb0) (by simpa using hb1)
      · intro B hB
        simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
        simpa [taintGRegionAbsOf_absId, taintGRegionAbsOf_waitsOn, taintGRegionAbsOf_edgeOutIds] using
          hfresh_w B₀ hB₀
      · intro hpc_eq
        simpa [taintGRegionAbsOf_absId, taintGRegionAbsOf_edgeOutIds] using hpc hpc_eq
      · dsimp only at hbody ⊢
        have hkept :
            ((((taintGStateAbsIds ids true Ω_l).removeAbs A₀.absId).removeAbs
                A₁.absId).abs.filter
              (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A_out.absId] =
              (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
                (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A_out.absId] := by
          rw [← taintGStateAbsIds_removeAbs, ← taintGStateAbsIds_removeAbs, taintGStateAbsIds_abs, List.filter_map]
          have hfn : ((fun B => !B.isErased tps θ) ∘ taintGRegionAbsOf ids true) =
              fun B => !B.isErased tps θ := funext fun B => by simp
          rw [hfn, List.map_map]; congr 2; funext B; simp
        simp only [taintGRegionAbsOf_absId]
        rw [substGStateWith_taintGStateAbsIds ids true tps θ hnc hnoImpStatic,
          taintAbsIds_findAbs?, taintAbsIds_findAbs?,
          hkept, substGRegionAbsWith?_taintGRegionAbsOf ids tps θ hnc hnoImpStatic]
        cases h0f : (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₀.absId with
        | none => simp [h0f] at hbody
        | some A₀_c =>
          cases h1f : (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₁.absId with
          | none => simp [h0f, h1f] at hbody
          | some A₁_c =>
            cases hof : substGRegionAbsWith? false (fun _ => 0) tps θ
                ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
                  (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A_out.absId]) A_out with
            | none => simp [h0f, h1f, hof] at hbody
            | some A_c =>
              simp only [h0f, h1f, hof] at hbody
              simp only [Option.map_some]
              have hfinal :
                  (if isParentChild = true then
                    { taintAbsOf ids true A_c with edgeOutTys := (taintAbsOf ids true A₀_c).edgeOutTys }
                  else taintAbsOf ids true A_c) =
                    taintAbsOf ids true (if isParentChild = true then { A_c with edgeOutTys := A₀_c.edgeOutTys } else A_c) := by
                cases isParentChild
                · rfl
                · by_cases hmem : A_c.absId ∈ ids <;> by_cases hmem₀ : A₀_c.absId ∈ ids <;>
                    simp [taintAbsOf, taintAbsNoPureShr, hmem, hmem₀]
              rw [hfinal]
              rcases hbody with ⟨hs, hm, hu, hp, hd, huc, hcb, hcl, hw, hpc2, _⟩
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hf => by cases hf⟩
              · intro ℓ hb hnb; rw [taintAbsOf_containsBorrowShrRes] at hb hnb
                rw [taintAbsOf_absId, taintAbsOf_absId, ← taintAbsIds_removeAbs, ← taintAbsIds_removeAbs,
                  taintAbsIds_containsLoanShr]
                exact hs ℓ hb hnb
              · intro ℓ hl hnl; rw [taintAbsOf_containsLoanMut] at hl hnl
                rw [taintAbsOf_containsLoan, taintAbsOf_absId, taintAbsOf_absId, ← taintAbsIds_removeAbs,
                  ← taintAbsIds_removeAbs, taintAbsIds_freshLoan]
                exact hm ℓ hl hnl
              · intro ℓ hl hb; rw [taintAbsOf_containsLoanMut] at hl ⊢; rw [taintAbsOf_containsBorrowMut] at hb
                exact hu ℓ hl hb
              · simpa using hp
              · intro p hp' q hq'; simpa using hd p (by simpa using hp') q (by simpa using hq')
              · simpa using huc
              · intro ℓ τ R hex hbm
                rcases hex with ⟨C, hC, hpl⟩
                simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
                simpa using hcb ℓ τ R ⟨C₀, hC₀, by simpa using hpl⟩ (by simpa using hbm)
              · intro ℓ τ R hex hlm
                rcases hex with ⟨C, hC, hpb⟩
                simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
                simpa using hcl ℓ τ R ⟨C₀, hC₀, by simpa using hpb⟩ (by simpa using hlm)
              · intro hiw; simpa [taintAbsOf_absId, taintAbsIds_waitsReachable] using hw hiw
              · intro hipc; simpa [taintAbsOf_absId, taintAbsIds_waitsReachable] using hpc2 hipc

private theorem stateRelGen_validForConcrete_taint {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (ids : List LLBCSharp.AbsId)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    (b : Bool) → {Ω₀ Ω₁ : GState} → (d : StateRelGen tps Ω₀ Ω₁) →
      (hok : StateRelGenTaintOk ids b d) →
      d.validForConcrete false (fun _ => 0) tps fnRegs θ →
      (taintStateRelGen ids b d hok).validForConcrete false (fun _ => 0) tps fnRegs θ
  | false, _, _, _, _, hv => by simpa [taintStateRelGen] using hv
  | true, _, _, .refl _, _, _ => trivial
  | true, _, _, .trans h₀₁ h₁₂, hok, hv =>
    ⟨stateRelGen_validForConcrete_taint ids hnc hnoImpStatic true h₀₁ hok.1 hv.1,
     stateRelGen_validForConcrete_taint ids hnc hnoImpStatic true h₁₂ hok.2 hv.2⟩
  | true, _, _, .toSymbolic .., _, _ => trivial
  | true, _, _, .moveValue .., _, _ => trivial
  | true, Ω_l, _, .toAbs (As := As) .., hnin, hv => by
    dsimp only [taintStateRelGen]
    rw [validForConcrete_cast]
    dsimp only [StateRelGen.validForConcrete]
    have hkept :
        ((taintGStateAbsIds ids true Ω_l).abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
          (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      rw [taintGStateAbsIds_abs, List.filter_map]
      have hfn : ((fun B => !B.isErased tps θ) ∘ taintGRegionAbsOf ids true) =
          fun B => !B.isErased tps θ := funext fun B => by simp
      rw [hfn, List.map_map]; congr 1; funext B; simp
    refine ⟨fun A hA B hB => ?_, hv.2.1, hv.2.2.1, ?_⟩
    · simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
      simpa [taintGRegionAbsOf_waitsOn, taintGRegionAbsOf_edgeOutIds] using hv.1 A hA B₀ hB₀
    · rw [hkept]; exact hv.2.2.2
  | true, Ω_l, _, .toAbsSymB .., _, hv => by
    dsimp only [taintStateRelGen]
    rw [validForConcrete_cast]
    refine ⟨fun B hB => ?_, hv.2⟩
    simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
    simpa [taintGRegionAbsOf_waitsOn, taintGRegionAbsOf_edgeOutIds] using hv.1 B₀ hB₀
  | true, _, _, .substSymBAt .., _, _ => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]; intro hf; cases hf
  | true, Ω_l, _, .substLoan .., _, hv => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]
    refine ⟨nofun, nofun, ?_⟩
    rw [substGStateWith_taintGStateAbsIds ids true tps θ hnc hnoImpStatic, taintAbsIds_validSubstLoan]
    exact hv.2.2
  | true, _, _, .reborrowMutBorrow .., _, _ => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]; intro hf; cases hf
  | true, _, _, .absPerm .., _, _ => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]; trivial
  | true, Ω_l, _, .absPermProjs (A := A) .., _, hv => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]
    dsimp only [StateRelGen.validForConcrete]
    rw [taintGRegionAbsOf_absId, substGStateWith_taintGStateAbsIds ids true tps θ hnc hnoImpStatic,
      taintAbsIds_findAbs?]
    intro A_c hfind
    simp only [Option.map_eq_some_iff] at hfind
    rcases hfind with ⟨A₀, hA₀, rfl⟩
    simpa [taintAbsOf_pendingProjLoansData, taintAbsOf_pendingProjBorrowsData] using hv A₀ hA₀
  | true, _, _, .absClearValue .., _, _ => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]; trivial
  | true, _, _, .absTaintNoPureShr (A := A) .., _, _ => by
    dsimp only [taintStateRelGen]
    by_cases hid : A.absId ∈ ids
    · simp only [hid, ↓reduceDIte]; rw [validForConcrete_cast]; trivial
    · simp only [hid, ↓reduceDIte]; rw [validForConcrete_cast]; trivial
  | true, _, _, .dropStaticMut .., _, _ => trivial
  | true, _, _, .dropStaticLoanMut .., _, _ => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]; intro hf; cases hf
  | true, _, _, .dropStaticShr .., _, _ => trivial
  | true, _, _, .dropStaticLoanShr .., _, _ => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]; intro hf; cases hf
  | true, _, _, .clearStaticAbs .., _, _ => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]; trivial
  | true, _, _, .introEmptyAbs .., _, _ => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]; trivial
  | true, _, _, .mergeAbs .., _, hv => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]
    exact mergeConcreteValid_taint ids hnc hnoImpStatic hv
  | true, _, _, .mergeAbsWaits .., _, hv => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]
    exact ⟨mergeConcreteValid_taint ids hnc hnoImpStatic hv.1, by simpa using hv.2⟩
  | true, _, _, .mergeParentChildWaits .., _, hv => by
    dsimp only [taintStateRelGen]; rw [validForConcrete_cast]
    exact ⟨mergeConcreteValid_taint ids hnc hnoImpStatic hv.1, by simpa using hv.2⟩

mutual
private def taintResolvePlaceGen (ids : List LLBCSharp.AbsId) (b : Bool) :
    {Ω : GState} → {k : LLBCSharp.Cap} → {p : GPlace} → {h : GHole} →
      ResolvePlaceGen Ω k p h → ResolvePlaceGen (taintGStateAbsIds ids b Ω) k p h
  | _, _, _, _, .base hdom => .base (by simpa using hdom)
  | _, _, _, _, .projPairFst hp hl =>
    .projPairFst (taintResolvePlaceInGen ids b hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .projPairSnd hp hl hp0 hnt hfst =>
    .projPairSnd (taintResolvePlaceInGen ids b hp)
      (by simpa [taintGStateAbsIds_lookupHole?] using hl) hp0 hnt hfst
  | _, _, _, _, .projSumLeft hp hl =>
    .projSumLeft (taintResolvePlaceInGen ids b hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .projSumRight hp hl =>
    .projSumRight (taintResolvePlaceInGen ids b hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .derefMutBorrow hk hp hl =>
    .derefMutBorrow hk (taintResolvePlaceInGen ids b hp)
      (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .derefSharedBorrow hp hl hln =>
    .derefSharedBorrow (taintResolvePlaceInGen ids b hp)
      (by simpa [taintGStateAbsIds_lookupHole?] using hl)
      (by simpa [taintGStateAbsIds_lookupHole?] using hln)

private def taintResolvePlaceInGen (ids : List LLBCSharp.AbsId) (b : Bool) :
    {Ω : GState} → {k : LLBCSharp.Cap} → {p : GPlace} → {h : GHole} →
      ResolvePlaceInGen Ω k p h → ResolvePlaceInGen (taintGStateAbsIds ids b Ω) k p h
  | _, _, _, _, .sub hp => .sub (taintResolvePlaceGen ids b hp)
  | _, _, _, _, .sharedLoan hp hl =>
    .sharedLoan (taintResolvePlaceInGen ids b hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
end

private def taintReadPlaceGen (ids : List LLBCSharp.AbsId) (b : Bool)
    {Ω : GState} {k : LLBCSharp.Cap} {p : GPlace} {v : GVal} :
    ReadPlaceGen Ω k p v → ReadPlaceGen (taintGStateAbsIds ids b Ω) k p v
  | .mk hnt hres hl hsz =>
    .mk hnt (taintResolvePlaceGen ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hsz

private def taintUpdatePlaceGen (ids : List LLBCSharp.AbsId) (b : Bool)
    {Ω : GState} {p : GPlace} {w v_p : GVal} {Ω' : GState} :
    UpdatePlaceGen Ω p w v_p Ω' → UpdatePlaceGen (taintGStateAbsIds ids b Ω) p w v_p (taintGStateAbsIds ids b Ω')
  | .mk hnt hres hl hov hupd hszp hszw htyp htyw =>
    .mk hnt (taintResolvePlaceGen ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hov
      (by simp [taintGStateAbsIds_updateHole?, hupd]) hszp hszw htyp htyw

private def taintCopyValGen (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} {Ω : GState} :
    {v v' : GVal} → CopyValGen tps Ω v v' → CopyValGen tps (taintGStateAbsIds ids b Ω) v v'
  | _, _, .scalar l => .scalar l
  | _, _, .unit => .unit
  | _, _, .sharedBorrow ℓ τ => .sharedBorrow ℓ τ
  | _, _, .sharedLoan hc => .sharedLoan (taintCopyValGen ids b hc)
  | _, _, .sumLeft hc => .sumLeft (taintCopyValGen ids b hc)
  | _, _, .sumRight hc => .sumRight (taintCopyValGen ids b hc)
  | _, _, .pair h0 h1 hd => .pair (taintCopyValGen ids b h0) (taintCopyValGen ids b h1) hd
  | _, _, .sym hfr hc => .sym (by simpa using hfr) hc

private def taintSharedLoanStepGen (ids : List LLBCSharp.AbsId) (b : Bool) {Ω : GState} {v v' : GVal} {ℓ : LLBC.Loan} :
    SharedLoanStepGen Ω v v' ℓ → SharedLoanStepGen (taintGStateAbsIds ids b Ω) v v' ℓ
  | .reuse heq => .reuse heq
  | .fresh hnot hfr => .fresh hnot (by simpa using hfr)

private def taintEvalOpGen (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} :
    {Ω : GState} → {op : GOperand} → {v : GVal} → {Ω' : GState} →
      EvalOpGen tps Ω op v Ω' → EvalOpGen tps (taintGStateAbsIds ids b Ω) op v (taintGStateAbsIds ids b Ω')
  | _, _, _, _, .move hnt hres hl hv hupd hsz =>
    .move hnt (taintResolvePlaceGen ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (by simp [taintGStateAbsIds_updateHole?, hupd]) hsz
  | _, _, _, _, .copy hr hc => .copy (taintReadPlaceGen ids b hr) (taintCopyValGen ids b hc)
  | _, _, _, _, .const l => .const l
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .sumLeft he => .sumLeft (taintEvalOpGen ids b he)
  | _, _, _, _, .sumRight he => .sumRight (taintEvalOpGen ids b he)
  | _, _, _, _, .pair h0 h1 hd =>
    .pair (taintEvalOpGen ids b h0) (taintEvalOpGen ids b h1) (fun σ hs hno => by
      apply hd σ hs
      intro id w hw; exact hno id w (by simpa using hw))

private def taintEvalRvalGen (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} :
    {Ω : GState} → {rv : GRval} → {v : GVal} → {Ω' : GState} →
      EvalRvalGen tps Ω rv v Ω' → EvalRvalGen tps (taintGStateAbsIds ids b Ω) rv v (taintGStateAbsIds ids b Ω')
  | _, _, _, _, .op he => .op (taintEvalOpGen ids b he)
  | _, _, _, _, .mutBorrow hnt hres hl hv hfr hupd hsz hty =>
    .mutBorrow hnt (taintResolvePlaceGen ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (by simpa using hfr) (by simp [taintGStateAbsIds_updateHole?, hupd]) hsz hty
  | _, _, _, _, .sharedBorrow hnt hres hl hv hs hupd hunq =>
    .sharedBorrow hnt (taintResolvePlaceGen ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (taintSharedLoanStepGen ids b hs) (by simp [taintGStateAbsIds_updateHole?, hupd])
      (by simpa [taintGStateAbsIds_uniqueAbsIn] using hunq)
  | _, _, _, _, .reservedBorrow hnt hres hl hv hs hupd =>
    .reservedBorrow hnt (taintResolvePlaceGen ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (taintSharedLoanStepGen ids b hs) (by simp [taintGStateAbsIds_updateHole?, hupd])
  | _, _, _, _, .unOpNeg he => .unOpNeg (taintEvalOpGen ids b he)
  | _, _, _, _, .unOpNot he => .unOpNot (taintEvalOpGen ids b he)
  | _, _, _, _, .binOpAdd h0 h1 => .binOpAdd (taintEvalOpGen ids b h0) (taintEvalOpGen ids b h1)
  | _, _, _, _, .binOpSub h0 h1 => .binOpSub (taintEvalOpGen ids b h0) (taintEvalOpGen ids b h1)
  | _, _, _, _, .binOpMul h0 h1 => .binOpMul (taintEvalOpGen ids b h0) (taintEvalOpGen ids b h1)
  | _, _, _, _, .binOpLe h0 h1 => .binOpLe (taintEvalOpGen ids b h0) (taintEvalOpGen ids b h1)
  | _, _, _, _, .binOpEq h0 h1 => .binOpEq (taintEvalOpGen ids b h0) (taintEvalOpGen ids b h1)

private def taintEvalArgsGen (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} :
    {Ω : GState} → {os : List GOperand} → {vs : List GVal} → {Ω' : GState} →
      EvalArgsGen tps Ω os vs Ω' → EvalArgsGen tps (taintGStateAbsIds ids b Ω) os vs (taintGStateAbsIds ids b Ω')
  | _, _, _, _, .nil _ => .nil _
  | _, _, _, _, .cons hh ht => .cons (taintEvalOpGen ids b hh) (taintEvalArgsGen ids b ht)

private theorem taintEvalOpGen_moveTyEq (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} :
    {Ω Ω' : GState} → {op : GOperand} → {v : GVal} → (he : EvalOpGen tps Ω op v Ω') →
      he.MoveTyEq → (taintEvalOpGen ids b he).MoveTyEq
  | _, _, _, _, .move .., h => h | _, _, _, _, .copy .., _ => trivial
  | _, _, _, _, .const _, _ => trivial | _, _, _, _, .unit, _ => trivial
  | _, _, _, _, .sumLeft he, h => taintEvalOpGen_moveTyEq ids b he h
  | _, _, _, _, .sumRight he, h => taintEvalOpGen_moveTyEq ids b he h
  | _, _, _, _, .pair h0 h1 _, h => ⟨taintEvalOpGen_moveTyEq ids b h0 h.1, taintEvalOpGen_moveTyEq ids b h1 h.2⟩

private theorem taintEvalRvalGen_moveTyEq (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} :
    {Ω Ω' : GState} → {rv : GRval} → {v : GVal} → (he : EvalRvalGen tps Ω rv v Ω') →
      he.MoveTyEq → (taintEvalRvalGen ids b he).MoveTyEq
  | _, _, _, _, .op he, h => taintEvalOpGen_moveTyEq ids b he h
  | _, _, _, _, .mutBorrow .., _ => trivial | _, _, _, _, .sharedBorrow .., _ => trivial
  | _, _, _, _, .reservedBorrow .., _ => trivial
  | _, _, _, _, .unOpNeg he, h => taintEvalOpGen_moveTyEq ids b he h
  | _, _, _, _, .unOpNot he, h => taintEvalOpGen_moveTyEq ids b he h
  | _, _, _, _, .binOpAdd h0 h1, h => ⟨taintEvalOpGen_moveTyEq ids b h0 h.1, taintEvalOpGen_moveTyEq ids b h1 h.2⟩
  | _, _, _, _, .binOpSub h0 h1, h => ⟨taintEvalOpGen_moveTyEq ids b h0 h.1, taintEvalOpGen_moveTyEq ids b h1 h.2⟩
  | _, _, _, _, .binOpMul h0 h1, h => ⟨taintEvalOpGen_moveTyEq ids b h0 h.1, taintEvalOpGen_moveTyEq ids b h1 h.2⟩
  | _, _, _, _, .binOpLe h0 h1, h => ⟨taintEvalOpGen_moveTyEq ids b h0 h.1, taintEvalOpGen_moveTyEq ids b h1 h.2⟩
  | _, _, _, _, .binOpEq h0 h1, h => ⟨taintEvalOpGen_moveTyEq ids b h0 h.1, taintEvalOpGen_moveTyEq ids b h1 h.2⟩

private theorem taintEvalArgsGen_moveTyEq (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} :
    {Ω Ω' : GState} → {os : List GOperand} → {vs : List GVal} → (he : EvalArgsGen tps Ω os vs Ω') →
      he.MoveTyEq → (taintEvalArgsGen ids b he).MoveTyEq
  | _, _, _, _, .nil _, _ => trivial
  | _, _, _, _, .cons hh ht, h => ⟨taintEvalOpGen_moveTyEq ids b hh h.1, taintEvalArgsGen_moveTyEq ids b ht h.2⟩

private theorem taintGStateAbsIds_noSymB (ids : List LLBCSharp.AbsId) (b : Bool) (σ : LLBCSharp.SymId) {Ω : GState} :
    (taintGStateAbsIds ids b Ω).noSymB σ ↔ Ω.noSymB σ := by
  simp [GState.noSymB, taintGStateAbsIds_lookupIdent?, taintGStateAbsIds_abs]

private theorem taintGStateAbsIds_symSizeMatchesAt (ids : List LLBCSharp.AbsId) (b : Bool) (θ : TySubst)
    (σ : LLBCSharp.SymId) (w : GVal) {Ω : GState} :
    (taintGStateAbsIds ids b Ω).symSizeMatchesAt θ σ w ↔ Ω.symSizeMatchesAt θ σ w := by
  simp [GState.symSizeMatchesAt, taintGStateAbsIds_lookupIdent?, taintGStateAbsIds_abs]

private theorem taintGStateAbsIds_projPartitionOkGen (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (Ω : GState) (inProjs : List GAbsProj) :
    projPartitionOkGen tps (taintGStateAbsIds ids b Ω) inProjs = projPartitionOkGen tps Ω inProjs := by
  cases b
  · rfl
  · simp [projPartitionOkGen, taintGStateAbsIds_true, List.flatMap_map, taintGRegionAbsOf_projs]

private noncomputable def taintWellTypedArgGen (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl}
    {Ω : GState} {regs : List LLBC.RegionVar}
    {allowAny : Bool} {v : GVal} {τ : GTy}
    (hw : WellTypedArgGen tps Ω regs allowAny v τ) :
    WellTypedArgGen tps (taintGStateAbsIds ids b Ω) regs allowAny v τ := by
  induction hw with
  | symbolic hnb hp hsz hty => exact .symbolic hnb hp hsz hty
  | pair _ _ ih0 ih1 => exact .pair ih0 ih1
  | sumLeft _ he ih => exact .sumLeft ih he
  | sumRight _ he ih => exact .sumRight ih he
  | shared hm hnb hl hp hsz hty =>
    exact .shared hm hnb (by simpa [taintGStateAbsIds_lookupHole?] using hl) hp hsz hty
  | mutPlain hm hnb hp hsz hty => exact .mutPlain hm hnb hp hsz hty
  | mutNested hm hb hf hns _ ih => exact .mutNested hm hb hf hns ih
  | symProj hb hf hr he hh hnr hnraw => exact .symProj hb hf hr he hh hnr hnraw
  | @staticShared ℓ τ h_loan A v_shr hnoBor hnr hroot hA hregs hnotImp hnoImpSt hloan hplain hsz hty =>
    have hA_eq : taintGRegionAbsOf ids b A = A :=
      taintGRegionAbsOf_of_containsStatic ids b
        (by rw [hregs]; exact List.contains_iff_mem.mpr List.mem_cons_self)
    exact .staticShared (A := A) hnoBor hnr hroot
      (by simp [taintGStateAbsIds_lookupAbs?, hA, hA_eq]) hregs hnotImp hnoImpSt
      (by simpa [taintGStateAbsIds_lookupHole?] using hloan) hplain hsz hty
  | @staticMut ℓ v₀ τ A hnoBor hnr hA hregs hnotImp hnoImpSt hloan hplain hsz hty =>
    have hA_eq : taintGRegionAbsOf ids b A = A :=
      taintGRegionAbsOf_of_containsStatic ids b
        (by rw [hregs]; exact List.contains_iff_mem.mpr List.mem_cons_self)
    exact .staticMut (A := A) hnoBor hnr
      (by rw [taintGStateAbsIds_abs]; exact List.mem_map.mpr ⟨A, hA, hA_eq⟩)
      hregs hnotImp hnoImpSt hloan hplain hsz hty

private noncomputable def taintWellTypedArgsGen (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl}
    {Ω : GState} {regs : List LLBC.RegionVar} :
    {vs : List GVal} → {τs : List GTy} →
      WellTypedArgsGen tps Ω regs vs τs → WellTypedArgsGen tps (taintGStateAbsIds ids b Ω) regs vs τs
  | _, _, .nil => .nil
  | _, _, .cons hh ht => .cons (taintWellTypedArgGen ids b hh) (taintWellTypedArgsGen ids b ht)

private def taintProjOutputGen (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} {Ω : GState} :
    {τ : GTy} → {v : GVal} → {A : LLBC.RegionVar → List GVal × List GAbsProj} →
    {P M : LLBC.RegionVar → List GAbsProj} →
      ProjOutputGen tps Ω τ v A P M → ProjOutputGen tps (taintGStateAbsIds ids b Ω) τ v A P M
  | _, _, _, _, _, .symbolic hnb hfs => .symbolic hnb (by simpa using hfs)
  | _, _, _, _, _, .pair h0 h1 hd => .pair (taintProjOutputGen ids b h0) (taintProjOutputGen ids b h1) hd
  | _, _, _, _, _, .shared hnb hfs hfl => .shared hnb (by simpa using hfs) (by simpa using hfl)
  | _, _, _, _, _, .mutPlain hnb hfs hfl => .mutPlain hnb (by simpa using hfs) (by simpa using hfl)
  | _, _, _, _, _, .mutNestedTvar htp hnb hr hns hfs hfl =>
    .mutNestedTvar htp hnb hr hns (by simpa using hfs) (by simpa using hfl)
  | _, _, _, _, _, .symProjTvar htp hnb hr hfs => .symProjTvar htp hnb hr (by simpa using hfs)
  | _, _, _, _, _, .symProjAdt hb hr hfs => .symProjAdt hb hr (by simpa using hfs)

private noncomputable def taintGInstSig (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl}
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState} :
    GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω' →
    (b = true → ∀ A ∈ newAbs, A.absId ∉ ids) →
    GInstSig tps sig tyInst regMap (taintGStateAbsIds ids b Ω) argVals retVal newAbs (taintGStateAbsIds ids b Ω')
  | .mk hpt hrt hnd h1 h2 h3 hndA hfr hty hin hout hshr hd hrty hpp hop hself hws hord hnew hΩ'
      hstaticId hnoStaticReg hnoImpStatic hparamShape hretShape, hnin =>
    by
      subst hΩ'
      rw [taintGStateAbsIds_pushAbsList ids b Ω hnin]
      exact .mk hpt hrt hnd h1 h2 h3 hndA (fun id hid => by simpa using hfr id hid)
        (taintWellTypedArgsGen ids b hty) hin (taintProjOutputGen ids b hout)
        (fun v hv ℓ hcb => by obtain ⟨h, w, hl⟩ := hshr v hv ℓ hcb; exact ⟨h, w, by simpa [taintGStateAbsIds_lookupHole?] using hl⟩)
        hd hrty (by simpa [taintGStateAbsIds_projPartitionOkGen] using hpp) hop hself hws hord hnew rfl
        ⟨hstaticId.1, by simpa using hstaticId.2⟩ hnoStaticReg hnoImpStatic hparamShape hretShape

private noncomputable def taintGInstSigPanic (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl}
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {newAbs : List GRegionAbs} {Ω' : GState} :
    GInstSigPanic tps sig tyInst regMap Ω argVals newAbs Ω' →
    (b = true → ∀ A ∈ newAbs, A.absId ∉ ids) →
    GInstSigPanic tps sig tyInst regMap (taintGStateAbsIds ids b Ω) argVals newAbs (taintGStateAbsIds ids b Ω')
  | .mk hpt hrt hnd h1 h2 h3 hndA hfr hty hin hshr hpp hself hws hord hnew hΩ'
      hnoStaticReg hnoImpStatic hparamShape hretShape, hnin =>
    by
      subst hΩ'
      rw [taintGStateAbsIds_pushAbsList ids b Ω hnin]
      exact .mk hpt hrt hnd h1 h2 h3 hndA (fun id hid => by simpa using hfr id hid)
        (taintWellTypedArgsGen ids b hty) hin
        (fun v hv ℓ hcb => by obtain ⟨h, w, hl⟩ := hshr v hv ℓ hcb; exact ⟨h, w, by simpa [taintGStateAbsIds_lookupHole?] using hl⟩)
        (by simpa [taintGStateAbsIds_projPartitionOkGen] using hpp) hself hws hord hnew rfl
        hnoStaticReg hnoImpStatic hparamShape hretShape

private theorem taintAbsIds_updateAbsListMultiKeepNoPureShr
    (ids : List LLBCSharp.AbsId) (b : Bool) (Ω : LLBCSharp.State)
    (targets : List LLBCSharp.SplitPendingTarget) (v_gb : LLBCSharp.Val) (τ_in : LLBCSharp.Ty) :
    taintAbsIds ids b (updateAbsListMultiKeepNoPureShr Ω targets v_gb τ_in) =
      updateAbsListMultiKeepNoPureShr (taintAbsIds ids b Ω) targets v_gb τ_in := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, updateAbsListMultiKeepNoPureShr]
    congr 1
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun A _ => ?_
    simp only [taintAbsOf_absId]
    cases targets.find? (fun t => t.pipeId == A.absId) with
    | none => rfl
    | some t =>
      dsimp only [taintAbsOf, taintAbsNoPureShr]
      split <;> rfl

private theorem splitPendingTaintOk_taintGStateAbsIds
    (ids : List LLBCSharp.AbsId) (b : Bool) (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω₂ : GState) (v_gb : GVal) (targets : List GSplitPendingTarget)
    (h : (b = true → ∀ t ∈ targets, t.pipeId ∈ ids ∧
            ∀ A ∈ (substGState tps θ Ω₂).abs, A.absId = t.pipeId →
              A.regions.contains LLBCSharp.staticRegion = false) ∧
         (b = false → ReorgGen.splitPendingTaintOk tps θ Ω₂ v_gb targets)) :
    ReorgGen.splitPendingTaintOk tps θ (taintGStateAbsIds ids b Ω₂) v_gb targets := by
  cases b
  · simpa [taintGStateAbsIds_false] using h.2 rfl
  · intro A hA tc hfind
    rw [substGState_taintGStateAbsIds ids true tps θ hnc hnoImpStatic, taintAbsIds_abs, List.mem_map] at hA
    rcases hA with ⟨A₀, hA₀, rfl⟩
    have hmem_c : tc ∈ targets.map (substGSplitPendingTarget tps θ) :=
      List.mem_of_find?_eq_some hfind
    have hid_eq : tc.pipeId = (taintAbsOf ids true A₀).absId := by
      simpa [beq_iff_eq] using List.find?_some hfind
    rw [List.mem_map] at hmem_c
    rcases hmem_c with ⟨t, ht, rfl⟩
    have h1 : t.pipeId = A₀.absId := by simpa [substGSplitPendingTarget] using hid_eq
    have ht_spec := h.1 rfl t ht
    have hmem_id : A₀.absId ∈ ids := h1 ▸ ht_spec.1
    have hns_A₀ : A₀.regions.contains LLBCSharp.staticRegion = false := ht_spec.2 A₀ hA₀ h1.symm
    left
    rw [taintAbsOf_noPureShr, hns_A₀, List.contains_iff_mem.mpr hmem_id]; simp

private theorem splitPendingValid_taintGStateAbsIds (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω₂ : GState)
    (h_loan : GHole) (ℓ : LLBC.Loan) (τ_in : GTy) (v_gb : GVal) (targets : List GSplitPendingTarget)
    (h : ReorgGen.splitPendingValid tps θ Ω₂ h_loan ℓ τ_in v_gb targets) :
    ReorgGen.splitPendingValid tps θ (taintGStateAbsIds ids b Ω₂) h_loan ℓ τ_in v_gb targets := by
  rcases h with ⟨hdisj, hbor, hok, hsp, hup, hp, harg, hnp, hnov, hnbm⟩
  refine ⟨hdisj, hbor, hok, hsp, ?_, ?_, harg, ?_, hnov, ?_⟩
  · rw [← taintGStateAbsIds_updateGAbsListMulti,
      substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic, hup,
      substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic,
      taintAbsIds_updateAbsListMultiKeepNoPureShr]
  · intro t ht
    obtain ⟨Ap, hAp, hner, hne, hw⟩ := hp t ht
    have hkept :
        ((Ω₂.abs.map (taintGRegionAbsOf ids b)).filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
          (Ω₂.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      cases b
      · rw [List.filter_map]
        have hfn : ((fun B => !B.isErased tps θ) ∘ taintGRegionAbsOf ids false) =
            fun B => !B.isErased tps θ := funext fun B => by simp
        rw [hfn, List.map_map]; congr 1
      · rw [List.filter_map]
        have hfn : ((fun B => !B.isErased tps θ) ∘ taintGRegionAbsOf ids true) =
            fun B => !B.isErased tps θ := funext fun B => by simp
        rw [hfn, List.map_map]; congr 1; funext B; simp
    exact ⟨taintGRegionAbsOf ids b Ap, by simp [taintGStateAbsIds_lookupAbs?, hAp],
      by simpa using hner, hne, by simpa [taintGStateAbsIds_abs, taintGRegionAbsOf_waitsOn, hkept] using hw⟩
  · intro B hB p hp'
    rw [substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic, taintAbsIds_abs, List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    rw [taintAbsOf_absId, taintAbsOf_projs] at hp'
    exact hnp B₀ hB₀ p hp'
  · intro ℓ_m hℓ B hB p hp'
    rw [substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic, taintAbsIds_abs, List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    exact hnbm ℓ_m hℓ B₀ hB₀ p (by simpa [taintAbsOf_projs] using hp')

private theorem postSplitPendingClearMidState_taintGStateAbsIds (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω₂ : GState)
    (aid : LLBCSharp.AbsId) (pre suf : List GVal) (τ_in : GTy) (v_gb : GVal)
    (targets : List GSplitPendingTarget) :
    postSplitPendingClearMidState tps θ (taintGStateAbsIds ids b Ω₂) aid pre suf τ_in v_gb targets =
      taintAbsIds ids b (postSplitPendingClearMidState tps θ Ω₂ aid pre suf τ_in v_gb targets) := by
  dsimp only [postSplitPendingClearMidState]
  split
  · rw [← taintGStateAbsIds_updateGAbsListMulti,
      substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic]
  · rw [taintGStateAbsIds_updateAbsVals,
      substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic]

private theorem synthPostSplitPendingClearITree_taintGStateAbsIds {E : Effect} {R : Type}
    (ids : List LLBCSharp.AbsId) (b : Bool) (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω : GState) (aid : LLBCSharp.AbsId) (idx : Nat) (h_borrow : GHole)
    (ℓ : LLBC.Loan) (τ_in : GTy) (targets : List GSplitPendingTarget) (k_r : LLBCSharp.ContITree E R) :
    synthPostSplitPendingClearITree tps θ (taintGStateAbsIds ids b Ω) aid idx h_borrow ℓ τ_in targets k_r =
      synthPostSplitPendingClearITree tps θ Ω aid idx h_borrow ℓ τ_in targets k_r := by
  dsimp only [synthPostSplitPendingClearITree]
  rw [substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic]
  split <;> simp

mutual
def SymEvalStmtGenTaintOk {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (ids : List LLBCSharp.AbsId) (b : Bool) :
    {Ω : GState} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg _ he => SymEvalStmtGenTaintOk relHint ids b he
  | _, _, _, .skip _ => True
  | _, _, _, .seq he₀ hc => SymEvalStmtGenTaintOk relHint ids b he₀ ∧ SymEvalContGenTaintOk relHint ids b hc
  | _, _, _, .ifTrue _ he => SymEvalStmtGenTaintOk relHint ids b he
  | _, _, _, .ifFalse _ he => SymEvalStmtGenTaintOk relHint ids b he
  | _, _, _, .ifSymbolic _ _ he₀ he₁ => SymEvalStmtGenTaintOk relHint ids b he₀ ∧ SymEvalStmtGenTaintOk relHint ids b he₁
  | _, _, _, .matchSumLeft _ _ he => SymEvalStmtGenTaintOk relHint ids b he
  | _, _, _, .matchSumRight _ _ he => SymEvalStmtGenTaintOk relHint ids b he
  | _, _, _, .output _ _ => True
  | _, _, _, .assign _ _ _ => True
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .callSymbolic (newAbs := newAbs) .. => b = true → ∀ A ∈ newAbs, A.absId ∉ ids
  | _, _, _, .callSymbolicWithPanic (newAbs := newAbs) (newAbs_panic := newAbs_panic)
      _ _ _ _ _ _ _ _ _ _ _ _ hunw =>
    (b = true → ∀ A ∈ newAbs, A.absId ∉ ids) ∧
    (b = true → ∀ A ∈ newAbs_panic, A.absId ∉ ids) ∧
    SymEvalStmtGenTaintOk relHint ids b hunw
  | _, _, _, .postReorg he _ _ => SymEvalStmtGenTaintOk relHint ids b he
  | _, _, _, .join (S₀ := S₀) (S := S) he hjoin hback =>
    SymEvalStmtGenTaintOk relHint ids b he ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      StateRelGenTaintOk ids b (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      StateRelGenTaintOk ids b (pickRelBack relHint (hback q hq)).2.2.2)
  | _, _, _, .postSplitPendingAndClear he .. => SymEvalStmtGenTaintOk relHint ids b he

def SymEvalContGenTaintOk {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (ids : List LLBCSharp.AbsId) (b : Bool) :
    {S₀ : List (LLBCSharp.Outcome × GState)} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit he₁ hr => SymEvalStmtGenTaintOk relHint ids b he₁ ∧ SymEvalContGenTaintOk relHint ids b hr
  | _, _, _, .consOther _ hr => SymEvalContGenTaintOk relHint ids b hr
end

private theorem map_taint_substGState_eq (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (S : List (LLBCSharp.Outcome × GState)) :
    (S.map fun p => (p.1, substGState tps θ (taintGStateAbsIds ids b p.2))) =
      S.map fun p => (p.1, taintAbsIds ids b (substGState tps θ p.2)) := by
  simp only [List.map_inj_left]
  intro p _; simp [substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic]

private theorem stateRelGenTaintOk_of_false {tps : List TyParamDecl} (ids : List LLBCSharp.AbsId) :
    ∀ {Ω₀ Ω₁ : GState} (d : StateRelGen tps Ω₀ Ω₁), StateRelGenTaintOk ids false d
  | _, _, .refl _ | _, _, .toSymbolic .. | _, _, .moveValue ..
  | _, _, .substSymBAt .. | _, _, .substLoan .. | _, _, .reborrowMutBorrow ..
  | _, _, .absPerm .. | _, _, .absPermProjs .. | _, _, .absClearValue ..
  | _, _, .absTaintNoPureShr ..
  | _, _, .dropStaticMut .. | _, _, .dropStaticLoanMut .. | _, _, .dropStaticShr ..
  | _, _, .dropStaticLoanShr .. | _, _, .clearStaticAbs .. => trivial
  | _, _, .trans h₀₁ h₁₂ => ⟨stateRelGenTaintOk_of_false ids h₀₁, stateRelGenTaintOk_of_false ids h₁₂⟩
  | _, _, .toAbs .. => fun hf => by cases hf
  | _, _, .toAbsSymB .. => fun hf => by cases hf
  | _, _, .introEmptyAbs .. => fun hf => by cases hf
  | _, _, .mergeAbs .. => fun hf => by cases hf
  | _, _, .mergeAbsWaits .. => fun hf => by cases hf
  | _, _, .mergeParentChildWaits .. => fun hf => by cases hf

mutual
theorem symEvalStmtGenTaintOk_of_false {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (ids : List LLBCSharp.AbsId) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S), SymEvalStmtGenTaintOk relHint ids false d
  | _, _, _, .reorg _ he => symEvalStmtGenTaintOk_of_false relHint ids he
  | _, _, _, .skip _ => trivial
  | _, _, _, .seq he₀ hc => ⟨symEvalStmtGenTaintOk_of_false relHint ids he₀, symEvalContGenTaintOk_of_false relHint ids hc⟩
  | _, _, _, .ifTrue _ he => symEvalStmtGenTaintOk_of_false relHint ids he
  | _, _, _, .ifFalse _ he => symEvalStmtGenTaintOk_of_false relHint ids he
  | _, _, _, .ifSymbolic _ _ he₀ he₁ => ⟨symEvalStmtGenTaintOk_of_false relHint ids he₀, symEvalStmtGenTaintOk_of_false relHint ids he₁⟩
  | _, _, _, .matchSumLeft _ _ he => symEvalStmtGenTaintOk_of_false relHint ids he
  | _, _, _, .matchSumRight _ _ he => symEvalStmtGenTaintOk_of_false relHint ids he
  | _, _, _, .output _ _ => trivial | _, _, _, .assign _ _ _ => trivial
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => trivial
  | _, _, _, .callSymbolic .. => Bool.noConfusion
  | _, _, _, .callSymbolicWithPanic _ _ _ _ _ _ _ _ _ _ _ _ hunw =>
    ⟨Bool.noConfusion, Bool.noConfusion, symEvalStmtGenTaintOk_of_false relHint ids hunw⟩
  | _, _, _, .postReorg he _ _ => symEvalStmtGenTaintOk_of_false relHint ids he
  | _, _, _, .join he hjoin hback =>
    ⟨symEvalStmtGenTaintOk_of_false relHint ids he,
     fun _ hi => stateRelGenTaintOk_of_false ids (pickRelBranch relHint (hjoin _ (List.getElem_mem hi))).2.2,
     fun q hq => stateRelGenTaintOk_of_false ids (pickRelBack relHint (hback q hq)).2.2.2⟩
  | _, _, _, .postSplitPendingAndClear he .. => symEvalStmtGenTaintOk_of_false relHint ids he

theorem symEvalContGenTaintOk_of_false {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (ids : List LLBCSharp.AbsId) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S), SymEvalContGenTaintOk relHint ids false c
  | _, _, _, .nil _ => trivial
  | _, _, _, .consUnit he₁ hr => ⟨symEvalStmtGenTaintOk_of_false relHint ids he₁, symEvalContGenTaintOk_of_false relHint ids hr⟩
  | _, _, _, .consOther _ hr => symEvalContGenTaintOk_of_false relHint ids hr
end

private theorem symEvalStmtGen_postSplit_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (ids : List LLBCSharp.AbsId) (b : Bool)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {gprog : GProg} {gexterns : List GFunSig}
    {Ω₀ Ω Ω₁ Ω₂ : GState} {s : GStmt} {r : LLBCSharp.Outcome}
    {aid : LLBCSharp.AbsId} {A : GRegionAbs} {pre suf : List GVal} {h_borrow : GHole}
    {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal} {targets : List GSplitPendingTarget}
    (heval : SymEvalStmtGen tps gprog gexterns Ω₀ s [(r, Ω)])
    (hne : targets ≠ []) (hnd : (targets.map GSplitPendingTarget.pipeId).Nodup)
    (hpipe_ne : ∀ t ∈ targets, t.pipeId ≠ aid)
    (hA : Ω.lookupAbs? aid = some A) (hA_vals : A.vals = pre ++ [.loanMut ℓ τ_in] ++ suf)
    (huniqA : Ω.UniqueAbsAt aid)
    (hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = false) (hnotInAbs : h_borrow.insideAbs = false)
    (hsize : sizeEqBool v_gb.ty τ_in = true) (hty_gb : v_gb.ty.eqUpToRegions τ_in = true)
    (hsplit_ign : (splitPendingByTyGen tps (targets.flatMap GSplitPendingTarget.R_reg) v_gb τ_in).1 = .ignored τ_in)
    (hupd₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.updateHole? (.inAbs aid pre.length .hole) (.ignored τ_in) = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      A_pipe.waitsOn.contains aid = true)
    (hother_pend : ∀ B ∈ Ω₂.abs,
      ∀ p ∈ (match targets.find? (fun t => t.pipeId == B.absId) with
        | some t => t.pre_p ++ t.suf_p | none => B.projs),
        ¬ (p.isPendingProjBorrowsGen = true ∧
          (p.containsLoan ℓ = true ∨
            ∃ t ∈ targets, ∃ p' ∈ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2,
              ∃ ℓ', p'.containsLoan ℓ' = true ∧ p.containsLoan ℓ' = true)))
    (hfree_end : τ_in.hasExplicitBorrowsGen = true ∨
      (v_gb.isSymBGen = true ∧
       ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧
         A_pipe.isImplicit = true ∧
         ∀ r ∈ t.R_reg, r ∈ A_pipe.regions ∧
           ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧ τ_in = .tvar tp.id))
    (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hval_s : ValidTySubst tps fnRegs θ) (her : ErasedAbsEmptyVals tps θ Ω₀)
    (hvalid₁ : symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval)
    (hvalid₂ : (substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingValid tps θ Ω₂ (.inAbs aid pre.length .hole) ℓ τ_in v_gb targets)
    (hsplit_taint : (substGTySym θ τ_in).hasBorrows = true →
      (b = true → ∀ t ∈ targets, t.pipeId ∈ ids ∧
        ∀ A ∈ (substGState tps θ Ω₂).abs, A.absId = t.pipeId →
          A.regions.contains LLBCSharp.staticRegion = false) ∧
      (b = false → ReorgGen.splitPendingTaintOk tps θ Ω₂ v_gb targets))
    (k_r : LLBCSharp.ContITree E R)
    (heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv (taintAbsIds ids b (substGState tps θ Ω₀))
      (substGStmtSym θ s)
      [(r, taintAbsIds ids b (substGState tps θ Ω))]
      [synthPostSplitPendingClearITree tps θ Ω aid pre.length h_borrow ℓ τ_in targets k_r]
      (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval
        [synthPostSplitPendingClearITree tps θ Ω aid pre.length h_borrow ℓ τ_in targets k_r])) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (taintAbsIds ids b (substGState tps θ Ω₀))
      (substGStmtSym θ s)
      [(r, taintAbsIds ids b (substGState tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf))))]
      [k_r]
      (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval
        [synthPostSplitPendingClearITree tps θ Ω aid pre.length h_borrow ℓ τ_in targets k_r]) := by
  have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval_s.not_containsStatic htp
  have her_mid := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval_s himp himp_none
    himp_uniq htp_uniq heval her hvalid₁ _ List.mem_cons_self
  have hpsp := postSplitPendingAndClear_subst_itree himp_uniq hnc
    (taintGStateAbsIds_erasedAbsEmptyVals ids b her_mid) hne hnd hpipe_ne
    (A := taintGRegionAbsOf ids b A)
    (by simp [taintGStateAbsIds_lookupAbs?, hA])
    (by dsimp only [taintGRegionAbsOf]; split <;> exact hA_vals)
    (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniqA)
    (by simp [taintGStateAbsIds_lookupHole?, hbor]) hnotInBor hnotInAbs hsize hty_gb hsplit_ign
    (Ω₁ := taintGStateAbsIds ids b Ω₁) (by simp only [taintGStateAbsIds_updateHole?, hupd₁, Option.map_some])
    (Ω₂ := taintGStateAbsIds ids b Ω₂) (by simp only [taintGStateAbsIds_updateHole?, hupd₂, Option.map_some])
    (fun t ht => by
      obtain ⟨Ap, hl, hu, hp, hw⟩ := hpipes t ht
      exact ⟨taintGRegionAbsOf ids b Ap, by simp [taintGStateAbsIds_lookupAbs?, hl],
        by simpa [taintGStateAbsIds_uniqueAbsAt] using hu,
        by simpa [taintGRegionAbsOf_projs] using hp,
        by simpa [taintGRegionAbsOf_waitsOn] using hw⟩)
    (fun B hB p hp' => by
      simp only [taintGStateAbsIds_abs, List.mem_map] at hB
      rcases hB with ⟨B₀, hB₀, rfl⟩
      rw [taintGRegionAbsOf_absId, taintGRegionAbsOf_projs] at hp'
      exact hother_pend B₀ hB₀ p hp')
    (by
      rcases hfree_end with hx | ⟨hsb, hf⟩
      · exact Or.inl hx
      · refine Or.inr ⟨hsb, fun t ht => ?_⟩
        obtain ⟨Ap, hl, hi, hr⟩ := hf t ht
        exact ⟨taintGRegionAbsOf ids b Ap, by simp [taintGStateAbsIds_lookupAbs?, hl],
          by simpa [taintGRegionAbsOf_isImplicit] using hi,
          by simpa [taintGRegionAbsOf_regions] using hr⟩)
    (by simpa using hnotStatic)
    (fun hb => splitPendingValid_taintGStateAbsIds ids b tps θ hnc hnoImpStatic Ω₂ _ ℓ τ_in v_gb targets (hvalid₂ hb))
    (fun hb => splitPendingTaintOk_taintGStateAbsIds ids b tps θ hnc hnoImpStatic Ω₂ v_gb targets (hsplit_taint hb)) k_r
  dsimp only at hpsp
  rw [postSplitPendingClearMidState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic,
    synthPostSplitPendingClearITree_taintGStateAbsIds ids b tps θ hnc hnoImpStatic,
    ← taintGStateAbsIds_updateGAbsListMulti, taintGStateAbsIds_updateAbsVals,
    substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic,
    substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic] at hpsp
  have heval_mid : LLBCSharp.SymEvalStmtITree prog fnEnv (taintAbsIds ids b (substGState tps θ Ω₀))
      (substGStmtSym θ s)
      [(r, taintAbsIds ids b (postSplitPendingClearMidState tps θ Ω₂ aid pre suf τ_in v_gb targets))]
      [k_r]
      (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval
        [synthPostSplitPendingClearITree tps θ Ω aid pre.length h_borrow ℓ τ_in targets k_r]) := by
    refine LLBCSharp.SymEvalStmtITree.postReorg heval_c rfl rfl ?_ ?_
    · intro i hi; have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi); subst hi0
      exact ⟨0, Nat.zero_lt_one, rfl, hpsp.1⟩
    · intro r' Ω' hm; rw [List.mem_singleton] at hm; injection hm with hr' hΩ'; subst hr' hΩ'
      exact ⟨taintAbsIds ids b (substGState tps θ Ω), k_r, _, List.mem_singleton.mpr rfl, hpsp.1⟩
  refine LLBCSharp.SymEvalStmtITree.join heval_mid rfl rfl ?_ ?_
  · intro i hi; have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi); subst hi0
    exact ⟨0, Nat.zero_lt_one, rfl, hpsp.2⟩
  · intro r' Ω' hm; rw [List.mem_singleton] at hm; injection hm with hr' hΩ'; subst hr' hΩ'
    exact ⟨taintAbsIds ids b (postSplitPendingClearMidState tps θ Ω₂ aid pre suf τ_in v_gb targets),
      k_r, k_r, List.mem_singleton.mpr rfl, hpsp.2⟩

private theorem symEvalStmtGen_postReorg_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (ids : List LLBCSharp.AbsId) (b : Bool)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {gprog : GProg} {gexterns : List GFunSig}
    {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
    (heval : SymEvalStmtGen tps gprog gexterns Ω s S₀)
    (hreorg : ∀ p ∈ S₀, ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    (hback : ∀ q ∈ S, ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    (ks : List (LLBCSharp.ContITree E R)) (hlen : ks.length = S.length)
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hval₁ : symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval)
    (hval_reorg : ∀ (i : Nat) (hi : i < S₀.length),
      let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))
      w.2.2.noSplitPending ∧ w.2.2.shrReleasesOk tps θ)
    (hval_back : ∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      let w := pickReorgBack reorgHint (hback q hq)
      w.2.2.2.noSplitPending ∧ w.2.2.2.shrReleasesOk tps θ)
    (K₀ : List (LLBCSharp.ContITree E R))
    (hK₀ : K₀ = (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenCont tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))
    (heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv (taintAbsIds ids b (substGState tps θ Ω))
      (substGStmtSym θ s) (S₀.map fun p => (p.1, taintAbsIds ids b (substGState tps θ p.2))) K₀
      (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K₀)) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (taintAbsIds ids b (substGState tps θ Ω))
      (substGStmtSym θ s) (S.map fun p => (p.1, taintAbsIds ids b (substGState tps θ p.2))) ks
      (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K₀) := by
  have hlen₀ : S₀.length = K₀.length := by simp [hK₀]
  refine LLBCSharp.SymEvalStmtITree.postReorg heval_c (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
  · intro i hi
    have hi₀ : i < S₀.length := by simpa using hi
    let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi₀) (List.getElem_mem hi₀))
    have hw_lt : w.1.1 < S.length := w.1.2
    have hw_v := hval_reorg i hi₀
    have her_i := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
      himp_uniq htp_uniq heval her hval₁ (S₀[i]'hi₀) (List.getElem_mem hi₀)
    have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
    have hget_K₀ : K₀[i]'(by omega) = lowerReorgGenCont tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
      subst hK₀; rw [List.getElem_map, List.getElem_finRange]
      exact congrArg (lowerReorgGenCont tps θ w.2.2) hget_ks
    have hre := taintAbsIds_reorgITreeM ids b
      (reorgGen_subst_itree_comp hval w.2.2 her_i hw_v.1 hw_v.2 (ks[w.1.1]'(by omega)))
    refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
    simpa [hget_K₀] using hre
  · intro r Ω₁_c hr_mem
    simp only [List.mem_map] at hr_mem
    rcases hr_mem with ⟨⟨r', Ω₁⟩, hmem₁, hEq⟩; cases hEq
    let w := pickReorgBack reorgHint (hback (r', Ω₁) hmem₁)
    have hw_v := hval_back (r', Ω₁) hmem₁
    have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
    have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
    have her_p := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
      himp_uniq htp_uniq heval her hval₁ w.1 w.2.1.down
    have hre := taintAbsIds_reorgITreeM ids b
      (reorgGen_subst_itree_comp (E := E) (R := R) hval w.2.2.2 her_p hw_v.1 hw_v.2 (fun _ => ITree.ub))
    exact ⟨taintAbsIds ids b (substGState tps θ w.1.2), _, _,
      List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hre⟩

private theorem symEvalStmtGen_join_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (ids : List LLBCSharp.AbsId) (b : Bool)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {gprog : GProg} {gexterns : List GFunSig}
    {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
    (heval : SymEvalStmtGen tps gprog gexterns Ω s S₀)
    (hjoin : ∀ p ∈ S₀, ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (hback : ∀ q ∈ S, ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (ks : List (LLBCSharp.ContITree E R)) (hlen : ks.length = S.length)
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hval₁ : symEvalStmtGen_valid reorgHint relHint prog fnRegs θ heval)
    (hval_j : ∀ (i : Nat) (hi : i < S₀.length),
      (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2.validForConcrete false (fun _ => 0) tps fnRegs θ)
    (hval_b : ∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      (pickRelBack relHint (hback q hq)).2.2.2.validForConcrete false (fun _ => 0) tps fnRegs θ)
    (hok_j : ∀ (i : Nat) (hi : i < S₀.length),
      StateRelGenTaintOk ids b (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2)
    (hok_b : ∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      StateRelGenTaintOk ids b (pickRelBack relHint (hback q hq)).2.2.2)
    (K₀ : List (LLBCSharp.ContITree E R))
    (hK₀ : K₀ = (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITree false (fun _ => 0) tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))
    (heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv (taintAbsIds ids b (substGState tps θ Ω))
      (substGStmtSym θ s) (S₀.map fun p => (p.1, taintAbsIds ids b (substGState tps θ p.2))) K₀
      (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K₀)) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (taintAbsIds ids b (substGState tps θ Ω))
      (substGStmtSym θ s) (S.map fun p => (p.1, taintAbsIds ids b (substGState tps θ p.2))) ks
      (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K₀) := by
  have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval.not_containsStatic htp
  have hlen₀ : S₀.length = K₀.length := by simp [hK₀]
  refine LLBCSharp.SymEvalStmtITree.join heval_c (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
  · intro i hi
    have hi₀ : i < S₀.length := by simpa using hi
    let w := pickRelBranch relHint (hjoin (S₀[i]'hi₀) (List.getElem_mem hi₀))
    have hw_lt : w.1.1 < S.length := w.1.2
    have her_i := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
      himp_uniq htp_uniq heval her hval₁ (S₀[i]'hi₀) (List.getElem_mem hi₀)
    have hsr := stateRelGen_subst hval himp_uniq
      (fun keptIds v' As' hta hexp hdist => toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
      (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr => mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
      (taintStateRelGen ids b w.2.2 (hok_j i hi₀))
      (taintGStateAbsIds_erasedAbsEmptyVals ids b her_i)
      (stateRelGen_validForConcrete_taint ids hnc hnoImpStatic b w.2.2 (hok_j i hi₀) (hval_j i hi₀))
      (ks[w.1.1]'(by omega))
    rw [synthStateRelGenITree_taint ids hnc hnoImpStatic,
      substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic,
      substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic] at hsr
    have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
    have hget_K₀ : K₀[i]'(by omega) =
        synthStateRelGenITree false (fun _ => 0) tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
      subst hK₀; rw [List.getElem_map, List.getElem_finRange]
      exact congrArg (synthStateRelGenITree false (fun _ => 0) tps θ w.2.2) hget_ks
    refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
    simpa [hget_K₀] using hsr
  · intro r Ω₁_c hr_mem
    simp only [List.mem_map] at hr_mem
    rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩; cases hEq
    let w := pickRelBack relHint (hback (r', Ω₁) hq_mem)
    have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
    have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
    have her_p := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none
      himp_uniq htp_uniq heval her hval₁ w.1 w.2.1.down
    have hsr := stateRelGen_subst hval himp_uniq
      (fun keptIds v' As' hta hexp hdist => toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
      (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr => mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
      (taintStateRelGen ids b w.2.2.2 (hok_b (r', Ω₁) hq_mem))
      (taintGStateAbsIds_erasedAbsEmptyVals ids b her_p)
      (stateRelGen_validForConcrete_taint ids hnc hnoImpStatic b w.2.2.2 (hok_b (r', Ω₁) hq_mem) (hval_b (r', Ω₁) hq_mem))
      (fun _ => (ITree.ub : ITree (BaseE ⊕ₑ E) R))
    rw [synthStateRelGenITree_taint ids hnc hnoImpStatic,
      substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic,
      substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic] at hsr
    exact ⟨taintAbsIds ids b (substGState tps θ w.1.2), _, _,
      List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hsr⟩

private theorem symEvalStmtGen_ifSym_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (ids : List LLBCSharp.AbsId) (b : Bool)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω Ω' : GState} {op : GOperand} {v : GVal} {σ : LLBCSharp.SymId} {s₀ s₁ : GStmt}
    {S₀ S₁ : List (LLBCSharp.Outcome × GState)}
    (hcond : EvalOpGen tps Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    (hmt : hcond.MoveTyEq) (hnb : Ω'.noSymB σ)
    (hsz₀ : Ω'.symSizeMatchesAt θ σ (.lit (.bool true)))
    (hsz₁ : Ω'.symSizeMatchesAt θ σ (.lit (.bool false)))
    (her : ErasedAbsEmptyVals tps θ Ω)
    (ks : List (LLBCSharp.ContITree E R)) (_hlen : ks.length = (S₀ ++ S₁).length)
    {k₀ k₁ : LLBCSharp.ContITree E R}
    (he₀ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds ids b (substGState tps θ (Ω'.substSym σ (.lit (.bool true)))))
      (substGStmtSym θ s₀) (S₀.map fun p => (p.1, taintAbsIds ids b (substGState tps θ p.2)))
      (ks.take S₀.length) k₀)
    (he₁ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds ids b (substGState tps θ (Ω'.substSym σ (.lit (.bool false)))))
      (substGStmtSym θ s₁) (S₁.map fun p => (p.1, taintAbsIds ids b (substGState tps θ p.2)))
      (ks.drop S₀.length) k₁) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (taintAbsIds ids b (substGState tps θ Ω))
      (substGStmtSym θ (.ite op s₀ s₁))
      ((S₀ ++ S₁).map fun p => (p.1, taintAbsIds ids b (substGState tps θ p.2))) ks
      (fun ρ => ITree.bind (LLBCSharp.translateOperandITree (substGState tps θ Ω) (substGOperandSym θ op) ρ) fun
        | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) := by
  have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval.not_containsStatic htp
  have her_t := taintGStateAbsIds_erasedAbsEmptyVals ids b her
  let hcond_t := taintEvalOpGen ids b hcond
  have htys := evalOpGen_envTypesPreserved tps θ hcond_t her_t (taintEvalOpGen_moveTyEq ids b hcond hmt)
  have hif := symEvalStmtGen_ifSymbolic_lower hval her_t hcond_t hsym
    ((taintGStateAbsIds_noSymB ids b σ).mpr hnb)
    ((taintGStateAbsIds_symSizeMatchesAt ids b θ σ _).mpr hsz₀)
    ((taintGStateAbsIds_symSizeMatchesAt ids b θ σ _).mpr hsz₁) htys
    (by rw [← taintGStateAbsIds_substSym, substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic]; exact he₀)
    (by rw [← taintGStateAbsIds_substSym, substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic]; exact he₁)
  rw [List.take_append_drop, ← List.map_append, substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic,
    taintAbsIds_translateOperandITree] at hif
  exact hif

mutual
theorem symEvalStmtGen_subst_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (ids : List LLBCSharp.AbsId) (b : Bool)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length → ErasedAbsEmptyVals tps θ Ω →
      symEvalStmtGen_valid reorgHint relHint prog fnRegs θ d →
      SymEvalStmtGenTaintOk relHint ids b d →
      SymEvalStmtGenSplitTaintOk θ ids b d →
      LLBCSharp.SymEvalStmtITree prog fnEnv (taintAbsIds ids b (substGState tps θ Ω))
        (substGStmtSym θ s) (S.map fun p => (p.1, taintAbsIds ids b (substGState tps θ p.2))) ks
        (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ d ks)
  | _, _, _, .reorg hreorg heval, ks, hlen, her, hvalid, hok, hst => by
    have her₁ := reorgGen_erasedAbsEmptyVals_of_noSplit tps θ hreorg her hvalid.1
    have heval_c := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic heval ks hlen her₁ hvalid.2.2 hok hst
    exact LLBCSharp.SymEvalStmtITree.reorg
      (taintAbsIds_reorgITreeM ids b (reorgGen_subst_itree_comp hval hreorg her hvalid.1 hvalid.2.1 _)) heval_c
  | Ω, _, _, .skip _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.skip _ (ks.headD (fun _ => ITree.ub))
  | _, _, _, .seq heval₀ hcont, ks, hlen, her, hvalid, hok, hst => by
    have hcont_c := symEvalContGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic hcont ks hlen
      (symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq heval₀ her hvalid.1)
      hvalid.2 hok.2 hst.2
    have heval_c := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic heval₀ (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ hcont ks)
      hcont_c.1 her hvalid.1 hok.1 hst.1
    exact LLBCSharp.SymEvalStmtITree.seq heval_c hcont_c.2
  | Ω, _, _, .ifTrue hcond heval, ks, hlen, her, hvalid, hok, hst => by
    have ht := taintGStateAbsIds_erasedAbsEmptyVals ids b her
    let hc := taintEvalOpGen ids b hcond
    have htys := evalOpGen_envTypesPreserved tps θ hc ht (taintEvalOpGen_moveTyEq ids b hcond hvalid.1)
    have he_c := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic heval ks hlen (evalOpGen_erasedAbsEmptyVals tps θ her hcond) hvalid.2 hok hst
    rw [← substGState_taintGStateAbsIds ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic,
      ← map_taint_substGState_eq ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_ifTrue_lower hval ht hc htys he_c
  | Ω, _, _, .ifFalse hcond heval, ks, hlen, her, hvalid, hok, hst => by
    have ht := taintGStateAbsIds_erasedAbsEmptyVals ids b her
    let hc := taintEvalOpGen ids b hcond
    have htys := evalOpGen_envTypesPreserved tps θ hc ht (taintEvalOpGen_moveTyEq ids b hcond hvalid.1)
    have he_c := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic heval ks hlen (evalOpGen_erasedAbsEmptyVals tps θ her hcond) hvalid.2 hok hst
    rw [← substGState_taintGStateAbsIds ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic,
      ← map_taint_substGState_eq ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_ifFalse_lower hval ht hc htys he_c
  | _, _, _, .ifSymbolic (S₀ := S₀) (S₁ := S₁) hcond hsym he₀ he₁, ks, hlen, her, hvalid, hok, hst => by
    simp only [List.length_append] at hlen
    have h0 := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic he₀ (ks.take S₀.length) (List.length_take_of_le (by omega))
      (erasedAbsEmptyVals_substSym tps θ _ _ _ (evalOpGen_erasedAbsEmptyVals tps θ her hcond))
      hvalid.2.2.2.2.1 hok.1 hst.1
    have h1 := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic he₁ (ks.drop S₀.length) (by rw [List.length_drop]; omega)
      (erasedAbsEmptyVals_substSym tps θ _ _ _ (evalOpGen_erasedAbsEmptyVals tps θ her hcond))
      hvalid.2.2.2.2.2 hok.2 hst.2
    exact symEvalStmtGen_ifSym_tainted ids b prog fnEnv θ hval hnoImpStatic hcond hsym hvalid.1 hvalid.2.1
      hvalid.2.2.1 hvalid.2.2.2.1 her ks (by simpa using hlen) h0 h1
  | Ω, _, _, .matchSumLeft hr hl he, ks, hlen, her, hvalid, hok, hst => by
    have he_c := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic he ks hlen her hvalid hok hst
    rw [← substGState_taintGStateAbsIds ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic,
      ← map_taint_substGState_eq ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_matchSumLeft_lower tps θ (taintGStateAbsIds_erasedAbsEmptyVals ids b her)
      (taintReadPlaceGen ids b hr) hl he_c
  | Ω, _, _, .matchSumRight hr hrg he, ks, hlen, her, hvalid, hok, hst => by
    have he_c := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic he ks hlen her hvalid hok hst
    rw [← substGState_taintGStateAbsIds ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic,
      ← map_taint_substGState_eq ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_matchSumRight_lower tps θ (taintGStateAbsIds_erasedAbsEmptyVals ids b her)
      (taintReadPlaceGen ids b hr) hrg he_c
  | Ω, _, _, .output hr hc, ks, hlen, her, _, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen, List.map_singleton,
      ← substGState_taintGStateAbsIds ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic]
    exact symEvalStmtGen_output_lower hval (taintGStateAbsIds_erasedAbsEmptyVals ids b her)
      (taintReadPlaceGen ids b hr) (taintCopyValGen ids b hc) (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .assign hrv hupd hfr, ks, hlen, her, hvalid, _, _ => by
    have ht := taintGStateAbsIds_erasedAbsEmptyVals ids b her
    let hr := taintEvalRvalGen ids b hrv
    have htys := evalRvalGen_envTypesPreserved tps θ hr ht (taintEvalRvalGen_moveTyEq ids b hrv hvalid)
    have ha := symEvalStmtGen_assign_lower (prog := prog) (fnEnv := fnEnv) hval ht hr
      (taintUpdatePlaceGen ids b hupd)
      (by simpa [taintGStateAbsIds_lookupIdent?] using hfr) htys (ks.headD (fun _ => ITree.ub))
    rw [substGState_taintGStateAbsIds ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic,
      taintAbsIds_applyAssignITree, ← taintGStateAbsIds_setIdent,
      substGState_taintGStateAbsIds ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic] at ha
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen, List.map_singleton]
    exact ha
  | _, _, _, .ret _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.ret _ (ks.headD (fun _ => ITree.ub))
  | _, _, _, .panic _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.panic _ (ks.headD (fun _ => ITree.ub))
  | _, _, _, .abort _, ks, hlen, _, _, _, _ => by
    cases ks with
    | nil => exact LLBCSharp.SymEvalStmtITree.abort _
    | cons _ _ => simp at hlen
  | _, _, _, .brk _ i, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.brk _ i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .cont _ i, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.cont _ i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .callSymbolic (onUnwind := onUnwind) _ _ _ _ _ _ _ hargs hinst hupd hfresh _, ks, hlen, her, hvalid, hok, _ => by
    obtain ⟨hmt, hft', htvar_ns, fd, hfd, hfd_regs, hfd_params, hfd_retTy, hfd_outlives, hfd_pure,
      hreg_disj, hp_nv, hp_nt, hp_sh, hp_exp, hp_regs, hr_sh, hr_exp, hr_regs, htvar_er,
      habs_sc, hfreshEdges, hni⟩ := hvalid
    have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
      intro tp htp; cases hnb : tp.noBorrows
      · exact hft' tp htp hnb
      · obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
        simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
    have ht := taintGStateAbsIds_erasedAbsEmptyVals ids b her
    let ha := taintEvalArgsGen ids b hargs
    have htys := evalArgsGen_envTypesPreserved tps θ ha ht (taintEvalArgsGen_moveTyEq ids b hargs hmt)
    have hcall := symEvalStmtGen_callSymbolic_lower (fnEnv := fnEnv) (onUnwind := onUnwind)
      hval himp himp_none himp_uniq htp_uniq
      htp_nodup hft htvar_ns ht hfd hfd_regs hfd_params hfd_retTy hfd_outlives hfd_pure
      ha htys (taintGInstSig ids b hinst hok) (taintUpdatePlaceGen ids b hupd)
      (by simpa [taintGStateAbsIds_lookupIdent?] using hfresh) hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs
      hr_sh hr_exp hr_regs htvar_er
      (fun A hA => by simp only [taintGStateAbsIds_abs, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩; simpa using habs_sc A₀ hA₀)
      (fun A hA id hid => by simp only [taintGStateAbsIds_abs, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩; simpa using hfreshEdges A₀ hA₀ id (by simpa using hid))
      hni (ks.headD (fun _ => ITree.ub))
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen, List.map_singleton]
    dsimp only [synthSymEvalStmtGenITree]; rw [hfd]
    dsimp only at hcall
    rw [substGState_taintGStateAbsIds ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic,
      taintAbsIds_applyCallSymbolicITree, ← taintGStateAbsIds_setIdent,
      substGState_taintGStateAbsIds ids b tps θ (fun _ htp => hval.not_containsStatic htp) hnoImpStatic] at hcall
    exact hcall.1
  | _, _, _, .callSymbolicWithPanic (Ω_panic_abs := Ω_panic_abs)
      _ _ _ _ _ _ _ hargs hinst hupd hfresh hinst_panic hunw,
      ks, hlen, her, hvalid, hok, hst => by
    cases ks with
    | nil => simp at hlen
    | cons k_ok K_unw =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨⟨hmt, hft', htvar_ns, fd, hfd, hfd_regs, hfd_params, hfd_retTy, hfd_outlives, hfd_pure,
        hreg_disj, hp_nv, hp_nt, hp_sh, hp_exp, hp_regs, hr_sh, hr_exp, hr_regs, htvar_er,
        habs_sc, hfreshEdges, hni⟩, hv_unw⟩ := hvalid
      have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
        intro tp htp; cases hnb : tp.noBorrows
        · exact hft' tp htp hnb
        · obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
          simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
      have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
        fun _ htp => hval.not_containsStatic htp
      have ht := taintGStateAbsIds_erasedAbsEmptyVals ids b her
      let ha := taintEvalArgsGen ids b hargs
      have htys := evalArgsGen_envTypesPreserved tps θ ha ht (taintEvalArgsGen_moveTyEq ids b hargs hmt)
      have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
      have her_panic := SubstPanicCore.gInstSigPanic_erasedAbsEmptyVals hinst_panic her_n hp_exp
      have hunw_c := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
        himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic hunw K_unw hlen her_panic hv_unw hok.2.2 hst
      rw [← substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic Ω_panic_abs] at hunw_c
      have hcall := symEvalStmtGen_callSymbolicWithPanic_lower (fnEnv := fnEnv) (k_ok := k_ok)
        hval himp himp_none himp_uniq htp_uniq htp_nodup hft htvar_ns ht hfd hfd_regs hfd_params
        hfd_retTy hfd_outlives hfd_pure ha htys (taintGInstSig ids b hinst hok.1)
        (taintUpdatePlaceGen ids b hupd) (by simpa [taintGStateAbsIds_lookupIdent?] using hfresh)
        (taintGInstSigPanic ids b hinst_panic hok.2.1)
        hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs hr_sh hr_exp hr_regs htvar_er
        (fun A hA => by simp only [taintGStateAbsIds_abs, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩; simpa using habs_sc A₀ hA₀)
        (fun A hA id hid => by simp only [taintGStateAbsIds_abs, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩; simpa using hfreshEdges A₀ hA₀ id (by simpa using hid))
        hni hunw_c
      dsimp only [synthSymEvalStmtGenITree, List.headD_cons, List.drop_succ_cons, List.drop_zero]
      rw [hfd]
      dsimp only at hcall
      rw [substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic,
        taintAbsIds_applyCallSymbolicWithPanicITree, ← taintGStateAbsIds_setIdent,
        substGState_taintGStateAbsIds ids b tps θ hnc hnoImpStatic] at hcall
      exact hcall
  | _, _, _, .postReorg (S₀ := S₀) heval hreorg hback, ks, hlen, her, hvalid, hok, hst => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenCont tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have he_c := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic heval K₀ (by simp [K₀]) her hvalid.1 hok hst
    exact symEvalStmtGen_postReorg_tainted ids b reorgHint relHint prog fnEnv θ hval himp himp_none
      himp_uniq htp_uniq heval hreorg hback ks hlen her hvalid.1 hvalid.2.1 hvalid.2.2 K₀ rfl he_c
  | _, _, _, .join (S₀ := S₀) heval hjoin hback, ks, hlen, her, hvalid, hok, hst => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITree false (fun _ => 0) tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have he_c := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic heval K₀ (by simp [K₀]) her hvalid.1 hok.1 hst
    exact symEvalStmtGen_join_tainted ids b reorgHint relHint prog fnEnv θ hval himp himp_none
      himp_fn himp_uniq htp_uniq hnoImpStatic heval hjoin hback ks hlen her hvalid.1 hvalid.2.1 hvalid.2.2
      hok.2.1 hok.2.2 K₀ rfl he_c
  | _, _, _, .postSplitPendingAndClear (Ω := Ω) (aid := aid) (pre := pre) (h_borrow := h_borrow)
      (ℓ := ℓ) (τ_in := τ_in) (targets := targets) heval hne hnd _ hpipe_ne hA hA_vals huniqA
      hbor hnotInBor hnotInAbs _ _ _ hsize hty_gb hsplit_ign hupd₁ hupd₂ hpipes hother_pend
      hfree_end hnotStatic, ks, hlen, her, hvalid, hok, hst => by
    let k_r := ks.headD (fun _ => ITree.ub)
    let k_mid := synthPostSplitPendingClearITree tps θ Ω aid pre.length h_borrow ℓ τ_in targets k_r
    have he_c := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic heval [k_mid] rfl her hvalid.1 hok hst.1
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_postSplit_tainted ids b reorgHint relHint prog fnEnv θ himp himp_none himp_uniq
      htp_uniq heval hne hnd hpipe_ne hA hA_vals huniqA hbor hnotInBor hnotInAbs hsize hty_gb hsplit_ign
      hupd₁ hupd₂ hpipes hother_pend hfree_end hnotStatic hnoImpStatic hval her hvalid.1 hvalid.2 hst.2 k_r he_c

theorem symEvalContGen_subst_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (ids : List LLBCSharp.AbsId) (b : Bool)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length → (∀ p ∈ S₀, ErasedAbsEmptyVals tps θ p.2) →
      symEvalContGen_valid reorgHint relHint prog fnRegs θ c → SymEvalContGenTaintOk relHint ids b c →
      SymEvalContGenSplitTaintOk θ ids b c →
      (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ c ks).length = S₀.length ∧
      LLBCSharp.SymEvalContITree prog fnEnv
        (S₀.map fun p => (p.1, taintAbsIds ids b (substGState tps θ p.2)))
        (substGStmtSym θ s)
        (S.map fun p => (p.1, taintAbsIds ids b (substGState tps θ p.2))) ks
        (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ c ks)
  | _, _, _, .nil s₁, ks, hlen, _, _, _, _ => by
    cases ks with | nil => exact ⟨rfl, .nil _⟩ | cons _ _ => simp at hlen
  | _, _, _, .consUnit (S₁ := S₁) (S := S_rest) heval₁ hrest, ks, hlen, her₀, hvalid, hok, hst => by
    simp only [List.length_append] at hlen
    have he₁ := symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic heval₁ (ks.take S₁.length) (List.length_take_of_le (by omega))
      (her₀ _ List.mem_cons_self) hvalid.1 hok.1 hst.1
    have hcr := symEvalContGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
      himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic hrest (ks.drop S₁.length) (by rw [List.length_drop]; omega)
      (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid.2 hok.2 hst.2
    refine ⟨by simp [synthSymEvalContGenITree, hcr.1], ?_⟩
    have hc := LLBCSharp.SymEvalContITree.consUnit he₁ hcr.2
    rw [List.take_append_drop, ← List.map_append] at hc; exact hc
  | _, _, _, .consOther hne hrest, ks, hlen, her₀, hvalid, hok, hst => by
    cases ks with
    | nil => simp at hlen
    | cons k k_rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hcr := symEvalContGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none
        himp_fn himp_uniq htp_uniq htp_nodup hnoImpStatic hrest k_rest hlen
        (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid hok hst
      exact ⟨by simp [synthSymEvalContGenITree, hcr.1], LLBCSharp.SymEvalContITree.consNonUnit hne hcr.2⟩
end

/-! ### DAG Stage 2b Assembly -/

def FunDeclDagSubstWF (gfd : GFunDecl) (θ : TySubst) : Prop :=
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
  (let fd := (substGFunDecl θ gfd).toSymbolicFunDecl;
    ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = [])) ∧
  (let fd := (substGFunDecl θ gfd).toSymbolicFunDecl;
    LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true) ∧
  (let fd := (substGFunDecl θ gfd).toSymbolicFunDecl;
    fd.hasNonStaticMutSignature = false → fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) ∧
  (substGFunDecl θ gfd).toSymbolicFunDecl.isStage1bNested2Sig = false ∧
  gfd.regions.contains LLBCSharp.staticRegion = false ∧
  gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true ∧
  (∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  (∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  gfd.retTy.staticShapeOkOf gfd.tyParams = true ∧
  gfd.body.staticShapeOkOf gfd.tyParams = true

def GenDerivDagExitValid {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hret : p.1 = .ret),
    let w := pickFinalRet finalHint hexit hp hret
    SubstInitFinal.finalMainImpIdsOf w.2 = SubstInitFinal.initMainImpIdsOf hinit ∧
    StateRelGen.validForConcrete false (fun _ => 0) gfd.tyParams gfd.regions θ (finalSymRelOf w.2) ∧
    (∀ q ∈ gfd.implicitRegions, ∀ c,
      (LLBCSharp.toSymbolicTy (θ q.1.id)).allRegions = [c] →
      gfd.outerRegionsOfImplicit q.2 ≠ [] →
      ∀ l ∈ SubstInitFinalDag.finalImpLinksOf w.2 q.2,
        (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature = true ∨
        (SubstInitFinal.gLinkLLBCTy? θ c l).isSome = true) ∧
    (∀ q ∈ gfd.implicitRegions,
      ∀ l ∈ SubstInitFinalDag.finalImpLinksOf w.2 q.2,
        match l with | .mutLoan _ τ | .symProj _ τ => tvarIn gfd.tyParams τ = true) ∧
    (∀ c ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysFor c =
        ((SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ
          (SubstInitFinalDag.finalImpLinksOf w.2) c).filterMap (LLBCSharp.InternalLink.dataTy c)))

def GenDerivDagPanicExitValid {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hpan : p.1 = .panic),
    let wp := pickFinalPanic finalPanicHint hexit hp hpan
    SubstPanicFanout.finalPanicMainImpIdsOf wp.2 = SubstInitFinal.initMainImpIdsOf hinit ∧
    StateRelGen.validForConcrete false (fun _ => 0) gfd.tyParams gfd.regions θ (finalPanicSymRelOf wp.2) ∧
    (∀ q ∈ gfd.implicitRegions, ∀ c,
      (LLBCSharp.toSymbolicTy (θ q.1.id)).allRegions = [c] →
      gfd.outerRegionsOfImplicit q.2 ≠ [] →
      ∀ l ∈ SubstPanicFanout.finalPanicImpLinksOf wp.2 q.2,
        (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature = true ∨
        (SubstInitFinal.gLinkLLBCTy? θ c l).isSome = true) ∧
    (∀ q ∈ gfd.implicitRegions,
      ∀ l ∈ SubstPanicFanout.finalPanicImpLinksOf wp.2 q.2,
        match l with | .mutLoan _ τ | .symProj _ τ => tvarIn gfd.tyParams τ = true) ∧
    (∀ c ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysPanicFor c =
        ((SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ
          (SubstPanicFanout.finalPanicImpLinksOf wp.2) c).filterMap (LLBCSharp.InternalLink.dataTy c)))

noncomputable def synthExitContsDag {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀ := fun _ => none) :
    List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let allAbsIds_c := ((substGState gfd.tyParams θ Ω₀).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId
  S.attach.map fun ⟨p, hp⟩ =>
    match h : p.1 with
    | .ret =>
      let w := pickFinalRet finalHint hexit hp h
      synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
        (LLBCSharp.finalContDagITree fd allAbsIds_c (substGState gfd.tyParams θ w.1))
    | .panic =>
      let wp := pickFinalPanic finalPanicHint hexit hp h
      synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalPanicSymRelOf wp.2)
        (LLBCSharp.finalContDagPanicITree fd allAbsIds_c (substGState gfd.tyParams θ wp.1))
    | _ => fun _ => ITree.ub

noncomputable def synthGenFnSemDag {E : Effect} {gprog : GProg} {gexterns : List GFunSig}
    {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none) :
    LLBCSharp.FnSem E :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let Ω₀_c := substGState gfd.tyParams θ d.Ω₀Of
  let K_exit := synthExitContsDag finalHint θ d.hexitOf finalPanicHint
  let e_body := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ d.hevalOf K_exit
  LLBCSharp.initSymWrapITree fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId)
    (d.paramValsOf.map (substGVal θ)) Ω₀_c.abs e_body

private theorem absListLoanShrCount_map_taintAbsOf (ids : List LLBCSharp.AbsId) (b : Bool)
    (As : List LLBCSharp.RegionAbs) :
    LLBCSharp.absListLoanShrCount (As.map (taintAbsOf ids b)) = LLBCSharp.absListLoanShrCount As := by
  induction As with
  | nil => rfl
  | cons A As ih => simp only [List.map_cons, LLBCSharp.absListLoanShrCount, taintAbsOf_vals, ih]

private theorem val_expandShrLoansStep_map_taintAbsOf (ids : List LLBCSharp.AbsId) (b : Bool)
    (As : List LLBCSharp.RegionAbs) (r₁ r₂ : LLBCSharp.Val → LLBCSharp.Val)
    (hrec : ∀ w, r₁ w = r₂ w) (v : LLBCSharp.Val) :
    v.expandShrLoansStep (As.map (taintAbsOf ids b)) r₁ = v.expandShrLoansStep As r₂ := by
  induction v with
  | pair _ _ ih₀ ih₁ => simp [LLBCSharp.Val.expandShrLoansStep, ih₀, ih₁]
  | left _ _ ih => simp [LLBCSharp.Val.expandShrLoansStep, ih]
  | right _ _ ih => simp [LLBCSharp.Val.expandShrLoansStep, ih]
  | borrowMut _ _ ih => simp [LLBCSharp.Val.expandShrLoansStep, ih]
  | loanShr _ _ ih => simp [LLBCSharp.Val.expandShrLoansStep, ih]
  | borrowShr ℓ τ =>
    dsimp only [LLBCSharp.Val.expandShrLoansStep]
    have hf : (As.map (taintAbsOf ids b)).findSome? (fun A => A.vals.findSome? (LLBCSharp.Val.findSharedLoan? ℓ)) =
        As.findSome? (fun A => A.vals.findSome? (LLBCSharp.Val.findSharedLoan? ℓ)) := by
      induction As with
      | nil => rfl
      | cons A As ih => simp [List.findSome?_cons, taintAbsOf_vals, ih]
    rw [hf]; cases As.findSome? _ <;> simp [hrec]
  | _ => rfl

private theorem val_expandShrLoans_map_taintAbsOf (ids : List LLBCSharp.AbsId) (b : Bool)
    (As : List LLBCSharp.RegionAbs) (v : LLBCSharp.Val) :
    v.expandShrLoans (As.map (taintAbsOf ids b)) = v.expandShrLoans As := by
  dsimp only [LLBCSharp.Val.expandShrLoans]
  rw [absListLoanShrCount_map_taintAbsOf]
  refine val_expandShrLoansStep_map_taintAbsOf ids b As _ _ (fun w => ?_) v
  induction LLBCSharp.absListLoanShrCount As generalizing w with
  | zero => rfl
  | succ n ih => exact val_expandShrLoansStep_map_taintAbsOf ids b As _ _ ih w

private theorem initSymWrapITree_taintAbsIds {E : Effect} (ids : List LLBCSharp.AbsId) (b : Bool)
    (fd : LLBCSharp.FunDecl) (paramVals : List LLBCSharp.Val) (Ω₀ : LLBCSharp.State)
    (e_body : LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :
    LLBCSharp.initSymWrapITree fd ((taintAbsIds ids b Ω₀).abs.map LLBCSharp.RegionAbs.absId)
        paramVals (taintAbsIds ids b Ω₀).abs e_body =
      LLBCSharp.initSymWrapITree fd (Ω₀.abs.map LLBCSharp.RegionAbs.absId) paramVals Ω₀.abs e_body := by
  cases b
  · rfl
  · funext argVals
    have hfold : ∀ (l : List (LLBCSharp.Val × LLBCSharp.DataVal))
        (k : LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)),
        l.foldr (fun x acc =>
          LLBCSharp.bindValSymsValITree (x.1.expandShrLoans (Ω₀.abs.map (taintAbsOf ids true))) x.2 acc) k =
        l.foldr (fun x acc =>
          LLBCSharp.bindValSymsValITree (x.1.expandShrLoans Ω₀.abs) x.2 acc) k := by
      intro l k; induction l <;> simp [val_expandShrLoans_map_taintAbsOf]
    have hfind_st : ∀ (As : List LLBCSharp.RegionAbs) (aid : LLBCSharp.AbsId),
        ((As.map (taintAbsOf ids true)).find? (fun x => x.absId == aid)).any LLBCSharp.RegionAbs.isStatic =
          (As.find? (fun x => x.absId == aid)).any LLBCSharp.RegionAbs.isStatic := by
      intro As aid
      induction As with
      | nil => rfl
      | cons A As ih =>
        simp only [List.map_cons, List.find?_cons, taintAbsOf_absId]
        cases A.absId == aid
        · exact ih
        · simp [Option.any, taintAbsOf_isStatic]
    dsimp only [LLBCSharp.initSymWrapITree, taintAbsIds_true]
    rw [List.map_map]
    have hids : ((fun x : LLBCSharp.RegionAbs => x.absId) ∘ taintAbsOf ids true) =
        LLBCSharp.RegionAbs.absId := funext fun A => taintAbsOf_absId ids true A
    rw [hids, hfold]
    simp only [hfind_st]

private theorem adaptFinalBacksDagAux_taintAbsIds {E : Effect} (ids : List LLBCSharp.AbsId) (b : Bool)
    (fd : LLBCSharp.FunDecl) (Ω₁ : LLBCSharp.State)
    (rs : List LLBC.RegionVar) (absIds : List LLBCSharp.AbsId) (backs : List (LLBCSharp.BackClosure E)) :
    LLBCSharp.adaptFinalBacksDagAux fd (taintAbsIds ids b Ω₁) rs absIds backs =
      LLBCSharp.adaptFinalBacksDagAux fd Ω₁ rs absIds backs := by
  induction rs generalizing absIds backs with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [LLBCSharp.adaptFinalBacksDagAux]
    have hperm : ∀ id_pipe? id_main (b_main : LLBCSharp.BackClosure E) mainIns,
        (ITree.bind (b_main (LLBCSharp.permMainDagIn fd (taintAbsIds ids b Ω₁) id_pipe? id_main r mainIns))
          fun outVals => .ret (LLBCSharp.permMainDagOut fd (taintAbsIds ids b Ω₁) id_main r mainIns outVals)) =
        (ITree.bind (b_main (LLBCSharp.permMainDagIn fd Ω₁ id_pipe? id_main r mainIns))
          fun outVals => .ret (LLBCSharp.permMainDagOut fd Ω₁ id_main r mainIns outVals)) := by
      intro id_pipe? id_main b_main mainIns
      have hin : LLBCSharp.permMainDagIn fd (taintAbsIds ids b Ω₁) id_pipe? id_main r mainIns =
          LLBCSharp.permMainDagIn fd Ω₁ id_pipe? id_main r mainIns := by
        simp only [LLBCSharp.permMainDagIn, taintAbsIds_findAbs?]
        cases id_pipe? <;> cases Ω₁.findAbs? id_main <;>
          simp [LLBCSharp.RegionAbs.borrowsMutData, LLBCSharp.RegionAbs.loansMutData]
        all_goals cases _ : Ω₁.findAbs? _ <;> simp
      have hout : ∀ outVals, LLBCSharp.permMainDagOut fd (taintAbsIds ids b Ω₁) id_main r mainIns outVals =
          LLBCSharp.permMainDagOut fd Ω₁ id_main r mainIns outVals := fun outVals => by
        simp only [LLBCSharp.permMainDagOut, taintAbsIds_findAbs?]
        cases Ω₁.findAbs? id_main <;>
          simp [LLBCSharp.RegionAbs.numBorrowsMutI, LLBCSharp.RegionAbs.borrowsMutI]
      rw [hin]; congr 1; funext outVals; rw [hout]
    split
    · cases absIds with | nil => rfl | cons id_p rest => cases rest with | nil => rfl | cons id_m ids' =>
      cases backs with | nil => rfl | cons bp restb => cases restb with | nil => rfl | cons bm bs' =>
        dsimp only; rw [ih]; congr 2; funext mainIns; exact hperm _ _ _ _
    · cases absIds with | nil => rfl | cons id_m ids' =>
      cases backs with | nil => rfl | cons bm bs' =>
        dsimp only; rw [ih]; congr 1; funext mainIns; exact hperm _ _ _ _

private theorem finalContDagITree_taintAbsIds {E : Effect} (ids : List LLBCSharp.AbsId) (b : Bool)
    (fd : LLBCSharp.FunDecl) (Ω₀ Ω₁ : LLBCSharp.State) :
    LLBCSharp.finalContDagITree (E := E) fd
        (((taintAbsIds ids b Ω₀).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
        (taintAbsIds ids b Ω₁) =
      LLBCSharp.finalContDagITree (E := E) fd
        ((Ω₀.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId) Ω₁ := by
  have hids : ((taintAbsIds ids b Ω₀).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId =
      (Ω₀.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId := by
    cases b
    · rfl
    · dsimp only [taintAbsIds_true]
      rw [List.filter_map]
      have hfn : ((fun x : LLBCSharp.RegionAbs => !x.isStatic) ∘ taintAbsOf ids true) =
          (fun x : LLBCSharp.RegionAbs => !x.isStatic) := funext fun A => by simp [taintAbsOf_isStatic]
      rw [hfn, List.map_map]
      congr 1; funext A; exact taintAbsOf_absId ids true A
  rw [hids]
  funext ρ
  simp only [LLBCSharp.finalContDagITree, LLBCSharp.adaptFinalBacksDag, adaptFinalBacksDagAux_taintAbsIds]

private theorem mem_buildDagAbsList_absId_mem_nonStatic_init
    {fd : LLBCSharp.FunDecl} {absIds_c : List LLBCSharp.AbsId}
    {A_ext_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {paramVals_c : List LLBCSharp.Val} {Ω₀_c : LLBCSharp.State} {b : Bool}
    (hinit_c : LLBCSharp.InitSymDag fd absIds_c A_ext_c paramVals_c
      (taintAbsIds ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId) b Ω₀_c))
    {pids₁ : List LLBCSharp.AbsId}
    (hlenP₁ : pids₁.length = fd.nestedInnerRegionsDag.length)
    (hpipe₀ : ∀ p ∈ pids₁.zip fd.nestedInnerRegionsDag,
      ∃ B ∈ (taintAbsIds ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId) b Ω₀_c).abs,
        B.absId = p.1 ∧ B.regions = [p.2])
    {pipeVals : LLBC.RegionVar → List LLBCSharp.Val}
    {pipeProjs : LLBC.RegionVar → List LLBCSharp.AbsProj}
    {mainVals : LLBC.RegionVar → List LLBCSharp.Val}
    {mainProjs : LLBC.RegionVar → List LLBCSharp.AbsProj}
    {pipeChildTys : LLBC.RegionVar → List LLBCSharp.DataTy}
    {outerEdgeTys outlivesEdgeTys : LLBC.RegionVar → LLBC.RegionVar → List LLBCSharp.DataTy}
    {nps : Bool} {A' : LLBCSharp.RegionAbs}
    (hA' : A' ∈ LLBCSharp.buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds_c pids₁
      fd.outerRegionsOfInnerDag fd.outlives pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys outlivesEdgeTys nps) :
    A'.absId ∈ (Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId := by
  let ids := (Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId
  have hinit_ex : ∃ Ω₀_g, Ω₀_g = taintAbsIds ids b Ω₀_c ∧
      LLBCSharp.InitSymDag fd absIds_c A_ext_c paramVals_c Ω₀_g := ⟨_, rfl, hinit_c⟩
  rcases hinit_ex with ⟨Ω₀_g, hΩ₀_gen, hinit_u⟩
  cases hinit_u with
  | @mk pipeIds_c A_out_c P_ext_c P_out_c _ A_in_c sid_c
      _ _ _ _ _ _ _ _ _ hA_in_c _ hndR_c _ _ hnoSt_c _ =>
    have habs_t : (taintAbsIds ids b Ω₀_c).abs = A_in_c := by
      rw [← hΩ₀_gen]; exact LLBCSharp.FunDecl.initSymState_abs _ _ _
    have hmem_of_taint : ∀ {Bt : LLBCSharp.RegionAbs} {ρ : LLBC.RegionVar},
        Bt ∈ (taintAbsIds ids b Ω₀_c).abs → Bt.absId = A'.absId → Bt.regions = [ρ] →
        ρ ∈ fd.regions → A'.absId ∈ ids := by
      intro Bt ρ hBt hBid hBreg hρ
      rw [taintAbsIds_abs, List.mem_map] at hBt
      rcases hBt with ⟨B, hB, rfl⟩
      rw [taintAbsOf_absId] at hBid; rw [taintAbsOf_regions] at hBreg
      have hnotSt : B.isStatic = false := by
        cases hst : B.isStatic with
        | false => rfl
        | true =>
          have hs := (LLBCSharp.RegionAbs.isStatic_iff B).mp hst
          rw [hBreg, List.singleton_inj] at hs; subst hs
          rw [List.contains_iff_mem.mpr hρ] at hnoSt_c; cases hnoSt_c
      exact List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hB, by simp [hnotSt]⟩, hBid⟩
    rcases LLBCSharp.buildDagAbsList_mem_cases hA' with ⟨ρ, hρ, hρ_ni, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · obtain ⟨idp, _, hlk⟩ := LLBCSharp.lookupDagAbsId?_mem hlenP₁ (hndR_c.filter _) hρ_ni
      obtain ⟨i, hi, hρ_eq, hid_eq⟩ := (LLBCSharp.lookupDagAbsId?_some_iff hlenP₁ (hndR_c.filter _)).mp hlk
      have hzip : (idp, ρ) ∈ pids₁.zip fd.nestedInnerRegionsDag :=
        List.mem_iff_getElem.mpr ⟨i, by simp [hlenP₁, hi], by simp [List.getElem_zip, hid_eq, hρ_eq]⟩
      obtain ⟨Bp, hBp_mem, hBp_id, hBp_reg⟩ := hpipe₀ (idp, ρ) hzip
      exact hmem_of_taint hBp_mem (by simpa [hlk] using hBp_id) hBp_reg hρ
    · have hm := LLBCSharp.buildDagAbsList_mem_main (pipeVals := fun _ => [])
        (pipeProjs := fun ρ => P_ext_c ρ ++ P_out_c ρ)
        (mainVals := fun ρ => (A_ext_c ρ).1 ++ (A_out_c ρ).1)
        (mainProjs := fun ρ => (A_ext_c ρ).2 ++ (A_out_c ρ).2)
        (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
        (outerOf := fd.outerRegionsOfInnerDag) (outlives := fd.outlives)
        (nestedInner := fd.nestedInnerRegionsDag) (absIds := absIds_c) (pipeIds := pipeIds_c)
        (noPureShr := (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) hρ
      have hm' := List.mem_append_left (LLBCSharp.mkStaticOutAbs sid_c (A_out_c LLBCSharp.staticRegion).1) hm
      rw [← hA_in_c, ← habs_t] at hm'
      exact hmem_of_taint hm' rfl rfl hρ

macro "substTopAutoEvalTaint" : tactic => `(tactic| (
  dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenTaintOk, SymEvalContGenTaintOk]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (simp [StateRelGenTaintOk]; done)
    | (intro _ A hA; revert A hA; decide)
    | (intro i hi
       try simp only [List.length_cons, List.length_nil] at hi
       rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
       all_goals first
         | omega
         | (refine stateRelGenTaintOk_pickRelBranch_from_opt _ _ _ ?_
            try simp [findRelIdx?, List.getElem_cons_zero, List.getElem_cons_succ]
            try ((conv => arg 1; dsimp only [findRelIdx?]; whnf); dsimp only)
            repeat' first
              | exact True.intro
              | (intro _; exact True.intro)
              | rfl
              | (simp [GState.pushAbsList]; done)
              | apply And.intro
              | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
              | (simp only [StateRelGenTaintOk, stateRelGenTaintOk_eq_rec_gstate_right,
                   stateRelGenTaintOk_eq_rec_gstate_left];
                 all_goals try (intro _; first | exact True.intro | decide))
              | ((conv => arg 3; whnf);
                 first
                 | exact True.intro
                 | apply And.intro
                 | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
                 | (simp only [StateRelGenTaintOk, stateRelGenTaintOk_eq_rec_gstate_right,
                      stateRelGenTaintOk_eq_rec_gstate_left];
                    all_goals try (intro _; first | exact True.intro | decide)))
              | decide))
    | (intro q hq
       try dsimp only [GenDeriv.SOf] at hq
       try ((conv at hq => arg 1; whnf)
            simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hq
            first | subst hq | (rcases hq with rfl | rfl) | (rcases hq with rfl | rfl | rfl))
       all_goals (
         refine stateRelGenTaintOk_pickRelBack_from_opt _ _ _ ?_
         try simp [findRelBack?]
         try ((conv => arg 1; dsimp only [findRelBack?]; whnf); dsimp only)
         repeat' first
           | exact True.intro
           | (intro _; exact True.intro)
           | rfl
           | (simp [GState.pushAbsList]; done)
           | apply And.intro
           | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
           | (simp only [StateRelGenTaintOk, stateRelGenTaintOk_eq_rec_gstate_right,
                stateRelGenTaintOk_eq_rec_gstate_left];
              all_goals try (intro _; first | exact True.intro | decide))
           | ((conv => arg 3; whnf);
              first
              | exact True.intro
              | apply And.intro
              | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
              | (simp only [StateRelGenTaintOk, stateRelGenTaintOk_eq_rec_gstate_right,
                   stateRelGenTaintOk_eq_rec_gstate_left];
                 all_goals try (intro _; first | exact True.intro | decide)))
           | decide))))

macro "substTopAutoExitTaint" : tactic => `(tactic| (
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf] at hp hret ⊢
  (conv at hp => arg 1; whnf)
  try (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
       first | subst hp | (rcases hp with rfl | rfl) | (rcases hp with rfl | rfl | rfl))
  all_goals try (cases hret; done)
  all_goals (
    dsimp only [pickFinalRet]
    refine stateRelGenTaintOk_pickFinal_from_opt _ _ _ ?_
    try simp [finalSymRelOf]
    try ((conv => arg 1; whnf); dsimp only [finalSymRelOf])
    repeat' first
      | exact True.intro
      | (intro _; exact True.intro)
      | rfl
      | (simp [GState.pushAbsList]; done)
      | apply And.intro
      | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
      | (simp only [StateRelGenTaintOk, stateRelGenTaintOk_eq_rec_gstate_right,
           stateRelGenTaintOk_eq_rec_gstate_left];
         all_goals try (intro _; first | exact True.intro | decide))
      | ((conv => arg 3; whnf);
         first
         | exact True.intro
         | apply And.intro
         | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
         | (simp only [StateRelGenTaintOk, stateRelGenTaintOk_eq_rec_gstate_right,
              stateRelGenTaintOk_eq_rec_gstate_left];
            all_goals try (intro _; first | exact True.intro | decide)))
      | decide)))

macro "substTopAutoSplitTaint" : tactic => `(tactic| (
  dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenSplitTaintOk,
    SymEvalContGenSplitTaintOk]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro h; (conv at h => lhs; whnf); cases h)
    | (intro _; constructor
       · intro _ t ht
         try simp only [List.mem_singleton] at ht; try subst ht
         decide
       · intro hf
         first | cases hf | ((conv at hf => lhs; whnf); cases hf)
               | (intro A hA t hfind; decide))))

macro "substTopAutoPanicExitValid" : tactic => `(tactic| (
  intro p hp hpan
  dsimp only [GenDeriv.SOf] at hp hpan
  (conv at hp => arg 1; whnf)
  simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
  first | (subst hp; cases hpan) | (rcases hp with rfl | rfl <;> cases hpan)
        | (rcases hp with rfl | rfl | rfl <;> cases hpan)))

macro "substTopAutoPanicExitTaint" : tactic => `(tactic| (
  intro p hp hpan
  dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf] at hp hpan ⊢
  (conv at hp => arg 1; whnf)
  try (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
       first | subst hp | (rcases hp with rfl | rfl) | (rcases hp with rfl | rfl | rfl))
  all_goals try (cases hpan; done)
  all_goals (
    dsimp only [pickFinalPanic]
    refine stateRelGenTaintOk_pickFinalPanicCore_from_opt _ _ _ ?_
    try simp [finalPanicSymRelOf]
    try ((conv => arg 1; whnf); dsimp only [finalPanicSymRelOf])
    repeat' first
      | exact True.intro
      | (intro _; exact True.intro)
      | rfl
      | (simp [GState.pushAbsList]; done)
      | apply And.intro
      | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
      | (simp only [StateRelGenTaintOk, stateRelGenTaintOk_eq_rec_gstate_right,
           stateRelGenTaintOk_eq_rec_gstate_left];
         all_goals try (intro _; first | exact True.intro | decide))
      | ((conv => arg 3; whnf);
         first
         | exact True.intro
         | apply And.intro
         | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
         | (simp only [StateRelGenTaintOk, stateRelGenTaintOk_eq_rec_gstate_right,
              stateRelGenTaintOk_eq_rec_gstate_left];
            all_goals try (intro _; first | exact True.intro | decide)))
      | decide)))

theorem borrowChecksSemDag_of_genDeriv_dag_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclDagSubstWF gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivDagExitValid finalHint θ d.hinitOf d.hexitOf)
    (heval_taint : SymEvalStmtGenTaintOk relHint
        (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        d.hevalOf := by substTopAutoEvalTaint)
    (hexit_taint : ∀ p (hp : p ∈ d.SOf) (hret : p.1 = .ret),
      StateRelGenTaintOk
        (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        (finalSymRelOf (pickFinalRet finalHint d.hexitOf hp hret).2) := by substTopAutoExitTaint)
    (hsplit_taint : SymEvalStmtGenSplitTaintOk θ
        (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        d.hevalOf := by substTopAutoSplitTaint)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivDagPanicExitValid finalPanicHint θ d.hinitOf d.hexitOf := by
      substTopAutoPanicExitValid)
    (hexit_panic_taint : ∀ p (hp : p ∈ d.SOf) (hpan : p.1 = .panic),
      StateRelGenTaintOk
        (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        (finalPanicSymRelOf (pickFinalPanic finalPanicHint d.hexitOf hp hpan).2) := by
      substTopAutoPanicExitTaint) :
    LLBCSharp.BorrowChecksSemDag prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemDag reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) := by
  obtain ⟨hval, hnd_id, himp, himp_none, himp_fn, himp_uniq,
    hparamTvars, hretTvars, hparamExp, hretExp, hparamDag, hretDag,
    hparamAdt, hretAdt, hexpNoNest, htvarSymParam, htvarSymRet,
    hout, htpOut, hnoBorShr, hdag, hwsDag, hnoMutRem, _,
    hnoStaticReg, htpOutlStatic, hparamShape, hlocalShape, hretShape, hbodyShape⟩ := hwf
  have himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true := by
    intro tp htp hnb
    obtain ⟨r_tp, hr⟩ := himp tp htp hnb
    simp [hr]
  have htp_uniq := implicitRegion_eq_of_id_nodup hnd_id
  rcases d with ⟨hinit, heval, hexit⟩
  rename_i absIds A_ext P_ext M_ext paramVals Ω₀ S
  dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf, GenDeriv.hinitOf,
    GenDeriv.hevalOf, GenDeriv.hexitOf] at finalHint finalPanicHint hvalid hexit_v hexit_panic_v heval_taint hexit_taint hexit_panic_taint hsplit_taint ⊢
  have hinit_extract := hinit
  cases hinit_extract with
  | @mk _ _ _ _ _ _ _ hlenAbs _ _ _ _ hnodupRegs _ _ _ _ _ _ _ _ hnoImpStatic _ _ =>
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
  let absIds_c := SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)
  let A_ext_c := _root_.LeanDev.LLBCSharp.Generic.lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext
  let paramVals_c := paramVals.map (substGVal θ)
  let Ω₀_c := substGState gfd.tyParams θ Ω₀
  let ids := (Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId
  let Ω₀_t := taintAbsIds ids b Ω₀_c
  let S_t := S.map fun p => (p.1, taintAbsIds ids b (substGState gfd.tyParams θ p.2))
  let K_c : List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
    synthExitContsDag finalHint θ hexit finalPanicHint
  let e_body := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K_c
  have hlenK : K_c.length = S.length := by simp [K_c, synthExitContsDag]
  have hlen_c : S_t.length = K_c.length := by simp [S_t, hlenK]
  have hΩ₀_eq : Ω₀_t = taintAllNoPureShr b Ω₀_c :=
    taintAbsIds_eq_taintAllNoPureShr_of_nonStatic_subset (ids := ids) (b := b) (Ω := Ω₀_c)
      (fun A hA hns => List.mem_map_of_mem (List.mem_filter.mpr ⟨hA, by simp [hns]⟩))
  have hinit_raw := initSymGen_subst_dag gfd θ hinit
    hval hnd_id himp_none himp_complete hparamTvars hretTvars hparamExp hretExp
    hparamDag hretDag hparamAdt hretAdt hexpNoNest htvarSymParam hout htpOut hdag hwsDag
  have hinit_c : LLBCSharp.InitSymDag fd absIds_c A_ext_c paramVals_c Ω₀_t := hΩ₀_eq ▸ hinit_raw
  have her₀ := initSymGen_erasedAbsEmptyVals (θ := θ) hinit
  have heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv Ω₀_t fd.body S_t K_c e_body :=
    symEvalStmtGen_subst_tainted reorgHint relHint prog fnEnv θ ids b hval himp himp_none himp_fn
      himp_uniq htp_uniq hnd_id hnoImpStatic heval K_c hlenK her₀ hvalid heval_taint hsplit_taint
  have hstaticWF : fd.regionsStaticWF = true :=
    SubstInitFinal.regionsStaticWF_substGFunDecl gfd θ hval hnoStaticReg (by simp [hout])
      htpOutlStatic hparamTvars hretTvars hparamExp hretExp
      hparamShape hlocalShape hretShape hbodyShape
  have hnc : ∀ tp ∈ gfd.tyParams,
      (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval.not_containsStatic htp
  refine ⟨absIds_c, A_ext_c, paramVals_c, Ω₀_t, S_t, K_c, e_body,
    hinit_c, heval_c, hlen_c, hstaticWF, ?_, ?_⟩
  · intro args; exact congrFun (initSymWrapITree_taintAbsIds ids b fd paramVals_c Ω₀_c e_body).symm
      (LLBCSharp.toDataTuple (fd.params.map Prod.snd) args)
  · intro i hi
    have hi_S : i < S.length := by simpa [S_t] using hi
    have hS_get : S_t[i]'hi = ((S[i]'hi_S).1, taintAbsIds ids b (substGState gfd.tyParams θ (S[i]'hi_S).2)) := by
      simp [S_t]
    have her_exit := symEvalStmtGen_erasedAbsEmptyVals reorgHint relHint prog θ hval himp
      himp_none himp_uniq htp_uniq heval her₀ hvalid (S[i]'hi_S) (List.getElem_mem hi_S)
    rcases hexit (S[i]'hi_S) (List.getElem_mem hi_S) with ⟨_, hpan, _⟩ | ⟨_, hret, _⟩
    · left
      let wp := pickFinalPanic finalPanicHint hexit (List.getElem_mem hi_S) hpan
      have hv_pan := hexit_panic_v (S[i]'hi_S) (List.getElem_mem hi_S) hpan
      have hfin_p_raw := finalSymGenPanic_subst_dag gfd θ ids wp.2 hlenAbs hnodupRegs
        hval hnd_id himp_none himp_complete hparamTvars hretTvars hparamExp hretExp
        hparamDag hretDag hparamAdt hretAdt hexpNoNest hout htpOut hparamShape hdag hwsDag
        hv_pan.2.2.1 hv_pan.2.2.2.1 hnoBorShr hv_pan.2.2.2.2
      have habs_p_eq :
          SubstInitFinal.flatAbsIds gfd θ absIds (SubstPanicFanout.finalPanicMainImpIdsOf wp.2) = absIds_c :=
        congrArg (SubstInitFinal.flatAbsIds gfd θ absIds) hv_pan.1
      dsimp only at hfin_p_raw
      rw [habs_p_eq] at hfin_p_raw
      have hΩ₁_p_eq : taintAllNoPureShr b (substGState gfd.tyParams θ wp.1) =
          taintAbsIds ids b (substGState gfd.tyParams θ wp.1) := by
        symm
        apply taintAbsIds_eq_taintAllNoPureShr_of_nonStatic_subset (ids := ids) (b := b)
          (Ω := substGState gfd.tyParams θ wp.1)
        intro A hA _
        have hmem_t : taintAbsNoPureShr b A ∈
            (taintAllNoPureShr b (substGState gfd.tyParams θ wp.1)).abs := by
          cases b
          · simpa [taintAbsNoPureShr] using hA
          · exact List.mem_map_of_mem hA
        have hfin_ex : ∃ Ω₁_g, Ω₁_g = taintAllNoPureShr b (substGState gfd.tyParams θ wp.1) ∧
            LLBCSharp.FinalSymDagPanic fd absIds_c A_ext_c Ω₀_t _ Ω₁_g := ⟨_, rfl, hfin_p_raw⟩
        rcases hfin_ex with ⟨Ω₁_g, hΩ₁_gen, hfin_u⟩
        cases hfin_u with
        | @mk pids₁ _ _ _ A_sig₁ _ _ hlenP₁ _ hpipe₀ _ _ _ _ _ _ _ _ _ _ _ hAsig₁ _ _ =>
          have hA_dag : taintAbsNoPureShr b A ∈ A_sig₁ := by
            rw [← LLBCSharp.FunDecl.finalSymState_abs fd (.bot fd.retTy) A_sig₁, hΩ₁_gen]
            exact hmem_t
          rw [hAsig₁] at hA_dag
          have hid : (taintAbsNoPureShr b A).absId ∈ ids :=
            mem_buildDagAbsList_absId_mem_nonStatic_init hinit_c hlenP₁
              (fun p hp => let ⟨Bp, h1, h2, h3, _⟩ := hpipe₀ p hp; ⟨Bp, h1, h2, h3⟩) hA_dag
          simpa only [taintAbsNoPureShr] using hid
      have hfin_p_c : LLBCSharp.FinalSymDagPanic fd absIds_c A_ext_c Ω₀_t
          (taintAbsIds ids b (substGState gfd.tyParams θ (S[i]'hi_S).2))
          (taintAbsIds ids b (substGState gfd.tyParams θ wp.1)) := hΩ₁_p_eq ▸ hfin_p_raw
      have hsr_p := stateRelGen_subst hval himp_uniq
        (fun keptIds v' As' hta hexp hdist =>
          toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
        (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr =>
          mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
        (taintStateRelGen ids b (finalPanicSymRelOf wp.2) (hexit_panic_taint _ (List.getElem_mem hi_S) hpan))
        (taintGStateAbsIds_erasedAbsEmptyVals ids b her_exit)
        (stateRelGen_validForConcrete_taint ids hnc hnoImpStatic b (finalPanicSymRelOf wp.2)
          (hexit_panic_taint _ (List.getElem_mem hi_S) hpan) hv_pan.2.1)
        (LLBCSharp.finalContDagPanicITree (E := E) fd ids
          (substGState gfd.tyParams θ wp.1))
      rw [synthStateRelGenITree_taint ids hnc hnoImpStatic,
        substGState_taintGStateAbsIds ids b gfd.tyParams θ hnc hnoImpStatic,
        substGState_taintGStateAbsIds ids b gfd.tyParams θ hnc hnoImpStatic] at hsr_p
      replace hsr_p := (congrArg (fun kr => LLBCSharp.StateRelITree
          (taintAbsIds ids b (substGState gfd.tyParams θ (S[i]'hi_S).2))
          (taintAbsIds ids b (substGState gfd.tyParams θ wp.1)) kr
          (synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalPanicSymRelOf wp.2)
            (LLBCSharp.finalContDagPanicITree fd ids
              (substGState gfd.tyParams θ wp.1))))
        (finalContDagPanicITree_taintAbsIds (E := E) ids b fd Ω₀_c (substGState gfd.tyParams θ wp.1)).symm).mp hsr_p
      refine ⟨taintAbsIds ids b (substGState gfd.tyParams θ (S[i]'hi_S).2),
        taintAbsIds ids b (substGState gfd.tyParams θ wp.1), ?_, hfin_p_c, ?_⟩
      · rw [hS_get, hpan]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree fd ids
                  (substGState gfd.tyParams θ w.1))
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContDagPanicITree fd ids
                  (substGState gfd.tyParams θ wp.1))
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · next hret' => cases hpan.symm.trans hret'
        · exact hsr_p
        · next _ hne => exact absurd hpan hne
    · right
      let w := pickFinalRet finalHint hexit (List.getElem_mem hi_S) hret
      have hv_ex := hexit_v (S[i]'hi_S) (List.getElem_mem hi_S) hret
      have hfin_raw := finalSymGen_subst_dag gfd θ ids w.2 hlenAbs hnodupRegs
        hval hnd_id himp_none himp_complete hparamTvars hretTvars hparamExp hretExp
        hparamDag hretDag hparamAdt hretAdt hexpNoNest htvarSymRet hout htpOut hdag hwsDag
        hv_ex.2.2.1 hv_ex.2.2.2.1 hnoBorShr hv_ex.2.2.2.2 hnoMutRem
      have habs_eq :
          SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.finalMainImpIdsOf w.2) = absIds_c :=
        congrArg (SubstInitFinal.flatAbsIds gfd θ absIds) hv_ex.1
      rw [habs_eq] at hfin_raw
      have hΩ₁_eq : taintAllNoPureShr b (substGState gfd.tyParams θ w.1) =
          taintAbsIds ids b (substGState gfd.tyParams θ w.1) := by
        symm
        apply taintAbsIds_eq_taintAllNoPureShr_of_nonStatic_subset (ids := ids) (b := b)
          (Ω := substGState gfd.tyParams θ w.1)
        intro A hA hnotSt
        have hmem_t : taintAbsNoPureShr b A ∈
            (taintAllNoPureShr b (substGState gfd.tyParams θ w.1)).abs := by
          cases b
          · simpa [taintAbsNoPureShr] using hA
          · exact List.mem_map_of_mem hA
        have hfin_ex : ∃ Ω₁_g, Ω₁_g = taintAllNoPureShr b (substGState gfd.tyParams θ w.1) ∧
            LLBCSharp.FinalSymDag fd absIds_c A_ext_c Ω₀_t _ Ω₁_g := ⟨_, rfl, hfin_raw⟩
        rcases hfin_ex with ⟨Ω₁_g, hΩ₁_gen, hfin_u⟩
        cases hfin_u with
        | @mk pids₁ _ v_out₁ _ _ _ _ A_sig₁ _ _ _ hlenP₁ _ hpipe₀ _ _ _ _ _ _ _ _ _ _ _ _ _ hAsig₁ _ _ _ =>
          have hA_mem₁ : taintAbsNoPureShr b A ∈ A_sig₁ := by
            rw [← LLBCSharp.FunDecl.finalSymState_abs fd v_out₁ A_sig₁, hΩ₁_gen]
            exact hmem_t
          rw [hAsig₁] at hA_mem₁
          rcases List.mem_append.mp hA_mem₁ with hA_dag | hA_st
          · have hid : (taintAbsNoPureShr b A).absId ∈ ids :=
              mem_buildDagAbsList_absId_mem_nonStatic_init hinit_c hlenP₁
                (fun p hp => let ⟨Bp, h1, h2, h3, _⟩ := hpipe₀ p hp; ⟨Bp, h1, h2, h3⟩) hA_dag
            simpa only [taintAbsNoPureShr] using hid
          · obtain ⟨_, heqA⟩ := LLBCSharp.mem_mkStaticOutAbs hA_st
            have hAst : (taintAbsNoPureShr b A).isStatic = true := by
              rw [heqA]; exact (LLBCSharp.RegionAbs.isStatic_iff _).mpr rfl
            simp [hnotSt] at hAst
      have hfin_c : LLBCSharp.FinalSymDag fd absIds_c A_ext_c Ω₀_t
          (taintAbsIds ids b (substGState gfd.tyParams θ (S[i]'hi_S).2))
          (taintAbsIds ids b (substGState gfd.tyParams θ w.1)) := hΩ₁_eq ▸ hfin_raw
      have hsr := stateRelGen_subst hval himp_uniq
        (fun keptIds v' As' hta hexp hdist =>
          toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
        (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr =>
          mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
        (taintStateRelGen ids b (finalSymRelOf w.2) (hexit_taint _ (List.getElem_mem hi_S) hret))
        (taintGStateAbsIds_erasedAbsEmptyVals ids b her_exit)
        (stateRelGen_validForConcrete_taint ids hnc hnoImpStatic b (finalSymRelOf w.2)
          (hexit_taint _ (List.getElem_mem hi_S) hret) hv_ex.2.1)
        (LLBCSharp.finalContDagITree (E := E) fd ids
          (substGState gfd.tyParams θ w.1))
      rw [synthStateRelGenITree_taint ids hnc hnoImpStatic,
        substGState_taintGStateAbsIds ids b gfd.tyParams θ hnc hnoImpStatic,
        substGState_taintGStateAbsIds ids b gfd.tyParams θ hnc hnoImpStatic] at hsr
      replace hsr := (congrArg (fun kr => LLBCSharp.StateRelITree
          (taintAbsIds ids b (substGState gfd.tyParams θ (S[i]'hi_S).2))
          (taintAbsIds ids b (substGState gfd.tyParams θ w.1)) kr
          (synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
            (LLBCSharp.finalContDagITree fd ids
              (substGState gfd.tyParams θ w.1))))
        (finalContDagITree_taintAbsIds (E := E) ids b fd Ω₀_c (substGState gfd.tyParams θ w.1)).symm).mp hsr
      refine ⟨taintAbsIds ids b (substGState gfd.tyParams θ (S[i]'hi_S).2),
        taintAbsIds ids b (substGState gfd.tyParams θ w.1), ?_, hfin_c, ?_⟩
      · rw [hS_get, hret]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree fd ids
                  (substGState gfd.tyParams θ w.1))
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContDagPanicITree fd ids
                  (substGState gfd.tyParams θ wp.1))
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · exact hsr
        · next hpan' => cases hret.symm.trans hpan'
        · next hne _ => exact absurd hret hne

theorem borrowChecksSafeNested_of_genDeriv_dag_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclDagSubstWF gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivDagExitValid finalHint θ d.hinitOf d.hexitOf)
    (heval_taint : SymEvalStmtGenTaintOk relHint
        (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        d.hevalOf := by substTopAutoEvalTaint)
    (hexit_taint : ∀ p (hp : p ∈ d.SOf) (hret : p.1 = .ret),
      StateRelGenTaintOk
        (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        (finalSymRelOf (pickFinalRet finalHint d.hexitOf hp hret).2) := by substTopAutoExitTaint)
    (hsplit_taint : SymEvalStmtGenSplitTaintOk θ
        (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        d.hevalOf := by substTopAutoSplitTaint)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivDagPanicExitValid finalPanicHint θ d.hinitOf d.hexitOf := by
      substTopAutoPanicExitValid)
    (hexit_panic_taint : ∀ p (hp : p ∈ d.SOf) (hpan : p.1 = .panic),
      StateRelGenTaintOk
        (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        (finalPanicSymRelOf (pickFinalPanic finalPanicHint d.hexitOf hp hpan).2) := by
      substTopAutoPanicExitTaint) :
    BorrowChecksSafeNested prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemDag reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) :=
  SubstInitFinalDag.borrowChecksSafeNested_of_subst_dag gfd θ
    hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (borrowChecksSemDag_of_genDeriv_dag_with reorgHint relHint prog fnEnv θ
      hwf d finalHint hvalid hexit_v heval_taint hexit_taint hsplit_taint
      finalPanicHint hexit_panic_v hexit_panic_taint)

theorem borrowChecksSafeNested_of_borrowChecksGen_dag {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclDagSubstWF gfd θ)
    (hgen : BorrowChecksGen gprog gexterns gfd)
    (hderiv : ∀ d : GenDeriv gprog gexterns gfd,
      ∃ (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
        (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
        (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of),
        symEvalStmtGen_valid reorgHint relHint prog gfd.regions θ d.hevalOf ∧
        GenDerivDagExitValid finalHint θ d.hinitOf d.hexitOf ∧
        GenDerivDagPanicExitValid finalPanicHint θ d.hinitOf d.hexitOf ∧
        SymEvalStmtGenTaintOk relHint
          (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
          ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
            !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
          d.hevalOf ∧
        (∀ p (hp : p ∈ d.SOf) (hret : p.1 = .ret),
          StateRelGenTaintOk
            (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
            ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
              !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
            (finalSymRelOf (pickFinalRet finalHint d.hexitOf hp hret).2)) ∧
        (∀ p (hp : p ∈ d.SOf) (hpan : p.1 = .panic),
          StateRelGenTaintOk
            (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
            ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
              !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
            (finalPanicSymRelOf (pickFinalPanic finalPanicHint d.hexitOf hp hpan).2)) ∧
        SymEvalStmtGenSplitTaintOk θ
          (((substGState gfd.tyParams θ d.Ω₀Of).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
          ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
            !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
          d.hevalOf) :
    ∃ fnSem : LLBCSharp.FnSem E,
      BorrowChecksSafeNested prog fnEnv
        (substGFunDecl θ gfd).toSymbolicFunDecl fnSem := by
  rcases hgen with ⟨d⟩
  rcases hderiv d with ⟨reorgHint, relHint, finalHint, finalPanicHint, hvalid,
    hexit_v, hexit_panic_v, heval_taint, hexit_taint, hexit_panic_taint, hsplit_taint⟩
  exact ⟨_, borrowChecksSafeNested_of_genDeriv_dag_with reorgHint relHint prog fnEnv θ
    hwf d finalHint hvalid hexit_v heval_taint hexit_taint hsplit_taint
    finalPanicHint hexit_panic_v hexit_panic_taint⟩

end LeanDev.LLBCSharp.Generic
