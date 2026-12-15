import LeanDev.LLBCSharp.IrisWP.StmtSoundNested

/-!
# Nested Dual-Mut-Pair Inner Helpers & `wrapNestedMainBack` Flattening (`StmtSoundNestedPairInner`)

Companion module to `StmtSoundNested.lean` and `StmtSoundNestedCall.lean` supporting
arbitrary `Ty.nestedPairCleanAt r τ_in = Bool.true` (including dual-mut pairs inside
`&^ρ' mut τ_in` such as `rebor_pair_swap`), covering:
1. Pure `DataValHasPairShape`, `FlattenTargetMatch`, `FlattenTargetMatchList`, and
   `flattenDataValToTys` / `flattenDataValsToTys` decomposition & length lemmas.
2. `wrapNestedMainBack` WP lifting and `bindCallBacksFor` / `bindCallBacksNestedAux`
   backward-closure extraction helpers for `StmtSoundNestedCallFront` / `StmtSoundNestedFinal`.
3. Generalized `projInput_inner_mutProj_match_gen` and `projInputNested_inner_mutProj_match_gen`
   proving `ProjResMut` ↔ flattened `absMutBorrowOutputsNested` / `absProjMutOutputs`
   uniformly across concrete pairs (Case 1), single `.symB` of pair (Case 2), and
   pairs of `.symB`s (Case 3).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure `DataTy` / `DataVal` Flattening & `bindCallBacksFor` Helpers -/

section NestedPairFlattenPure

/-- Structural pair-shape predicate on `DataVal` against a `DataTy`. -/
def DataValHasPairShape : DataTy → DataVal → Prop
  | .pair s₀ s₁, .pair d₀ d₁ => DataValHasPairShape s₀ d₀ ∧ DataValHasPairShape s₁ d₁
  | .pair _ _, _ => False
  | _, _ => True

/-- Witness that target `DataTy` list `ts` arises by flattening `s` across `.pair` boundaries. -/
inductive FlattenTargetMatch : DataTy → List DataTy → Prop where
  | exact (d : DataTy) : FlattenTargetMatch d [d]
  | pair {s₀ s₁ : DataTy} {ts₀ ts₁ : List DataTy} :
      FlattenTargetMatch s₀ ts₀ → FlattenTargetMatch s₁ ts₁ →
      FlattenTargetMatch (.pair s₀ s₁) (ts₀ ++ ts₁)

/-- Exact `.pair` shape predicate induced by `FlattenTargetMatch s ts`: checks `.pair` only at split nodes. -/
inductive DataValMatchesFlatten :
    ∀ {s : DataTy} {ts : List DataTy}, FlattenTargetMatch s ts → DataVal → Prop where
  | exact (d : DataTy) (dv : DataVal) : DataValMatchesFlatten (.exact d) dv
  | pair {s₀ s₁ : DataTy} {ts₀ ts₁ : List DataTy}
      {h₀ : FlattenTargetMatch s₀ ts₀} {h₁ : FlattenTargetMatch s₁ ts₁} {d₀ d₁ : DataVal} :
      DataValMatchesFlatten h₀ d₀ → DataValMatchesFlatten h₁ d₁ →
      DataValMatchesFlatten (.pair h₀ h₁) (.pair d₀ d₁)

/-- List-level flattening witness matching `srcTys` to `tgtTys`. -/
inductive FlattenTargetMatchList : List DataTy → List DataTy → Prop where
  | nil : FlattenTargetMatchList [] []
  | cons {s : DataTy} {ss t₀ t₁ : List DataTy} :
      FlattenTargetMatch s t₀ → FlattenTargetMatchList ss t₁ →
      FlattenTargetMatchList (s :: ss) (t₀ ++ t₁)

/-- List-level shape witness matching `FlattenTargetMatchList` with `dvs`. -/
inductive DataValsMatchFlattenList :
    ∀ {ss ts : List DataTy}, FlattenTargetMatchList ss ts → List DataVal → Prop where
  | nil : DataValsMatchFlattenList .nil []
  | cons {s : DataTy} {ss t₀ t₁ : List DataTy}
      {hm₀ : FlattenTargetMatch s t₀} {hm₁ : FlattenTargetMatchList ss t₁}
      {dv : DataVal} {dvs : List DataVal} :
      DataValMatchesFlatten hm₀ dv → DataValsMatchFlattenList hm₁ dvs →
      DataValsMatchFlattenList (.cons hm₀ hm₁) (dv :: dvs)

theorem DataValMatchesFlatten.of_hasPairShape :
    ∀ {s : DataTy} {ts : List DataTy} (hm : FlattenTargetMatch s ts) {dv : DataVal},
      DataValHasPairShape s dv → DataValMatchesFlatten hm dv
  | _, _, .exact d, dv, _ => .exact d dv
  | .pair _ _, _, .pair hm₀ hm₁, dv, hsh => by
    cases dv with
    | pair d₀ d₁ =>
      exact .pair (DataValMatchesFlatten.of_hasPairShape hm₀ hsh.1)
        (DataValMatchesFlatten.of_hasPairShape hm₁ hsh.2)
    | _ => cases hsh

theorem DataValsMatchFlattenList.of_forall2_hasPairShape :
    ∀ {ss ts : List DataTy} (hm : FlattenTargetMatchList ss ts) {dvs : List DataVal},
      List.Forall₂ DataValHasPairShape ss dvs → DataValsMatchFlattenList hm dvs
  | _, _, .nil, _, .nil => .nil
  | _, _, .cons hm₀ hm₁, _, .cons hsh₀ hsh₁ =>
    .cons (DataValMatchesFlatten.of_hasPairShape hm₀ hsh₀)
      (DataValsMatchFlattenList.of_forall2_hasPairShape hm₁ hsh₁)

theorem FlattenTargetMatch.head_sizeOf_le :
    ∀ {s : DataTy} {ts : List DataTy},
      FlattenTargetMatch s ts → ∃ t rest, ts = t :: rest ∧ sizeOf t ≤ sizeOf s
  | _, _, .exact d => ⟨d, [], rfl, Nat.le_refl _⟩
  | .pair s₀ s₁, _, .pair h₀ _ => by
    obtain ⟨t, rest, hts₀, hle⟩ := FlattenTargetMatch.head_sizeOf_le h₀
    refine ⟨t, rest ++ _, by rw [hts₀]; rfl, ?_⟩
    have hsz : sizeOf s₀ < sizeOf (DataTy.pair s₀ s₁) := by simp; omega
    omega

theorem FlattenTargetMatch.nonempty {s : DataTy} {ts : List DataTy}
    (hm : FlattenTargetMatch s ts) : ts ≠ [] := by
  obtain ⟨t, rest, rfl, _⟩ := hm.head_sizeOf_le
  simp

theorem FlattenTargetMatch.ne_pair_head {s₀ s₁ : DataTy} {ts₀ : List DataTy}
    (hm : FlattenTargetMatch s₀ ts₀) : ts₀.head? ≠ some (.pair s₀ s₁) := by
  obtain ⟨t, rest, rfl, hle⟩ := hm.head_sizeOf_le
  intro h
  simp only [List.head?_cons, Option.some.injEq] at h
  subst h
  have hlt : sizeOf s₀ < sizeOf (DataTy.pair s₀ s₁) := by simp; omega
  have hlt2 : sizeOf (DataTy.pair s₀ s₁) ≤ sizeOf s₀ := hle
  omega

theorem FlattenTargetMatchList.refl : ∀ ts : List DataTy, FlattenTargetMatchList ts ts
  | [] => .nil
  | t :: ts =>
    have h : [t] ++ ts = t :: ts := rfl
    h ▸ .cons (.exact t) (FlattenTargetMatchList.refl ts)

theorem FlattenTargetMatchList.of_eq {ss ts : List DataTy} (h : ss = ts) :
    FlattenTargetMatchList ss ts := h ▸ FlattenTargetMatchList.refl ts

theorem FlattenTargetMatchList.append :
    ∀ {ss₀ ss₁ ts₀ ts₁ : List DataTy},
      FlattenTargetMatchList ss₀ ts₀ → FlattenTargetMatchList ss₁ ts₁ →
      FlattenTargetMatchList (ss₀ ++ ss₁) (ts₀ ++ ts₁)
  | _, _, _, _, .nil, h₁ => h₁
  | _, _, _, _, .cons hm₀ hm₁, h₁ => by
    rw [List.cons_append, List.append_assoc]
    exact .cons hm₀ (FlattenTargetMatchList.append hm₁ h₁)

theorem flattenDataValToTys_self (d : DataTy) (ts : List DataTy) (dv : DataVal) :
    flattenDataValToTys d (d :: ts) dv = ([dv], ts) := by
  unfold flattenDataValToTys
  simp

theorem flattenDataValsToTys_self :
    ∀ (ts : List DataTy) (dvs : List DataVal),
      dvs.length = ts.length → flattenDataValsToTys ts ts dvs = dvs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | d :: ts, dv :: dvs, h => by
    simp only [flattenDataValsToTys, flattenDataValToTys_self, List.singleton_append]
    congr 1
    exact flattenDataValsToTys_self ts dvs (Nat.succ.inj h)

theorem FlattenTargetMatch.flatten_exists :
    ∀ {s : DataTy} {ts₀ : List DataTy} {hm : FlattenTargetMatch s ts₀} {dv : DataVal},
      DataValMatchesFlatten hm dv →
      ∃ flat, flat.length = ts₀.length ∧
        ∀ rest, flattenDataValToTys s (ts₀ ++ rest) dv = (flat, rest) := by
  intro s ts₀ hm dv hsh
  induction hsh with
  | exact d dv =>
    exact ⟨[dv], rfl, fun rest => flattenDataValToTys_self d rest dv⟩
  | @pair s₀ s₁ tsA tsB hm₀ hm₁ d₀ d₁ hsh₀ hsh₁ ih₀ ih₁ =>
    obtain ⟨flat₀, hlen₀, h0⟩ := ih₀
    obtain ⟨flat₁, hlen₁, h1⟩ := ih₁
    obtain ⟨t, r, htsA, _⟩ := hm₀.head_sizeOf_le
    have hne : (DataTy.pair s₀ s₁ == t) = Bool.false := by
      cases hbeq : (DataTy.pair s₀ s₁ == t) with
      | false => rfl
      | true =>
        have hhd := hm₀.ne_pair_head (s₁ := s₁)
        rw [htsA, List.head?_cons, (beq_iff_eq.mp hbeq).symm] at hhd
        exact absurd rfl hhd
    refine ⟨flat₀ ++ flat₁, by simp [hlen₀, hlen₁], fun rest => ?_⟩
    have heq_list : (tsA ++ tsB) ++ rest = t :: (r ++ tsB ++ rest) := by
      rw [htsA]; simp [List.append_assoc]
    rw [heq_list, flattenDataValToTys, hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrec0 : flattenDataValToTys s₀ (t :: (r ++ tsB ++ rest)) d₀ = (flat₀, tsB ++ rest) := by
      simpa [htsA, List.append_assoc] using h0 (tsB ++ rest)
    simp only [hrec0, h1 rest]

theorem FlattenTargetMatch.flatten_append {s : DataTy} {ts₀ rest : List DataTy} {dv : DataVal}
    {hm : FlattenTargetMatch s ts₀} (hsh : DataValMatchesFlatten hm dv) :
    flattenDataValToTys s (ts₀ ++ rest) dv = ((flattenDataValToTys s ts₀ dv).1, rest) ∧
    (flattenDataValToTys s ts₀ dv).1.length = ts₀.length := by
  obtain ⟨flat, hlen, hfor⟩ := FlattenTargetMatch.flatten_exists hsh
  have hnil := hfor []
  rw [List.append_nil] at hnil
  rw [hfor rest, hnil]
  exact ⟨rfl, hlen⟩

theorem FlattenTargetMatchList.flatten_append :
    ∀ {ss₀ ss₁ ts₀ ts₁ : List DataTy} {hm : FlattenTargetMatchList ss₀ ts₀}
      {dvs₀ dvs₁ : List DataVal},
      DataValsMatchFlattenList hm dvs₀ →
      flattenDataValsToTys (ss₀ ++ ss₁) (ts₀ ++ ts₁) (dvs₀ ++ dvs₁) =
        flattenDataValsToTys ss₀ ts₀ dvs₀ ++ flattenDataValsToTys ss₁ ts₁ dvs₁ ∧
      (flattenDataValsToTys ss₀ ts₀ dvs₀).length = ts₀.length := by
  intro ss₀ ss₁ ts₀ ts₁ hm dvs₀ dvs₁ hsh
  induction hsh with
  | nil => exact ⟨rfl, rfl⟩
  | @cons s ss t₀ t₁ hm₀ hm₁ dv dvs₀' hsh₀ hsh₁ ih =>
    obtain ⟨hflat₀, hlen₀⟩ := hm₀.flatten_append (rest := t₁ ++ ts₁) hsh₀
    obtain ⟨hflat₀_nil, _⟩ := hm₀.flatten_append (rest := t₁) hsh₀
    obtain ⟨hrest, hlen_rest⟩ := ih
    simp only [List.cons_append, flattenDataValsToTys, List.append_assoc]
    rw [hflat₀, hflat₀_nil]
    dsimp only
    rw [hrest]
    exact ⟨rfl, by simp [hlen₀, hlen_rest]⟩

theorem FlattenTargetMatchList.flatten_length {ss ts : List DataTy} {dvs : List DataVal}
    {hm : FlattenTargetMatchList ss ts} (hsh : DataValsMatchFlattenList hm dvs) :
    (flattenDataValsToTys ss ts dvs).length = ts.length :=
  (FlattenTargetMatchList.flatten_append (ss₁ := []) (ts₁ := []) (dvs₁ := []) hsh).2

theorem FlattenTargetMatchList.tgt_length_eq_flatten {ss ts : List DataTy} {dvs : List DataVal}
    {hm : FlattenTargetMatchList ss ts} (hsh : DataValsMatchFlattenList hm dvs) :
    ts.length = (flattenDataValsToTys ss ts dvs).length :=
  (FlattenTargetMatchList.flatten_length hsh).symm

theorem flattenDataValToTys_pair_of_match {s₀ s₁ : DataTy} {ts₀ ts₁ : List DataTy}
    {hm₀ : FlattenTargetMatch s₀ ts₀} {hm₁ : FlattenTargetMatch s₁ ts₁}
    {d₀ d₁ : DataVal}
    (hs₀ : DataValMatchesFlatten hm₀ d₀) (hs₁ : DataValMatchesFlatten hm₁ d₁) :
    (flattenDataValToTys (.pair s₀ s₁) (ts₀ ++ ts₁) (.pair d₀ d₁)).1 =
      (flattenDataValToTys s₀ ts₀ d₀).1 ++ (flattenDataValToTys s₁ ts₁ d₁).1 ∧
    (flattenDataValToTys s₀ ts₀ d₀).1.length = ts₀.length ∧
    (flattenDataValToTys s₁ ts₁ d₁).1.length = ts₁.length := by
  obtain ⟨f0, hl0, h0⟩ := FlattenTargetMatch.flatten_exists hs₀
  obtain ⟨f1, hl1, h1⟩ := FlattenTargetMatch.flatten_exists hs₁
  obtain ⟨t, r, hts₀, _⟩ := hm₀.head_sizeOf_le
  have hne : (DataTy.pair s₀ s₁ == t) = Bool.false := by
    cases hbeq : (DataTy.pair s₀ s₁ == t) with
    | false => rfl
    | true =>
      have hhd := hm₀.ne_pair_head (s₁ := s₁)
      rw [hts₀, List.head?_cons, (beq_iff_eq.mp hbeq).symm] at hhd
      exact absurd rfl hhd
  have h0_nil := h0 []
  have h1_nil := h1 []
  rw [List.append_nil] at h0_nil h1_nil
  have h0_ts1 : flattenDataValToTys s₀ (t :: (r ++ ts₁)) d₀ = (f0, ts₁) := by
    simpa [hts₀, List.append_assoc] using h0 ts₁
  have hpair : ts₀ ++ ts₁ = t :: (r ++ ts₁) := by rw [hts₀]; rfl
  rw [hpair, flattenDataValToTys, hne]
  simp only [Bool.false_eq_true, ↓reduceIte, h0_ts1, h1_nil]
  rw [h0_nil]
  exact ⟨rfl, hl0, hl1⟩

theorem wrapNestedMainBack_wpWithFail {hlc : HasLC} {GF : BundledGFunctors} {E : CoPset}
    {Eff : LeanDev.ITree.Effect} [_root_.Iris.InvGS_gen hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    {srcTys tgtTys : List DataTy} (b : BackClosure Eff) (inVals : List DataVal)
    (Φ : List DataVal → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs E Φ_fail (b inVals)
      (fun outVals => Φ (flattenDataValsToTys srcTys tgtTys outVals)) ⊢
    LeanDev.ITree.Iris.wpWithFail MSpecs E Φ_fail (wrapNestedMainBack srcTys tgtTys b inVals) Φ := by
  dsimp only [wrapNestedMainBack]
  rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  iintro Hwp
  iapply (LeanDev.ITree.Iris.wpWithFail_wand (MSpecs := MSpecs) (M := E) (Φ_fail := Φ_fail)) $$ [] Hwp
  iintro %outVals Hphi
  rw [LeanDev.ITree.Iris.wpWithFail_ret]
  imodintro
  iexact Hphi

theorem wrapNestedMainBack_wpWith {hlc : HasLC} {GF : BundledGFunctors} {E : CoPset}
    {Eff : LeanDev.ITree.Effect} [_root_.Iris.InvGS_gen hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (Φ_panic : IProp GF)
    {srcTys tgtTys : List DataTy} (b : BackClosure Eff) (inVals : List DataVal)
    (Φ : List DataVal → IProp GF) :
    LeanDev.ITree.Iris.wpWith MSpecs E Φ_panic (b inVals)
      (fun outVals => Φ (flattenDataValsToTys srcTys tgtTys outVals)) ⊢
    LeanDev.ITree.Iris.wpWith MSpecs E Φ_panic (wrapNestedMainBack srcTys tgtTys b inVals) Φ :=
  wrapNestedMainBack_wpWithFail MSpecs (.unwindOnly Φ_panic) b inVals Φ

theorem wrapNestedMainBack_ite_wpMWithFail {hlc : HasLC} {GF : BundledGFunctors} {E : CoPset}
    {Eff : LeanDev.ITree.Effect} [_root_.Iris.InvGS_gen hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (srcTys tgtTys : List DataTy) (bm : BackClosure Eff) (inVals : List DataVal)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List DataVal → IProp GF) :
    LeanDev.ITree.Iris.wpMWithFail E Φ_fail (bm inVals)
      (fun outVals => iprop(⌜outVals.length = srcTys.length⌝ ∗
        Ψ (flattenDataValsToTys srcTys tgtTys outVals))) ⊢
    LeanDev.ITree.Iris.wpMWithFail E Φ_fail
      ((if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm) inVals) Ψ := by
  by_cases heq : (srcTys == tgtTys) = Bool.true
  · simp only [heq, ↓reduceIte]
    have hst : srcTys = tgtTys := beq_iff_eq.mp heq
    iintro Hwp
    iapply (LeanDev.ITree.Iris.wpWithFail_wand (MSpecs := LeanDev.ITree.Iris.HasMagicSpecs.mspecs)
      (M := E) (Φ_fail := Φ_fail)) $$ [] Hwp
    iintro %outVals ⟨%hlen, Hpsi⟩
    have hself : flattenDataValsToTys srcTys tgtTys outVals = outVals := by
      rw [← hst]; exact flattenDataValsToTys_self srcTys outVals hlen
    rw [hself]
    iexact Hpsi
  · have hf : (srcTys == tgtTys) = Bool.false := Bool.eq_false_iff.mpr heq
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    iintro Hwp
    iapply (wrapNestedMainBack_wpWithFail (E := E) (MSpecs := LeanDev.ITree.Iris.HasMagicSpecs.mspecs)
      (Φ_fail := Φ_fail) (srcTys := srcTys) (tgtTys := tgtTys))
    iapply (LeanDev.ITree.Iris.wpWithFail_wand (MSpecs := LeanDev.ITree.Iris.HasMagicSpecs.mspecs)
      (M := E) (Φ_fail := Φ_fail)) $$ [] Hwp
    iintro %outVals ⟨_, Hpsi⟩
    iexact Hpsi

theorem wrapNestedMainBack_ite_wpMWith {hlc : HasLC} {GF : BundledGFunctors} {E : CoPset}
    {Eff : LeanDev.ITree.Effect} [_root_.Iris.InvGS_gen hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (srcTys tgtTys : List DataTy) (bm : BackClosure Eff) (inVals : List DataVal)
    (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF) :
    LeanDev.ITree.Iris.wpMWith E Φ_panic (bm inVals)
      (fun outVals => iprop(⌜outVals.length = srcTys.length⌝ ∗
        Ψ (flattenDataValsToTys srcTys tgtTys outVals))) ⊢
    LeanDev.ITree.Iris.wpMWith E Φ_panic
      ((if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm) inVals) Ψ :=
  wrapNestedMainBack_ite_wpMWithFail srcTys tgtTys bm inVals (.unwindOnly Φ_panic) Ψ

theorem bindCallBacksNestedAux_of_eq {Eff : LeanDev.ITree.Effect} {fd : FunDecl}
    {rs : List RegionVar} {As₁ As₂ : List RegionAbs} {bs : List (BackClosure Eff)}
    {ρ : SemEnv Eff}
    (hid : As₁.map RegionAbs.absId = As₂.map RegionAbs.absId)
    (hslot : As₁.map RegionAbs.allOutSlotData = As₂.map RegionAbs.allOutSlotData) :
    bindCallBacksNestedAux fd rs As₁ bs ρ = bindCallBacksNestedAux fd rs As₂ bs ρ := by
  induction rs generalizing As₁ As₂ bs ρ with
  | nil =>
    cases As₁ <;> cases As₂ <;> simp at hid <;> cases bs <;> rfl
  | cons r rs ih =>
    dsimp only [bindCallBacksNestedAux]
    split
    · cases As₁ with
      | nil => cases As₂ with | nil => rfl | cons _ _ => simp at hid
      | cons A₁p As₁0 =>
        cases As₂ with
        | nil => simp at hid
        | cons A₂p As₂0 =>
          cases As₁0 with
          | nil =>
            cases As₂0 with
            | nil => cases bs <;> rfl
            | cons _ _ => simp at hid
          | cons A₁m As₁' =>
            cases As₂0 with
            | nil => simp at hid
            | cons A₂m As₂' =>
              cases bs with
              | nil => rfl
              | cons bp bs0 =>
                cases bs0 with
                | nil => rfl
                | cons bm bs' =>
                  simp only [List.map_cons, List.cons.injEq] at hid hslot
                  dsimp only
                  rw [hid.1, hid.2.1, hslot.2.1]
                  exact ih hid.2.2 hslot.2.2
    · cases As₁ with
      | nil => cases As₂ with | nil => rfl | cons _ _ => simp at hid
      | cons A₁ As₁' =>
        cases As₂ with
        | nil => simp at hid
        | cons A₂ As₂' =>
          cases bs with
          | nil => rfl
          | cons b bs' =>
            simp only [List.map_cons, List.cons.injEq] at hid hslot
            dsimp only
            rw [hid.1]
            exact ih hid.2 hslot.2

end NestedPairFlattenPure

/-! ## Section 2: `bindCallBacksFor` & `ProjResMut` Pair-Shape Extraction -/

section BindCallBacksNestedAndShape

theorem getBack_bindCallBacksNestedAux_of_not_mem {Eff : LeanDev.ITree.Effect} {fd : FunDecl} :
    ∀ {rs : List RegionVar} {As : List RegionAbs} {bs : List (BackClosure Eff)}
      {ρ ρ' : SemEnv Eff} {a : AbsId},
      bindCallBacksNestedAux fd rs As bs ρ = some ρ' →
      a ∉ As.map RegionAbs.absId →
      ρ'.getBack a = ρ.getBack a
  | [], [], [], _, _, _, h, _ => by cases h; rfl
  | [], _ :: _, _, _, _, _, h, _ => by cases h
  | [], [], _ :: _, _, _, _, h, _ => by cases h
  | r :: rs, As, bs, ρ, ρ', a, h, hnot => by
    dsimp only [bindCallBacksNestedAux] at h
    split at h
    · cases As with
      | nil => cases h
      | cons Ap As0 =>
        cases As0 with
        | nil => cases bs <;> cases h
        | cons Am As' =>
          cases bs with
          | nil => cases h
          | cons bp bs0 =>
            cases bs0 with
            | nil => cases h
            | cons bm bs' =>
              simp only [List.map_cons, List.mem_cons, not_or] at hnot
              have hrec := getBack_bindCallBacksNestedAux_of_not_mem h hnot.2.2
              rw [hrec, SemEnv.getBack_setBack, ite_eq_right_iff.mpr (fun he => absurd he hnot.2.1),
                SemEnv.getBack_setBack, ite_eq_right_iff.mpr (fun he => absurd he hnot.1)]
    · cases As with
      | nil => cases h
      | cons A As' =>
        cases bs with
        | nil => cases h
        | cons b bs' =>
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          have hrec := getBack_bindCallBacksNestedAux_of_not_mem h hnot.2
          rw [hrec, SemEnv.getBack_setBack, ite_eq_right_iff.mpr (fun he => absurd he hnot.1)]

theorem bindCallBacksFor_buildNestedAbsList_hback {Eff : LeanDev.ITree.Effect}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hnoStatic : fd.regions.contains staticRegion = Bool.false := by decide)
    {As_extra : List RegionAbs}
    (hextra_static : As_extra.filter (!·.isStatic) = [] := by rfl) :
    let As_fin := buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr
    let As := As_fin ++ As_extra
    ∀ (backs : List (BackClosure Eff)) (ρ_in ρ_out : SemEnv Eff),
      (As_fin.map RegionAbs.absId).Nodup →
      bindCallBacksFor fd As backs ρ_in = some ρ_out →
      ∀ entry ∈ pairRegionsWithNestedBacks fd.regions fd.nestedInnerRegions backs,
        let aid_m := (lookupRegionAbsId? (absIds.zip fd.regions) entry.1).getD 0
        let aid_p := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) entry.1).getD 0
        if entry.2.1 then
          match entry.2.2 with
          | [bp, bm] =>
            let srcTys := fd.mainOutDataTysAt entry.1
            let A_m : RegionAbs :=
              { absId := aid_m, regions := [entry.1], vals := mainVals entry.1,
                projs := mainProjs entry.1, waitsOn := [aid_p], edgeOutTys := [],
                noPureShr := noPureShr }
            let tgtTys := A_m.allOutSlotData.map Prod.snd
            let bm' := if fd.nestedInnerRegions.isEmpty then bm
              else if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm
            ρ_out.getBack aid_p = some bp ∧ ρ_out.getBack aid_m = some bm'
          | _ => False
        else
          match entry.2.2 with
          | [bm] => ρ_out.getBack aid_m = some bm
          | _ => False := by
  intro As_fin As backs ρ_in ρ_out hnd_As hbind entry hentry
  have hfilt : As.filter (!·.isStatic) = As_fin := by
    dsimp only [As, As_fin]
    rw [List.filter_append, hextra_static, List.append_nil]
    exact filter_not_isStatic_buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
      outerOf pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr hnoStatic
  by_cases hem : fd.nestedInnerRegions.isEmpty = true
  · have hbind' : bindCallBacks As_fin backs (bindStaticCallBacks As ρ_in) = some ρ_out := by
      simpa [bindCallBacksFor, hem, hfilt] using hbind
    have hgo : ∀ (rs : List RegionVar) (bs : List (BackClosure Eff)) (ρ_cur : SemEnv Eff),
        ((rs.flatMap fun ρ =>
          let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0
          if fd.nestedInnerRegions.contains ρ then
            let id_pipe := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ).getD 0
            let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
            [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
                waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)],
                noPureShr := noPureShr },
              { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
                waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr } ]
          else
            let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
              (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
            [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
                waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr } ]).map RegionAbs.absId).Nodup →
        bindCallBacks (rs.flatMap fun ρ =>
          let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0
          if fd.nestedInnerRegions.contains ρ then
            let id_pipe := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ).getD 0
            let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
            [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
                waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)],
                noPureShr := noPureShr },
              { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
                waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr } ]
          else
            let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
              (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
            [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
                waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr } ]) bs ρ_cur = some ρ_out →
        ∀ e ∈ pairRegionsWithNestedBacks rs fd.nestedInnerRegions bs,
          let aid_m := (lookupRegionAbsId? (absIds.zip fd.regions) e.1).getD 0
          let aid_p := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) e.1).getD 0
          if e.2.1 then
            match e.2.2 with
            | [bp, bm] => ρ_out.getBack aid_p = some bp ∧ ρ_out.getBack aid_m = some bm
            | _ => False
          else
            match e.2.2 with
            | [bm] => ρ_out.getBack aid_m = some bm
            | _ => False := by
      intro rs
      induction rs with
      | nil =>
        intro bs _ _ _ e he
        simp [pairRegionsWithNestedBacks] at he
      | cons r rs ih =>
        intro bs ρ_cur hnd_r hbind_r e he
        have hni_f : fd.nestedInnerRegions.contains r = Bool.false := by
          cases hni : fd.nestedInnerRegions with
          | nil => rfl
          | cons _ _ => simp [hni] at hem
        simp only [List.flatMap_cons, hni_f, Bool.false_eq_true, ↓reduceIte,
          List.singleton_append] at hnd_r hbind_r
        simp only [pairRegionsWithNestedBacks, hni_f, Bool.false_eq_true, ↓reduceIte] at he
        cases bs with
        | nil => cases he
        | cons b bs' =>
          simp only [bindCallBacks] at hbind_r
          simp only [List.map_cons, List.nodup_cons] at hnd_r
          rcases List.mem_cons.mp he with rfl | he'
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [getBack_bindCallBacks_of_not_mem hbind_r hnd_r.1, SemEnv.getBack_setBack]
            simp only [↓reduceIte]
          · exact ih bs' _ hnd_r.2 hbind_r e he'
    have hfin := hgo fd.regions backs (bindStaticCallBacks As ρ_in) hnd_As hbind' entry hentry
    dsimp only at hfin ⊢
    rcases entry with ⟨er, ⟨eb, ebs⟩⟩
    cases eb
    · exact hfin
    · rcases ebs with _ | ⟨bp, _ | ⟨bm, _ | _⟩⟩ <;> try exact False.elim hfin
      simp only [↓reduceIte, hem] at hfin ⊢
      exact hfin
  · have hbind' : bindCallBacksNestedAux fd fd.regions As_fin backs (bindStaticCallBacks As ρ_in) = some ρ_out := by
      simpa [bindCallBacksFor, hem, hfilt] using hbind
    have hgo : ∀ (rs : List RegionVar) (bs : List (BackClosure Eff)) (ρ_cur : SemEnv Eff),
        ((rs.flatMap fun ρ =>
          let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0
          if fd.nestedInnerRegions.contains ρ then
            let id_pipe := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ).getD 0
            let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
            [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
                waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)],
                noPureShr := noPureShr },
              { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
                waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr } ]
          else
            let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
              (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
            [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
                waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr } ]).map RegionAbs.absId).Nodup →
        bindCallBacksNestedAux fd rs (rs.flatMap fun ρ =>
          let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0
          if fd.nestedInnerRegions.contains ρ then
            let id_pipe := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ).getD 0
            let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
            [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
                waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)],
                noPureShr := noPureShr },
              { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
                waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr } ]
          else
            let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
              (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
            [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
                waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr } ]) bs ρ_cur = some ρ_out →
        ∀ e ∈ pairRegionsWithNestedBacks rs fd.nestedInnerRegions bs,
          let aid_m := (lookupRegionAbsId? (absIds.zip fd.regions) e.1).getD 0
          let aid_p := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) e.1).getD 0
          if e.2.1 then
            match e.2.2 with
            | [bp, bm] =>
              let srcTys := fd.mainOutDataTysAt e.1
              let A_m : RegionAbs :=
                { absId := aid_m, regions := [e.1], vals := mainVals e.1,
                  projs := mainProjs e.1, waitsOn := [aid_p], edgeOutTys := [],
                  noPureShr := noPureShr }
              let tgtTys := A_m.allOutSlotData.map Prod.snd
              let bm' := if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm
              ρ_out.getBack aid_p = some bp ∧ ρ_out.getBack aid_m = some bm'
            | _ => False
          else
            match e.2.2 with
            | [bm] => ρ_out.getBack aid_m = some bm
            | _ => False := by
      intro rs
      induction rs with
      | nil =>
        intro bs _ _ _ e he
        simp [pairRegionsWithNestedBacks] at he
      | cons r rs ih =>
        intro bs ρ_cur hnd_r hbind_r e he
        by_cases hni : fd.nestedInnerRegions.contains r = Bool.true
        · simp only [List.flatMap_cons, hni, ↓reduceIte, List.cons_append] at hnd_r hbind_r
          simp only [pairRegionsWithNestedBacks, hni, ↓reduceIte] at he
          rcases bs with _ | ⟨bp, _ | ⟨bm, rest⟩⟩ <;> try (cases he; done)
          dsimp only [bindCallBacksNestedAux] at hbind_r
          rw [hni] at hbind_r
          simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or,
            List.nil_append] at hnd_r hbind_r
          rcases List.mem_cons.mp he with rfl | he'
          · simp only [↓reduceIte]
            have hp_eq := getBack_bindCallBacksNestedAux_of_not_mem hbind_r hnd_r.1.2
            have hm_eq := getBack_bindCallBacksNestedAux_of_not_mem hbind_r hnd_r.2.1
            rw [hp_eq, hm_eq]
            refine ⟨?_, ?_⟩
            · rw [SemEnv.getBack_setBack, ite_eq_right_iff.mpr (fun heq => absurd heq hnd_r.1.1),
                SemEnv.getBack_setBack]
              simp only [↓reduceIte]
            · rw [SemEnv.getBack_setBack]
              simp only [↓reduceIte]
          · exact ih rest _ hnd_r.2.2 hbind_r e he'
        · have hnf : fd.nestedInnerRegions.contains r = Bool.false := Bool.eq_false_iff.mpr hni
          simp only [List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
            List.singleton_append] at hnd_r hbind_r
          simp only [pairRegionsWithNestedBacks, hnf, Bool.false_eq_true, ↓reduceIte] at he
          cases bs with
          | nil => cases he
          | cons b rest =>
            dsimp only [bindCallBacksNestedAux] at hbind_r
            rw [hnf] at hbind_r
            simp only [List.map_cons, List.nodup_cons] at hnd_r
            rcases List.mem_cons.mp he with rfl | he'
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [getBack_bindCallBacksNestedAux_of_not_mem hbind_r hnd_r.1,
                SemEnv.getBack_setBack]
              simp only [↓reduceIte]
            · exact ih rest _ hnd_r.2 hbind_r e he'
    have hfin := hgo fd.regions backs (bindStaticCallBacks As ρ_in) hnd_As hbind' entry hentry
    dsimp only at hfin ⊢
    rcases entry with ⟨er, ⟨eb, ebs⟩⟩
    cases eb
    · exact hfin
    · rcases ebs with _ | ⟨bp, _ | ⟨bm, _ | _⟩⟩ <;> try exact False.elim hfin
      simp only [hem, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
      exact hfin

theorem OwnPlainValTy_pairShape :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      OwnPlainValTy τ v hv → DataValHasPairShape (eraseTyData τ) hv := by
  intro τ v hv h
  induction h with
  | pair _ _ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  | _ => exact trivial

/-- `Ty`-indexed witness matching `τ`'s `giveBackDataTy [r] τ` against `ts`
    (splitting only across `Ty.pair` nodes where both sides project). -/
inductive TyFlattenTargetMatch (r : RegionVar) : Ty → List DataTy → Prop where
  | exact (τ : Ty) : TyFlattenTargetMatch r τ [giveBackDataTy [r] τ]
  | pair {τ₀ τ₁ : Ty} {ts₀ ts₁ : List DataTy}
      (hg₀ : (giveBackDataTy? [r] τ₀).isSome = Bool.true)
      (hg₁ : (giveBackDataTy? [r] τ₁).isSome = Bool.true) :
      TyFlattenTargetMatch r τ₀ ts₀ → TyFlattenTargetMatch r τ₁ ts₁ →
      TyFlattenTargetMatch r (.pair τ₀ τ₁) (ts₀ ++ ts₁)
  | pairLeft {τ₀ τ₁ : Ty} {ts₀ : List DataTy}
      (hg₀ : (giveBackDataTy? [r] τ₀).isSome = Bool.true)
      (hg₁ : giveBackDataTy? [r] τ₁ = none) :
      TyFlattenTargetMatch r τ₀ ts₀ → TyFlattenTargetMatch r (.pair τ₀ τ₁) ts₀
  | pairRight {τ₀ τ₁ : Ty} {ts₁ : List DataTy}
      (hg₀ : giveBackDataTy? [r] τ₀ = none)
      (hg₁ : (giveBackDataTy? [r] τ₁).isSome = Bool.true) :
      TyFlattenTargetMatch r τ₁ ts₁ → TyFlattenTargetMatch r (.pair τ₀ τ₁) ts₁

theorem TyFlattenTargetMatch.toData {r : RegionVar} :
    ∀ {τ : Ty} {ts : List DataTy},
      TyFlattenTargetMatch r τ ts → FlattenTargetMatch (giveBackDataTy [r] τ) ts
  | _, _, .exact τ => .exact (giveBackDataTy [r] τ)
  | .pair τ₀ τ₁, _, .pair hg₀ hg₁ h₀ h₁ => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : giveBackDataTy [r] (.pair τ₀ τ₁) =
        .pair (giveBackDataTy [r] τ₀) (giveBackDataTy [r] τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hgb]
    rw [hgd]
    exact .pair h₀.toData h₁.toData
  | .pair τ₀ τ₁, _, .pairLeft hg₀ hg₁ h₀ => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    have hgd : giveBackDataTy [r] (.pair τ₀ τ₁) = giveBackDataTy [r] τ₀ := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hg₁]
    rw [hgd]
    exact h₀.toData
  | .pair τ₀ τ₁, _, .pairRight hg₀ hg₁ h₁ => by
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : giveBackDataTy [r] (.pair τ₀ τ₁) = giveBackDataTy [r] τ₁ := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hg₀, hgb]
    rw [hgd]
    exact h₁.toData

inductive TyFlattenTargetMatchList (r : RegionVar) : List Ty → List DataTy → Prop where
  | nil : TyFlattenTargetMatchList r [] []
  | cons {τ : Ty} {τs : List Ty} {t₀ t₁ : List DataTy} :
      TyFlattenTargetMatch r τ t₀ → TyFlattenTargetMatchList r τs t₁ →
      TyFlattenTargetMatchList r (τ :: τs) (t₀ ++ t₁)

theorem TyFlattenTargetMatchList.toData {r : RegionVar} :
    ∀ {τs : List Ty} {tgtTys : List DataTy},
      TyFlattenTargetMatchList r τs tgtTys →
      FlattenTargetMatchList (τs.map (giveBackDataTy [r])) tgtTys
  | _, _, .nil => .nil
  | _, _, .cons hm₀ hm₁ => .cons hm₀.toData hm₁.toData

theorem TyFlattenTargetMatchList.refl (r : RegionVar) :
    ∀ τs : List Ty, TyFlattenTargetMatchList r τs (τs.map (giveBackDataTy [r]))
  | [] => .nil
  | τ :: τs => by
    rw [List.map_cons, ← List.singleton_append]
    exact .cons (.exact τ) (TyFlattenTargetMatchList.refl r τs)

theorem TyFlattenTargetMatchList.append {r : RegionVar} :
    ∀ {τs₀ τs₁ : List Ty} {ts₀ ts₁ : List DataTy},
      TyFlattenTargetMatchList r τs₀ ts₀ → TyFlattenTargetMatchList r τs₁ ts₁ →
      TyFlattenTargetMatchList r (τs₀ ++ τs₁) (ts₀ ++ ts₁)
  | _, _, _, _, .nil, h₁ => h₁
  | _, _, _, _, .cons hm₀ hm₁, h₁ => by
    rw [List.cons_append, List.append_assoc]
    exact .cons hm₀ (hm₁.append h₁)

theorem DataValMatchesFlatten_cast {s s' : DataTy} {ts : List DataTy}
    {hm : FlattenTargetMatch s ts} {hm' : FlattenTargetMatch s' ts}
    (hs : s = s') {dv : DataVal} :
    DataValMatchesFlatten hm dv → DataValMatchesFlatten hm' dv := by
  subst hs; exact id

theorem ProjResMut_tyMatchesFlatten {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ {τ : Ty} {ts : List DataTy} {hm : TyFlattenTargetMatch r τ ts}
      (v_llbc : LLBC.Val) (hv : DataVal),
      ProjResMut (GF := GF) γt [r] τ v_llbc hv ⊢
        ⌜DataValMatchesFlatten hm.toData hv⌝ ∗
        ProjResMut (GF := GF) γt [r] τ v_llbc hv
  | _, _, .exact τ, _, hv => by
    iintro H; isplitl []; · ipureintro; exact .exact _ hv
    · iexact H
  | .pair τ₀ τ₁, _, .pair hg₀ hg₁ h₀ h₁, v_llbc, hv => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : DataTy.pair (giveBackDataTy [r] τ₀) (giveBackDataTy [r] τ₁) =
        giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hgb]
    dsimp only [ProjResMut]; rw [hga, hgb]
    cases v_llbc with
    | pair v₀ v₁ =>
      cases hv with
      | pair gb₀ gb₁ =>
        iintro ⟨H0, H1⟩
        icases ProjResMut_tyMatchesFlatten (hm := h₀) v₀ gb₀ $$ H0 with ⟨%hs0, H0'⟩
        icases ProjResMut_tyMatchesFlatten (hm := h₁) v₁ gb₁ $$ H1 with ⟨%hs1, H1'⟩
        isplitl []
        · ipureintro
          exact DataValMatchesFlatten_cast hgd (.pair hs0 hs1)
        · isplitl [H0']; · iexact H0'
          · iexact H1'
      | _ => iintro Hfalse; iexfalso; iexact Hfalse
    | _ => iintro Hfalse; iexfalso; iexact Hfalse
  | .pair τ₀ τ₁, _, .pairLeft hg₀ hg₁ h₀, v_llbc, hv => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    have hgd : giveBackDataTy [r] τ₀ = giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hg₁]
    dsimp only [ProjResMut]; rw [hga, hg₁]
    cases v_llbc with
    | pair v₀ v₁ =>
      iintro H0
      icases ProjResMut_tyMatchesFlatten (hm := h₀) v₀ hv $$ H0 with ⟨%hs0, H0'⟩
      isplitl []
      · ipureintro; exact DataValMatchesFlatten_cast hgd hs0
      · iexact H0'
    | _ => iintro Hfalse; iexfalso; iexact Hfalse
  | .pair τ₀ τ₁, _, .pairRight hg₀ hg₁ h₁, v_llbc, hv => by
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : giveBackDataTy [r] τ₁ = giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hg₀, hgb]
    dsimp only [ProjResMut]; rw [hg₀, hgb]
    cases v_llbc with
    | pair v₀ v₁ =>
      iintro H1
      icases ProjResMut_tyMatchesFlatten (hm := h₁) v₁ hv $$ H1 with ⟨%hs1, H1'⟩
      isplitl []
      · ipureintro; exact DataValMatchesFlatten_cast hgd hs1
      · iexact H1'
    | _ => iintro Hfalse; iexfalso; iexact Hfalse

theorem concreteProjMut_tyMatchesFlatten {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ (slots : List (Ty × LLBC.Val)) {tgtTys : List DataTy}
      {hm : TyFlattenTargetMatchList r (slots.map Prod.fst) tgtTys}
      (hvs : List DataVal),
      concreteProjMut (GF := GF) γt r slots hvs ⊢
        ⌜DataValsMatchFlattenList hm.toData hvs⌝ ∗
        concreteProjMut (GF := GF) γt r slots hvs
  | [], _, hm, [] => by
    cases hm
    dsimp only [concreteProjMut]
    iintro Htr; isplitl []; · ipureintro; exact .nil
    · iexact Htr
  | [], _, _, _ :: _ | _ :: _, _, _, [] => by
    dsimp only [concreteProjMut]
    iintro Hfalse; iexfalso; iexact Hfalse
  | (τ, v_llbc) :: slots, _, hm, hv :: hvs => by
    cases hm with
    | cons hm₀ hm₁ =>
      dsimp only [concreteProjMut]
      iintro ⟨H0, H1⟩
      icases ProjResMut_tyMatchesFlatten (hm := hm₀) v_llbc hv $$ H0 with ⟨%hs0, H0'⟩
      icases concreteProjMut_tyMatchesFlatten slots (hm := hm₁) hvs $$ H1 with ⟨%hs1, H1'⟩
      isplitl []
      · ipureintro; exact .cons hs0 hs1
      · isplitl [H0']; · iexact H0'
        · iexact H1'

end BindCallBacksNestedAndShape

/-! ## Section 3: Generalized Inner `ProjInput` / `ProjInputNested` Dual-Mut Matching -/

section NestedPairInnerMatch

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

theorem projInputNested_dir_eq_nil_of_giveBack_none {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      giveBackDataTy? [r] τ = none →
      dir.flatMap activeBorrowMutTys = [] := by
  intro allowAny v τ dir nest projs pipe hpi hg
  induction hpi with
  | base h => exact projInput_dir_eq_nil_of_giveBack_none h hg
  | pair _ _ iha ihb =>
    unfold giveBackDataTy? combinePairBackTy at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    rw [List.flatMap_append, iha hga, ihb hgb, List.nil_append]
  | sumLeft _ _ _ iha =>
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact iha hga
  | sumRight _ _ _ ihb =>
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact ihb hgb
  | @mutNested _ _ _ ρ' _ _ _ _ _ _ _ _ _ =>
    dsimp only [giveBackDataTy?] at hg
    by_cases hrr : (r == ρ') = Bool.true
    · have hc : ([r].contains ρ') = Bool.true := by simp [beq_iff_eq.mp hrr]
      rw [hc] at hg; cases hg
    · have hrf : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr hrr
      simp [hrf]
  | symProjInner _ _ _ _ => rfl

theorem projInputNested_noMutProjBorrows_of_giveBack_none {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      τ.hasNestedMut = Bool.false →
      giveBackDataTy? [r] τ = none →
      ∀ p ∈ projs, p.isProjBorrows = Bool.false ∨
        ∃ σ τ_p R, p = .projBorrows σ τ_p R ∧ giveBackDataTy? R τ_p = none := by
  intro allowAny v τ dir nest projs pipe hpi hnn hg p hp
  induction hpi with
  | base h => exact projInput_noMutProjBorrows_of_giveBack_none h hg p hp
  | pair _ _ iha ihb =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    unfold giveBackDataTy? combinePairBackTy at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    rcases List.mem_append.mp hp with hp0 | hp1
    · exact iha hnn.1 hga hp0
    · exact ihb hnn.2 hgb hp1
  | sumLeft _ _ _ iha =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact iha hnn.1 hga hp
  | sumRight _ _ _ ihb =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact ihb hnn.2 hgb hp
  | mutNested hbor hflat _ _ _ => simp [Ty.hasNestedMut, hbor, hflat] at hnn
  | symProjInner _ _ _ _ =>
    simp only [List.mem_singleton] at hp; rw [hp]; exact .inr ⟨_, _, _, rfl, hg⟩

private theorem pi_giveBackDataTy?_none_of_containsRegion_false {r : RegionVar}
    {τ : Ty} (h : τ.containsRegion r = Bool.false) : giveBackDataTy? [r] τ = none :=
  giveBackDataTy?_eq_none_of_containsAnyRegion_false (R := [r]) (by simp [Ty.containsAnyRegion, h])

private theorem pi_subHasMutAt_false_of_giveBack_none {r : RegionVar} :
    ∀ (v : Val) (τ : Ty), giveBackDataTy? [r] τ = none →
      subHasConcreteMutAt r v τ = Bool.false ∧ subHasSymMutAt r v τ = Bool.false := by
  intro v τ hg
  induction v generalizing τ with
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      unfold giveBackDataTy? combinePairBackTy at hg
      cases hga : giveBackDataTy? [r] τ₀ <;> cases hgb : giveBackDataTy? [r] τ₁ <;>
        rw [hga, hgb] at hg <;> try cases hg
      obtain ⟨hc0, hs0⟩ := ih₀ τ₀ hga
      obtain ⟨hc1, hs1⟩ := ih₁ τ₁ hgb
      exact ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hs0, hs1]⟩
    | _ => simp [subHasConcreteMutAt, subHasSymMutAt, hg]
  | symB _ _ => simp [subHasConcreteMutAt, subHasSymMutAt, hg]
  | lit _ | rawPtr _ _ _ | left _ _ | right _ _ | bot _ | loanMut _ _ | borrowMut _ _
  | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [subHasConcreteMutAt, subHasSymMutAt, hg]

theorem absMutBorrowOutputsNested_single_plain_pi {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF}
    {ℓ : Loan} {τ_leaf : Ty} {hv : DataVal}
    (hnb : τ_leaf.hasBorrows = Bool.false) :
    (iprop(∃ v_in_llbc : LLBC.Val,
      ⌜τ_leaf.hasBorrows = Bool.false ∧ OwnPlainValTy τ_leaf v_in_llbc hv⌝ ∗
      (L ℓ ↦mut[γt] v_in_llbc))) ⊢
      absMutBorrowOutputsNested (GF := GF) γt L ctx [(ℓ, τ_leaf)] [hv] := by
  dsimp only [absMutBorrowOutputsNested]
  have hn : isNestedMutSlot τ_leaf = Bool.false := by simp [isNestedMutSlot, hnb]
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨%vin, %hp, Hpt⟩
  isplitl [Hpt]
  · iexists vin; iframe Hpt; ipureintro; exact hp.2
  · ipureintro; trivial

theorem absMutBorrowOutputsNested_append_pi {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs : List DataVal},
      hvs.length = slots₀.length + slots₁.length →
      (∀ p ∈ slots₀ ++ slots₁, isNestedMutSlot p.2 = Bool.false) →
      absMutBorrowOutputsNested (GF := GF) γt L ctx (slots₀ ++ slots₁) hvs ⊣⊢
        absMutBorrowOutputsNested (GF := GF) γt L ctx slots₀ (hvs.take slots₀.length) ∗
        absMutBorrowOutputsNested (GF := GF) γt L ctx slots₁ (hvs.drop slots₀.length)
  | [], slots₁, hvs, _, _ => by
    simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero, absMutBorrowOutputsNested]
    exact BI.emp_sep.symm
  | (ℓ, τ) :: slots₀, slots₁, hv :: hvs, hlen, hnn => by
    have hnn0 : isNestedMutSlot τ = Bool.false := hnn (ℓ, τ) (.head _)
    have htl := absMutBorrowOutputsNested_append_pi (γt := γt) (L := L)
      (ctx := ctx) (slots₀ := slots₀) (slots₁ := slots₁)
      (hvs := hvs) (by simp at hlen; omega) (fun p hp => hnn p (.tail _ hp))
    dsimp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      absMutBorrowOutputsNested]
    simp only [hnn0, Bool.false_eq_true, ↓reduceIte]
    exact (BI.sep_congr_right htl).trans BI.sep_assoc.symm
  | _ :: _, _, [], hlen, _ => by simp at hlen; omega

theorem TyFlattenTargetMatch.giveBack_eq_of_some {r : RegionVar} {τ : Ty} {dty : DataTy}
    (h : giveBackDataTy? [r] τ = some dty) : giveBackDataTy [r] τ = dty := by
  simp [giveBackDataTy, h]

private theorem hasMutBorrows_false_of_canUnfoldShared_pi :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasMutBorrows = Bool.false := by
  intro τ h
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at h
    simp [Ty.hasMutBorrows, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih =>
    simp only [Ty.canUnfoldShared] at h
    exact ih h
  | bool | int | unit => rfl
  | rawPtr _ | refMut _ _ | sum _ _ | unsafeCell _ | adt _ =>
    simp [Ty.canUnfoldShared] at h

private theorem projInput_projs_eq_nil_of_canUnfoldShared_pi {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ dir projs → τ.canUnfoldShared = Bool.true → projs = [] := by
  intro v τ dir projs hpi hunf
  induction hpi with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ => rfl
  | sharedNested _ hunf_in _ _ _ ih => exact ih hunf_in
  | «mut» _ | sumLeft _ _ _ _ | sumRight _ _ _ _ => simp [Ty.canUnfoldShared] at hunf
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp [ih₀ hunf.1, ih₁ hunf.2]
  | @symProj _ _ τ _ _ _ hhead _ =>
    cases τ <;> first | (simp [Ty.isSymProjHead] at hhead; done) | simp [Ty.canUnfoldShared] at hunf

theorem projInput_inner_mutProj_match_gen {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {allowAny : Bool} {v_in : Val} {τ_in : Ty} {v_in_llbc : LLBC.Val}
      {innerDir : List Val} {innerProjs : List AbsProj},
      WellTypedArgNested Ω regions allowAny v_in τ_in →
      WellTypedArgLLBCFacts L S_sym τ_in v_in v_in_llbc →
      τ_in.flatMut = Bool.true →
      τ_in.noNestedMutInSum = Bool.true →
      τ_in.nestedPairCleanAt r = Bool.true →
      !(subHasConcreteMutAt r v_in τ_in && subHasSymMutAt r v_in τ_in) = Bool.true →
      ProjInput Ω r v_in τ_in innerDir innerProjs →
      (giveBackDataTy? [r] τ_in = none →
        subHasConcreteMutAt r v_in τ_in = Bool.false ∧
        subHasSymMutAt r v_in τ_in = Bool.false ∧
        innerDir.flatMap activeBorrowMutTys = [] ∧
        innerProjs.filterMap AbsProj.projBorrowsSlotData? = [] ∧
        ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym innerProjs [])) ∧
      (∀ dty, giveBackDataTy? [r] τ_in = some dty →
        (subHasConcreteMutAt r v_in τ_in = Bool.true ∧
         subHasSymMutAt r v_in τ_in = Bool.false ∧
         innerProjs.filterMap AbsProj.projBorrowsSlotData? = [] ∧
         ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym innerProjs []) ∧
         (innerDir.flatMap activeBorrowMutTys ≠ []) ∧
         (∀ p ∈ innerDir.flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
         TyFlattenTargetMatch r τ_in ((innerDir.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
         (∀ (ctx : NestedResCtx GF) hv,
           ProjResMut (GF := GF) γt [r] τ_in v_in_llbc hv ⊢
             absMutBorrowOutputsNested (GF := GF) γt L ctx
               (innerDir.flatMap activeBorrowMutTys)
               (flattenDataValToTys dty ((innerDir.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hv).1)) ∨
        (subHasConcreteMutAt r v_in τ_in = Bool.false ∧
         subHasSymMutAt r v_in τ_in = Bool.true ∧
         innerDir.flatMap activeBorrowMutTys = [] ∧
         (innerProjs.filterMap AbsProj.projBorrowsSlotData? ≠ []) ∧
         TyFlattenTargetMatch r τ_in ((innerProjs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) ∧
         (∀ hv,
           ProjResMut (GF := GF) γt [r] τ_in v_in_llbc hv ⊢
             absProjMutOutputs (GF := GF) γt S_sym innerProjs
               (flattenDataValToTys dty ((innerProjs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1))) := by
  intro allowAny v_in τ_in v_in_llbc innerDir innerProjs hwt hfacts hflat hnsum hclean hmix hpi
  induction hpi generalizing allowAny v_in_llbc with
  | @ignore v_ig τ_ig hnoReg =>
    have hg := pi_giveBackDataTy?_none_of_containsRegion_false hnoReg
    obtain ⟨hsc, hss⟩ := pi_subHasMutAt_false_of_giveBack_none v_ig τ_ig hg
    exact ⟨fun _ => ⟨hsc, hss, rfl, rfl, .rfl⟩, fun _ h => by rw [hg] at h; cases h⟩
  | @pair v₀ v₁ τ₀ τ₁ dir₀ dir₁ ps₀ ps₁ h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.flatMut, Ty.noNestedMutInSum, Ty.nestedPairCleanAt,
      Bool.and_eq_true] at hflat hnsum hclean
    have hm' := hmix
    simp only [subHasConcreteMutAt, subHasSymMutAt, Bool.not_eq_true'] at hm'
    have hmix_or : (subHasConcreteMutAt r v₀ τ₀ || subHasConcreteMutAt r v₁ τ₁) = Bool.false ∨
        (subHasSymMutAt r v₀ τ₀ || subHasSymMutAt r v₁ τ₁) = Bool.false :=
      Bool.and_eq_false_iff.mp hm'
    have hmix0 : !(subHasConcreteMutAt r v₀ τ₀ && subHasSymMutAt r v₀ τ₀) = Bool.true := by
      simp only [Bool.not_eq_true']; apply Bool.and_eq_false_iff.mpr
      rcases hmix_or with h | h
      · exact .inl (Bool.or_eq_false_iff.mp h).1
      · exact .inr (Bool.or_eq_false_iff.mp h).1
    have hmix1 : !(subHasConcreteMutAt r v₁ τ₁ && subHasSymMutAt r v₁ τ₁) = Bool.true := by
      simp only [Bool.not_eq_true']; apply Bool.and_eq_false_iff.mpr
      rcases hmix_or with h | h
      · exact .inl (Bool.or_eq_false_iff.mp h).2
      · exact .inr (Bool.or_eq_false_iff.mp h).2
    have pairComb :
        ∀ (hw₀ : WellTypedArgNested Ω regions allowAny v₀ τ₀)
          (hw₁ : WellTypedArgNested Ω regions allowAny v₁ τ₁),
          (giveBackDataTy? [r] (.pair τ₀ τ₁) = none →
            subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
            subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
            (dir₀ ++ dir₁).flatMap activeBorrowMutTys = [] ∧
            (ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData? = [] ∧
            ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) [])) ∧
          (∀ dty, giveBackDataTy? [r] (.pair τ₀ τ₁) = some dty →
            (subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.true ∧
             subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
             (ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData? = [] ∧
             ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) []) ∧
             ((dir₀ ++ dir₁).flatMap activeBorrowMutTys ≠ []) ∧
             (∀ p ∈ (dir₀ ++ dir₁).flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
             TyFlattenTargetMatch r (.pair τ₀ τ₁)
               (((dir₀ ++ dir₁).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
             (∀ (ctx : NestedResCtx GF) hv,
               ProjResMut (GF := GF) γt [r] (.pair τ₀ τ₁) v_in_llbc hv ⊢
                 absMutBorrowOutputsNested (GF := GF) γt L ctx
                   ((dir₀ ++ dir₁).flatMap activeBorrowMutTys)
                   (flattenDataValToTys dty
                     (((dir₀ ++ dir₁).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hv).1)) ∨
            (subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
             subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.true ∧
             (dir₀ ++ dir₁).flatMap activeBorrowMutTys = [] ∧
             ((ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData? ≠ []) ∧
             TyFlattenTargetMatch r (.pair τ₀ τ₁)
               (((ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) ∧
             (∀ hv,
               ProjResMut (GF := GF) γt [r] (.pair τ₀ τ₁) v_in_llbc hv ⊢
                 absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁)
                   (flattenDataValToTys dty
                     (((ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1))) := by
      intro hw₀ hw₁
      obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
      obtain ⟨hn0, hs0⟩ := ih₀ hw₀ hf0 hflat.1 hnsum.1 hclean.1 hmix0
      obtain ⟨hn1, hs1⟩ := ih₁ hw₁ hf1 hflat.2 hnsum.2 hclean.2 hmix1
      refine ⟨fun hg => ?_, fun dty hg => ?_⟩
      · unfold giveBackDataTy? combinePairBackTy at hg
        rcases hga : giveBackDataTy? [r] τ₀ with _ | d₀ <;>
          rcases hgb : giveBackDataTy? [r] τ₁ with _ | d₁ <;>
          rw [hga, hgb] at hg <;> try cases hg
        obtain ⟨hc0, hsym0, hd0, hf0', he0⟩ := hn0 hga
        obtain ⟨hc1, hsym1, hd1, hf1', he1⟩ := hn1 hgb
        refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
          by simp [List.flatMap_append, hd0, hd1],
          by simp [List.filterMap_append, hf0', hf1'], ?_⟩
        have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
          (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
        exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
      · unfold giveBackDataTy? combinePairBackTy at hg
        rcases hga : giveBackDataTy? [r] τ₀ with _ | d₀ <;>
          rcases hgb : giveBackDataTy? [r] τ₁ with _ | d₁ <;>
          rw [hga, hgb] at hg <;> try cases hg
        · obtain ⟨hc0, hsym0, hd0, hf0', he0⟩ := hn0 hga
          rcases hs1 dty hgb with ⟨hc1, hsym1, hf1', he1, hne1, hm1, htf1, hk1⟩ |
              ⟨hc1, hsym1, hd1, hf1', htf1, hk1⟩
          · left
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.filterMap_append, hf0', hf1'], ?_,
              by simp [List.flatMap_append, hd0, hne1],
              fun p hp => by rw [List.flatMap_append, hd0] at hp; exact hm1 p hp, ?_, fun ctx hv => ?_⟩
            · have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
            · rw [List.flatMap_append, hd0, List.nil_append]
              exact .pairRight hga (by simp [hgb]) htf1
            · rw [List.flatMap_append, hd0, List.nil_append]
              dsimp only [ProjResMut]; rw [hga, hgb]
              exact hk1 ctx hv
          · right
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.flatMap_append, hd0, hd1],
              by simp [List.filterMap_append, hf0', hf1'], ?_, fun hv => ?_⟩
            · rw [List.filterMap_append, hf0', List.nil_append]
              exact .pairRight hga (by simp [hgb]) htf1
            · rw [List.filterMap_append, hf0', List.nil_append]
              dsimp only [ProjResMut]; rw [hga, hgb]
              have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := [])
                (hvs₁ := (flattenDataValToTys dty ((ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1)
                (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 (hk1 hv)).trans happ.mpr)
        · obtain ⟨hc1, hsym1, hd1, hf1', he1⟩ := hn1 hgb
          rcases hs0 dty hga with ⟨hc0, hsym0, hf0', he0, hne0, hm0, htf0, hk0⟩ |
              ⟨hc0, hsym0, hd0, hf0', htf0, hk0⟩
          · left
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.filterMap_append, hf0', hf1'], ?_,
              by simp [List.flatMap_append, hd1, hne0],
              fun p hp => by rw [List.flatMap_append, hd1, List.append_nil] at hp; exact hm0 p hp,
              ?_, fun ctx hv => ?_⟩
            · have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
            · rw [List.flatMap_append, hd1, List.append_nil]
              exact .pairLeft (by simp [hga]) hgb htf0
            · rw [List.flatMap_append, hd1, List.append_nil]
              dsimp only [ProjResMut]; rw [hga, hgb]
              exact hk0 ctx hv
          · right
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.flatMap_append, hd0, hd1],
              by simp [List.filterMap_append, hf0', hf1'], ?_, fun hv => ?_⟩
            · rw [List.filterMap_append, hf1', List.append_nil]
              exact .pairLeft (by simp [hga]) hgb htf0
            · rw [List.filterMap_append, hf1', List.append_nil]
              dsimp only [ProjResMut]; rw [hga, hgb]
              iintro H0
              icases ProjResMut_tyMatchesFlatten (hm := htf0) v0 hv $$ H0 with ⟨%hm0', H0'⟩
              have hgd0 : giveBackDataTy [r] τ₀ = dty := TyFlattenTargetMatch.giveBack_eq_of_some hga
              have hm0'' : DataValMatchesFlatten (hgd0 ▸ htf0.toData) hv := by
                cases hgd0; exact hm0'
              have hfl0 := (FlattenTargetMatch.flatten_append (rest := []) hm0'').2
              have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁)
                (hvs₀ := (flattenDataValToTys dty ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1)
                (hvs₁ := []) (by simpa [List.length_map] using hfl0)
              rw [List.append_nil] at happ
              iapply happ.mpr
              isplitl [H0']
              · iapply (hk0 hv) $$ H0'
              · exact he1
        · rcases hs0 d₀ hga with ⟨hc0, hsym0, hf0', he0, hne0, hm0, htf0, hk0⟩ |
              ⟨hc0, hsym0, hd0, hf0', htf0, hk0⟩ <;>
          rcases hs1 d₁ hgb with ⟨hc1, hsym1, hf1', he1, hne1, hm1, htf1, hk1⟩ |
              ⟨hc1, hsym1, hd1, hf1', htf1, hk1⟩
          · left
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.filterMap_append, hf0', hf1'], ?_,
              by simp [List.flatMap_append, hne0, hne1],
              fun p hp => by
                rw [List.flatMap_append, List.mem_append] at hp
                rcases hp with hp0 | hp1; exact hm0 p hp0; exact hm1 p hp1,
              ?_, fun ctx hv => ?_⟩
            · have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
            · rw [List.flatMap_append, List.map_append]
              exact .pair (by simp [hga]) (by simp [hgb]) htf0 htf1
            · rw [List.flatMap_append, List.map_append]
              dsimp only [ProjResMut]; rw [hga, hgb]
              cases hv with
              | pair gb₀ gb₁ =>
                iintro ⟨H0, H1⟩
                icases ProjResMut_tyMatchesFlatten (hm := htf0) v0 gb₀ $$ H0 with ⟨%hm0', H0'⟩
                icases ProjResMut_tyMatchesFlatten (hm := htf1) v1 gb₁ $$ H1 with ⟨%hm1', H1'⟩
                have hgd0 : giveBackDataTy [r] τ₀ = d₀ := TyFlattenTargetMatch.giveBack_eq_of_some hga
                have hgd1 : giveBackDataTy [r] τ₁ = d₁ := TyFlattenTargetMatch.giveBack_eq_of_some hgb
                have hm0'' : DataValMatchesFlatten (hgd0 ▸ htf0.toData) gb₀ := by cases hgd0; exact hm0'
                have hm1'' : DataValMatchesFlatten (hgd1 ▸ htf1.toData) gb₁ := by cases hgd1; exact hm1'
                obtain ⟨hflat_eq, hlen0, hlen1⟩ := flattenDataValToTys_pair_of_match hm0'' hm1''
                rw [hflat_eq]
                have hlen_t0 : ((dir₀.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2)).length =
                    (dir₀.flatMap activeBorrowMutTys).length := List.length_map _
                have hlen_t1 : ((dir₁.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2)).length =
                    (dir₁.flatMap activeBorrowMutTys).length := List.length_map _
                have happ := absMutBorrowOutputsNested_append_pi (γt := γt) (L := L) (ctx := ctx)
                  (slots₀ := dir₀.flatMap activeBorrowMutTys)
                  (slots₁ := dir₁.flatMap activeBorrowMutTys)
                  (hvs := (flattenDataValToTys d₀ ((dir₀.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) gb₀).1 ++
                    (flattenDataValToTys d₁ ((dir₁.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) gb₁).1)
                  (by simp [hlen0, hlen1, hlen_t0, hlen_t1])
                  (fun p hp => by
                    rw [List.mem_append] at hp
                    rcases hp with hp0 | hp1; exact hm0 p hp0; exact hm1 p hp1)
                rw [List.take_left' (by omega), List.drop_left' (by omega)] at happ
                iapply happ.mpr
                isplitl [H0']
                · iapply (hk0 ctx gb₀) $$ H0'
                · iapply (hk1 ctx gb₁) $$ H1'
              | _ => iintro Hfalse; iexfalso; iexact Hfalse
          · exact absurd (Bool.and_eq_true_iff.mpr ⟨hc0, hsym1⟩)
              (by simp [subHasConcreteMutAt, subHasSymMutAt,
                hc0, hsym1, Bool.true_or, Bool.or_true] at hmix)
          · exact absurd (Bool.and_eq_true_iff.mpr ⟨hsym0, hc1⟩)
              (by simp [subHasConcreteMutAt, subHasSymMutAt,
                hsym0, hc1, Bool.true_or, Bool.or_true] at hmix)
          · right
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.flatMap_append, hd0, hd1],
              by simp [List.filterMap_append, hf0', hf1'], ?_, fun hv => ?_⟩
            · rw [List.filterMap_append, List.map_append]
              exact .pair (by simp [hga]) (by simp [hgb]) htf0 htf1
            · rw [List.filterMap_append, List.map_append]
              dsimp only [ProjResMut]; rw [hga, hgb]
              cases hv with
              | pair gb₀ gb₁ =>
                iintro ⟨H0, H1⟩
                icases ProjResMut_tyMatchesFlatten (hm := htf0) v0 gb₀ $$ H0 with ⟨%hm0', H0'⟩
                icases ProjResMut_tyMatchesFlatten (hm := htf1) v1 gb₁ $$ H1 with ⟨%hm1', H1'⟩
                have hgd0 : giveBackDataTy [r] τ₀ = d₀ := TyFlattenTargetMatch.giveBack_eq_of_some hga
                have hgd1 : giveBackDataTy [r] τ₁ = d₁ := TyFlattenTargetMatch.giveBack_eq_of_some hgb
                have hm0'' : DataValMatchesFlatten (hgd0 ▸ htf0.toData) gb₀ := by cases hgd0; exact hm0'
                have hm1'' : DataValMatchesFlatten (hgd1 ▸ htf1.toData) gb₁ := by cases hgd1; exact hm1'
                obtain ⟨hflat_eq, hlen0, _⟩ := flattenDataValToTys_pair_of_match hm0'' hm1''
                rw [hflat_eq]
                have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                  (ps₀ := ps₀) (ps₁ := ps₁)
                  (hvs₀ := (flattenDataValToTys d₀ ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) gb₀).1)
                  (hvs₁ := (flattenDataValToTys d₁ ((ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) gb₁).1)
                  (by simpa [List.length_map] using hlen0)
                iapply happ.mpr
                isplitl [H0']
                · iapply (hk0 gb₀) $$ H0'
                · iapply (hk1 gb₁) $$ H1'
              | _ => iintro Hfalse; iexfalso; iexact Hfalse
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
        obtain ⟨hsc, hss⟩ := pi_subHasMutAt_false_of_giveBack_none (.pair v₀ v₁) (.pair τ₀ τ₁) hg
        obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
          (S_sym := S_sym) (projInput_noMutProjBorrows_of_giveBack_none (.pair h₀ h₁) hg)
        exact ⟨fun _ => ⟨hsc, hss, projInput_dir_eq_nil_of_giveBack_none (.pair h₀ h₁) hg, hf, hent⟩,
          fun _ h => by rw [hg] at h; cases h⟩
      | pair hw₀ hw₁ => exact pairComb (.base hw₀) (.base hw₁)
    | pair hw₀ hw₁ => exact pairComb hw₀ hw₁
  | @sumLeft _ _ τ₀ τ₁ _ _ h_s heq₁ hnm _ =>
    have hg : giveBackDataTy? [r] (.sum τ₀ τ₁) = none := hnm
    have hpi' : ProjInput Ω r _ (.sum τ₀ τ₁) _ _ := .sumLeft h_s heq₁ hnm
    obtain ⟨hsc, hss⟩ := pi_subHasMutAt_false_of_giveBack_none _ _ hg
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInput_noMutProjBorrows_of_giveBack_none hpi' hg)
    exact ⟨fun _ => ⟨hsc, hss, projInput_dir_eq_nil_of_giveBack_none hpi' hg, hf, hent⟩,
      fun _ h => by rw [hg] at h; cases h⟩
  | @sumRight _ _ τ₀ τ₁ _ _ h_s heq₀ hnm _ =>
    have hg : giveBackDataTy? [r] (.sum τ₀ τ₁) = none := hnm
    have hpi' : ProjInput Ω r _ (.sum τ₀ τ₁) _ _ := .sumRight h_s heq₀ hnm
    obtain ⟨hsc, hss⟩ := pi_subHasMutAt_false_of_giveBack_none _ _ hg
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInput_noMutProjBorrows_of_giveBack_none hpi' hg)
    exact ⟨fun _ => ⟨hsc, hss, projInput_dir_eq_nil_of_giveBack_none hpi' hg, hf, hent⟩,
      fun _ h => by rw [hg] at h; cases h⟩
  | shared _ =>
    exact ⟨fun _ => ⟨rfl, rfl, by simp [activeBorrowMutTys], rfl, .rfl⟩,
      fun _ h => by simp [giveBackDataTy?] at h⟩
  | sharedOpaque _ _ _ _ _ =>
    exact ⟨fun _ => ⟨rfl, rfl, by split <;> simp [activeBorrowMutTys], rfl, .rfl⟩,
      fun _ h => by simp [giveBackDataTy?] at h⟩
  | sharedNested _ hunf _ _ hinner =>
    have hdir_nil := projInput_dir_eq_nil_of_giveBack_none hinner
      (giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r
        (hasMutBorrows_false_of_canUnfoldShared_pi hunf))
    have hprojs_nil := projInput_projs_eq_nil_of_canUnfoldShared_pi hinner hunf
    refine ⟨fun _ => ⟨rfl, rfl, ?_, ?_, ?_⟩, fun _ h => by simp [giveBackDataTy?] at h⟩
    · rw [List.flatMap_append, hdir_nil, List.append_nil]; split <;> simp [activeBorrowMutTys]
    · rw [hprojs_nil]; rfl
    · rw [hprojs_nil]; exact .rfl
  | @«mut» ℓ v_leaf τ_leaf _ =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    obtain ⟨vin, rfl, _⟩ := hfacts
    have hc : ([r].contains r) = Bool.true := by simp
    refine ⟨fun hg => (by dsimp only [giveBackDataTy?] at hg; rw [hc] at hg; cases hg),
      fun dty hg_eq => .inl ?_⟩
    have hdty : dty = eraseTyData τ_leaf := by
      dsimp only [giveBackDataTy?] at hg_eq; rw [hc] at hg_eq; exact Option.some.inj hg_eq.symm
    subst hdty
    refine ⟨?_, rfl, rfl, .rfl, by simp [activeBorrowMutTys], ?_, ?_, fun ctx hv => ?_⟩
    · dsimp only [subHasConcreteMutAt, giveBackDataTy?]; rw [hc]; rfl
    · simp only [activeBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_singleton, forall_eq, isNestedMutSlot, Bool.and_eq_false_iff, Val.ty]
      exact .inl hflat
    · simp only [activeBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, Val.ty]
      have hgb : giveBackDataTy [r] (.refMut r τ_leaf) = eraseTyData τ_leaf := by
        simp [giveBackDataTy, giveBackDataTy?]
      rw [← hgb]
      exact .exact (.refMut r τ_leaf)
    · dsimp only [ProjResMut]; simp only [hc, hflat, Bool.false_eq_true, ↓reduceIte]
      simp only [activeBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, Val.ty, flattenDataValToTys_self]
      dsimp only [absMutBorrowOutputsNested]
      have hn : isNestedMutSlot τ_leaf = Bool.false := by simp [isNestedMutSlot, hflat]
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%vin', %hp, Hpt⟩
      isplitl [Hpt]
      · iexists vin'; iframe Hpt; ipureintro; exact hp.2
      · ipureintro; trivial
  | @symProj σ τ_sv τ hreg _ _ =>
    have ⟨shrOrig, _, hS, _⟩ : ∃ shrOrig hv_sb,
        S_sym σ = some (.owned v_in_llbc shrOrig) ∧
          SymShrTokMatch shrOrig (symShrLeaves τ_sv v_in_llbc hv_sb) := by
      cases τ <;> exact hfacts
    refine ⟨fun hg => ?_, fun dty hg => .inr ?_⟩
    · obtain ⟨hsc, hss⟩ := pi_subHasMutAt_false_of_giveBack_none (.symB σ τ_sv) τ hg
      refine ⟨hsc, hss, rfl, by simp [AbsProj.projBorrowsSlotData?, hg], ?_⟩
      dsimp only [absProjMutOutputs]; simp only [hg]; exact .rfl
    · refine ⟨rfl, ?_, rfl, by simp [AbsProj.projBorrowsSlotData?, hg], ?_, fun hv => ?_⟩
      · dsimp only [subHasSymMutAt]; simp [hg]
      · simp only [AbsProj.projBorrowsSlotData?, hg, Option.map_some, List.filterMap_cons,
          List.filterMap_nil, List.map_cons, List.map_nil]
        have hgb : giveBackDataTy [r] τ = dty := TyFlattenTargetMatch.giveBack_eq_of_some hg
        rw [← hgb]
        exact .exact τ
      · simp only [AbsProj.projBorrowsSlotData?, hg, Option.map_some, List.filterMap_cons,
          List.filterMap_nil, List.map_cons, List.map_nil, flattenDataValToTys_self]
        dsimp only [absProjMutOutputs]; simp only [hg, projMutAtom, hS]; exact BI.sep_emp.mpr

theorem projInputNested_inner_mutProj_match_gen {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {allowAny : Bool} {v_in : Val} {τ_in : Ty} {v_in_llbc : LLBC.Val}
      {innerDir innerNest : List Val} {innerProjs pipeInner : List AbsProj},
      WellTypedArgNested Ω regions allowAny v_in τ_in →
      WellTypedArgLLBCFacts L S_sym τ_in v_in v_in_llbc →
      τ_in.hasNestedMut = Bool.false →
      τ_in.flatMut = Bool.true →
      τ_in.noNestedMutInSum = Bool.true →
      τ_in.nestedPairCleanAt r = Bool.true →
      !(subHasConcreteMutAt r v_in τ_in && subHasSymMutAt r v_in τ_in) = Bool.true →
      ProjInputNested Ω r allowAny v_in τ_in innerDir innerNest innerProjs pipeInner →
      (giveBackDataTy? [r] τ_in = none →
        subHasConcreteMutAt r v_in τ_in = Bool.false ∧
        subHasSymMutAt r v_in τ_in = Bool.false ∧
        innerDir.flatMap activeBorrowMutTys = [] ∧
        innerProjs.filterMap AbsProj.projBorrowsSlotData? = [] ∧
        ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym innerProjs [])) ∧
      (∀ dty, giveBackDataTy? [r] τ_in = some dty →
        (subHasConcreteMutAt r v_in τ_in = Bool.true ∧
         subHasSymMutAt r v_in τ_in = Bool.false ∧
         innerProjs.filterMap AbsProj.projBorrowsSlotData? = [] ∧
         ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym innerProjs []) ∧
         (innerDir.flatMap activeBorrowMutTys ≠ []) ∧
         (∀ p ∈ innerDir.flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
         TyFlattenTargetMatch r τ_in ((innerDir.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
         (∀ (ctx : NestedResCtx GF) hv,
           ProjResMut (GF := GF) γt [r] τ_in v_in_llbc hv ⊢
             absMutBorrowOutputsNested (GF := GF) γt L ctx
               (innerDir.flatMap activeBorrowMutTys)
               (flattenDataValToTys dty ((innerDir.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hv).1)) ∨
        (subHasConcreteMutAt r v_in τ_in = Bool.false ∧
         subHasSymMutAt r v_in τ_in = Bool.true ∧
         innerDir.flatMap activeBorrowMutTys = [] ∧
         (innerProjs.filterMap AbsProj.projBorrowsSlotData? ≠ []) ∧
         TyFlattenTargetMatch r τ_in ((innerProjs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) ∧
         (∀ hv,
           ProjResMut (GF := GF) γt [r] τ_in v_in_llbc hv ⊢
             absProjMutOutputs (GF := GF) γt S_sym innerProjs
               (flattenDataValToTys dty ((innerProjs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1))) := by
  intro allowAny v_in τ_in v_in_llbc innerDir innerNest innerProjs pipeInner hwt hfacts hnn hflat hnsum hclean hmix hpi
  induction hpi generalizing v_in_llbc with
  | base hb => exact projInput_inner_mutProj_match_gen hwt hfacts hflat hnsum hclean hmix hb
  | @pair allowAny' v₀ v₁ τ₀ τ₁ dir₀ dir₁ _ _ ps₀ ps₁ _ _ h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    simp only [Ty.flatMut, Ty.noNestedMutInSum, Ty.nestedPairCleanAt,
      Bool.and_eq_true] at hflat hnsum hclean
    have hm' := hmix
    simp only [subHasConcreteMutAt, subHasSymMutAt, Bool.not_eq_true'] at hm'
    have hmix_or : (subHasConcreteMutAt r v₀ τ₀ || subHasConcreteMutAt r v₁ τ₁) = Bool.false ∨
        (subHasSymMutAt r v₀ τ₀ || subHasSymMutAt r v₁ τ₁) = Bool.false :=
      Bool.and_eq_false_iff.mp hm'
    have hmix0 : !(subHasConcreteMutAt r v₀ τ₀ && subHasSymMutAt r v₀ τ₀) = Bool.true := by
      simp only [Bool.not_eq_true']; apply Bool.and_eq_false_iff.mpr
      rcases hmix_or with h | h
      · exact .inl (Bool.or_eq_false_iff.mp h).1
      · exact .inr (Bool.or_eq_false_iff.mp h).1
    have hmix1 : !(subHasConcreteMutAt r v₁ τ₁ && subHasSymMutAt r v₁ τ₁) = Bool.true := by
      simp only [Bool.not_eq_true']; apply Bool.and_eq_false_iff.mpr
      rcases hmix_or with h | h
      · exact .inl (Bool.or_eq_false_iff.mp h).2
      · exact .inr (Bool.or_eq_false_iff.mp h).2
    have pairComb :
        ∀ (hw₀ : WellTypedArgNested Ω regions allowAny' v₀ τ₀)
          (hw₁ : WellTypedArgNested Ω regions allowAny' v₁ τ₁),
          (giveBackDataTy? [r] (.pair τ₀ τ₁) = none →
            subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
            subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
            (dir₀ ++ dir₁).flatMap activeBorrowMutTys = [] ∧
            (ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData? = [] ∧
            ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) [])) ∧
          (∀ dty, giveBackDataTy? [r] (.pair τ₀ τ₁) = some dty →
            (subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.true ∧
             subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
             (ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData? = [] ∧
             ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) []) ∧
             ((dir₀ ++ dir₁).flatMap activeBorrowMutTys ≠ []) ∧
             (∀ p ∈ (dir₀ ++ dir₁).flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
             TyFlattenTargetMatch r (.pair τ₀ τ₁)
               (((dir₀ ++ dir₁).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
             (∀ (ctx : NestedResCtx GF) hv,
               ProjResMut (GF := GF) γt [r] (.pair τ₀ τ₁) v_in_llbc hv ⊢
                 absMutBorrowOutputsNested (GF := GF) γt L ctx
                   ((dir₀ ++ dir₁).flatMap activeBorrowMutTys)
                   (flattenDataValToTys dty
                     (((dir₀ ++ dir₁).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hv).1)) ∨
            (subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
             subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.true ∧
             (dir₀ ++ dir₁).flatMap activeBorrowMutTys = [] ∧
             ((ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData? ≠ []) ∧
             TyFlattenTargetMatch r (.pair τ₀ τ₁)
               (((ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) ∧
             (∀ hv,
               ProjResMut (GF := GF) γt [r] (.pair τ₀ τ₁) v_in_llbc hv ⊢
                 absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁)
                   (flattenDataValToTys dty
                     (((ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1))) := by
      intro hw₀ hw₁
      obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
      obtain ⟨hn0, hs0⟩ := ih₀ hw₀ hf0 hnn.1 hflat.1 hnsum.1 hclean.1 hmix0
      obtain ⟨hn1, hs1⟩ := ih₁ hw₁ hf1 hnn.2 hflat.2 hnsum.2 hclean.2 hmix1
      refine ⟨fun hg => ?_, fun dty hg => ?_⟩
      · unfold giveBackDataTy? combinePairBackTy at hg
        rcases hga : giveBackDataTy? [r] τ₀ with _ | d₀ <;>
          rcases hgb : giveBackDataTy? [r] τ₁ with _ | d₁ <;>
          rw [hga, hgb] at hg <;> try cases hg
        obtain ⟨hc0, hsym0, hd0, hf0', he0⟩ := hn0 hga
        obtain ⟨hc1, hsym1, hd1, hf1', he1⟩ := hn1 hgb
        refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
          by simp [List.flatMap_append, hd0, hd1],
          by simp [List.filterMap_append, hf0', hf1'], ?_⟩
        have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
          (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
        exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
      · unfold giveBackDataTy? combinePairBackTy at hg
        rcases hga : giveBackDataTy? [r] τ₀ with _ | d₀ <;>
          rcases hgb : giveBackDataTy? [r] τ₁ with _ | d₁ <;>
          rw [hga, hgb] at hg <;> try cases hg
        · obtain ⟨hc0, hsym0, hd0, hf0', he0⟩ := hn0 hga
          rcases hs1 dty hgb with ⟨hc1, hsym1, hf1', he1, hne1, hm1, htf1, hk1⟩ |
              ⟨hc1, hsym1, hd1, hf1', htf1, hk1⟩
          · left
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.filterMap_append, hf0', hf1'], ?_,
              by simp [List.flatMap_append, hd0, hne1],
              fun p hp => by rw [List.flatMap_append, hd0] at hp; exact hm1 p hp, ?_, fun ctx hv => ?_⟩
            · have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
            · rw [List.flatMap_append, hd0, List.nil_append]
              exact .pairRight hga (by simp [hgb]) htf1
            · rw [List.flatMap_append, hd0, List.nil_append]
              dsimp only [ProjResMut]; rw [hga, hgb]
              exact hk1 ctx hv
          · right
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.flatMap_append, hd0, hd1],
              by simp [List.filterMap_append, hf0', hf1'], ?_, fun hv => ?_⟩
            · rw [List.filterMap_append, hf0', List.nil_append]
              exact .pairRight hga (by simp [hgb]) htf1
            · rw [List.filterMap_append, hf0', List.nil_append]
              dsimp only [ProjResMut]; rw [hga, hgb]
              have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := [])
                (hvs₁ := (flattenDataValToTys dty ((ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1)
                (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 (hk1 hv)).trans happ.mpr)
        · obtain ⟨hc1, hsym1, hd1, hf1', he1⟩ := hn1 hgb
          rcases hs0 dty hga with ⟨hc0, hsym0, hf0', he0, hne0, hm0, htf0, hk0⟩ |
              ⟨hc0, hsym0, hd0, hf0', htf0, hk0⟩
          · left
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.filterMap_append, hf0', hf1'], ?_,
              by simp [List.flatMap_append, hd1, hne0],
              fun p hp => by rw [List.flatMap_append, hd1, List.append_nil] at hp; exact hm0 p hp,
              ?_, fun ctx hv => ?_⟩
            · have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
            · rw [List.flatMap_append, hd1, List.append_nil]
              exact .pairLeft (by simp [hga]) hgb htf0
            · rw [List.flatMap_append, hd1, List.append_nil]
              dsimp only [ProjResMut]; rw [hga, hgb]
              exact hk0 ctx hv
          · right
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.flatMap_append, hd0, hd1],
              by simp [List.filterMap_append, hf0', hf1'], ?_, fun hv => ?_⟩
            · rw [List.filterMap_append, hf1', List.append_nil]
              exact .pairLeft (by simp [hga]) hgb htf0
            · rw [List.filterMap_append, hf1', List.append_nil]
              dsimp only [ProjResMut]; rw [hga, hgb]
              iintro H0
              icases ProjResMut_tyMatchesFlatten (hm := htf0) v0 hv $$ H0 with ⟨%hm0', H0'⟩
              have hgd0 : giveBackDataTy [r] τ₀ = dty := TyFlattenTargetMatch.giveBack_eq_of_some hga
              have hm0'' : DataValMatchesFlatten (hgd0 ▸ htf0.toData) hv := by cases hgd0; exact hm0'
              have hfl0 := (FlattenTargetMatch.flatten_append (rest := []) hm0'').2
              have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁)
                (hvs₀ := (flattenDataValToTys dty ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1)
                (hvs₁ := []) (by simpa [List.length_map] using hfl0)
              rw [List.append_nil] at happ
              iapply happ.mpr
              isplitl [H0']
              · iapply (hk0 hv) $$ H0'
              · exact he1
        · rcases hs0 d₀ hga with ⟨hc0, hsym0, hf0', he0, hne0, hm0, htf0, hk0⟩ |
              ⟨hc0, hsym0, hd0, hf0', htf0, hk0⟩ <;>
          rcases hs1 d₁ hgb with ⟨hc1, hsym1, hf1', he1, hne1, hm1, htf1, hk1⟩ |
              ⟨hc1, hsym1, hd1, hf1', htf1, hk1⟩
          · left
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.filterMap_append, hf0', hf1'], ?_,
              by simp [List.flatMap_append, hne0, hne1],
              fun p hp => by
                rw [List.flatMap_append, List.mem_append] at hp
                rcases hp with hp0 | hp1; exact hm0 p hp0; exact hm1 p hp1,
              ?_, fun ctx hv => ?_⟩
            · have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
            · rw [List.flatMap_append, List.map_append]
              exact .pair (by simp [hga]) (by simp [hgb]) htf0 htf1
            · rw [List.flatMap_append, List.map_append]
              dsimp only [ProjResMut]; rw [hga, hgb]
              cases hv with
              | pair gb₀ gb₁ =>
                iintro ⟨H0, H1⟩
                icases ProjResMut_tyMatchesFlatten (hm := htf0) v0 gb₀ $$ H0 with ⟨%hm0', H0'⟩
                icases ProjResMut_tyMatchesFlatten (hm := htf1) v1 gb₁ $$ H1 with ⟨%hm1', H1'⟩
                have hgd0 : giveBackDataTy [r] τ₀ = d₀ := TyFlattenTargetMatch.giveBack_eq_of_some hga
                have hgd1 : giveBackDataTy [r] τ₁ = d₁ := TyFlattenTargetMatch.giveBack_eq_of_some hgb
                have hm0'' : DataValMatchesFlatten (hgd0 ▸ htf0.toData) gb₀ := by cases hgd0; exact hm0'
                have hm1'' : DataValMatchesFlatten (hgd1 ▸ htf1.toData) gb₁ := by cases hgd1; exact hm1'
                obtain ⟨hflat_eq, hlen0, hlen1⟩ := flattenDataValToTys_pair_of_match hm0'' hm1''
                rw [hflat_eq]
                have hlen_t0 : ((dir₀.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2)).length =
                    (dir₀.flatMap activeBorrowMutTys).length := List.length_map _
                have hlen_t1 : ((dir₁.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2)).length =
                    (dir₁.flatMap activeBorrowMutTys).length := List.length_map _
                have happ := absMutBorrowOutputsNested_append_pi (γt := γt) (L := L) (ctx := ctx)
                  (slots₀ := dir₀.flatMap activeBorrowMutTys)
                  (slots₁ := dir₁.flatMap activeBorrowMutTys)
                  (hvs := (flattenDataValToTys d₀ ((dir₀.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) gb₀).1 ++
                    (flattenDataValToTys d₁ ((dir₁.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) gb₁).1)
                  (by simp [hlen0, hlen1, hlen_t0, hlen_t1])
                  (fun p hp => by
                    rw [List.mem_append] at hp
                    rcases hp with hp0 | hp1; exact hm0 p hp0; exact hm1 p hp1)
                rw [List.take_left' (by omega), List.drop_left' (by omega)] at happ
                iapply happ.mpr
                isplitl [H0']
                · iapply (hk0 ctx gb₀) $$ H0'
                · iapply (hk1 ctx gb₁) $$ H1'
              | _ => iintro Hfalse; iexfalso; iexact Hfalse
          · exact absurd (Bool.and_eq_true_iff.mpr ⟨hc0, hsym1⟩)
              (by simp [subHasConcreteMutAt, subHasSymMutAt,
                hc0, hsym1, Bool.true_or, Bool.or_true] at hmix)
          · exact absurd (Bool.and_eq_true_iff.mpr ⟨hsym0, hc1⟩)
              (by simp [subHasConcreteMutAt, subHasSymMutAt,
                hsym0, hc1, Bool.true_or, Bool.or_true] at hmix)
          · right
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.flatMap_append, hd0, hd1],
              by simp [List.filterMap_append, hf0', hf1'], ?_, fun hv => ?_⟩
            · rw [List.filterMap_append, List.map_append]
              exact .pair (by simp [hga]) (by simp [hgb]) htf0 htf1
            · rw [List.filterMap_append, List.map_append]
              dsimp only [ProjResMut]; rw [hga, hgb]
              cases hv with
              | pair gb₀ gb₁ =>
                iintro ⟨H0, H1⟩
                icases ProjResMut_tyMatchesFlatten (hm := htf0) v0 gb₀ $$ H0 with ⟨%hm0', H0'⟩
                icases ProjResMut_tyMatchesFlatten (hm := htf1) v1 gb₁ $$ H1 with ⟨%hm1', H1'⟩
                have hgd0 : giveBackDataTy [r] τ₀ = d₀ := TyFlattenTargetMatch.giveBack_eq_of_some hga
                have hgd1 : giveBackDataTy [r] τ₁ = d₁ := TyFlattenTargetMatch.giveBack_eq_of_some hgb
                have hm0'' : DataValMatchesFlatten (hgd0 ▸ htf0.toData) gb₀ := by cases hgd0; exact hm0'
                have hm1'' : DataValMatchesFlatten (hgd1 ▸ htf1.toData) gb₁ := by cases hgd1; exact hm1'
                obtain ⟨hflat_eq, hlen0, _⟩ := flattenDataValToTys_pair_of_match hm0'' hm1''
                rw [hflat_eq]
                have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                  (ps₀ := ps₀) (ps₁ := ps₁)
                  (hvs₀ := (flattenDataValToTys d₀ ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) gb₀).1)
                  (hvs₁ := (flattenDataValToTys d₁ ((ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) gb₁).1)
                  (by simpa [List.length_map] using hlen0)
                iapply happ.mpr
                isplitl [H0']
                · iapply (hk0 gb₀) $$ H0'
                · iapply (hk1 gb₁) $$ H1'
              | _ => iintro Hfalse; iexfalso; iexact Hfalse
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
        obtain ⟨hsc, hss⟩ := pi_subHasMutAt_false_of_giveBack_none (.pair v₀ v₁) (.pair τ₀ τ₁) hg
        obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
          (S_sym := S_sym) (projInputNested_noMutProjBorrows_of_giveBack_none (.pair h₀ h₁)
            (hasNestedMut_false_of_hasBorrows_false _ hnb) hg)
        exact ⟨fun _ => ⟨hsc, hss, projInputNested_dir_eq_nil_of_giveBack_none (.pair h₀ h₁) hg, hf, hent⟩,
          fun _ h => by rw [hg] at h; cases h⟩
      | pair hw₀ hw₁ => exact pairComb (.base hw₀) (.base hw₁)
    | pair hw₀ hw₁ => exact pairComb hw₀ hw₁
  | @sumLeft _ _ _ τ₀ τ₁ _ _ _ _ h_s heq₁ hnm _ =>
    have hg : giveBackDataTy? [r] (.sum τ₀ τ₁) = none := hnm
    have hpi' : ProjInputNested Ω r _ _ (.sum τ₀ τ₁) _ _ _ _ := .sumLeft h_s heq₁ hnm
    obtain ⟨hsc, hss⟩ := pi_subHasMutAt_false_of_giveBack_none _ _ hg
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInputNested_noMutProjBorrows_of_giveBack_none hpi' hnn hg)
    exact ⟨fun _ => ⟨hsc, hss, projInputNested_dir_eq_nil_of_giveBack_none hpi' hg, hf, hent⟩,
      fun _ h => by rw [hg] at h; cases h⟩
  | @sumRight _ _ _ τ₀ τ₁ _ _ _ _ h_s heq₀ hnm _ =>
    have hg : giveBackDataTy? [r] (.sum τ₀ τ₁) = none := hnm
    have hpi' : ProjInputNested Ω r _ _ (.sum τ₀ τ₁) _ _ _ _ := .sumRight h_s heq₀ hnm
    obtain ⟨hsc, hss⟩ := pi_subHasMutAt_false_of_giveBack_none _ _ hg
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInputNested_noMutProjBorrows_of_giveBack_none hpi' hnn hg)
    exact ⟨fun _ => ⟨hsc, hss, projInputNested_dir_eq_nil_of_giveBack_none hpi' hg, hf, hent⟩,
      fun _ h => by rw [hg] at h; cases h⟩
  | mutNested hbor hflat_in _ _ _ => simp [Ty.hasNestedMut, hbor, hflat_in] at hnn
  | @symProjInner σ τ_sv τ hreg _ _ _ =>
    have ⟨shrOrig, _, hS, _⟩ : ∃ shrOrig hv_sb,
        S_sym σ = some (.owned v_in_llbc shrOrig) ∧
          SymShrTokMatch shrOrig (symShrLeaves τ_sv v_in_llbc hv_sb) := by
      cases hwt with
      | base hb =>
        cases hb with
        | symbolic _ hplain _ _ => simp [Val.isPlainVal] at hplain
        | symProj _ _ _ _ _ _ _ => cases τ <;> exact hfacts
      | symProjInner _ _ _ _ _ _ => cases τ <;> exact hfacts
    refine ⟨fun hg => ?_, fun dty hg => .inr ?_⟩
    · obtain ⟨hsc, hss⟩ := pi_subHasMutAt_false_of_giveBack_none (.symB σ τ_sv) τ hg
      refine ⟨hsc, hss, rfl, by simp [AbsProj.projBorrowsSlotData?, hg], ?_⟩
      dsimp only [absProjMutOutputs]; simp only [hg]; exact .rfl
    · refine ⟨rfl, ?_, rfl, by simp [AbsProj.projBorrowsSlotData?, hg], ?_, fun hv => ?_⟩
      · dsimp only [subHasSymMutAt]; simp [hg]
      · simp only [AbsProj.projBorrowsSlotData?, hg, Option.map_some, List.filterMap_cons,
          List.filterMap_nil, List.map_cons, List.map_nil]
        have hgb : giveBackDataTy [r] τ = dty := TyFlattenTargetMatch.giveBack_eq_of_some hg
        rw [← hgb]
        exact .exact τ
      · simp only [AbsProj.projBorrowsSlotData?, hg, Option.map_some, List.filterMap_cons,
          List.filterMap_nil, List.map_cons, List.map_nil, flattenDataValToTys_self]
        dsimp only [absProjMutOutputs]; simp only [hg, projMutAtom, hS]; exact BI.sep_emp.mpr

theorem concreteProjMut_flatten_append_nest {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF} {r : RegionVar}
    {slotsConc₀ slotsConc₁ : List (Ty × LLBC.Val)}
    {nestSlots₀ nestSlots₁ : List (Loan × Ty)}
    {hm₀ : TyFlattenTargetMatchList r (slotsConc₀.map Prod.fst) (nestSlots₀.map fun p => eraseTyData p.2)}
    {hm₁ : TyFlattenTargetMatchList r (slotsConc₁.map Prod.fst) (nestSlots₁.map fun p => eraseTyData p.2)}
    (hnn : ∀ p ∈ nestSlots₀ ++ nestSlots₁, isNestedMutSlot p.2 = Bool.false)
    (hc0 : ∀ hvs0, hvs0.length = slotsConc₀.length →
      concreteProjMut (GF := GF) γt r slotsConc₀ hvs0 ⊢
        absMutBorrowOutputsNested (GF := GF) γt L ctx nestSlots₀
          (flattenDataValsToTys (slotsConc₀.map (fun q => giveBackDataTy [r] q.1))
            (nestSlots₀.map fun p => eraseTyData p.2) hvs0))
    (hc1 : ∀ hvs1, hvs1.length = slotsConc₁.length →
      concreteProjMut (GF := GF) γt r slotsConc₁ hvs1 ⊢
        absMutBorrowOutputsNested (GF := GF) γt L ctx nestSlots₁
          (flattenDataValsToTys (slotsConc₁.map (fun q => giveBackDataTy [r] q.1))
            (nestSlots₁.map fun p => eraseTyData p.2) hvs1))
    {hvs : List DataVal} (hlen : hvs.length = (slotsConc₀ ++ slotsConc₁).length) :
    concreteProjMut (GF := GF) γt r (slotsConc₀ ++ slotsConc₁) hvs ⊢
      absMutBorrowOutputsNested (GF := GF) γt L ctx (nestSlots₀ ++ nestSlots₁)
        (flattenDataValsToTys ((slotsConc₀ ++ slotsConc₁).map (fun q => giveBackDataTy [r] q.1))
          ((nestSlots₀ ++ nestSlots₁).map fun p => eraseTyData p.2) hvs) := by
  rw [List.length_append] at hlen
  iintro Hc
  icases (concreteProjMut_append slotsConc₀ slotsConc₁ hvs).mp $$ Hc with ⟨Hc0, Hc1⟩
  icases concreteProjMut_tyMatchesFlatten (hm := hm₀) slotsConc₀ (hvs.take slotsConc₀.length) $$ Hc0 with
    ⟨%hm_d0, Hc0'⟩
  icases concreteProjMut_tyMatchesFlatten (hm := hm₁) slotsConc₁ (hvs.drop slotsConc₀.length) $$ Hc1 with
    ⟨%hm_d1, Hc1'⟩
  have hsplit : hvs = hvs.take slotsConc₀.length ++ hvs.drop slotsConc₀.length :=
    (List.take_append_drop _ _).symm
  have happ := FlattenTargetMatchList.flatten_append (ss₁ := slotsConc₁.map (fun q => giveBackDataTy [r] q.1))
    (ts₁ := nestSlots₁.map fun p => eraseTyData p.2) (dvs₁ := hvs.drop slotsConc₀.length) hm_d0
  have hlen1 := FlattenTargetMatchList.flatten_length hm_d1
  simp only [List.map_append]
  have hmap0 : (slotsConc₀.map Prod.fst).map (giveBackDataTy [r]) =
      slotsConc₀.map (fun q => giveBackDataTy [r] q.1) := by simp [List.map_map, Function.comp]
  rw [hmap0] at happ
  have happ' : flattenDataValsToTys
      ((slotsConc₀.map fun q => giveBackDataTy [r] q.1) ++ slotsConc₁.map fun q => giveBackDataTy [r] q.1)
      ((nestSlots₀.map fun p => eraseTyData p.2) ++ nestSlots₁.map fun p => eraseTyData p.2) hvs =
      flattenDataValsToTys (slotsConc₀.map fun q => giveBackDataTy [r] q.1)
        (nestSlots₀.map fun p => eraseTyData p.2) (hvs.take slotsConc₀.length) ++
      flattenDataValsToTys (slotsConc₁.map fun q => giveBackDataTy [r] q.1)
        (nestSlots₁.map fun p => eraseTyData p.2) (hvs.drop slotsConc₀.length) := by
    conv => lhs; rw [hsplit]
    exact happ.1
  rw [happ']
  have hlen_flat0 : (flattenDataValsToTys (slotsConc₀.map fun q => giveBackDataTy [r] q.1)
      (nestSlots₀.map fun p => eraseTyData p.2) (hvs.take slotsConc₀.length)).length =
      nestSlots₀.length := by simpa [List.length_map] using happ.2
  have hlen_flat1 : (flattenDataValsToTys (slotsConc₁.map fun q => giveBackDataTy [r] q.1)
      (nestSlots₁.map fun p => eraseTyData p.2) (hvs.drop slotsConc₀.length)).length =
      nestSlots₁.length := by
    simpa [List.map_map, Function.comp_def, List.length_map] using hlen1
  have habs := absMutBorrowOutputsNested_append_pi (γt := γt) (L := L) (ctx := ctx)
    (slots₀ := nestSlots₀) (slots₁ := nestSlots₁)
    (hvs := flattenDataValsToTys (slotsConc₀.map fun q => giveBackDataTy [r] q.1)
        (nestSlots₀.map fun p => eraseTyData p.2) (hvs.take slotsConc₀.length) ++
      flattenDataValsToTys (slotsConc₁.map fun q => giveBackDataTy [r] q.1)
        (nestSlots₁.map fun p => eraseTyData p.2) (hvs.drop slotsConc₀.length))
    (by simp [hlen_flat0, hlen_flat1]) hnn
  rw [List.take_left' hlen_flat0, List.drop_left' hlen_flat0] at habs
  iapply habs.mpr
  isplitl [Hc0']
  · iapply (hc0 _ (by simp [hlen])) $$ Hc0'
  · iapply (hc1 _ (by simp [hlen])) $$ Hc1'

theorem concreteProjMut_flatten_append_sym {γt : LLBC.ThreadId}
    {S_sym : SymCtx} {r : RegionVar}
    {slotsSym₀ slotsSym₁ : List (Ty × LLBC.Val)}
    {ps₀ ps₁ : List AbsProj}
    {hm₀ : TyFlattenTargetMatchList r (slotsSym₀.map Prod.fst) ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)}
    {hm₁ : TyFlattenTargetMatchList r (slotsSym₁.map Prod.fst) ((ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)}
    (hc0 : ∀ hvs0, hvs0.length = slotsSym₀.length →
      concreteProjMut (GF := GF) γt r slotsSym₀ hvs0 ⊢
        absProjMutOutputs (GF := GF) γt S_sym ps₀
          (flattenDataValsToTys (slotsSym₀.map (fun q => giveBackDataTy [r] q.1))
            ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs0))
    (hc1 : ∀ hvs1, hvs1.length = slotsSym₁.length →
      concreteProjMut (GF := GF) γt r slotsSym₁ hvs1 ⊢
        absProjMutOutputs (GF := GF) γt S_sym ps₁
          (flattenDataValsToTys (slotsSym₁.map (fun q => giveBackDataTy [r] q.1))
            ((ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs1))
    {hvs : List DataVal} (hlen : hvs.length = (slotsSym₀ ++ slotsSym₁).length) :
    concreteProjMut (GF := GF) γt r (slotsSym₀ ++ slotsSym₁) hvs ⊢
      absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁)
        (flattenDataValsToTys ((slotsSym₀ ++ slotsSym₁).map (fun q => giveBackDataTy [r] q.1))
          (((ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs) := by
  rw [List.length_append] at hlen
  iintro Hc
  icases (concreteProjMut_append slotsSym₀ slotsSym₁ hvs).mp $$ Hc with ⟨Hc0, Hc1⟩
  icases concreteProjMut_tyMatchesFlatten (hm := hm₀) slotsSym₀ (hvs.take slotsSym₀.length) $$ Hc0 with
    ⟨%hm_d0, Hc0'⟩
  icases concreteProjMut_tyMatchesFlatten (hm := hm₁) slotsSym₁ (hvs.drop slotsSym₀.length) $$ Hc1 with
    ⟨%hm_d1, Hc1'⟩
  have hsplit : hvs = hvs.take slotsSym₀.length ++ hvs.drop slotsSym₀.length :=
    (List.take_append_drop _ _).symm
  have happ := FlattenTargetMatchList.flatten_append
    (ss₁ := slotsSym₁.map (fun q => giveBackDataTy [r] q.1))
    (ts₁ := (ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)
    (dvs₁ := hvs.drop slotsSym₀.length) hm_d0
  simp only [List.map_append, List.filterMap_append]
  have hmap0 : (slotsSym₀.map Prod.fst).map (giveBackDataTy [r]) =
      slotsSym₀.map (fun q => giveBackDataTy [r] q.1) := by simp [List.map_map, Function.comp]
  rw [hmap0] at happ
  have happ' : flattenDataValsToTys
      ((slotsSym₀.map fun q => giveBackDataTy [r] q.1) ++ slotsSym₁.map fun q => giveBackDataTy [r] q.1)
      ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd ++
        (ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs =
      flattenDataValsToTys (slotsSym₀.map fun q => giveBackDataTy [r] q.1)
        ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) (hvs.take slotsSym₀.length) ++
      flattenDataValsToTys (slotsSym₁.map fun q => giveBackDataTy [r] q.1)
        ((ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) (hvs.drop slotsSym₀.length) := by
    conv => lhs; rw [hsplit]
    exact happ.1
  rw [happ']
  have hlen_flat0 : (flattenDataValsToTys (slotsSym₀.map fun q => giveBackDataTy [r] q.1)
      ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)
      (hvs.take slotsSym₀.length)).length =
      (ps₀.filterMap AbsProj.projBorrowsSlotData?).length := by
    simpa [List.length_map] using happ.2
  have habs := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
    (ps₀ := ps₀) (ps₁ := ps₁)
    (hvs₀ := flattenDataValsToTys (slotsSym₀.map fun q => giveBackDataTy [r] q.1)
      ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) (hvs.take slotsSym₀.length))
    (hvs₁ := flattenDataValsToTys (slotsSym₁.map fun q => giveBackDataTy [r] q.1)
      ((ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) (hvs.drop slotsSym₀.length))
    hlen_flat0
  iapply habs.mpr
  isplitl [Hc0']
  · iapply (hc0 _ (by simp [hlen])) $$ Hc0'
  · iapply (hc1 _ (by simp [hlen])) $$ Hc1'

theorem flattenDataValsToTys_append_self_left :
    ∀ (srcDir ss : List DataTy) (ts : List DataTy) (outDir dvs : List DataVal),
      outDir.length = srcDir.length →
      flattenDataValsToTys (srcDir ++ ss) (srcDir ++ ts) (outDir ++ dvs) =
        outDir ++ flattenDataValsToTys ss ts dvs
  | [], _, _, [], dvs, _ => rfl
  | [], _, _, _ :: _, _, h => by simp at h
  | _ :: _, _, _, [], _, h => by simp at h
  | d :: srcDir, ss, ts, dv :: outDir, dvs, h => by
    simp only [List.cons_append, flattenDataValsToTys, flattenDataValToTys_self]
    congr 1
    exact flattenDataValsToTys_append_self_left srcDir ss ts outDir dvs (Nat.succ.inj h)

theorem flattenDataValsToTys_mainOut_split
    {srcDir srcConc srcSym tgtConc tgtSym : List DataTy}
    {hmConc : FlattenTargetMatchList srcConc tgtConc}
    {hmSym : FlattenTargetMatchList srcSym tgtSym}
    {outDir outConc outSym : List DataVal}
    (hdir : outDir.length = srcDir.length)
    (hshConc : DataValsMatchFlattenList hmConc outConc)
    (_hshSym : DataValsMatchFlattenList hmSym outSym) :
    flattenDataValsToTys (srcDir ++ (srcConc ++ srcSym)) (srcDir ++ (tgtConc ++ tgtSym))
        (outDir ++ (outConc ++ outSym)) =
      outDir ++ (flattenDataValsToTys srcConc tgtConc outConc ++
        flattenDataValsToTys srcSym tgtSym outSym) := by
  rw [flattenDataValsToTys_append_self_left srcDir (srcConc ++ srcSym) (tgtConc ++ tgtSym)
    outDir (outConc ++ outSym) hdir]
  rw [(FlattenTargetMatchList.flatten_append (ss₁ := srcSym) (ts₁ := tgtSym) (dvs₁ := outSym) hshConc).1]

end NestedPairInnerMatch

end LeanDev.LLBCSharp.IrisWP

