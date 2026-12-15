import LeanDev.LLBCSharp.Generic.SubstReorg
import LeanDev.LLBCSharp.Generic.SubstGInstSigMain

/-!
# Per-Constructor Statement & Reorganization Lowering Helpers (`Generic/SubstStmtHelpers.lean`)

Provides computable `ReorgGen` continuation lowering (`expandRefMut = false`) and
per-constructor `SymEvalStmtGen` → `SymEvalStmtITree` lowering lemmas for `Generic/SubstTop.lean`,
including `ErasedAbsEmptyVals` preservation and `State.envTypesPreserved` helpers.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree (Effect ITree BaseE SumE)

/-! ## Section 1: Computable Shared-Loan Release Translation (`bindShrReleasesITree?`) -/

private def translateValCoreITree {E : Effect}
    (chase : LLBC.Loan → Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal)) :
    LLBCSharp.Val → Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal)
  | .lit l => some (fun _ => .ret (.lit (LLBCSharp.evalLitData l)))
  | .rawPtr bi off _ => some (fun _ => .ret (.rawPtr bi off))
  | .sym σ _ | .symB σ _ =>
    some (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub)
  | .pair v₀ v₁ =>
    match translateValCoreITree chase v₀, translateValCoreITree chase v₁ with
    | some f₀, some f₁ =>
      some (fun ρ => (f₀ ρ).bind fun dv₀ => (f₁ ρ).bind fun dv₁ => .ret (dv₀.pair dv₁))
    | _, _ => none
  | .left v _ =>
    (translateValCoreITree chase v).map (fun f ρ => (f ρ).bind fun dv => .ret dv.inl)
  | .right v _ =>
    (translateValCoreITree chase v).map (fun f ρ => (f ρ).bind fun dv => .ret dv.inr)
  | .borrowMut _ v => translateValCoreITree chase v
  | .loanShr _ v => translateValCoreITree chase v
  | .borrowShr ℓ _ => chase ℓ
  | .borrowRes ℓ _ => chase ℓ
  | .bot τ => some (fun _ => .ret (LLBCSharp.defaultDataVal τ))
  | .loanMut _ τ => some (fun _ => .ret (LLBCSharp.defaultDataVal τ))
  | .ignored τ => some (fun _ => .ret (LLBCSharp.defaultDataVal τ))

private def translateValAuxITree {E : Effect} (Ω : LLBCSharp.State) :
    Nat → LLBCSharp.Val → Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal)
  | 0, v => translateValCoreITree (fun _ => none) v
  | n + 1, v =>
    translateValCoreITree (fun ℓ => (Ω.findSharedLoanVal? ℓ).bind (translateValAuxITree Ω n)) v

private def translateValITree? {E : Effect} (Ω : LLBCSharp.State) (v : LLBCSharp.Val) :
    Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal) :=
  translateValAuxITree Ω (Ω.allLoansShrI.length + 1) v

private theorem translateValITree_of_translateValCore {E : Effect} {Ω : LLBCSharp.State}
    {chase : LLBC.Loan → Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal)}
    (hchase : ∀ ℓ f τ, chase ℓ = some f → LLBCSharp.TranslateValITree Ω (.borrowShr ℓ τ) f)
    (hchaseRes : ∀ ℓ f τ, chase ℓ = some f → LLBCSharp.TranslateValITree Ω (.borrowRes ℓ τ) f)
    {v : LLBCSharp.Val} {f : LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal}
    (h : translateValCoreITree chase v = some f) :
    LLBCSharp.TranslateValITree Ω v f := by
  induction v generalizing f with
  | lit l => simp only [translateValCoreITree, Option.some.injEq] at h; subst h; exact .lit l
  | rawPtr bi off τ =>
    simp only [translateValCoreITree, Option.some.injEq] at h; subst h; exact .rawPtr bi off τ
  | sym σ τ => simp only [translateValCoreITree, Option.some.injEq] at h; subst h; exact .sym σ τ
  | symB σ τ => simp only [translateValCoreITree, Option.some.injEq] at h; subst h; exact .symB σ τ
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [translateValCoreITree] at h
    split at h <;> try contradiction
    rename_i f₀ f₁ h₀ h₁
    injection h with hEq; subst hEq
    exact .pair (ih₀ h₀) (ih₁ h₁)
  | left v τ ih =>
    simp only [translateValCoreITree, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    exact .left τ (ih hf')
  | right v τ ih =>
    simp only [translateValCoreITree, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    exact .right τ (ih hf')
  | borrowMut ℓ v ih => exact .borrowMut ℓ (ih h)
  | loanShr ℓ v ih => exact .loanShr ℓ (ih h)
  | borrowShr ℓ τ => exact hchase ℓ f τ h
  | borrowRes ℓ τ => exact hchaseRes ℓ f τ h
  | bot τ => simp only [translateValCoreITree, Option.some.injEq] at h; subst h; exact .bot τ
  | loanMut ℓ τ => simp only [translateValCoreITree, Option.some.injEq] at h; subst h; exact .loanMut ℓ τ
  | ignored τ => simp only [translateValCoreITree, Option.some.injEq] at h; subst h; exact .ignored τ

private theorem translateValITree_of_translateValAuxITree {E : Effect} {Ω : LLBCSharp.State}
    {n : Nat} {v : LLBCSharp.Val} {f : LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal}
    (h : translateValAuxITree Ω n v = some f) : LLBCSharp.TranslateValITree Ω v f := by
  induction n generalizing v f with
  | zero =>
    exact translateValITree_of_translateValCore
      (by intro _ _ _ h'; cases h') (by intro _ _ _ h'; cases h') h
  | succ n ih =>
    refine translateValITree_of_translateValCore ?_ ?_ h
    · intro ℓ f τ hc
      simp only [Option.bind_eq_some_iff] at hc
      obtain ⟨w, hw, hwe⟩ := hc
      exact .borrowShr τ hw (ih hwe)
    · intro ℓ f τ hc
      simp only [Option.bind_eq_some_iff] at hc
      obtain ⟨w, hw, hwe⟩ := hc
      exact .borrowRes τ hw (ih hwe)

private theorem translateValITree_of_translateValITree? {E : Effect} {Ω : LLBCSharp.State}
    {v : LLBCSharp.Val} {f : LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal}
    (h : translateValITree? Ω v = some f) : LLBCSharp.TranslateValITree Ω v f :=
  translateValITree_of_translateValAuxITree h

/-- Effect-independent boolean check matching `translateValCoreITree`. -/
def canTranslateValCore (chase : LLBC.Loan → Bool) : LLBCSharp.Val → Bool
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .symB _ _ | .bot _ | .loanMut _ _ | .ignored _ => true
  | .pair v₀ v₁ => canTranslateValCore chase v₀ && canTranslateValCore chase v₁
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => canTranslateValCore chase v
  | .borrowShr ℓ _ | .borrowRes ℓ _ => chase ℓ

/-- Effect-independent bounded shared-loan chase check matching `translateValAuxITree`. -/
def canTranslateValAux (Ω : LLBCSharp.State) : Nat → LLBCSharp.Val → Bool
  | 0, v => canTranslateValCore (fun _ => false) v
  | n + 1, v =>
    canTranslateValCore (fun ℓ =>
      match Ω.findSharedLoanVal? ℓ with
      | some w => canTranslateValAux Ω n w
      | none => false) v

/-- Effect-independent check that `translateValITree? Ω v` succeeds (`isSome = true`). -/
def canTranslateVal? (Ω : LLBCSharp.State) (v : LLBCSharp.Val) : Bool :=
  canTranslateValAux Ω (Ω.allLoansShrI.length + 1) v

private theorem translateValCoreITree_isSome_of_canTranslateValCore {E : Effect.{0}}
    {chase : LLBC.Loan → Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal)}
    {bchase : LLBC.Loan → Bool}
    (hc : ∀ ℓ, bchase ℓ = true → (chase ℓ).isSome = true) :
    ∀ (v : LLBCSharp.Val), canTranslateValCore bchase v = true →
      (translateValCoreITree chase v).isSome = true := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ =>
    intro _; rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [canTranslateValCore, Bool.and_eq_true] at h
    have h₀ := ih₀ h.1
    have h₁ := ih₁ h.2
    rw [Option.isSome_iff_exists] at h₀ h₁
    obtain ⟨f₀, hf₀⟩ := h₀
    obtain ⟨f₁, hf₁⟩ := h₁
    simp [translateValCoreITree, hf₀, hf₁]
  | left v _ ih =>
    intro h
    have hv := ih h
    rw [Option.isSome_iff_exists] at hv
    obtain ⟨f, hf⟩ := hv
    simp [translateValCoreITree, hf]
  | right v _ ih =>
    intro h
    have hv := ih h
    rw [Option.isSome_iff_exists] at hv
    obtain ⟨f, hf⟩ := hv
    simp [translateValCoreITree, hf]
  | borrowMut _ v ih => exact ih
  | loanShr _ v ih => exact ih
  | borrowShr ℓ _ => exact hc ℓ
  | borrowRes ℓ _ => exact hc ℓ

theorem translateValITree?_isSome_of_canTranslateVal? {E : Effect.{0}} {Ω : LLBCSharp.State}
    {v : LLBCSharp.Val} (h : canTranslateVal? Ω v = true) :
    (translateValITree? (E := E) Ω v).isSome = true := by
  dsimp only [canTranslateVal?, translateValITree?] at h ⊢
  generalize Ω.allLoansShrI.length + 1 = n at h ⊢
  induction n generalizing v with
  | zero =>
    exact translateValCoreITree_isSome_of_canTranslateValCore (fun _ hc => by cases hc) v h
  | succ n ih =>
    refine translateValCoreITree_isSome_of_canTranslateValCore (fun ℓ hc => ?_) v h
    cases hfind : Ω.findSharedLoanVal? ℓ with
    | none => rw [hfind] at hc; cases hc
    | some w =>
      rw [hfind] at hc
      simpa [Option.bind_some] using ih hc

/-- Computable continuation transformer for releasing shared borrows in `shrPairs`. -/
def bindShrReleasesITree? {E : Effect.{0}} {R : Type} (Ω_rem : LLBCSharp.State) :
    List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty) →
      Option (LLBCSharp.ContITree E R → LLBCSharp.ContITree E R)
  | [] => some (fun k => k)
  | (u, ℓ, τ) :: rest =>
    match translateValITree? Ω_rem (.borrowShr ℓ τ), bindShrReleasesITree? Ω_rem rest with
    | some f_shr, some K_rest =>
      some (fun k ρ => (f_shr ρ).bind fun dv => K_rest k (ρ.setVar (.anon u) dv))
    | _, _ => none

/-- Effect-independent check that `bindShrReleasesITree? Ω_rem shrPairs` succeeds. -/
def canBindShrReleases (Ω_rem : LLBCSharp.State)
    (shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty)) : Bool :=
  shrPairs.all fun (_, ℓ, τ) => canTranslateVal? Ω_rem (.borrowShr ℓ τ)

theorem bindShrReleasesITree?_isSome_of_canBindShrReleases {E : Effect.{0}} {R : Type}
    {Ω_rem : LLBCSharp.State} {shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty)}
    (h : canBindShrReleases Ω_rem shrPairs = true) :
    (bindShrReleasesITree? (E := E) (R := R) Ω_rem shrPairs).isSome = true := by
  induction shrPairs with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨u, ℓ, τ⟩
    simp only [canBindShrReleases, List.all_cons, Bool.and_eq_true] at h
    have h₁ := translateValITree?_isSome_of_canTranslateVal? (E := E) h.1
    have h₂ := ih h.2
    rw [Option.isSome_iff_exists] at h₁ h₂
    obtain ⟨f, hf⟩ := h₁
    obtain ⟨K, hK⟩ := h₂
    simp [bindShrReleasesITree?, hf, hK]

theorem bindShrReleasesITree_of_bindShrReleasesITree? {E : Effect.{0}} {R : Type}
    {Ω_rem : LLBCSharp.State} {shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty)}
    {K : LLBCSharp.ContITree E R → LLBCSharp.ContITree E R}
    (h : bindShrReleasesITree? Ω_rem shrPairs = some K) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.BindShrReleasesITree Ω_rem shrPairs k (K k) := by
  induction shrPairs generalizing K with
  | nil =>
    simp only [bindShrReleasesITree?, Option.some.injEq] at h; subst h; exact .nil k
  | cons hd rest ih =>
    rcases hd with ⟨u, ℓ, τ⟩
    simp only [bindShrReleasesITree?] at h
    split at h <;> try contradiction
    rename_i f_shr K_rest hf hrest
    injection h with hEq; subst hEq
    exact .cons (translateValITree_of_translateValITree? hf) (ih hrest)

/-! ## Section 2: Computable `ReorgGen` Lowering (`expandRefMut = false`) -/

/-- Computably compute `(pairs, nestedPairs, shrPairs, Ω_mid_c)` for `ReleaseAbsValsGen`
    starting from concrete state `Ω_c`. -/
def lowerReleaseValsAux (θ : TySubst) (Ω_c : LLBCSharp.State) :
    ∀ {Ω_g Ω_g' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω_g vs Ω_g' rels →
      List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty) ×
      List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.SymId × LLBCSharp.Ty) ×
      List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty) ×
      LLBCSharp.State
  | _, _, _, _, .nil _ => ([], [], [], Ω_c)
  | _, _, _, _, .plain _ hrest => lowerReleaseValsAux θ Ω_c hrest
  | _, _, _, _, .sharedBorrow (ℓ := ℓ) (τ := τ) (u := u) _ hrest =>
    let τ_c := substGTySym θ τ
    let (ps, nps, sps, Ω_mid) :=
      lowerReleaseValsAux θ (Ω_c.set (.unnamed u) (.borrowShr ℓ τ_c)) hrest
    (ps, nps, (u, ℓ, τ_c) :: sps, Ω_mid)
  | _, _, _, _, .mutBorrow (ℓ := ℓ) (u := u) (σ := σ) (τ := τ) _ _ _ _ _ _ _ hrest =>
    let τ_c := substGTySym θ τ
    let (ps, nps, sps, Ω_mid) :=
      lowerReleaseValsAux θ (Ω_c.set (.unnamed u) (.borrowMut ℓ (.sym σ τ_c))) hrest
    ((u, σ, τ_c) :: ps, nps, sps, Ω_mid)
  | _, _, _, _, .mutBorrowPending (ℓ := ℓ) (u := u) (σ_new := σ_new) (τ_in := τ_in)
      _ _ _ _ _ _ hrest =>
    let τ_c := substGTySym θ τ_in
    if τ_c.hasBorrows then
      let Ω_next :=
        (Ω_c.set (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_c))).resolvePendingLoanProjs ℓ σ_new
      let (ps, nps, sps, Ω_mid) := lowerReleaseValsAux θ Ω_next hrest
      ((u, σ_new, τ_c) :: ps, (u, ℓ, σ_new, τ_c) :: nps, sps, Ω_mid)
    else
      let Ω_next := Ω_c.set (.unnamed u) (.borrowMut ℓ (.sym σ_new τ_c))
      let (ps, nps, sps, Ω_mid) := lowerReleaseValsAux θ Ω_next hrest
      ((u, σ_new, τ_c) :: ps, nps, sps, Ω_mid)

/-- Computably compute `(links, Ω_p_c)` for `ReleaseAbsProjsGen` starting from concrete state `Ω_c`. -/
def lowerReleaseProjsAux (tps : List TyParamDecl) (θ : TySubst) (Ω_c : LLBCSharp.State) :
    ∀ {Ω_g Ω_g' : GState} {ps : List GAbsProj},
      ReleaseAbsProjsGen tps Ω_g ps Ω_g' → List LLBCSharp.ProjReleaseLink × LLBCSharp.State
  | _, _, _, .nil _ => ([], Ω_c)
  | _, _, _, .projBorrows (σ := σ) (τ := τ) (R := R) (ancId := ancId)
      (pre := pre) (suf := suf) _ _ _ _ _ _ _ _ _ hrest =>
    let R_c := R.flatMap (mapRegion tps θ)
    if R_c.isEmpty then
      lowerReleaseProjsAux tps θ Ω_c hrest
    else
      let τ_c := substGTySym θ τ
      let pre_c := pre.filterMap (substGAbsProj? tps θ)
      let suf_c := suf.filterMap (substGAbsProj? tps θ)
      let Ω_c' := Ω_c.updateAbsProjs ancId (pre_c ++ suf_c)
      let (links, Ω_p) := lowerReleaseProjsAux tps θ Ω_c' hrest
      match LLBCSharp.giveBackDataTy? R_c τ_c, Ω_c.findAbs? ancId with
      | some dty, some Ac_anc =>
        ({ ancId := ancId
           inSlotsBefore := Ac_anc.inSlotData
           inSlotsAfter := ({ Ac_anc with projs := pre_c ++ suf_c }).inSlotData
           ancSlot := .symProj σ R_c
           dty := dty
           childSlot := .symProj σ R_c } :: links, Ω_p)
      | _, _ => (links, Ω_p)

/-- Computable `ContITreeT` transformer for `ReorgGen` (`expandRefMut = false`).
    Produces the exact ITree continuation expected by `ReorgITreeM` without `Classical.choose`. -/
def lowerReorgGenCont {E : Effect.{0}} {R : Type} (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState}, ReorgGen tps Ω₀ Ω₁ →
      (LLBCSharp.ContITree E R → LLBCSharp.ContITree E R)
  | _, _, .refl _ => fun k => k
  | _, _, .trans h₀₁ h₁₂ => fun k =>
    lowerReorgGenCont tps θ h₀₁ (lowerReorgGenCont tps θ h₁₂ k)
  | Ω, _, .endMutBorrow (h_loan := h_loan) (h_borrow := h_borrow)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    LLBCSharp.applyReorgEndMutITree (substGState tps θ Ω)
      (substGHole h_loan) (substGHole h_borrow)
  | _, _, .endShrBorrow _ _ _ _ _ _ => fun k => k
  | Ω, _, .endSharedLoan (h := h) _ _ _ _ _ _ _ =>
    LLBCSharp.applyReorgEndShrLoanITree (substGState tps θ Ω) (substGHole h)
  | _, _, .activateReserved _ _ _ _ _ _ _ _ _ _ _ _ _ => fun k => k
  | Ω, _, .endAbstraction (A := A) _ _ _ _ _ hrel _ _ _ =>
    if A.isErased tps θ then
      fun k => k
    else
      let keepIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
      match substGRegionAbs? tps θ keepIds A with
      | none => fun k => k
      | some Ac =>
        let Ω_rem := (substGState tps θ Ω).removeAbs A.absId
        let (pairs, nestedPairs, shrPairs, Ω_mid_c) := lowerReleaseValsAux θ Ω_rem hrel
        let K_shr := (bindShrReleasesITree? Ω_rem shrPairs).getD id
        fun k =>
          LLBCSharp.applyReorgEndAbsNestedITree Ac Ω_rem.abs Ω_mid_c [] pairs nestedPairs (K_shr k)
  | Ω, _, .endAbstractionNested (A := A) _ _ _ _ hrel _ hrelProjs _ _ =>
    if A.isErased tps θ then
      fun k => k
    else
      let keepIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
      match substGRegionAbs? tps θ keepIds A with
      | none => fun k => k
      | some Ac =>
        let Ω_rem := (substGState tps θ Ω).removeAbs A.absId
        let (pairs, nestedPairs, shrPairs, Ω_mid_c) := lowerReleaseValsAux θ Ω_rem hrel
        let (links, Ω_p_c) := lowerReleaseProjsAux tps θ Ω_mid_c hrelProjs
        let K_shr := (bindShrReleasesITree? Ω_rem shrPairs).getD id
        fun k =>
          LLBCSharp.applyReorgEndAbsNestedITree Ac Ω_rem.abs Ω_p_c links pairs nestedPairs (K_shr k)
  | _, _, .splitPendingMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => fun k => k
  | _, _, .dropStaticMut _ _ _ _ _ _ _ _ _ _ _ _ => fun k => k
  | _, _, .dropStaticLoanMut _ _ _ _ _ _ _ _ _ => fun k => k
  | _, _, .dropStaticLoanShr .. => fun k => k
  | _, _, .freezeStatic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => fun k => k
  | _, _, .clearStaticAbs _ _ _ _ _ _ _ _ _ => fun k => k

/-- Condition that every non-erased abstraction release inside `h : ReorgGen tps Ω₀ Ω₁`
    has translatable shared-borrow releases (`canBindShrReleases = true`).
    Automatically `True` whenever no shared borrows are released. -/
def ReorgGen.shrReleasesOk (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState}, ReorgGen tps Ω₀ Ω₁ → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ => h₀₁.shrReleasesOk tps θ ∧ h₁₂.shrReleasesOk tps θ
  | _, _, .endMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _, _, .endShrBorrow _ _ _ _ _ _ => True
  | _, _, .endSharedLoan _ _ _ _ _ _ _ => True
  | _, _, .activateReserved _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | Ω, _, .endAbstraction (A := A) _ _ _ _ _ hrel _ _ _ =>
    A.isErased tps θ = false →
    let Ω_rem := (substGState tps θ Ω).removeAbs A.absId
    let (_, _, shrPairs, _) := lowerReleaseValsAux θ Ω_rem hrel
    canBindShrReleases Ω_rem shrPairs = true
  | Ω, _, .endAbstractionNested (A := A) _ _ _ _ hrel _ _ _ _ =>
    A.isErased tps θ = false →
    let Ω_rem := (substGState tps θ Ω).removeAbs A.absId
    let (_, _, shrPairs, _) := lowerReleaseValsAux θ Ω_rem hrel
    canBindShrReleases Ω_rem shrPairs = true
  | _, _, .splitPendingMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _, _, .dropStaticMut _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _, _, .dropStaticLoanMut _ _ _ _ _ _ _ _ _ => True
  | _, _, .dropStaticLoanShr .. => True
  | _, _, .freezeStatic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _, _, .clearStaticAbs _ _ _ _ _ _ _ _ _ => True

private theorem state_FreshSym_removeWaitsOnAll_iff (Ω : LLBCSharp.State)
    (aid : LLBCSharp.AbsId) (σ : LLBCSharp.SymId) :
    (Ω.removeWaitsOnAll aid).FreshSym σ ↔ Ω.FreshSym σ := by
  have h1 : ∀ B : LLBCSharp.RegionAbs, (B.removeWaitsOn aid).containsSym σ = B.containsSym σ := by
    intro B
    rcases B with ⟨absId, regions, vals, projs, waitsOn, edgeOutTys, noPureShr⟩
    simp [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
      LLBCSharp.RegionAbs.containsProjsSym, LLBCSharp.RegionAbs.removeWaitsOn]
  simp only [LLBCSharp.State.FreshSym, LLBCSharp.State.containsSym,
    LLBCSharp.State.removeWaitsOnAll]
  constructor <;> intro h hsym <;> apply h <;> rcases hsym with ⟨id, v, hv⟩ | ⟨B, hB, hsymB⟩
  · exact Or.inl ⟨id, v, hv⟩
  · exact Or.inr ⟨B.removeWaitsOn aid, List.mem_map.mpr ⟨B, hB, rfl⟩, (h1 B).symm ▸ hsymB⟩
  · exact Or.inl ⟨id, v, hv⟩
  · rw [List.mem_map] at hB
    obtain ⟨C, hC, rfl⟩ := hB
    exact Or.inr ⟨C, hC, (h1 C) ▸ hsymB⟩

private theorem substGState_resolvePendingLoanProjs_of_noPending (tps : List TyParamDecl)
    (θ : TySubst) {Ω : GState} {ℓ : LLBC.Loan} {σ_new : LLBCSharp.SymId}
    (hno : ∀ B ∈ Ω.abs, ∀ τ R, GAbsProj.pendingProjLoans ℓ τ R ∉ B.projs) :
    substGState tps θ (Ω.resolvePendingLoanProjs ℓ σ_new) = substGState tps θ Ω := by
  exact substGStateWith_resolvePendingLoanProjs_of_noPending false (fun _ => 0) tps θ hno

private theorem substGState_resolvePendingLoanProjs_comm (tps : List TyParamDecl)
    (θ : TySubst) (Ω : GState) (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) :
    substGState tps θ (Ω.resolvePendingLoanProjs ℓ σ_new) =
      (substGState tps θ Ω).resolvePendingLoanProjs ℓ σ_new := by
  exact substGState_resolvePendingLoanProjs_uncond tps θ Ω ℓ σ_new

private theorem releaseAbsValsGen_freshForProjs_nil {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
      (h : ReleaseAbsValsGen tps Ω vs Ω' rels), h.freshForProjs tps θ []
  | _, _, _, _, .nil _ => trivial
  | _, _, _, _, .plain _ hrest => releaseAbsValsGen_freshForProjs_nil hrest
  | _, _, _, _, .sharedBorrow _ hrest => releaseAbsValsGen_freshForProjs_nil hrest
  | _, _, _, _, .mutBorrow _ _ _ _ _ _ _ hrest => releaseAbsValsGen_freshForProjs_nil hrest
  | _, _, _, _, .mutBorrowPending _ _ _ _ _ _ hrest =>
    ⟨by simp, releaseAbsValsGen_freshForProjs_nil hrest⟩

private theorem lowerReleaseValsAux_sound {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (projs : List GAbsProj) (aid : LLBCSharp.AbsId) :
    ∀ {Ω_g Ω_g' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
      (hrel : ReleaseAbsValsGen tps Ω_g vs Ω_g' rels),
      hrel.freshForProjs tps θ projs →
      ∀ (Ω_c : LLBCSharp.State),
        Ω_c.removeWaitsOnAll aid = substGState tps θ Ω_g →
        let res := lowerReleaseValsAux θ Ω_c hrel
        LLBCSharp.ReleaseAbsValsNestedI (projs.filterMap (substGAbsProj? tps θ))
          Ω_c (vs.map (substGVal θ)) res.2.2.2 res.1 res.2.1 res.2.2.1 ∧
        res.2.2.2.removeWaitsOnAll aid = substGState tps θ Ω_g'
  | _, _, _, _, .nil _, _, Ω_c, hEq =>
    ⟨LLBCSharp.ReleaseAbsValsNestedI.nil Ω_c, hEq⟩
  | _, _, _, _, .plain hplain hrest, hfp, Ω_c, hEq => by
    obtain ⟨hrel', hpost⟩ := lowerReleaseValsAux_sound hval projs aid hrest hfp Ω_c hEq
    exact ⟨LLBCSharp.ReleaseAbsValsNestedI.plain
      (substGValWith_hasNoLoansOrBorrows_of_hasNoLoansOrBorrows false (fun _ => 0) θ hplain)
      hrel', hpost⟩
  | Ω_g, _, _, _, .sharedBorrow (ℓ := ℓ) (τ := τ) (u := u) hfresh hrest, hfp, Ω_c, hEq => by
    have hfresh_c : Ω_c (.unnamed u) = none := by
      change (Ω_c.removeWaitsOnAll aid) (.unnamed u) = none
      rw [hEq, substGState_lookupIdent?, hfresh]; rfl
    have hset : (Ω_c.set (.unnamed u) (.borrowShr ℓ (substGTySym θ τ))).removeWaitsOnAll aid =
        substGState tps θ (Ω_g.setIdent (.unnamed u) (.borrowShr ℓ τ)) := by
      rw [substGState_setIdent]
      change (Ω_c.removeWaitsOnAll aid).set (.unnamed u) (.borrowShr ℓ (substGTySym θ τ)) = _
      rw [hEq]; rfl
    obtain ⟨hrel', hpost⟩ := lowerReleaseValsAux_sound hval projs aid hrest hfp _ hset
    exact ⟨LLBCSharp.ReleaseAbsValsNestedI.sharedBorrow hfresh_c hrel', hpost⟩
  | Ω_g, _, _, _, .mutBorrow (ℓ := ℓ) (v' := v') (u := u) (σ := σ) (τ := τ)
      hfreshAnon hfreshSym hnonNested hsize hty hv' hnr hrest, hfp, Ω_c, hEq => by
    have hfreshAnon_c : Ω_c (.unnamed u) = none := by
      change (Ω_c.removeWaitsOnAll aid) (.unnamed u) = none
      rw [hEq, substGState_lookupIdent?, hfreshAnon]; rfl
    have hfreshSym_c : Ω_c.FreshSym σ := by
      rw [← state_FreshSym_removeWaitsOnAll_iff Ω_c aid σ, hEq]
      exact substGStateWith_freshSym false (fun _ => 0) tps θ hfreshSym
    have hset : (Ω_c.set (.unnamed u) (.borrowMut ℓ (.sym σ (substGTySym θ τ)))).removeWaitsOnAll aid =
        substGState tps θ (Ω_g.setIdent (.unnamed u) (.borrowMut ℓ (.sym σ τ))) := by
      rw [substGState_setIdent]
      change (Ω_c.removeWaitsOnAll aid).set (.unnamed u) (.borrowMut ℓ (.sym σ (substGTySym θ τ))) = _
      rw [hEq]; rfl
    obtain ⟨hrel', hpost⟩ := lowerReleaseValsAux_sound hval projs aid hrest hfp _ hset
    have hb_false := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnonNested
    have hty_eq := eq_of_eqUpToRegions_of_hasBorrows_false
      (LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v')
        (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
      hb_false (substGTySym_noRawPtrRegions_of_gen hval τ hnr hnonNested)
    exact ⟨LLBCSharp.ReleaseAbsValsNestedI.mutBorrow hfreshAnon_c hfreshSym_c hrel'
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize))
      hty_eq
      (substGValWith_isPlainOrIgnored_of_isPlainOrIgnored false (fun _ => 0) θ hv')
      (by simp [hb_false]), hpost⟩
  | Ω_g, _, _, _, .mutBorrowPending (ℓ := ℓ) (u := u) (σ_new := σ_new) (τ_in := τ_in)
      _ hshape hnoRef hexpBor hfreshAnon hfreshSym hrest, hfp, Ω_c, hEq => by
    dsimp [ReleaseAbsValsGen.freshForProjs] at hfp
    rcases hfp with ⟨hnotInProjs, hrestFP⟩
    have hfreshAnon_c : Ω_c (.unnamed u) = none := by
      change (Ω_c.removeWaitsOnAll aid) (.unnamed u) = none
      rw [hEq, substGState_lookupIdent?, hfreshAnon]; rfl
    have hfreshSym_c : Ω_c.FreshSym σ_new := by
      rw [← state_FreshSym_removeWaitsOnAll_iff Ω_c aid σ_new, hEq]
      exact substGStateWith_freshSym false (fun _ => 0) tps θ hfreshSym
    dsimp only [lowerReleaseValsAux]
    cases hb : (substGTySym θ τ_in).hasBorrows
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnoPend : ∀ B ∈ (Ω_g.setIdent (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).abs,
          ∀ τ R, GAbsProj.pendingProjLoans ℓ τ R ∉ B.projs := by
        rcases hexpBor with hexp | hnoPend
        · have htr := hasExplicitBorrowsGen_imp_substGTySym θ hexp
          rw [htr] at hb; cases hb
        · exact hnoPend
      have hset : (Ω_c.set (.unnamed u) (.borrowMut ℓ (.sym σ_new (substGTySym θ τ_in)))).removeWaitsOnAll aid =
          substGState tps θ ((Ω_g.setIdent (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new) := by
        rw [substGState_resolvePendingLoanProjs_of_noPending tps θ hnoPend, substGState_setIdent]
        have hval_bm : substGVal θ (.borrowMut ℓ (.symB σ_new τ_in)) =
            .borrowMut ℓ (.sym σ_new (substGTySym θ τ_in)) := by
          simp [substGVal, substGValWith, hb]
        rw [hval_bm]
        change (Ω_c.removeWaitsOnAll aid).set (.unnamed u) (.borrowMut ℓ (.sym σ_new (substGTySym θ τ_in))) = _
        rw [hEq]
      obtain ⟨hrel', hpost⟩ := lowerReleaseValsAux_sound hval projs aid hrest hrestFP _ hset
      exact ⟨LLBCSharp.ReleaseAbsValsNestedI.mutBorrow hfreshAnon_c hfreshSym_c hrel'
        rfl rfl rfl (by simp [hb]), hpost⟩
    · simp only [↓reduceIte]
      have hcomm : ((Ω_c.set (.unnamed u) (.borrowMut ℓ (.symB σ_new (substGTySym θ τ_in)))).resolvePendingLoanProjs ℓ σ_new).removeWaitsOnAll aid =
          substGState tps θ ((Ω_g.setIdent (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new) := by
        rw [substGState_resolvePendingLoanProjs_comm, substGState_setIdent]
        have hval_bm : substGVal θ (.borrowMut ℓ (.symB σ_new τ_in)) =
            .borrowMut ℓ (.symB σ_new (substGTySym θ τ_in)) := by
          simp [substGVal, substGValWith, hb]
        rw [hval_bm]
        have hrem_comm : ((Ω_c.set (.unnamed u) (.borrowMut ℓ (.symB σ_new (substGTySym θ τ_in)))).resolvePendingLoanProjs ℓ σ_new).removeWaitsOnAll aid =
            ((Ω_c.removeWaitsOnAll aid).set (.unnamed u) (.borrowMut ℓ (.symB σ_new (substGTySym θ τ_in)))).resolvePendingLoanProjs ℓ σ_new := by
          apply LLBCSharp.State.ext
          · intro _; rfl
          · simp [LLBCSharp.State.removeWaitsOnAll, LLBCSharp.State.resolvePendingLoanProjs,
              LLBCSharp.State.set, LLBCSharp.RegionAbs.removeWaitsOn, List.map_map, Function.comp_def]
        rw [hrem_comm, hEq]
      obtain ⟨hrel', hpost⟩ := lowerReleaseValsAux_sound hval projs aid hrest hrestFP _ hcomm
      exact ⟨LLBCSharp.ReleaseAbsValsNestedI.mutBorrowPending hb
        (substGTySym_nestedMutShapeOk_of_gen hval hshape)
        hfreshAnon_c hfreshSym_c hrel' hnotInProjs
        (substGTySym_noRefInRef_of_gen hval hnoRef), hpost⟩

private theorem mem_of_find?_eq_some_h {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : a ∈ xs :=
  List.mem_of_find?_eq_some h

private theorem find?_some_h {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : p a = true :=
  List.find?_some h

private theorem findAbs?_removeWaitsOnAll_some_h {Ω : LLBCSharp.State} {aid ancId : LLBCSharp.AbsId}
    {A_anc' : LLBCSharp.RegionAbs} (hfind : (Ω.removeWaitsOnAll aid).findAbs? ancId = some A_anc') :
    ∃ A_anc, Ω.findAbs? ancId = some A_anc ∧ A_anc' = A_anc.removeWaitsOn aid := by
  rcases Ω with ⟨env, abs⟩
  dsimp only [LLBCSharp.State.findAbs?, LLBCSharp.State.removeWaitsOnAll] at hfind ⊢
  induction abs with
  | nil => cases hfind
  | cons B Bs ih =>
    simp only [List.map_cons, List.find?_cons] at hfind ⊢
    change (match B.absId == ancId with
      | true => some (B.removeWaitsOn aid)
      | false => (Bs.map (LLBCSharp.RegionAbs.removeWaitsOn aid)).find? (·.absId == ancId)) = some A_anc' at hfind
    by_cases hB : B.absId == ancId
    · simp only [hB, Option.some.injEq] at hfind ⊢
      exact ⟨B, rfl, hfind.symm⟩
    · have hBf : (B.absId == ancId) = false := Bool.eq_false_iff.mpr hB
      simp only [hBf] at hfind ⊢
      exact ih hfind

private theorem uniqueAbsAt_of_removeWaitsOnAll_h {Ω : LLBCSharp.State} {aid ancId : LLBCSharp.AbsId}
    (huniq : (Ω.removeWaitsOnAll aid).UniqueAbsAt ancId) : Ω.UniqueAbsAt ancId := by
  have hcnt : ∀ xs : List LLBCSharp.RegionAbs,
      (xs.map (LLBCSharp.RegionAbs.removeWaitsOn aid)).countP (fun B => B.absId == ancId) =
        xs.countP (fun B => B.absId == ancId) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      have hid : (B.removeWaitsOn aid).absId = B.absId := rfl
      simp only [List.map_cons, List.countP_cons, hid, ih]
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.removeWaitsOnAll] at huniq ⊢
  rw [hcnt] at huniq
  exact huniq

private theorem updateAbsProjs_removeWaitsOnAll_comm_h (Ω : LLBCSharp.State)
    (aid ancId : LLBCSharp.AbsId) (projs' : List LLBCSharp.AbsProj) :
    (Ω.removeWaitsOnAll aid).updateAbsProjs ancId projs' =
      (Ω.updateAbsProjs ancId projs').removeWaitsOnAll aid := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [LLBCSharp.State.removeWaitsOnAll, LLBCSharp.State.updateAbsProjs]
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro B _
    by_cases hB : B.absId == ancId <;> simp [hB, LLBCSharp.RegionAbs.removeWaitsOn]

private theorem substGAbsProj?_isProjLoans_h {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {pc : LLBCSharp.AbsProj} {σ : LLBCSharp.SymId}
    (hsub : substGAbsProj? tps θ p = some pc)
    (hl : pc.isProjLoans = true) (hsym : pc.symId = σ) :
    p.isProjLoansGen = true ∧ p.containsSym σ = true := by
  cases p with
  | projLoans σ' _ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub
      dsimp only [LLBCSharp.AbsProj.symId] at hsym
      subst hsym
      simp [GAbsProj.isProjLoansGen, GAbsProj.containsSym]
  | projBorrows _ _ R | pendingProjLoans _ _ R | pendingProjBorrows _ _ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub; cases hl

private theorem list_map_eq_self_h {α : Type} {f : α → α} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x List.mem_cons_self,
      list_map_eq_self_h (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem substGRegionAbsWith?_absId_h (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) (A : GRegionAbs) (Ac : LLBCSharp.RegionAbs)
    (h : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some Ac) :
    Ac.absId = A.absId := by
  dsimp only [substGRegionAbsWith?] at h
  by_cases her : A.isErased tps θ
  · simp [her] at h
  · have herf : A.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte] at h
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · simp only [↓reduceIte, Option.some.injEq] at h; subst h; rfl

private theorem eq_of_find?_eq_some_of_uniqueAbsAt_h {xs : List GRegionAbs} {aid : LLBCSharp.AbsId}
    {A C : GRegionAbs} (huniq : (xs.filter (fun B => B.absId == aid)).length ≤ 1)
    (hfind : xs.find? (fun B => B.absId == aid) = some A)
    (hC : C ∈ xs) (hCid : (C.absId == aid) = true) : C = A := by
  induction xs with
  | nil => cases hfind
  | cons B Bs ih =>
    simp only [List.find?_cons] at hfind
    rcases List.mem_cons.mp hC with rfl | hCBs
    · simp only [hCid, Option.some.injEq] at hfind
      exact hfind
    · by_cases hBid : B.absId == aid
      · simp only [List.filter_cons, hBid, ↓reduceIte, List.length_cons] at huniq
        have hpos : 0 < (Bs.filter (fun X => X.absId == aid)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hCBs, hCid⟩)
        omega
      · have hBf : (B.absId == aid) = false := Bool.eq_false_iff.mpr hBid
        simp [hBf] at hfind
        have huniq' : (Bs.filter (fun X => X.absId == aid)).length ≤ 1 := by
          simpa [List.filter_cons, hBf] using huniq
        exact ih huniq' hfind hCBs

private theorem substGAbsProj?_noPendingProjBorrows_h {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (hsub : substGAbsProj? tps θ p = some pc)
    (hp : pc.isPendingProjBorrows = true) (hl : pc.containsLoan ℓ = true) :
    p = .pendingProjBorrows ℓ p.ty p.regions := by
  cases p with
  | projLoans _ _ R | projBorrows _ _ R | pendingProjLoans _ _ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub; cases hp
  | pendingProjBorrows ℓ' τ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub
      simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hl
      subst hl; rfl

private theorem substGStateWith_noPendingProjBorrows_h (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan}
    (hno : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p = .pendingProjBorrows ℓ p.ty p.regions)) :
    ∀ Bc ∈ (substGStateWith expandRefMut loanOf tps θ Ω).abs,
      ∀ pc ∈ Bc.projs, ¬ (pc.isPendingProjBorrows = true ∧ pc.containsLoan ℓ = true) := by
  intro Bc hBc pc hpc ⟨hp, hl⟩
  simp only [substGStateWith, List.mem_filterMap] at hBc
  rcases hBc with ⟨B, hB, hsubB⟩
  dsimp only [substGRegionAbsWith?] at hsubB
  by_cases her : B.isErased tps θ
  · simp [her] at hsubB
  · have herf : B.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubB
    subst hsubB
    dsimp only at hpc
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hpc
      rcases hpc with ⟨p, hpB, hsubp⟩
      exact hno B hB p hpB (substGAbsProj?_noPendingProjBorrows_h hsubp hp hl)
    · simp only [↓reduceIte, List.mem_filterMap] at hpc
      rcases hpc with ⟨p, hpB, hsubp⟩
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp only [] at hsubp
        split at hsubp
        · split at hsubp
          · cases hsubp
          · exact hno B hB _ hpB (substGAbsProj?_noPendingProjBorrows_h hsubp hp hl)
        · exact hno B hB _ hpB (substGAbsProj?_noPendingProjBorrows_h hsubp hp hl)
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        exact hno B hB _ hpB (substGAbsProj?_noPendingProjBorrows_h hsubp hp hl)

private theorem updateHole?_preserves_uniqueAbsIn_h {Ω Ω' : GState} {h h₀ : GHole} {w : GVal}
    (hupd : Ω.updateHole? h w = some Ω') (huniq : h₀.UniqueAbsIn Ω) :
    h₀.UniqueAbsIn Ω' := by
  dsimp only [GHole.UniqueAbsIn] at huniq ⊢
  cases heq : h₀.absId? with
  | none => trivial
  | some aid =>
    rw [heq] at huniq
    cases h with
    | inVar id hv =>
      dsimp only [GState.updateHole?] at hupd
      cases hlook : Ω.lookupIdent? id with
      | none => simp [hlook] at hupd
      | some v =>
        simp only [hlook, Option.bind_some] at hupd
        cases hval : hv.updateVal? v w with
        | none => simp [hval] at hupd
        | some v' =>
          simp only [hval, Option.map_some, Option.some.injEq] at hupd
          subst hupd; exact huniq
    | inAbs aid' idx hv =>
      dsimp only [GState.updateHole?] at hupd
      cases hfind : Ω.lookupAbs? aid' with
      | none => simp [hfind] at hupd
      | some A =>
        simp only [hfind, Option.bind_some] at hupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte] at hupd
          cases hget : A.vals[idx]? with
          | none => simp [hget] at hupd
          | some v =>
            simp only [hget, Option.bind_some] at hupd
            cases hval : hv.updateVal? v w with
            | none => simp [hval] at hupd
            | some v' =>
              simp only [hval, Option.map_some, Option.some.injEq] at hupd
              subst hupd
              dsimp only [GState.UniqueAbsAt, GState.updateAbsVals] at huniq ⊢
              rw [← List.countP_eq_length_filter] at huniq ⊢
              rw [List.countP_map]
              have hfn :
                  ((fun C : GRegionAbs => C.absId == aid) ∘
                    fun B : GRegionAbs => if B.absId == aid' then { B with vals := A.vals.set idx v' } else B) =
                  (fun B : GRegionAbs => B.absId == aid) := by
                funext B
                dsimp only [Function.comp_def]
                by_cases hB : B.absId == aid' <;> simp [hB]
              rw [hfn]
              exact huniq
        · simp [hlt] at hupd
    | _ => simp [GState.updateHole?] at hupd

private theorem keptIds_updateAbsProjs_h (tps : List TyParamDecl) (θ : TySubst)
    (xs : List GRegionAbs) (aid : LLBCSharp.AbsId) (projs' : List GAbsProj) :
    ((xs.map fun B => if B.absId == aid then { B with projs := projs' } else B).filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
      (xs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
  induction xs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : B.absId == aid
    · have he : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
      simp only [h, ↓reduceIte, he]
      cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
    · have hf : (B.absId == aid) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]

private theorem substGState_updateAbsProjs_h (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {projs' : List GAbsProj} :
    substGState tps θ (Ω.updateAbsProjs aid projs') =
      (substGState tps θ Ω).updateAbsProjs aid (projs'.filterMap (substGAbsProj? tps θ)) := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGState, substGStateWith, GState.updateAbsProjs, LLBCSharp.State.updateAbsProjs]
    rw [keptIds_updateAbsProjs_h]
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.filterMap_cons]
      by_cases h : B.absId == aid
      · have he : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
        simp only [h, ↓reduceIte]
        cases hBe : B.isErased tps θ
        · simp only [substGRegionAbsWith?, he, hBe, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, h, ih]
        · simp only [substGRegionAbsWith?, he, hBe, ↓reduceIte]
          exact ih
      · have hf : (B.absId == aid) = false := Bool.eq_false_iff.mpr h
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        cases hBe : B.isErased tps θ
        · simp only [substGRegionAbsWith?, hBe, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, hf, ih]
        · simp only [substGRegionAbsWith?, hBe, ↓reduceIte]
          exact ih

private theorem updateAbsProjs_eq_self_of_projs_eq_h {Ω : LLBCSharp.State} {aid : LLBCSharp.AbsId}
    {A : LLBCSharp.RegionAbs} {projs' : List LLBCSharp.AbsProj}
    (hfind : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hprojs : A.projs = projs') :
    Ω.updateAbsProjs aid projs' = Ω := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [LLBCSharp.State.updateAbsProjs, LLBCSharp.State.findAbs?,
      LLBCSharp.State.UniqueAbsAt] at hfind huniq ⊢
    induction abs with
    | nil => cases hfind
    | cons B Bs ih =>
      simp only [List.find?_cons, List.countP_cons] at hfind huniq
      simp only [List.map_cons]
      by_cases hB : B.absId == aid
      · simp only [hB, Option.some.injEq] at hfind
        subst hfind
        have hBs : Bs.map (fun C => if C.absId == aid then { C with projs := projs' } else C) = Bs := by
          apply list_map_eq_self_h
          intro C hC
          simp only [hB, ↓reduceIte] at huniq
          have hz := List.countP_eq_zero.mp (Nat.le_zero.mp (Nat.succ_le_succ_iff.mp huniq)) C hC
          have hCf : (C.absId == aid) = false := Bool.eq_false_iff.mpr hz
          simp [hCf]
        rw [hBs, hB]
        simp only [↓reduceIte, List.cons.injEq, and_true]
        cases B
        simp only [LLBCSharp.RegionAbs.mk.injEq, true_and, and_true]
        exact hprojs.symm
      · have hBf : (B.absId == aid) = false := Bool.eq_false_iff.mpr hB
        simp only [hBf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfind huniq ⊢
        rw [ih hfind huniq]

private theorem substGState_updateAbsProjs_of_erased_h (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ancId : LLBCSharp.AbsId} {A_anc : GRegionAbs} {projs' : List GAbsProj}
    (hanc : Ω.lookupAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (hAe : A_anc.isErased tps θ = true) :
    substGState tps θ (Ω.updateAbsProjs ancId projs') = substGState tps θ Ω := by
  rw [substGState_updateAbsProjs_h]
  apply LLBCSharp.State.ext
  · intro _; rfl
  · refine list_map_eq_self_h fun Bc hBc => ?_
    simp only [substGState, substGStateWith, List.mem_filterMap] at hBc
    rcases hBc with ⟨B, hB, hsub⟩
    dsimp only [substGRegionAbsWith?] at hsub
    by_cases hBe : B.isErased tps θ
    · simp [hBe] at hsub
    · have hBef : B.isErased tps θ = false := Bool.eq_false_iff.mpr hBe
      simp only [hBef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      by_cases hEq : Bc.absId == ancId
      · have hid : B.absId = ancId := by subst hsub; exact beq_iff_eq.mp hEq
        have hBeq := eq_of_find?_eq_some_of_uniqueAbsAt_h huniq hanc hB (beq_iff_eq.mpr hid)
        subst hBeq
        exact absurd hAe hBe
      · have hEqf : (Bc.absId == ancId) = false := Bool.eq_false_iff.mpr hEq
        simp [hEqf]

private theorem erasedAbsEmptyVals_updateAbsProjs_sub_h (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω)
    {aid : LLBCSharp.AbsId} {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hsub : ∀ p ∈ projs', p ∈ A.projs) :
    ErasedAbsEmptyVals tps θ (Ω.updateAbsProjs aid projs') := by
  intro B hB hBer
  simp only [GState.updateAbsProjs, List.mem_map] at hB
  rcases hB with ⟨C, hC, rfl⟩
  by_cases hCeq : C.absId == aid
  · simp only [hCeq, ↓reduceIte] at hBer ⊢
    have hBeq := eq_of_find?_eq_some_of_uniqueAbsAt_h huniq hA hC hCeq
    subst hBeq
    have hCe : C.isErased tps θ = true := hBer
    exact ⟨(her C hC hCe).1, fun p hp => (her C hC hCe).2 p (hsub p hp)⟩
  · have hCeqf : (C.absId == aid) = false := Bool.eq_false_iff.mpr hCeq
    simp only [hCeqf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
    exact her C hC hBer

private theorem lowerReleaseProjsAux_sound {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (aid : LLBCSharp.AbsId) :
    ∀ {Ω_g Ω_g' : GState} {ps : List GAbsProj},
      ErasedAbsEmptyVals tps θ Ω_g →
      ∀ (hrel : ReleaseAbsProjsGen tps Ω_g ps Ω_g') (Ω_c : LLBCSharp.State),
        Ω_c.removeWaitsOnAll aid = substGState tps θ Ω_g →
        let res := lowerReleaseProjsAux tps θ Ω_c hrel
        LLBCSharp.ReleaseAbsProjsI Ω_c (ps.filterMap (substGAbsProj? tps θ)) res.2 res.1 ∧
        res.2.removeWaitsOnAll aid = substGState tps θ Ω_g'
  | _, _, _, _, .nil _, Ω_c, hEq => ⟨LLBCSharp.ReleaseAbsProjsI.nil Ω_c, hEq⟩
  | Ω_g, Ω_g', .projBorrows σ τ R :: ps, her,
      .projBorrows (τ' := τ') (R' := R') (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf)
        hanc huniq hprojs huniqSlot huniqLender hty hregs hnr _ hrest, Ω_c, hEq => by
    subst hty; subst hregs
    have her₁ : ErasedAbsEmptyVals tps θ (Ω_g.updateAbsProjs ancId (pre ++ suf)) := by
      refine erasedAbsEmptyVals_updateAbsProjs_sub_h tps θ her hanc huniq fun p hp => ?_
      rw [hprojs]
      simp only [List.mem_append, List.mem_singleton] at hp ⊢
      rcases hp with hp | hp
      · exact Or.inl (Or.inl hp)
      · exact Or.inr hp
    dsimp only [lowerReleaseProjsAux, List.filterMap_cons]
    by_cases hRemp : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp only [hRemp, ↓reduceIte]
      have hproj_none : substGAbsProj? tps θ (.projBorrows σ τ R) = none := by
        simp [substGAbsProj?, hRemp]
      have hloan_none : substGAbsProj? tps θ (.projLoans σ τ R) = none := by
        simp [substGAbsProj?, hRemp]
      rw [hproj_none]; dsimp only
      have hst_eq : substGState tps θ (Ω_g.updateAbsProjs ancId (pre ++ suf)) =
          substGState tps θ Ω_g := by
        by_cases hAe : A_anc.isErased tps θ
        · exact substGState_updateAbsProjs_of_erased_h tps θ hanc huniq hAe
        · have hAner : A_anc.isErased tps θ = false := Bool.eq_false_iff.mpr hAe
          have hfind_c := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hanc hAner
          dsimp only [] at hfind_c
          cases hsubA : substGRegionAbsWith? false (fun _ => 0) tps θ
              ((Ω_g.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A_anc with
          | none => simp [substGRegionAbsWith?, hAner] at hsubA
          | some Ac_anc =>
            rw [hsubA] at hfind_c
            have hAc_projs_eq : Ac_anc.projs = A_anc.projs.filterMap (substGAbsProj? tps θ) := by
              simp only [substGRegionAbsWith?, hAner, Bool.false_eq_true, ↓reduceIte,
                Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
              subst hsubA; rfl
            have hprojs_filt : (pre ++ suf).filterMap (substGAbsProj? tps θ) = Ac_anc.projs := by
              rw [hAc_projs_eq, hprojs]; simp [List.filterMap_append, hloan_none]
            rw [substGState_updateAbsProjs_h, hprojs_filt]
            exact updateAbsProjs_eq_self_of_projs_eq_h hfind_c
              (substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq) rfl
      exact lowerReleaseProjsAux_sound hval aid her₁ hrest Ω_c (by rw [hEq, hst_eq])
    · simp only [hRemp, Bool.false_eq_true, ↓reduceIte]
      have hAner : A_anc.isErased tps θ = false := by
        rw [← Bool.not_eq_true]
        intro hAe
        have hp_none := (her A_anc (mem_of_find?_eq_some_h hanc) hAe).2 (.projLoans σ τ R)
          (by rw [hprojs]; simp)
        simp [substGAbsProj?, hRemp] at hp_none
      have hfind_c' := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hanc hAner
      dsimp only [] at hfind_c'
      cases hsubA : substGRegionAbsWith? false (fun _ => 0) tps θ
          ((Ω_g.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A_anc with
      | none =>
        dsimp only [substGRegionAbsWith?] at hsubA
        simp [hAner] at hsubA
      | some Ac_anc' =>
        rw [hsubA] at hfind_c'
        have hAc'_projs_eq : Ac_anc'.projs = A_anc.projs.filterMap (substGAbsProj? tps θ) := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hsubA
          subst hsubA; rfl
        have hfind_c'' : (Ω_c.removeWaitsOnAll aid).findAbs? ancId = some Ac_anc' := by
          rw [hEq]; exact hfind_c'
        obtain ⟨Ac_anc, hfind_c, hAc'_eq⟩ := findAbs?_removeWaitsOnAll_some_h hfind_c''
        have huniq_c' : (substGState tps θ Ω_g).UniqueAbsAt ancId :=
          substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq
        have huniq_c : Ω_c.UniqueAbsAt ancId :=
          uniqueAbsAt_of_removeWaitsOnAll_h (by rw [hEq]; exact huniq_c')
        have hRempF : (R.flatMap (mapRegion tps θ)).isEmpty = false := Bool.eq_false_iff.mpr hRemp
        let R_c := R.flatMap (mapRegion tps θ)
        let τ_c := substGTySym θ τ
        let pre_c := pre.filterMap (substGAbsProj? tps θ)
        let suf_c := suf.filterMap (substGAbsProj? tps θ)
        have hproj_some : substGAbsProj? tps θ (.projBorrows σ τ R) = some (.projBorrows σ τ_c R_c) := by
          simp [substGAbsProj?, hRempF, R_c, τ_c]
        have hloan_some : substGAbsProj? tps θ (.projLoans σ τ R) = some (.projLoans σ τ_c R_c) := by
          simp [substGAbsProj?, hRempF, R_c, τ_c]
        rw [hproj_some]; dsimp only
        have hAc_projs_eq : Ac_anc.projs = Ac_anc'.projs := by
          rw [hAc'_eq]; rfl
        have hAc_projs : Ac_anc.projs = pre_c ++ [.projLoans σ τ_c R_c] ++ suf_c := by
          rw [hAc_projs_eq, hAc'_projs_eq, hprojs]
          simp [List.filterMap_append, hloan_some, pre_c, suf_c]
        have huniqSlot_c : ∀ pc ∈ pre_c ++ suf_c,
            ¬ (pc.isProjLoans = true ∧ pc.symId = σ ∧ pc.regions = R_c) := by
          intro pc hpc ⟨hl, hsym, _⟩
          rw [← List.filterMap_append, List.mem_filterMap] at hpc
          rcases hpc with ⟨p, hp, hsubp⟩
          exact huniqSlot p hp (substGAbsProj?_isProjLoans_h hsubp hl hsym)
        have huniqLender_c : ∀ Bc ∈ Ω_c.abs, Bc.absId ≠ ancId →
            ∀ pc ∈ Bc.projs, ¬ (pc.isProjLoans = true ∧ pc.symId = σ ∧ pc.regions = R_c) := by
          intro Bc hBc hBne pc hpc ⟨hl, hsym, _⟩
          have hBc_rem : Bc.removeWaitsOn aid ∈ (substGState tps θ Ω_g).abs := by
            rw [← hEq]
            exact List.mem_map.mpr ⟨Bc, hBc, rfl⟩
          simp only [substGState, substGStateWith, List.mem_filterMap] at hBc_rem
          rcases hBc_rem with ⟨B, hB, hsubB⟩
          dsimp only [substGRegionAbsWith?] at hsubB
          by_cases hBe : B.isErased tps θ
          · simp [hBe] at hsubB
          · have hBef : B.isErased tps θ = false := Bool.eq_false_iff.mpr hBe
            simp only [hBef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubB
            have hidB : Bc.absId = B.absId := by
              have h1 : (Bc.removeWaitsOn aid).absId = Bc.absId := rfl
              rw [← hsubB] at h1; exact h1.symm
            have hprojsB : Bc.projs = B.projs.filterMap (substGAbsProj? tps θ) := by
              have h1 : (Bc.removeWaitsOn aid).projs = Bc.projs := rfl
              rw [← hsubB] at h1; exact h1.symm
            rw [hprojsB, List.mem_filterMap] at hpc
            rcases hpc with ⟨p, hp, hsubp⟩
            exact huniqLender B hB (hidB ▸ hBne) p hp (substGAbsProj?_isProjLoans_h hsubp hl hsym)
        have hmask_c : LLBCSharp.projMaskMatch τ_c R_c τ_c R_c = true :=
          LLBCSharp.projMaskMatch_refl τ_c R_c
        have hnr_c : τ_c.noRawPtrRegions = true :=
          substGTySym_noRawPtrRegions_of_strictGen hval hnr
        have hEq' : (Ω_c.updateAbsProjs ancId (pre_c ++ suf_c)).removeWaitsOnAll aid =
            substGState tps θ (Ω_g.updateAbsProjs ancId (pre ++ suf)) := by
          rw [← updateAbsProjs_removeWaitsOnAll_comm_h, hEq,
            substGState_updateAbsProjs_h, List.filterMap_append]
        obtain ⟨hrest_c, hpost⟩ := lowerReleaseProjsAux_sound hval aid her₁ hrest _ hEq'
        rw [hfind_c]
        cases hd : LLBCSharp.giveBackDataTy? R_c τ_c with
        | some dty =>
          exact ⟨LLBCSharp.ReleaseAbsProjsI.projBorrows hfind_c huniq_c hAc_projs
            huniqSlot_c huniqLender_c hmask_c hnr_c hd hd hrest_c, hpost⟩
        | none =>
          exact ⟨LLBCSharp.ReleaseAbsProjsI.projBorrowsEmpty hfind_c huniq_c hAc_projs
            huniqSlot_c huniqLender_c hmask_c hnr_c hd hd hrest_c, hpost⟩

private theorem list_filter_comm_h {α : Type} (p q : α → Bool) :
    ∀ xs : List α, (xs.filter p).filter q = (xs.filter q).filter p
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, list_filter_comm_h p q xs]

private theorem list_filter_and_comm_h {α : Type} (p q : α → Bool) :
    ∀ xs : List α, xs.filter (fun x => p x && q x) = (xs.filter p).filter q
  | [] => rfl
  | x :: xs => by
    have ih := list_filter_and_comm_h p q xs
    by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq, ih]

private theorem substGState_removeWaitsOnAll_comm_h (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (aid : LLBCSharp.AbsId) :
    substGState tps θ (Ω.removeWaitsOnAll aid) = (substGState tps θ Ω).removeWaitsOnAll aid := by
  have hkept : ∀ xs : List GRegionAbs,
      ((xs.map (fun B => { B with waitsOn := B.waitsOn.filter (· != aid) })).filter
          (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
        (xs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
    intro xs
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      have her : ({ B with waitsOn := B.waitsOn.filter (· != aid) } : GRegionAbs).isErased tps θ =
          B.isErased tps θ := rfl
      simp only [List.map_cons, List.filter_cons, her]
      cases !B.isErased tps θ <;> simp [ih]
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGState, substGStateWith, GState.removeWaitsOnAll, LLBCSharp.State.removeWaitsOnAll]
    rw [hkept]
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      have her : ({ B with waitsOn := B.waitsOn.filter (· != aid) } : GRegionAbs).isErased tps θ =
          B.isErased tps θ := rfl
      simp only [List.map_cons, List.filterMap_cons]
      cases hBe : B.isErased tps θ
      · simp only [substGRegionAbsWith?, her, hBe, Bool.false_eq_true, ↓reduceIte,
          Bool.false_eq_true, ↓reduceIte, LLBCSharp.RegionAbs.removeWaitsOn, List.map_cons,
          list_filter_comm_h, ih]
      · simp only [substGRegionAbsWith?, her, hBe, ↓reduceIte]
        exact ih

private theorem substGState_removeAbs_of_not_erased_h (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (_hA : Ω.lookupAbs? aid = some A) (_hner : A.isErased tps θ = false)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ aid → aid ∉ C.edgeOutIds) :
    substGState tps θ (Ω.removeAbs aid) = ((substGState tps θ Ω).removeAbs aid).removeWaitsOnAll aid := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGState, substGStateWith, GState.removeAbs, LLBCSharp.State.removeAbs,
      LLBCSharp.State.removeWaitsOnAll]
    have hkept_mem : ∀ xs : List GRegionAbs, ∀ x,
        ((((xs.filter (fun C => C.absId != aid)).filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId).contains x =
          (((xs.filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId).contains x && (x != aid))) := by
      intro xs x
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map, List.mem_filter,
        Bool.not_eq_true', bne_iff_ne]
      constructor
      · rintro ⟨D, ⟨⟨hD, hDne⟩, hDer⟩, rfl⟩
        exact ⟨⟨D, ⟨hD, hDer⟩, rfl⟩, hDne⟩
      · rintro ⟨⟨D, ⟨hD, hDer⟩, rfl⟩, hxne⟩
        exact ⟨D, ⟨⟨hD, hxne⟩, hDer⟩, rfl⟩
    have hkept_mem_Ω := hkept_mem Ω.abs
    clear _hA _hner hkept_mem
    generalize ((Ω.abs.filter (fun C => C.absId != aid)).filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId = keptRm at hkept_mem_Ω ⊢
    generalize (Ω.abs.filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId = keptAll at hkept_mem_Ω ⊢
    rcases Ω with ⟨env, abs⟩
    dsimp only at hnoEdgeOut
    change (abs.filter _).filterMap (substGRegionAbsWith? false (fun _ => 0) tps θ keptRm) =
      ((abs.filterMap (substGRegionAbsWith? false (fun _ => 0) tps θ keptAll)).filter _).map
        (LLBCSharp.RegionAbs.removeWaitsOn aid)
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have ih' := ih (fun C hC => hnoEdgeOut C (List.mem_cons_of_mem B hC))
      simp only [List.filter_cons, List.filterMap_cons]
      by_cases hEq : B.absId = aid
      · have hne : (B.absId != aid) = false := by simp [hEq]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases hsub : substGRegionAbsWith? false (fun _ => 0) tps θ keptAll B with
        | none => exact ih'
        | some Bc =>
          have hid : Bc.absId = B.absId :=
            substGRegionAbsWith?_absId_h false (fun _ => 0) tps θ keptAll B Bc hsub
          simp only [List.filter_cons, hid, hEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ih'
      · have hne : (B.absId != aid) = true := bne_iff_ne.mpr hEq
        simp only [hne, ↓reduceIte, List.filterMap_cons]
        have hwaits_eq : B.waitsOn.filter (keptRm.contains ·) =
            (B.waitsOn.filter (keptAll.contains ·)).filter (· != aid) := by
          rw [List.filter_congr (fun w _ => hkept_mem_Ω w), list_filter_and_comm_h]
        have hedge_eq : B.edgeOutIds.filter (keptRm.contains ·) =
            B.edgeOutIds.filter (keptAll.contains ·) := by
          apply List.filter_congr
          intro w hw
          have hwne : (w != aid) = true := bne_iff_ne.mpr (fun hW => hnoEdgeOut B List.mem_cons_self hEq (hW ▸ hw))
          rw [hkept_mem_Ω w, hwne, Bool.and_true]
        cases hBe : B.isErased tps θ
        · simp only [substGRegionAbsWith?, hBe, Bool.false_eq_true, ↓reduceIte,
            Bool.false_eq_true, ↓reduceIte, List.filter_cons, bne_iff_ne.mpr hEq, List.map_cons,
            LLBCSharp.RegionAbs.removeWaitsOn, hwaits_eq, hedge_eq, ih']
        · simp only [substGRegionAbsWith?, hBe, ↓reduceIte]
          exact ih'

private theorem substGState_removeAbs_removeWaitsOnAll_of_erased_h (tps : List TyParamDecl)
    (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hAe : A.isErased tps θ = true) :
    substGState tps θ ((Ω.removeAbs aid).removeWaitsOnAll aid) = substGState tps θ Ω := by
  rw [substGState_removeWaitsOnAll_comm_h]
  change (substGStateWith false (fun _ => 0) tps θ (Ω.removeAbs aid)).removeWaitsOnAll aid =
    substGStateWith false (fun _ => 0) tps θ Ω
  rw [substGStateWith_removeAbs_of_erased false (fun _ => 0) tps θ hA huniq hAe]
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [LLBCSharp.State.removeWaitsOnAll, substGStateWith]
    have hnotMem : aid ∉ (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      intro hmem
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hmem
      rcases hmem with ⟨B, ⟨hB, hBer⟩, hBid⟩
      have hEq := eq_of_find?_eq_some_of_uniqueAbsAt_h huniq hA hB (beq_iff_eq.mpr hBid)
      subst hEq
      rw [hAe] at hBer
      cases hBer
    apply list_map_eq_self_h
    intro Bc hBc
    simp only [List.mem_filterMap] at hBc
    rcases hBc with ⟨B, hB, hsubB⟩
    dsimp only [substGRegionAbsWith?] at hsubB
    by_cases hBe : B.isErased tps θ
    · simp [hBe] at hsubB
    · have hBef : B.isErased tps θ = false := Bool.eq_false_iff.mpr hBe
      simp only [hBef, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hsubB
      subst hsubB
      dsimp only [LLBCSharp.RegionAbs.removeWaitsOn]
      have hfil : ((B.waitsOn.filter (((Ω.abs.filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId).contains ·)).filter
          (· != aid)) =
          (B.waitsOn.filter (((Ω.abs.filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId).contains ·)) := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [List.mem_filter, List.contains_iff_mem] at hx
        exact bne_iff_ne.mpr (fun hEq => hnotMem (hEq ▸ hx.2))
      rw [hfil]

private theorem releaseAbsProjsGen_subst_eq_self_of_dropped_h {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω Ω' : GState} {ps : List GAbsProj},
      (∀ p ∈ ps, substGAbsProj? tps θ p = none) →
      ReleaseAbsProjsGen tps Ω ps Ω' →
      substGState tps θ Ω' = substGState tps θ Ω
  | _, _, _, _, .nil _ => rfl
  | Ω, _, .projBorrows σ τ R :: ps, hall,
      .projBorrows (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf)
        hanc huniq hprojs _ _ hty hregs _ _ hrest => by
    subst hty; subst hregs
    have hnone := hall (.projBorrows σ τ R) List.mem_cons_self
    have hRemp : (R.flatMap (mapRegion tps θ)).isEmpty = true := by
      dsimp only [substGAbsProj?] at hnone
      by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
      · exact he
      · simp [he] at hnone
    have hloan_none : substGAbsProj? tps θ (.projLoans σ τ R) = none := by
      simp [substGAbsProj?, hRemp]
    have hst_eq : substGState tps θ (Ω.updateAbsProjs ancId (pre ++ suf)) = substGState tps θ Ω := by
      by_cases hAe : A_anc.isErased tps θ
      · exact substGState_updateAbsProjs_of_erased_h tps θ hanc huniq hAe
      · have hAner : A_anc.isErased tps θ = false := Bool.eq_false_iff.mpr hAe
        have hfind_c := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hanc hAner
        dsimp only [] at hfind_c
        cases hsubA : substGRegionAbsWith? false (fun _ => 0) tps θ
            ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A_anc with
        | none => simp [substGRegionAbsWith?, hAner] at hsubA
        | some Ac_anc =>
          rw [hsubA] at hfind_c
          have hAc_projs_eq : Ac_anc.projs = A_anc.projs.filterMap (substGAbsProj? tps θ) := by
            simp only [substGRegionAbsWith?, hAner, Bool.false_eq_true, ↓reduceIte,
              Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
            subst hsubA; rfl
          have hprojs_filt : (pre ++ suf).filterMap (substGAbsProj? tps θ) = Ac_anc.projs := by
            rw [hAc_projs_eq, hprojs]; simp [List.filterMap_append, hloan_none]
          rw [substGState_updateAbsProjs_h, hprojs_filt]
          exact updateAbsProjs_eq_self_of_projs_eq_h hfind_c
            (substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq) rfl
    rw [releaseAbsProjsGen_subst_eq_self_of_dropped_h (fun p hp => hall p (List.mem_cons_of_mem _ hp)) hrest, hst_eq]

private theorem removeWaitsOnAll_idempotent_h (Ω : LLBCSharp.State) (aid : LLBCSharp.AbsId) :
    (Ω.removeWaitsOnAll aid).removeWaitsOnAll aid = Ω.removeWaitsOnAll aid := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [LLBCSharp.State.removeWaitsOnAll]
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro B _
    simp [LLBCSharp.RegionAbs.removeWaitsOn, List.filter_filter]

theorem reorgGen_erasedAbsEmptyVals_of_noSplit (tps : List TyParamDecl) (θ : TySubst)
    {Ω₀ Ω₁ : GState} (h : ReorgGen tps Ω₀ Ω₁) (her : ErasedAbsEmptyVals tps θ Ω₀)
    (hns : h.noSplitPending) : ErasedAbsEmptyVals tps θ Ω₁ :=
  reorgGen_erasedAbsEmptyVals false (fun _ => 0) tps θ h her
    (reorgGen_validForConcrete_of_noSplit tps θ h hns)

/-- Constructive `ReorgGen` lowering into `LLBCSharp.ReorgITree` (`expandRefMut = false`)
    using `lowerReorgGenCont` with ZERO `Classical.choose`. -/
theorem reorgGen_subst_itree_comp {E : Effect} {R : Type} {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {Ω₀ Ω₁ : GState} (h : ReorgGen tps Ω₀ Ω₁),
      ErasedAbsEmptyVals tps θ Ω₀ → h.noSplitPending → h.shrReleasesOk tps θ →
      ∀ (k : LLBCSharp.ContITree E R),
        LLBCSharp.ReorgITree (substGState tps θ Ω₀) (substGState tps θ Ω₁)
          k (lowerReorgGenCont tps θ h k)
  | _, _, .refl _, _, _, _, k => LLBCSharp.ReorgITreeM.none
  | _, _, .trans h₀₁ h₁₂, her, hns, hshr, k => by
    have her₁ := reorgGen_erasedAbsEmptyVals_of_noSplit tps θ h₀₁ her hns.1
    exact LLBCSharp.ReorgITreeM.seq
      (reorgGen_subst_itree_comp hval h₀₁ her hns.1 hshr.1 (lowerReorgGenCont tps θ h₁₂ k))
      (reorgGen_subst_itree_comp hval h₁₂ her₁ hns.2 hshr.2 k)
  | Ω, _, .endMutBorrow (τ := τ) (v := v)
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hty hplain hnr huniq hnoPend hnotStatic,
      her, _, _, k => by
    have hclean_loan := lookupHole?_some_isRootedClean hloan
    have hclean_bor := lookupHole?_some_isRootedClean hbor
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hupd₁_c := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq_b hupd₁
    have hbot : substGValWith false (fun _ => 0) θ (.bot (.refMut 0 v.ty)) =
        .bot (.refMut 0 (substGValWith false (fun _ => 0) θ v).ty) := by
      simp [substGValWith, substGValWith_ty_eq false (fun _ => 0) θ v
        (GVal.preservesExactTy_of_false θ v)]
    rw [hbot] at hupd₁_c
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hupd₁
    have huniq_l₁ := updateHole?_preserves_uniqueAbsIn_h hupd₁ huniq
    have hupd₂_c := substGStateWith_updateHole? false (fun _ => 0) tps θ her₁ huniq_l₁ hupd₂
    have hloan_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hloan
    have hbor_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hbor
    dsimp only [substGValWith] at hloan_c hbor_c
    exact LLBCSharp.ReorgITreeM.endMutBorrow hloan_c hbor_c
      (by simpa [substGHole_insideBorrowedValue hclean_bor] using hnotInBor)
      (by simpa [substGHole_insideAbs hclean_bor] using hnotInAbs)
      (substGValWith_canEndMutBor false (fun _ => 0) θ hvalid)
      hupd₁_c hupd₂_c
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize))
      (fun hAbs => by
        rw [substGHole_insideAbs hclean_loan] at hAbs
        exact substGValWith_hasPlainTy false (fun _ => 0) hval (hplain hAbs).1 hty (hplain hAbs).2
          (noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ (hnr hAbs) (hplain hAbs).2))
      (substGStateWith_uniqueAbsIn false (fun _ => 0) tps θ hclean_loan huniq)
      (by simpa [LLBCSharp.eqUpToRegions_eraseRegions_left_iff] using
          LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v)
            (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
      (substGStateWith_noPendingProjBorrows_h false (fun _ => 0) tps θ hnoPend)
      (fun hAbs => by
        rw [substGHole_insideAbs hclean_loan] at hAbs
        simp [substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval (hplain hAbs).2])
      (substGHole_insideStaticAbs_false false (fun _ => 0) (fun _ htp => hval.not_containsStatic htp)
        hclean_loan huniq hnotStatic)
  | Ω, _, .endShrBorrow hlook hv hnotInBor hnotInAbs hloan hupd, her, _, _, k => by
    have hclean := lookupHole?_some_isRootedClean hlook
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hupd_c := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
    have hlook_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hlook
    have hloan_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hloan
    dsimp only [substGValWith] at hloan_c
    rcases hv with ⟨τ_b, rfl | rfl⟩
    · exact LLBCSharp.ReorgITreeM.endSharedReservedBorrow hlook_c
        ⟨substGTySym θ τ_b, Or.inl rfl⟩
        (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
        (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
        hloan_c hupd_c
    · exact LLBCSharp.ReorgITreeM.endSharedReservedBorrow hlook_c
        ⟨substGTySym θ τ_b, Or.inr rfl⟩
        (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
        (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
        hloan_c hupd_c
  | Ω, Ω', .endSharedLoan hlook hnoBor hupd hfres_abs hnoTopBsr huniq hnotTopStatic, her, _, _, k => by
    have hclean := lookupHole?_some_isRootedClean hlook
    have hlook_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hlook
    dsimp only [substGValWith] at hlook_c
    refine LLBCSharp.ReorgITreeM.endSharedLoan hlook_c
      (substGStateWith_not_containsBorrowShrRes false (fun _ => 0) tps θ hnoBor)
      (substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq hupd)
      ?_ (substGStateWith_uniqueAbsIn false (fun _ => 0) tps θ hclean huniq) ?_
      (fun hst => by
        rw [substGHole_insideSharedValue hclean]
        exact hnotTopStatic (substGHole_insideStaticAbs_imp_true false (fun _ => 0)
          (fun _ htp => hval.not_containsStatic htp) hclean huniq hst))
    · intro hAbs
      rw [substGHole_insideAbs hclean] at hAbs
      exact substGStateWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) (hfres_abs hAbs)
    · intro hAbs
      rw [substGHole_insideAbs hclean] at hAbs
      simpa [substGValWith_hasTopBorrowShrRes] using hnoTopBsr hAbs
  | Ω, _, .activateReserved (Ω₁ := Ω₁) (Ω₃ := Ω₃) (v := v) hloan hbor hloanNotAbs hborNotAbs hvalid
      hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty, her, _, _, k => by
    have hclean_l := lookupHole?_some_isRootedClean hloan
    have hclean_b := lookupHole?_some_isRootedClean hbor
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hborNotAbs
    have hclear₁_c := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq_b hclear₁
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hclear₁
    have huniq_l₁ := GHole.uniqueAbsIn_of_insideAbs_false Ω₁ hloanNotAbs
    have hclear₂_c := substGStateWith_updateHole? false (fun _ => 0) tps θ her₁ huniq_l₁ hclear₂
    have hupd₁_c := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq_b hupd₁
    have her₃ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hupd₁
    have huniq_l₃ := GHole.uniqueAbsIn_of_insideAbs_false Ω₃ hloanNotAbs
    have hupd₂_c := substGStateWith_updateHole? false (fun _ => 0) tps θ her₃ huniq_l₃ hupd₂
    have hloan_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hloan
    have hbor_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hbor
    dsimp only [substGValWith] at hloan_c hbor_c hclear₁_c hupd₁_c hupd₂_c
    exact LLBCSharp.ReorgITreeM.activateReserved hloan_c hbor_c
      (by simpa [substGHole_insideAbs hclean_l] using hloanNotAbs)
      (by simpa [substGHole_insideAbs hclean_b] using hborNotAbs)
      (substGValWith_canEndMutBor false (fun _ => 0) θ hvalid)
      (by simpa [substGHole_insideSharedValue hclean_l] using hnotInShr)
      hclear₁_c hclear₂_c
      (substGStateWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hnoLoan)
      hupd₁_c hupd₂_c
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize))
      (by rw [LLBCSharp.stateValTy_eq, LLBCSharp.eqUpToRegions_eraseRegions_left_iff]
          exact LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v)
            (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
  | Ω, Ω', .endAbstraction (A := A) hA hnoLoans hwaits _ hnoEdgeOut hrel hprojs huniq hnotStatic,
      her, _, hshr, k => by
    dsimp only [lowerReorgGenCont]
    by_cases hAe : A.isErased tps θ
    · simp only [hAe, ↓reduceIte]
      have hvals : A.vals = [] := (her A (mem_of_find?_eq_some_h hA) hAe).1
      rw [hvals] at hrel
      cases hrel
      change LLBCSharp.ReorgITree (substGStateWith false (fun _ => 0) tps θ Ω)
        (substGStateWith false (fun _ => 0) tps θ (Ω.removeAbs A.absId)) k k
      rw [substGStateWith_removeAbs_of_erased false (fun _ => 0) tps θ hA huniq hAe]
      exact LLBCSharp.ReorgITreeM.none
    · have hAner : A.isErased tps θ = false := Bool.eq_false_iff.mpr hAe
      simp only [hAner, Bool.false_eq_true, ↓reduceIte]
      have hfind := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA hAner
      dsimp only [] at hfind
      cases hsubA : substGRegionAbsWith? false (fun _ => 0) tps θ
          ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
      | none =>
        dsimp only [substGRegionAbsWith?] at hsubA
        simp [hAner] at hsubA
      | some Ac =>
        have hsubA' : substGRegionAbs? tps θ
            ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A = some Ac := hsubA
        rw [hsubA] at hfind
        rw [hsubA']
        dsimp only
        have hAc_id := substGRegionAbsWith?_absId_h false (fun _ => 0) tps θ _ A Ac hsubA
        have hAc_waits : Ac.waitsOn = [] := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
          subst hsubA; simp [hwaits]
        have hAc_projs : Ac.projs = [] := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
            Option.some.injEq] at hsubA
          subst hsubA; rfl
        have hAc_vals : Ac.vals = A.vals.map (substGVal θ) := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hsubA
          subst hsubA
          simp [substGVal]
        have hAc_noLoans := substGRegionAbsWith?_hasNoActiveLoans false (fun _ => 0) tps θ _ hsubA
          hnoLoans hprojs
        have huniq_c : (substGState tps θ Ω).UniqueAbsAt Ac.absId := by
          rw [hAc_id]
          exact substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq
        have hrem := substGState_removeAbs_of_not_erased_h tps θ hA hAner hnoEdgeOut
        let Ω_rem := (substGState tps θ Ω).removeAbs A.absId
        have hEq_rem : Ω_rem.removeWaitsOnAll A.absId = substGState tps θ (Ω.removeAbs A.absId) :=
          hrem.symm
        obtain ⟨hrel_c, hpost⟩ := lowerReleaseValsAux_sound hval [] A.absId hrel
          (releaseAbsValsGen_freshForProjs_nil hrel) Ω_rem hEq_rem
        rw [List.filterMap_nil, ← hAc_projs, ← hAc_vals] at hrel_c
        have hshr_can := hshr hAner
        have hshr_some := bindShrReleasesITree?_isSome_of_canBindShrReleases (E := E) (R := R) hshr_can
        rw [Option.isSome_iff_exists] at hshr_some
        obtain ⟨K_shr, hK_shr⟩ := hshr_some
        rw [hK_shr, Option.getD_some]
        have hbind := bindShrReleasesITree_of_bindShrReleasesITree? hK_shr k
        have hfind' : (substGState tps θ Ω).findAbs? Ac.absId = some Ac := by
          rw [hAc_id]; exact hfind
        have hrel_c' : LLBCSharp.ReleaseAbsValsNestedI Ac.projs
            ((substGState tps θ Ω).removeAbs Ac.absId) Ac.vals
            (lowerReleaseValsAux θ Ω_rem hrel).2.2.2
            (lowerReleaseValsAux θ Ω_rem hrel).1
            (lowerReleaseValsAux θ Ω_rem hrel).2.1
            (lowerReleaseValsAux θ Ω_rem hrel).2.2.1 := by
          simpa [hAc_id] using hrel_c
        have hbind' : LLBCSharp.BindShrReleasesITree ((substGState tps θ Ω).removeAbs Ac.absId)
            (lowerReleaseValsAux θ Ω_rem hrel).2.2.1 k (K_shr k) := by
          simpa [hAc_id] using hbind
        have hAc_notStatic : Ac.isStatic = false := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
          subst hsubA
          dsimp only [LLBCSharp.RegionAbs.isStatic]
          rw [beq_eq_false_iff_ne]
          intro heq
          have hfc := flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnotStatic
          rw [heq] at hfc; cases hfc
        have he := LLBCSharp.ReorgITreeM.endAbstractionNested (Or.inr rfl)
          hfind' hAc_noLoans hAc_waits hrel_c'
          (hAc_projs ▸ LLBCSharp.ReleaseAbsProjsI.nil _) hbind' huniq_c hAc_notStatic
        simpa [hAc_id, hpost] using he
  | Ω, _, .endAbstractionNested (A := A) (Ω_mid := Ω_mid) (Ω_p := Ω_p)
      hA hnoLoans hwaits hnoEdgeOut hrel hfreshProjs hrelProjs huniq hnotStatic,
      her, _, hshr, k => by
    dsimp only [lowerReorgGenCont]
    by_cases hAe : A.isErased tps θ
    · simp only [hAe, ↓reduceIte]
      have hvp := her A (mem_of_find?_eq_some_h hA) hAe
      rw [hvp.1] at hrel
      cases hrel
      have hmid_eq : substGState tps θ Ω_p = substGState tps θ (Ω.removeAbs A.absId) :=
        releaseAbsProjsGen_subst_eq_self_of_dropped_h hvp.2 hrelProjs
      have hrem_eq : substGState tps θ (Ω_p.removeWaitsOnAll A.absId) = substGState tps θ Ω := by
        rw [substGState_removeWaitsOnAll_comm_h, hmid_eq, ← substGState_removeWaitsOnAll_comm_h,
          substGState_removeAbs_removeWaitsOnAll_of_erased_h tps θ hA huniq hAe]
      rw [hrem_eq]
      exact LLBCSharp.ReorgITreeM.none
    · have hAner : A.isErased tps θ = false := Bool.eq_false_iff.mpr hAe
      simp only [hAner, Bool.false_eq_true, ↓reduceIte]
      have hfind := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA hAner
      dsimp only [] at hfind
      cases hsubA : substGRegionAbsWith? false (fun _ => 0) tps θ
          ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
      | none =>
        dsimp only [substGRegionAbsWith?] at hsubA
        simp [hAner] at hsubA
      | some Ac =>
        have hsubA' : substGRegionAbs? tps θ
            ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A = some Ac := hsubA
        rw [hsubA] at hfind
        rw [hsubA']
        dsimp only
        have hAc_id := substGRegionAbsWith?_absId_h false (fun _ => 0) tps θ _ A Ac hsubA
        have hAc_waits : Ac.waitsOn = [] := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
          subst hsubA; simp [hwaits]
        have hAc_projs : Ac.projs = A.projs.filterMap (substGAbsProj? tps θ) := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
          subst hsubA; rfl
        have hAc_vals : Ac.vals = A.vals.map (substGVal θ) := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hsubA
          subst hsubA
          simp [substGVal]
        have hAc_noLoans : Ac.hasNoActiveLoans = true :=
          substGRegionAbs?_hasNoActiveLoans tps θ _ hsubA hnoLoans
        have huniq_c : (substGState tps θ Ω).UniqueAbsAt Ac.absId := by
          rw [hAc_id]
          exact substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq
        have hnoAct : A.projs.any GAbsProj.isActiveProj = false := by
          dsimp only [GRegionAbs.hasNoActiveLoans] at hnoLoans
          rw [Bool.and_eq_true, Bool.not_eq_true'] at hnoLoans
          exact hnoLoans.2
        have hfp := ReleaseAbsValsGen.freshForProjs_of_freshForProjsGen tps θ hnoAct hrel hfreshProjs
        have hrem := substGState_removeAbs_of_not_erased_h tps θ hA hAner hnoEdgeOut
        let Ω_rem := (substGState tps θ Ω).removeAbs A.absId
        have hEq_rem : Ω_rem.removeWaitsOnAll A.absId = substGState tps θ (Ω.removeAbs A.absId) :=
          hrem.symm
        obtain ⟨hrel_c, hmid_eq⟩ := lowerReleaseValsAux_sound hval A.projs A.absId hrel hfp Ω_rem hEq_rem
        have her_mid : ErasedAbsEmptyVals tps θ Ω_mid :=
          erasedAbsEmptyVals_releaseAbsValsGen tps θ (erasedAbsEmptyVals_removeAbs tps θ her _) hrel
        obtain ⟨hrelProjs_c, hp_eq⟩ :=
          lowerReleaseProjsAux_sound hval A.absId her_mid hrelProjs _ hmid_eq
        have hshr_can := hshr hAner
        have hshr_some := bindShrReleasesITree?_isSome_of_canBindShrReleases (E := E) (R := R) hshr_can
        rw [Option.isSome_iff_exists] at hshr_some
        obtain ⟨K_shr, hK_shr⟩ := hshr_some
        rw [hK_shr, Option.getD_some]
        have hbind := bindShrReleasesITree_of_bindShrReleasesITree? hK_shr k
        rw [← hAc_projs, ← hAc_vals] at hrel_c
        rw [← hAc_projs] at hrelProjs_c
        have hfind' : (substGState tps θ Ω).findAbs? Ac.absId = some Ac := by
          rw [hAc_id]; exact hfind
        have hrel_c' : LLBCSharp.ReleaseAbsValsNestedI Ac.projs
            ((substGState tps θ Ω).removeAbs Ac.absId) Ac.vals
            (lowerReleaseValsAux θ Ω_rem hrel).2.2.2
            (lowerReleaseValsAux θ Ω_rem hrel).1
            (lowerReleaseValsAux θ Ω_rem hrel).2.1
            (lowerReleaseValsAux θ Ω_rem hrel).2.2.1 := by
          simpa [hAc_id] using hrel_c
        have hbind' : LLBCSharp.BindShrReleasesITree ((substGState tps θ Ω).removeAbs Ac.absId)
            (lowerReleaseValsAux θ Ω_rem hrel).2.2.1 k (K_shr k) := by
          simpa [hAc_id] using hbind
        have hAc_notStatic : Ac.isStatic = false := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
          subst hsubA
          dsimp only [LLBCSharp.RegionAbs.isStatic]
          rw [beq_eq_false_iff_ne]
          intro heq
          have hfc := flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnotStatic
          rw [heq] at hfc; cases hfc
        have he := LLBCSharp.ReorgITreeM.endAbstractionNested (Or.inr rfl)
          hfind' hAc_noLoans hAc_waits hrel_c' hrelProjs_c hbind' huniq_c hAc_notStatic
        rw [substGState_removeWaitsOnAll_comm_h, ← hp_eq, removeWaitsOnAll_idempotent_h]
        simpa [hAc_id] using he
  | _, _, .splitPendingMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, _, hns, _, _ =>
    False.elim hns
  | Ω, _, .dropStaticMut (v_plain := v_plain) (A := A) (τ := τ) (ℓ := ℓ)
      hlook hnotInBor hnotInAbs hplain hA hnotImp hregs hnoImpStatic hloan hnoBor hnr hupd, her, _, _, k => by
    have hclean := lookupHole?_some_isRootedClean hlook
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hlook_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hlook
    dsimp only [substGValWith] at hlook_c
    have hupd_c := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq_b hupd
    have hbot : substGValWith false (fun _ => 0) θ (.bot (.refMut 0 v_plain.ty)) =
        .bot (.refMut 0 (substGValWith false (fun _ => 0) θ v_plain).ty) := by
      simp [substGValWith, substGValWith_ty_eq_of_isPlain false (fun _ => 0) θ hplain]
    rw [hbot] at hupd_c
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    let keptIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    cases hsubA : substGRegionAbsWith? false (fun _ => 0) tps θ keptIds A with
    | none =>
      dsimp only [substGRegionAbsWith?] at hsubA; simp [hAner] at hsubA
    | some Ac =>
      have hAc_mem : Ac ∈ (substGState tps θ Ω).abs :=
        List.mem_filterMap.mpr ⟨A, hA, hsubA⟩
      have hAc_static : Ac.isStatic = true := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA
        simp [LLBCSharp.RegionAbs.isStatic, hregs,
          mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
      have hloan_c : LLBCSharp.Val.loanMut ℓ (substGTySym θ τ) ∈ Ac.vals := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA
        exact List.mem_append_left _
          (by simpa [substGValWith] using List.mem_map_of_mem (f := substGValWith false (fun _ => 0) θ) hloan)
      exact LLBCSharp.ReorgITreeM.dropStaticMut hlook_c
        (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
        (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
        (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
        hAc_mem hAc_static hloan_c
        (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        (substGTySym_noRawPtrRegions hval τ hnr)
        hupd_c
  | Ω, _, .dropStaticLoanMut (A := A) (ℓ := ℓ) (τ := τ) (pre := pre) (suf := suf)
      hA hnotImp hregs hprojs hnoImpStatic hvals hnoBor hfreshLoan huniq, _, _, _, k => by
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    obtain ⟨Ac, hsubA, hupd_eq⟩ :=
      substGStateWith_updateAbsVals false (fun _ => 0) tps θ hA huniq hAner (pre ++ suf)
    have hdrop_nil : Ac.vals.drop A.vals.length = [] := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA; simp
    rw [hdrop_nil, List.append_nil, List.map_append] at hupd_eq
    have hAc_id : Ac.absId = A.absId :=
      substGRegionAbsWith?_absId_h false (fun _ => 0) tps θ _ A Ac hsubA
    have hfind : (substGState tps θ Ω).findAbs? Ac.absId = some Ac := by
      rw [hAc_id]
      have hf := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA hAner
      dsimp only [] at hf; rwa [hsubA] at hf
    have hAc_static : Ac.isStatic = true := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
      subst hsubA
      simp [LLBCSharp.RegionAbs.isStatic, hregs,
        mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
    have hAc_vals : Ac.vals = pre.map (substGValWith false (fun _ => 0) θ) ++
        [.loanMut ℓ (substGTySym θ τ)] ++ suf.map (substGValWith false (fun _ => 0) θ) := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA; simp [hvals, substGValWith]
    have hfresh_c := substGStateWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hfreshLoan
    dsimp only [lowerReorgGenCont, substGState]
    rw [hupd_eq, ← hAc_id] at hfresh_c ⊢
    exact LLBCSharp.ReorgITreeM.dropStaticLoanMut hfind hAc_static hAc_vals
      (substGStateWith_not_containsBorrowMut false (fun _ => 0) tps θ (fun h => by cases h) hnoBor)
      hfresh_c
      (hAc_id ▸ substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq)
  | _, _, .dropStaticLoanShr .., _, hns, _, _ => False.elim hns
  | Ω, _, .freezeStatic (Ω₁ := Ω₁) (ℓ_leak := ℓ_leak) (ℓ_s := ℓ_s) (v_plain := v_plain)
      (A := A) (τ := τ) (pre := pre) (suf := suf)
      hlook hnotInBor hnotInAbs hplain hty hupd hnoBorMut hA hnotImp hregs hprojs hnoImpStatic
      hvals hnoBor hnr huniq hfreshLeak hnoBorRes, her, _, _, k => by
    have hclean := lookupHole?_some_isRootedClean hlook
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hlook_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hlook
    dsimp only [substGValWith] at hlook_c
    have hupd_c := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq_b hupd
    have hbot : substGValWith false (fun _ => 0) θ (.bot (.refMut 0 v_plain.ty)) =
        .bot (.refMut 0 (substGValWith false (fun _ => 0) θ v_plain).ty) := by
      simp [substGValWith, substGValWith_ty_eq_of_isPlain false (fun _ => 0) θ hplain]
    rw [hbot] at hupd_c
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    obtain ⟨Ac, hsubA, hupd_vals⟩ :=
      substGStateWith_updateAbsVals false (fun _ => 0) tps θ hA huniq hAner
        (pre ++ [.loanShr ℓ_s v_plain] ++ suf)
    obtain ⟨Ac₀, hsubA₀, hupd_vals₀⟩ :=
      substGStateWith_updateAbsVals false (fun _ => 0) tps θ hA huniq hAner (pre ++ suf)
    have hAc₀_eq : Ac₀ = Ac := Option.some.inj (hsubA₀.symm.trans hsubA)
    rw [hAc₀_eq] at hupd_vals₀
    have hdrop_nil : Ac.vals.drop A.vals.length = [] := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA; simp
    rw [hdrop_nil, List.append_nil] at hupd_vals hupd_vals₀
    have hAc_id : Ac.absId = A.absId :=
      substGRegionAbsWith?_absId_h false (fun _ => 0) tps θ _ A Ac hsubA
    have hfind : (substGState tps θ Ω₁).findAbs? Ac.absId = some Ac := by
      rw [hAc_id]
      have hf := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA hAner
      dsimp only [] at hf; rwa [hsubA] at hf
    have hAc_static : Ac.isStatic = true := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
      subst hsubA
      simp [LLBCSharp.RegionAbs.isStatic, hregs,
        mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
    have hAc_vals : Ac.vals = pre.map (substGValWith false (fun _ => 0) θ) ++
        [.loanMut ℓ_leak (substGTySym θ τ)] ++ suf.map (substGValWith false (fun _ => 0) θ) := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA; simp [hvals, substGValWith]
    have hfresh_c := substGStateWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hfreshLeak
    rw [hupd_vals₀, List.map_append, ← hAc_id] at hfresh_c
    dsimp only [lowerReorgGenCont, substGState]
    rw [hupd_vals, List.map_append, List.map_append, ← hAc_id]
    dsimp only [List.map, substGValWith]
    exact LLBCSharp.ReorgITreeM.freezeStatic hlook_c
      (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
      (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
      (substGValWith_hasPlainTy false (fun _ => 0) hval hplain hty hnoBor hnr)
      hupd_c
      (substGStateWith_not_containsBorrowMut false (fun _ => 0) tps θ (fun h => by cases h) hnoBorMut)
      hfind hAc_static hAc_vals
      (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
      (substGTySym_noRawPtrRegions hval τ hnr)
      (hAc_id ▸ substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq)
      hfresh_c
      (substGStateWith_not_containsBorrowRes false (fun _ => 0) tps θ hnoBorRes)
  | Ω, _, .clearStaticAbs (A := A)
      hA hnotImp hregs hnoImpStatic hempty hwaits hnoWaiter hnoEdgeOut huniq, _, _, _, k => by
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    have hrem := substGStateWith_removeAbs_of_not_erased false (fun _ => 0) tps θ
      hA hAner (fun C hC _ => hnoWaiter C hC) hnoEdgeOut
    cases hsubA : substGRegionAbsWith? false (fun _ => 0) tps θ
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
    | none =>
      dsimp only [substGRegionAbsWith?] at hsubA; simp [hAner] at hsubA
    | some Ac =>
      have hAc_id : Ac.absId = A.absId :=
        substGRegionAbsWith?_absId_h false (fun _ => 0) tps θ _ A Ac hsubA
      have hfind : (substGState tps θ Ω).findAbs? Ac.absId = some Ac := by
        rw [hAc_id]
        have hf := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA hAner
        dsimp only [] at hf; rwa [hsubA] at hf
      have hAc_static : Ac.isStatic = true := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA
        simp [LLBCSharp.RegionAbs.isStatic, hregs,
          mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
      have hAc_empty : Ac.vals = [] ∧ Ac.projs = [] := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, hempty.1, hempty.2,
          List.map_nil, List.filterMap_nil, Option.some.injEq] at hsubA
        subst hsubA; simp
      have hAc_waits : Ac.waitsOn = [] := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, hwaits, List.filter_nil,
          Option.some.injEq] at hsubA
        subst hsubA; rfl
      have hnoWaiter_c : ∀ C ∈ (substGState tps θ Ω).abs, Ac.absId ∉ C.waitsOn := by
        rw [hAc_id]
        intro C hC hm
        obtain ⟨B, hB, hsubB⟩ := List.mem_filterMap.mp hC
        dsimp only [substGRegionAbsWith?] at hsubB
        split at hsubB
        · cases hsubB
        · injection hsubB with hEq; subst hEq
          exact hnoWaiter B hB (List.mem_filter.mp hm).1
      dsimp only [lowerReorgGenCont, substGState]
      rw [hrem, ← hAc_id]
      exact LLBCSharp.ReorgITreeM.clearStaticAbs hfind hAc_static hAc_empty hAc_waits hnoWaiter_c
        (hAc_id ▸ substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq)

/-- Lower `SymEvalStmtGen.reorg` into `SymEvalStmtITree.reorg` via `lowerReorgGenCont`. -/
theorem symEvalStmtGen_reorg_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω₀ Ω₁ : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K : List (LLBCSharp.ContITree E R)} {k₁ : LLBCSharp.ContITree E R}
    (hreorg : ReorgGen tps Ω₀ Ω₁) (her : ErasedAbsEmptyVals tps θ Ω₀)
    (hns : hreorg.noSplitPending) (hshr : hreorg.shrReleasesOk tps θ)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω₁)
      (substGStmtSym θ s) S K k₁) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω₀)
      (substGStmtSym θ s) S K (lowerReorgGenCont tps θ hreorg k₁) :=
  LLBCSharp.SymEvalStmtITree.reorg
    (reorgGen_subst_itree_comp hval hreorg her hns hshr k₁) heval

/-- Lower `SymEvalStmtGen.postReorg` into `SymEvalStmtITree.postReorg` when each branch carries
    an explicit computable `ReorgGen` witness (`PSigma`). -/
theorem symEvalStmtGen_postReorg_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
    {K₀ K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ s) (S₀.map fun p => (p.1, substGState tps θ p.2)) K₀ k)
    (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
    (hreorg : ∀ (i : Nat) (hi : i < S₀.length),
      ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        ∃ h : ReorgGen tps (S₀[i]'hi).2 (S[j]'hj).2,
          ErasedAbsEmptyVals tps θ (S₀[i]'hi).2 ∧
          h.noSplitPending ∧ h.shrReleasesOk tps θ ∧
          lowerReorgGenCont tps θ h (K[j]'(by omega)) = K₀[i]'(by omega))
    (hback : ∀ r Ω₁, (r, Ω₁) ∈ S →
      ∃ Ω₀', ∃ h : ReorgGen tps Ω₀' Ω₁, (r, Ω₀') ∈ S₀ ∧
        ErasedAbsEmptyVals tps θ Ω₀' ∧ h.noSplitPending ∧ h.shrReleasesOk tps θ) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ s) (S.map fun p => (p.1, substGState tps θ p.2)) K k := by
  refine LLBCSharp.SymEvalStmtITree.postReorg heval
    (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
  · intro i hi
    have hi₀ : i < S₀.length := by simpa using hi
    obtain ⟨j, hj, hout, h, her, hns, hshr, hcont⟩ := hreorg i hi₀
    refine ⟨j, by simpa using hj, by simpa using hout, ?_⟩
    have hre := reorgGen_subst_itree_comp hval h her hns hshr (K[j]'(by omega))
    rw [hcont] at hre
    simpa using hre
  · intro r Ω₁_c hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨⟨r', Ω₁⟩, hmem₁, hEq⟩
    cases hEq
    obtain ⟨Ω₀', h, hmem₀, her, hns, hshr⟩ := hback r' Ω₁ hmem₁
    have hre := reorgGen_subst_itree_comp (E := E) (R := R) hval h her hns hshr (fun _ => ITree.ub)
    exact ⟨substGState tps θ Ω₀', _, _, List.mem_map.mpr ⟨(r', Ω₀'), hmem₀, rfl⟩, hre⟩

/-! ## Section 3: `envTypesPreserved`, `substSym`, `ErasedAbsEmptyVals`, and Single-Step Lowering -/

/-- Strong state-environment type preservation invariant (reflexive and transitive across
    `State.update` steps that preserve `EqUpToRegions`). -/
def EnvTypesPreservedStrong (Ω Ω' : LLBCSharp.State) : Prop :=
  (∀ id, (Ω id).isSome = true → (Ω' id).isSome = true) ∧
  (∀ id u u', Ω id = some u → Ω' id = some u' →
    LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω' u') (LLBCSharp.stateValTy Ω u))

theorem EnvTypesPreservedStrong.refl (Ω : LLBCSharp.State) : EnvTypesPreservedStrong Ω Ω :=
  ⟨fun _ h => h, fun _ _ _ hu hu' => by rw [hu] at hu'; cases hu'; exact LLBCSharp.EqUpToRegions.refl _⟩

theorem EnvTypesPreservedStrong.trans {Ω₀ Ω₁ Ω₂ : LLBCSharp.State}
    (h₀₁ : EnvTypesPreservedStrong Ω₀ Ω₁) (h₁₂ : EnvTypesPreservedStrong Ω₁ Ω₂) :
    EnvTypesPreservedStrong Ω₀ Ω₂ := by
  refine ⟨fun id h => h₁₂.1 id (h₀₁.1 id h), fun id u₀ u₂ hu₀ hu₂ => ?_⟩
  have h1 : (Ω₁ id).isSome = true := h₀₁.1 id (by simp [hu₀])
  rw [Option.isSome_iff_exists] at h1
  obtain ⟨u₁, hu₁⟩ := h1
  exact LLBCSharp.EqUpToRegions.trans (h₁₂.2 id u₁ u₂ hu₁ hu₂) (h₀₁.2 id u₀ u₁ hu₀ hu₁)

theorem EnvTypesPreservedStrong.to_envTypesPreserved {Ω Ω' : LLBCSharp.State}
    (h : EnvTypesPreservedStrong Ω Ω') : Ω.envTypesPreserved Ω' = Bool.true := by
  simp only [LLBCSharp.State.envTypesPreserved, List.all_eq_true]
  intro ⟨id, w⟩ hmem
  have hw : Ω id = some w :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF) (m := Ω.env) (k := id) (v := w)).mp hmem
  cases hw' : Ω' id with
  | none => rfl
  | some w' =>
    simp only [decide_eq_true_eq]
    exact h.2 id w w' hw hw'

theorem state_update_preserves_envTypesStrong {Ω Ω' : LLBCSharp.State} :
    ∀ {h : LLBCSharp.Hole} {v_old w : LLBCSharp.Val},
      Ω.lookup h = some v_old → Ω.update h w = some Ω' →
      LLBCSharp.EqUpToRegions w.ty v_old.ty →
      EnvTypesPreservedStrong Ω Ω'
  | .id i, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update, Option.some.injEq] at hupd
    subst hupd
    refine ⟨fun id h => ?_, fun id u u' hu hu' => ?_⟩
    · by_cases hi : id = i
      · subst hi; simp
      · simpa [LLBCSharp.State.set_ne _ _ hi] using h
    · by_cases hi : id = i
      · subst hi
        have hu_eq : u = v_old := by rw [hlook] at hu; cases hu; rfl
        have hu'_eq : u' = w := by simp at hu'; exact hu'.symm
        subst hu_eq; subst hu'_eq
        simpa [LLBCSharp.stateValTy_eq] using hty
      · rw [LLBCSharp.State.set_ne _ _ hi, hu] at hu'
        cases hu'
        exact LLBCSharp.EqUpToRegions.refl _
  | .abs aid idx, _, _, _, hupd, _ => by
    simp only [LLBCSharp.State.update] at hupd
    cases hfind : Ω.findAbs? aid with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
        subst hupd
        refine ⟨fun _ h => h, fun id u u' hu hu' => ?_⟩
        have hEq : u' = u := by
          change (Ω.updateAbsVals aid (A.vals.set idx _)) id = some u' at hu'
          rw [LLBCSharp.State.updateAbsVals_apply] at hu'
          rw [hu] at hu'; cases hu'; rfl
        subst hEq; exact LLBCSharp.EqUpToRegions.refl _
      · simp [hlt] at hupd
  | .step h .fst, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | pair v₀ v₁ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong hsub hupd (LLBCSharp.EqUpToRegions.pair hty (.refl _))
      | _ => simp at hlook
  | .step h .snd, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | pair v₀ v₁ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong hsub hupd (LLBCSharp.EqUpToRegions.pair (.refl _) hty)
      | _ => simp at hlook
  | .step h .left, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | left v₀ τ₁ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong hsub hupd (LLBCSharp.EqUpToRegions.sum hty (.refl _))
      | _ => simp at hlook
  | .step h .right, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | right v₀ τ₀ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong hsub hupd (LLBCSharp.EqUpToRegions.sum (.refl _) hty)
      | _ => simp at hlook
  | .step h .borrowMut, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | borrowMut ℓ v₀ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong hsub hupd (LLBCSharp.EqUpToRegions.refMut 0 0 hty)
      | _ => simp at hlook
  | .step h .loanShr, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | loanShr ℓ v₀ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong hsub hupd hty
      | _ => simp at hlook

/-- Guard stating that every `.move` step in `EvalOpGen` preserves the hole's type up to regions. -/
def EvalOpGen.MoveTyEq {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal}, EvalOpGen tps Ω op v Ω' → Prop
  | _, _, _, _, .move (p := p) (v := v) _ _ _ _ _ _ => v.ty.eqUpToRegions p.ty = true
  | _, _, _, _, .copy _ _ => True
  | _, _, _, _, .const _ => True
  | _, _, _, _, .unit => True
  | _, _, _, _, .sumLeft he => he.MoveTyEq
  | _, _, _, _, .sumRight he => he.MoveTyEq
  | _, _, _, _, .pair h₀ h₁ _ => h₀.MoveTyEq ∧ h₁.MoveTyEq

/-- Guard stating that every `.move` step in `EvalRvalGen` preserves the hole's type up to regions. -/
def EvalRvalGen.MoveTyEq {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal}, EvalRvalGen tps Ω rv v Ω' → Prop
  | _, _, _, _, .op he => he.MoveTyEq
  | _, _, _, _, .mutBorrow _ _ _ _ _ _ _ _ => True
  | _, _, _, _, .sharedBorrow _ _ _ _ _ _ _ => True
  | _, _, _, _, .reservedBorrow _ _ _ _ _ _ => True
  | _, _, _, _, .unOpNeg he => he.MoveTyEq
  | _, _, _, _, .unOpNot he => he.MoveTyEq
  | _, _, _, _, .binOpAdd h₀ h₁ => h₀.MoveTyEq ∧ h₁.MoveTyEq
  | _, _, _, _, .binOpSub h₀ h₁ => h₀.MoveTyEq ∧ h₁.MoveTyEq
  | _, _, _, _, .binOpMul h₀ h₁ => h₀.MoveTyEq ∧ h₁.MoveTyEq
  | _, _, _, _, .binOpLe h₀ h₁ => h₀.MoveTyEq ∧ h₁.MoveTyEq
  | _, _, _, _, .binOpEq h₀ h₁ => h₀.MoveTyEq ∧ h₁.MoveTyEq

/-- Guard stating that every `.move` step in `EvalArgsGen` preserves the hole's type up to regions. -/
def EvalArgsGen.MoveTyEq {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal}, EvalArgsGen tps Ω ops vs Ω' → Prop
  | _, _, _, _, .nil _ => True
  | _, _, _, _, .cons hh ht => hh.MoveTyEq ∧ ht.MoveTyEq

theorem evalOpGen_envTypesPreservedStrong (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω'),
      ErasedAbsEmptyVals tps θ Ω → he.MoveTyEq →
      EnvTypesPreservedStrong (substGState tps θ Ω) (substGState tps θ Ω')
  | Ω, Ω', .move p, v, .move hnoTvar hres hlook _ hupd _, her, hmt => by
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    have hbot : substGValWith false (fun _ => 0) θ (.bot p.ty) = .bot (substGPlaceSym θ p).ty := by
      simp [substGValWith, substGPlaceSym_ty θ hnoTvar]
    have hupdc := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
    rw [hbot] at hupdc
    have hlookc := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hlook
    have hty : LLBCSharp.EqUpToRegions (LLBCSharp.Val.bot (substGPlaceSym θ p).ty).ty
        (substGValWith false (fun _ => 0) θ v).ty := by
      simp only [LLBCSharp.Val.ty]
      rw [substGPlaceSym_ty θ hnoTvar]
      exact LLBCSharp.EqUpToRegions.symm
        (LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v)
          (eqUpToRegions_substGTySym_of_eqUpToRegions hmt θ))
    exact state_update_preserves_envTypesStrong hlookc hupdc hty
  | _, _, _, _, .copy _ _, _, _ => EnvTypesPreservedStrong.refl _
  | _, _, _, _, .const _, _, _ => EnvTypesPreservedStrong.refl _
  | _, _, _, _, .unit, _, _ => EnvTypesPreservedStrong.refl _
  | _, _, _, _, .sumLeft he, her, hmt => evalOpGen_envTypesPreservedStrong tps θ he her hmt
  | _, _, _, _, .sumRight he, her, hmt => evalOpGen_envTypesPreservedStrong tps θ he her hmt
  | _, _, _, _, .pair h₀ h₁ _, her, hmt =>
    EnvTypesPreservedStrong.trans
      (evalOpGen_envTypesPreservedStrong tps θ h₀ her hmt.1)
      (evalOpGen_envTypesPreservedStrong tps θ h₁ (evalOpGen_erasedAbsEmptyVals tps θ her h₀) hmt.2)

theorem evalOpGen_envTypesPreserved (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω')
    (her : ErasedAbsEmptyVals tps θ Ω) (hmt : he.MoveTyEq) :
    (substGState tps θ Ω).envTypesPreserved (substGState tps θ Ω') = Bool.true :=
  (evalOpGen_envTypesPreservedStrong tps θ he her hmt).to_envTypesPreserved

theorem evalRvalGen_envTypesPreservedStrong (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal} (hr : EvalRvalGen tps Ω rv v Ω'),
      ErasedAbsEmptyVals tps θ Ω → hr.MoveTyEq →
      EnvTypesPreservedStrong (substGState tps θ Ω) (substGState tps θ Ω')
  | _, _, _, _, .op he, her, hmt => evalOpGen_envTypesPreservedStrong tps θ he her hmt
  | Ω, _, _, _, .mutBorrow (τ := τ) (v := v) _ hres hlook _ _ hupd _ htyEq, her, _ => by
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    have hlookc := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hlook
    have hupdc := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
    have hty : LLBCSharp.EqUpToRegions (substGValWith false (fun _ => 0) θ (.loanMut 0 τ)).ty
        (substGValWith false (fun _ => 0) θ v).ty := by
      dsimp only [substGValWith, LLBCSharp.Val.ty]
      exact LLBCSharp.EqUpToRegions.symm
        (LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v)
          (eqUpToRegions_substGTySym_of_eqUpToRegions htyEq θ))
    exact state_update_preserves_envTypesStrong hlookc hupdc hty
  | _, _, _, _, .sharedBorrow (v := v) _ _ hlook _ hloan hupd huniq, her, _ => by
    have hlookc := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hlook
    have hupdc := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
    cases hloan with
    | reuse heq =>
      subst heq
      exact state_update_preserves_envTypesStrong hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
    | fresh _ _ =>
      exact state_update_preserves_envTypesStrong hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
  | Ω, _, _, _, .reservedBorrow (v := v) _ hres hlook _ hloan hupd, her, _ => by
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    have hlookc := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hlook
    have hupdc := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
    cases hloan with
    | reuse heq =>
      subst heq
      exact state_update_preserves_envTypesStrong hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
    | fresh _ _ =>
      exact state_update_preserves_envTypesStrong hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
  | _, _, _, _, .unOpNeg he, her, hmt | _, _, _, _, .unOpNot he, her, hmt =>
    evalOpGen_envTypesPreservedStrong tps θ he her hmt
  | _, _, _, _, .binOpAdd h₀ h₁, her, hmt | _, _, _, _, .binOpSub h₀ h₁, her, hmt
  | _, _, _, _, .binOpMul h₀ h₁, her, hmt | _, _, _, _, .binOpLe h₀ h₁, her, hmt
  | _, _, _, _, .binOpEq h₀ h₁, her, hmt =>
    EnvTypesPreservedStrong.trans
      (evalOpGen_envTypesPreservedStrong tps θ h₀ her hmt.1)
      (evalOpGen_envTypesPreservedStrong tps θ h₁ (evalOpGen_erasedAbsEmptyVals tps θ her h₀) hmt.2)

theorem evalRvalGen_envTypesPreserved (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {rv : GRval} {v : GVal} (hr : EvalRvalGen tps Ω rv v Ω')
    (her : ErasedAbsEmptyVals tps θ Ω) (hmt : hr.MoveTyEq) :
    (substGState tps θ Ω).envTypesPreserved (substGState tps θ Ω') = Bool.true :=
  (evalRvalGen_envTypesPreservedStrong tps θ hr her hmt).to_envTypesPreserved

theorem evalArgsGen_envTypesPreservedStrong (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal} (ha : EvalArgsGen tps Ω ops vs Ω'),
      ErasedAbsEmptyVals tps θ Ω → ha.MoveTyEq →
      EnvTypesPreservedStrong (substGState tps θ Ω) (substGState tps θ Ω')
  | _, _, _, _, .nil _, _, _ => EnvTypesPreservedStrong.refl _
  | _, _, _, _, .cons hh ht, her, hmt =>
    EnvTypesPreservedStrong.trans
      (evalOpGen_envTypesPreservedStrong tps θ hh her hmt.1)
      (evalArgsGen_envTypesPreservedStrong tps θ ht (evalOpGen_erasedAbsEmptyVals tps θ her hh) hmt.2)

theorem evalArgsGen_envTypesPreserved (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal} (ha : EvalArgsGen tps Ω ops vs Ω')
    (her : ErasedAbsEmptyVals tps θ Ω) (hmt : ha.MoveTyEq) :
    (substGState tps θ Ω).envTypesPreserved (substGState tps θ Ω') = Bool.true :=
  (evalArgsGen_envTypesPreservedStrong tps θ ha her hmt).to_envTypesPreserved

theorem erasedAbsEmptyVals_substSym (tps : List TyParamDecl) (θ : TySubst) (Ω : GState)
    (σ : LLBCSharp.SymId) (w : GVal) (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (Ω.substSym σ w) := by
  intro B hB hBer
  simp only [GState.substSym, List.mem_map] at hB
  rcases hB with ⟨A, hA, rfl⟩
  have hAer : A.isErased tps θ = true := hBer
  have ⟨hvals, hprojs⟩ := her A hA hAer
  exact ⟨by simp [hvals], hprojs⟩

theorem erasedAbsEmptyVals_updatePlaceGen (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {p : GPlace} {w v_p : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (hu : UpdatePlaceGen Ω p w v_p Ω') :
    ErasedAbsEmptyVals tps θ Ω' := by
  rcases hu with ⟨_, hres, _, _, hupd, _, _, _, _⟩
  exact erasedAbsEmptyVals_updateHole? tps θ her
    (GHole.uniqueAbsIn_of_insideAbs_false Ω (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide)))
    hupd

theorem erasedAbsEmptyVals_assign (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' Ω'' : GState} {p : GPlace} {rv : GRval} {v v_p : GVal} {u : LLBCSharp.Unnamed}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hrv : EvalRvalGen tps Ω rv v Ω')
    (hupd : UpdatePlaceGen Ω' p v v_p Ω'') :
    ErasedAbsEmptyVals tps θ (Ω''.setIdent (.unnamed u) v_p) :=
  erasedAbsEmptyVals_setIdent tps θ
    (erasedAbsEmptyVals_updatePlaceGen tps θ (evalRvalGen_erasedAbsEmptyVals tps θ her hrv) hupd)
    (.unnamed u) v_p

/-- Condition that `Ω` has no `.symB σ _` matching `σ_old`. -/
def GState.noSymB (σ_old : LLBCSharp.SymId) (Ω : GState) : Prop :=
  (∀ id v, Ω.lookupIdent? id = some v → v.noSymB σ_old = true) ∧
  (∀ A ∈ Ω.abs, ∀ v ∈ A.vals, v.noSymB σ_old = true)

/-- Condition that every `.sym σ_old τ` in `Ω` has size matching `substGVal θ w`. -/
def GState.symSizeMatchesAt (Ω : GState) (θ : TySubst) (σ_old : LLBCSharp.SymId) (w : GVal) : Prop :=
  (∀ id v, Ω.lookupIdent? id = some v → GVal.symSizeMatches false (fun _ => 0) θ σ_old w v = true) ∧
  (∀ A ∈ Ω.abs, ∀ v ∈ A.vals, GVal.symSizeMatches false (fun _ => 0) θ σ_old w v = true)

private theorem lookup_map_snd {α β γ : Type} [BEq α] [LawfulBEq α] (f : β → γ) (q : α) :
    ∀ xs : List (α × β), (xs.map fun (k, v) => (k, f v)).lookup q = (xs.lookup q).map f
  | [] => rfl
  | (k, v) :: rest => by
    simp only [List.map_cons, List.lookup]
    cases q == k
    · exact lookup_map_snd f q rest
    · rfl

theorem substGState_substSym (tps : List TyParamDecl) (θ : TySubst) {Ω : GState}
    {σ_old : LLBCSharp.SymId} {w : GVal}
    (hnb : Ω.noSymB σ_old) (hsz : Ω.symSizeMatchesAt θ σ_old w) :
    substGState tps θ (Ω.substSym σ_old w) =
      (substGState tps θ Ω).substSym σ_old (substGVal θ w) := by
  apply LLBCSharp.State.ext
  · intro q
    rw [substGState_lookupIdent?, LLBCSharp.State.substSym_apply, substGState_lookupIdent?]
    dsimp only [GState.substSym, GState.lookupIdent?]
    rw [lookup_map_snd (GVal.substSym σ_old w) q Ω.env]
    cases hlook : Ω.env.lookup q with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      exact congrArg some (substGValWith_substSym false (fun _ => 0) θ σ_old w (hnb.1 q v hlook) (hsz.1 q v hlook))
  · have hkept :
        ((Ω.abs.map fun A => { A with vals := A.vals.map (GVal.substSym σ_old w) }).filter
            (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
          (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      induction Ω.abs with
      | nil => rfl
      | cons B Bs ih =>
        have her : ({ B with vals := B.vals.map (GVal.substSym σ_old w) } : GRegionAbs).isErased tps θ =
            B.isErased tps θ := rfl
        simp only [List.map_cons, List.filter_cons, her]
        cases !B.isErased tps θ <;> simp [ih]
    dsimp only [substGState, substGStateWith, GState.substSym, LLBCSharp.State.substSym]
    rw [hkept]
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
    have hnb_abs := hnb.2
    have hsz_abs := hsz.2
    revert hnb_abs hsz_abs
    induction Ω.abs with
    | nil => intro _ _; rfl
    | cons B Bs ih =>
      intro hnb_abs hsz_abs
      have ih' := ih (fun A hA => hnb_abs A (List.mem_cons_of_mem B hA))
        (fun A hA => hsz_abs A (List.mem_cons_of_mem B hA))
      have her : ({ B with vals := B.vals.map (GVal.substSym σ_old w) } : GRegionAbs).isErased tps θ =
          B.isErased tps θ := rfl
      simp only [List.map_cons, List.filterMap_cons]
      cases hBe : B.isErased tps θ
      · simp only [substGRegionAbsWith?, her, hBe, Bool.false_eq_true, ↓reduceIte,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.cons.injEq]
        refine ⟨?_, ih'⟩
        dsimp only [LLBCSharp.RegionAbs.substSym]
        simp only [List.append_nil, List.map_map, Function.comp_def, LLBCSharp.RegionAbs.mk.injEq,
          true_and, and_true]
        apply List.map_congr_left
        intro v hv
        exact substGValWith_substSym false (fun _ => 0) θ σ_old w
          (hnb_abs B List.mem_cons_self v hv) (hsz_abs B List.mem_cons_self v hv)
      · simp only [substGRegionAbsWith?, her, hBe, ↓reduceIte]
        exact ih'

/-- Lower `SymEvalStmtGen.skip`. -/
theorem symEvalStmtGen_skip_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ .skip) [(.unit, substGState tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.skip (substGState tps θ Ω) k

/-- Lower `SymEvalStmtGen.ret`. -/
theorem symEvalStmtGen_ret_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ .ret) [(.ret, substGState tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.ret (substGState tps θ Ω) k

/-- Lower `SymEvalStmtGen.panic`. -/
theorem symEvalStmtGen_panic_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ .panic) [(.panic, substGState tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.panic (substGState tps θ Ω) k

/-- Lower `SymEvalStmtGen.abort`. -/
theorem symEvalStmtGen_abort_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (R := R) (substGState tps θ Ω)
      (substGStmtSym θ .abort) [] [] (fun _ => ITree.abort) :=
  LLBCSharp.SymEvalStmtITree.abort (substGState tps θ Ω)

/-- Lower `SymEvalStmtGen.brk`. -/
theorem symEvalStmtGen_brk_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (i : Nat) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ (.brk i)) [(.brk i, substGState tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.brk (substGState tps θ Ω) i k

/-- Lower `SymEvalStmtGen.cont`. -/
theorem symEvalStmtGen_cont_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (i : Nat) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ (.cont i)) [(.cont i, substGState tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.cont (substGState tps θ Ω) i k

/-- Lower `SymEvalStmtGen.output`. -/
theorem symEvalStmtGen_output_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω : GState} {p : GPlace} {v v' : GVal} (her : ErasedAbsEmptyVals tps θ Ω)
    (hread : ReadPlaceGen Ω .imm p v) (hcopy : CopyValGen tps Ω v v')
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ (.output p)) [(.unit, substGState tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.output
    (readPlaceGen_substWith false (fun _ => 0) tps θ her hread)
    (copyValGen_substWith false (fun _ => 0) hval hcopy)

/-- Lower `SymEvalStmtGen.assign` into `SymEvalStmtITree.assign` with explicit
    `applyAssignITree` continuation and `ErasedAbsEmptyVals` preservation. -/
theorem symEvalStmtGen_assign_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω Ω' Ω'' : GState} {p : GPlace} {rv : GRval} {v v_p : GVal} {u : LLBCSharp.Unnamed}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hrv : EvalRvalGen tps Ω rv v Ω') (hupd : UpdatePlaceGen Ω' p v v_p Ω'')
    (hfresh : Ω''.lookupIdent? (.unnamed u) = none)
    (htys_rv : (substGState tps θ Ω).envTypesPreserved (substGState tps θ Ω') = Bool.true)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ (.assign p rv))
      [(.unit, substGState tps θ (Ω''.setIdent (.unnamed u) v_p))] [k]
      (LLBCSharp.applyAssignITree (substGState tps θ Ω) (substGPlaceSym θ p)
        (substGRvalSym θ rv) (substGVal θ v) (substGVal θ v_p) u k) := by
  have her' := evalRvalGen_erasedAbsEmptyVals tps θ her hrv
  have hrv_c := evalRvalGen_subst hval her hrv
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_v_eq⟩ :=
    updatePlaceGen_substWith false (fun _ => 0) tps θ her' hupd
  have hfresh_c : (substGState tps θ Ω'') (.unnamed u) = none := by
    simp [substGState_lookupIdent?, hfresh]
  have hty_v : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy (substGState tps θ Ω') (substGVal θ v)) (substGPlaceSym θ p).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]
    exact hty_v_eq
  have hty_p : ∀ _ : (substGVal θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData (LLBCSharp.stateValTy (substGState tps θ Ω') (substGVal θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ p).ty := by
    intro _
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGVal θ v).ty (substGVal θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_v_eq hty_p_eq.symm
  rw [substGState_setIdent]
  exact LLBCSharp.SymEvalStmtITree.assign hrv_c hres_c hlook_c hover_c hupd_c hfresh_c
    hsize_p hsize_v htys_rv hty_v hty_p hty_bor

/-- Lower `SymEvalStmtGen.ifTrue`. -/
theorem symEvalStmtGen_ifTrue_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R} (her : ErasedAbsEmptyVals tps θ Ω)
    (hcond : EvalOpGen tps Ω op (.lit (.bool true)) Ω')
    (htys : (substGState tps θ Ω).envTypesPreserved (substGState tps θ Ω') = Bool.true)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω')
      (substGStmtSym θ s₀) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) S K k := by
  have hcond_c := evalOpGen_substWith false (fun _ => 0) hval her hcond
  exact LLBCSharp.SymEvalStmtITree.ifTrue hcond_c heval htys

/-- Lower `SymEvalStmtGen.ifFalse`. -/
theorem symEvalStmtGen_ifFalse_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R} (her : ErasedAbsEmptyVals tps θ Ω)
    (hcond : EvalOpGen tps Ω op (.lit (.bool false)) Ω')
    (htys : (substGState tps θ Ω).envTypesPreserved (substGState tps θ Ω') = Bool.true)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω')
      (substGStmtSym θ s₁) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) S K k := by
  have hcond_c := evalOpGen_substWith false (fun _ => 0) hval her hcond
  exact LLBCSharp.SymEvalStmtITree.ifFalse hcond_c heval htys

/-- Lower `SymEvalStmtGen.ifSymbolic` into `SymEvalStmtITree.ifSymbolic`. -/
theorem symEvalStmtGen_ifSymbolic_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω Ω' : GState} {op : GOperand} {v : GVal} {σ : LLBCSharp.SymId} {s₀ s₁ : GStmt}
    {S₀ S₁ : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K₀ K₁ : List (LLBCSharp.ContITree E R)} {k₀ k₁ : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hcond : EvalOpGen tps Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    (hnb : Ω'.noSymB σ)
    (hsz₀ : Ω'.symSizeMatchesAt θ σ (.lit (.bool true)))
    (hsz₁ : Ω'.symSizeMatchesAt θ σ (.lit (.bool false)))
    (htys : (substGState tps θ Ω).envTypesPreserved (substGState tps θ Ω') = Bool.true)
    (heval₀ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGState tps θ (Ω'.substSym σ (.lit (.bool true)))) (substGStmtSym θ s₀) S₀ K₀ k₀)
    (heval₁ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGState tps θ (Ω'.substSym σ (.lit (.bool false)))) (substGStmtSym θ s₁) S₁ K₁ k₁) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) (S₀ ++ S₁) (K₀ ++ K₁)
      (fun ρ => ITree.bind (LLBCSharp.translateOperandITree (substGState tps θ Ω) (substGOperandSym θ op) ρ) fun
        | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) := by
  have hcond_c := evalOpGen_substWith false (fun _ => 0) hval her hcond
  have hsym_c : (substGVal θ v).stripLoans = .sym σ .bool := by
    change (substGValWith false (fun _ => 0) θ v).stripLoans = .sym σ .bool
    rw [substGValWith_stripLoans, hsym]; rfl
  rw [substGState_substSym tps θ hnb hsz₀] at heval₀
  rw [substGState_substSym tps θ hnb hsz₁] at heval₁
  exact LLBCSharp.SymEvalStmtITree.ifSymbolic hcond_c hsym_c heval₀ heval₁ htys

/-- Lower `SymEvalStmtGen.matchSumLeft` into `SymEvalStmtITree.matchSum`. -/
theorem symEvalStmtGen_matchSumLeft_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt} {v w : GVal} {τ₁ : GTy}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hread : ReadPlaceGen Ω .imm p v) (hleft : v.stripLoans = .left w τ₁)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ s₀) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ (.matchSum p s₀ s₁)) S K k := by
  have hread_c := readPlaceGen_substWith false (fun _ => 0) tps θ her hread
  have hleft_c : (substGVal θ v).stripLoans = .left (substGVal θ w) (substGTySym θ τ₁) := by
    change (substGValWith false (fun _ => 0) θ v).stripLoans = _
    rw [substGValWith_stripLoans, hleft]; rfl
  exact LLBCSharp.SymEvalStmtITree.matchSum hread_c
    (Or.inl ⟨substGVal θ w, substGTySym θ τ₁, hleft_c, rfl⟩) heval

/-- Lower `SymEvalStmtGen.matchSumRight` into `SymEvalStmtITree.matchSum`. -/
theorem symEvalStmtGen_matchSumRight_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt} {v w : GVal} {τ₀ : GTy}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hread : ReadPlaceGen Ω .imm p v) (hright : v.stripLoans = .right τ₀ w)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ s₁) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω)
      (substGStmtSym θ (.matchSum p s₀ s₁)) S K k := by
  have hread_c := readPlaceGen_substWith false (fun _ => 0) tps θ her hread
  have hright_c : (substGVal θ v).stripLoans = .right (substGVal θ w) (substGTySym θ τ₀) := by
    change (substGValWith false (fun _ => 0) θ v).stripLoans = _
    rw [substGValWith_stripLoans, hright]; rfl
  exact LLBCSharp.SymEvalStmtITree.matchSum hread_c
    (Or.inr ⟨substGVal θ w, substGTySym θ τ₀, hright_c, rfl⟩) heval

/-! ## Section 4: `SymEvalStmtGen.callSymbolic` Lowering -/

private theorem funDecl_nestedInnerRegions_eq (fd : LLBCSharp.FunDecl) :
    fd.nestedInnerRegions =
      LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
  have hfp : ∀ ρ,
      ((fd.params.map Prod.snd).map (fun τ => (("", τ) : LLBC.Var × LLBCSharp.Ty))).flatMap
        (fun (_, τ) => τ.collectNestedOuterRegions ρ) =
      fd.params.flatMap (fun (_, τ) => τ.collectNestedOuterRegions ρ) := by
    intro ρ
    induction fd.params with
    | nil => rfl
    | cons hd tl ih =>
      dsimp only [List.map_cons, List.flatMap_cons]
      exact congrArg (_ ++ ·) ih
  dsimp only [LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.nestedInnerRegionsOf]
  apply List.filter_congr
  intro ρ _
  simp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, hfp]

private theorem funDecl_callExpectedChildTys_of_nestedInner_nil (fd : LLBCSharp.FunDecl)
    (hni : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) :
    fd.callExpectedChildTys = List.replicate fd.regions.length [] := by
  dsimp only [LLBCSharp.FunDecl.callExpectedChildTys]
  rw [funDecl_nestedInnerRegions_eq, hni]
  have hflat : ∀ rs : List LLBC.RegionVar,
      (rs.flatMap fun ρ =>
        if ([] : List LLBC.RegionVar).contains ρ then [fd.remSlotTysFor ρ, []]
        else [fd.outerChildDataTysAt ρ]) =
      rs.map fd.outerChildDataTysAt := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      dsimp only [List.flatMap_cons, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append, List.map_cons]
      exact congrArg (_ :: ·) ih
  rw [hflat]
  have hzero : ∀ ρ, fd.outerChildDataTysAt ρ = [] := by
    intro ρ
    dsimp only [LLBCSharp.FunDecl.outerChildDataTysAt]
    rw [hni]; rfl
  induction fd.regions with
  | nil => rfl
  | cons r rs ih => simp [hzero r, ih, List.replicate]

section CallSymbolicLowering

open SubstInstSig SubstGInstSig SubstGInstSigMain

/-- Lower `SymEvalStmtGen.callSymbolic` into `SymEvalStmtITree.callSymbolic` (`expandRefMut = false`),
    producing `ErasedAbsEmptyVals` preservation as well via `gInstSig_erasedAbsEmptyVals`. -/
theorem symEvalStmtGen_callSymbolic_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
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
    {Ω₀ Ω_n Ω_abs Ω' : GState} {dest : GPlace} {fnName : LLBC.FunName}
    {args : List GOperand} {onUnwind : GStmt} {sig : GFunSig} {tyInst : TyVar → GTy}
    {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {argVals : List GVal} {newAbs : List GRegionAbs} {v_out v_p : GVal} {u : LLBCSharp.Unnamed}
    {fd : LLBCSharp.FunDecl}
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
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_nv : ∀ v ∈ argVals, v.noRawPtrRegionsOf tps = true)
    (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.nestedMutShapeOkGen tps = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
    (hfreshEdges : ∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id)
    (hni : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (k : LLBCSharp.ContITree E R) :
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω₀)
      (substGStmtSym θ (.call dest fnName args onUnwind))
      [(.unit, substGState tps θ (Ω'.setIdent (.unnamed u) v_p))] [k]
      (LLBCSharp.applyCallSymbolicITree fnEnv (substGState tps θ Ω₀) (substGPlaceSym θ dest)
        fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u k) ∧
    ErasedAbsEmptyVals tps θ (Ω'.setIdent (.unnamed u) v_p) := by
  have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
  have hargs_c := evalArgsGen_substWith false (fun _ => 0) hval her hargs
  have hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsOf
      ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
      (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
      SubstInstSig.noNestBeforeDirList c
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true := by
    intro c hc
    rw [← hfd_regs, ← hfd_params, ← hfd_retTy, hni] at hc
    cases hc
  obtain ⟨hinst_c, habs_eq, hmeta⟩ := gInstSig_subst hval himp himp_none himp_uniq htp_uniq
    htp_nodup hflat_tvar htvar_ns hinst her_n hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs
    hr_sh hr_exp hr_regs htvar_er habs_sc hfreshEdges hnbd
  have hchild_flat := gInstSig_childOutTys_flat hval himp himp_none himp_uniq htp_uniq htp_nodup
    hflat_tvar hinst hreg_disj hp_sh hr_sh hp_exp hr_exp hp_regs hr_regs
    (by rw [← hfd_regs, ← hfd_params, ← hfd_retTy]; exact hni)
  have her_abs : ErasedAbsEmptyVals tps θ Ω_abs :=
    gInstSig_erasedAbsEmptyVals hval himp himp_none himp_uniq htp_uniq hflat_tvar hinst her_n
      hreg_disj hp_exp hr_sh hr_exp hr_regs
  have her_post : ErasedAbsEmptyVals tps θ (Ω'.setIdent (.unnamed u) v_p) :=
    erasedAbsEmptyVals_setIdent tps θ (erasedAbsEmptyVals_updatePlaceGen tps θ her_abs hupd)
      (.unnamed u) v_p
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
    rw [substGTySym_allRegions_eq_flatMap hval himp himp_uniq _ hr_sh (fun r hr => (hr_exp r hr).1),
      List.mem_flatMap] at hρ_all
    rcases hρ_all with ⟨r, hr_mem, hρ_map⟩
    have hr_cont := (containsRegion_gen_iff_mem_allRegionsGen himp_none r _).mpr hr_mem
    rcases hr_regs r hr_cont with rfl | hr_in
    · rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic, List.mem_singleton] at hρ_map
      exact absurd hρ_map hρ_ne
    · rw [hfd_regs, List.mem_flatMap]
      exact ⟨r, hr_in, hρ_map⟩
  have hty_out : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy (substGState tps θ Ω_abs) (substGVal θ v_out))
      (substGPlaceSym θ dest).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]
    exact hty_out_eq
  have hty_p : ∀ _ : (substGVal θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData (LLBCSharp.stateValTy (substGState tps θ Ω_abs) (substGVal θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ dest).ty := by
    intro _
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGVal θ v_out).ty (substGVal θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_out_eq hty_p_eq.symm
  have hchild_call :
      ((newAbs.filterMap (substGRegionAbs? tps θ
        ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).filter (!·.isStatic)).map
        LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTys := by
    rw [funDecl_callExpectedChildTys_of_nestedInner_nil fd hni, hfd_regs]
    exact hchild_flat
  have hnoPureShr_call : ∀ A ∈ newAbs.filterMap (substGRegionAbs? tps θ
      ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)),
      A.noPureShr = (if A.isStatic then Bool.false
        else if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
        else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
    intro A hA
    have hni_fd : fd.nestedInnerRegions = [] := (funDecl_nestedInnerRegions_eq fd).trans hni
    simp only [List.isEmpty_iff.mpr hni_fd, ↓reduceIte, hfd_pure]
    exact (hmeta A hA).1
  rw [← hfd_params, ← hfd_regs, ← hfd_retTy] at hinst_c
  have hargs_c' : LLBCSharp.EvalArgs .llbcSharp (substGState tps θ Ω₀)
      (args.map (substGOperandSym θ)) (argVals.map (substGVal θ)) (substGState tps θ Ω_n) :=
    hargs_c
  have hres_c' : LLBCSharp.ResolvePlace (substGState tps θ Ω_abs) .mut (substGPlaceSym θ dest) hc :=
    hres_c
  have hlook_c' : (substGState tps θ Ω_abs).lookup hc = some (substGVal θ v_p) := hlook_c
  have hover_c' : (substGVal θ v_p).canOverwriteInAssign = true := hover_c
  have hupd_c' : (substGState tps θ Ω_abs).update hc (substGVal θ v_out) =
      some (substGState tps θ Ω') := hupd_c
  have hcall_eq : substGStmtSym θ (.call dest fnName args onUnwind) =
      LLBCSharp.Stmt.call (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ))
        (substGStmtSym θ onUnwind) := by
    simp [substGStmtSym, substGStmt, LLBCSharp.toSymbolicStmt, Function.comp_def]
  refine ⟨?_, her_post⟩
  rw [hcall_eq, substGState_setIdent]
  exact LLBCSharp.SymEvalStmtITree.callSymbolic (fnEnv := fnEnv) (k := k)
    hfd hargs_c' hinst_c habs_eq
    hres_c' hlook_c' hover_c' hupd_c' hfresh_c hsize_p hsize_v htys_args
    hret_regs_c hty_out hty_p hty_bor hchild_call hnoPureShr_call hfd_outlives

end CallSymbolicLowering

end LeanDev.LLBCSharp.Generic
