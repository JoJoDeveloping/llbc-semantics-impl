import LeanDev.Examples.Utils.EvalStmt
import LeanDev.LLBCSharp.Basic.Semantics

namespace LeanDev.LLBCSharp

open LeanDev.ITree (Effect ITree BaseE SumE)

/-! ## Computable Value Translation (`TranslateValITree`, `HoleOrValITree`) -/

def translateValCoreITree {E : Effect}
    (chase : Loan → Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)) :
    Val → Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)
  | .lit l => some (fun _ => .ret (.lit (evalLitData l)))
  | .rawPtr bi off _ => some (fun _ => .ret (.rawPtr bi off))
  | .sym σ _ | .symB σ _ =>
    some (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.panic)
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
  | .bot τ => some (fun _ => .ret (defaultDataVal τ))
  | .loanMut _ τ => some (fun _ => .ret (defaultDataVal τ))
  | .ignored τ => some (fun _ => .ret (defaultDataVal τ))

def translateValAuxITree {E : Effect} (Ω : State) :
    Nat → Val → Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)
  | 0, v => translateValCoreITree (fun _ => none) v
  | n + 1, v =>
    translateValCoreITree (fun ℓ => (Ω.findSharedLoanVal? ℓ).bind (translateValAuxITree Ω n)) v

def translateValITree? {E : Effect} (Ω : State) (v : Val) :
    Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) :=
  translateValAuxITree Ω (Ω.allLoansShrI.length + 1) v

theorem translateValITree_of_translateValCore {E : Effect} {Ω : State}
    {chase : Loan → Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)}
    (hchase : ∀ ℓ f τ, chase ℓ = some f → TranslateValITree Ω (.borrowShr ℓ τ) f)
    (hchaseRes : ∀ ℓ f τ, chase ℓ = some f → TranslateValITree Ω (.borrowRes ℓ τ) f)
    {v : Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    (h : translateValCoreITree chase v = some f) :
    TranslateValITree Ω v f := by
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

theorem translateValITree_of_translateValAuxITree {E : Effect} {Ω : State} {n : Nat} {v : Val}
    {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    (h : translateValAuxITree Ω n v = some f) : TranslateValITree Ω v f := by
  induction n generalizing v f with
  | zero => exact translateValITree_of_translateValCore (by intro _ _ _ h'; cases h') (by intro _ _ _ h'; cases h') h
  | succ n ih =>
    refine translateValITree_of_translateValCore ?_ ?_ h
    · intro ℓ f τ hc; simp only [Option.bind_eq_some_iff] at hc; obtain ⟨w, hw, hwe⟩ := hc
      exact .borrowShr τ hw (ih hwe)
    · intro ℓ f τ hc; simp only [Option.bind_eq_some_iff] at hc; obtain ⟨w, hw, hwe⟩ := hc
      exact .borrowRes τ hw (ih hwe)

theorem translateValITree_of_translateValITree? {E : Effect} {Ω : State} {v : Val}
    {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    (h : translateValITree? Ω v = some f) : TranslateValITree Ω v f :=
  translateValITree_of_translateValAuxITree h

def holeOrValITree? {E : Effect} (Ω : State) (h : Hole) (v : Val) :
    Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) :=
  match holeToITreeState Ω h with
  | some f => some f
  | none => translateValITree? Ω v

theorem holeOrValITree_of_holeOrValITree? {E : Effect} {Ω : State} {h : Hole} {v : Val}
    {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    (hh : holeOrValITree? Ω h v = some f) : HoleOrValITree Ω h v f := by
  simp only [holeOrValITree?] at hh
  split at hh
  · injection hh with hEq; subst hEq; exact .someHole ‹_›
  · exact .noneHole ‹_› (translateValITree_of_translateValITree? hh)

/-! ## Computable `ToAbsITree` (`toAbsITree?`) -/

abbrev ContITreeT (E : Effect) (R : Type) := ContITree E R → ContITree E R

def toAbsITree? {E : Effect} {R : Type} (regions : List RegionVar) :
    AbsId → (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) → Val →
      Option (List RegionAbs × AbsId × ContITreeT E R)
  | nextId, _, .lit _ | nextId, _, .rawPtr _ _ _ | nextId, _, .bot _
  | nextId, _, .sym _ _ | nextId, _, .ignored _ =>
    some ([], nextId, fun k => k)
  | nextId, m_u, .symB σ τ =>
    if !regions.contains staticRegion && !τ.containsRegion staticRegion &&
       τ.flatMut && τ.isFlatSymForget then
      some ([{ absId := nextId
               regions := regions
               vals := []
               projs := τ.distinctRegions.map (fun ρ => .projBorrows σ τ [ρ]) }],
            nextId + 1, fun k => synthesizeToAbsSymBITree m_u τ nextId k)
    else none
  | _, _, .borrowRes _ _ => none
  | nextId, _, .borrowShr ℓ τ =>
    if !regions.contains staticRegion then
      some ([{ absId := nextId, regions := regions, vals := [.borrowShr ℓ τ] }], nextId + 1,
        fun k ρ => k (ρ.setBack nextId fun _ => .ret []))
    else none
  | nextId, m_u, .loanShr ℓ w =>
    if !regions.contains staticRegion then
      some ([{ absId := nextId, regions := regions, vals := [.loanShr ℓ w] }], nextId + 1,
        fun k => synthesizeToAbsSharedLoanITree m_u w nextId k)
    else none
  | nextId, _, .loanMut ℓ τ =>
    if !regions.contains staticRegion then
      some ([{ absId := nextId, regions := regions, vals := [.loanMut ℓ τ] }], nextId + 1,
        fun k ρ => k (ρ.setBack nextId fun _ => .ret []))
    else none
  | nextId, m_u, .borrowMut ℓ w =>
    if !regions.contains staticRegion && w.hasNoBorrowsOrBot then
      match toAbsAuto? (nextId + 1) regions w with
      | some (As, nextId') =>
        some ([{ absId := nextId, regions := regions
                 vals := .borrowMut ℓ (.ignored w.ty) :: As.flatMap RegionAbs.vals
                 projs := As.flatMap RegionAbs.projs }],
              nextId', fun k => synthesizeToAbsMutBorrowITree m_u w As nextId k)
      | none => none
    else none
  | nextId, m_u, .left w _ =>
    toAbsITree? regions nextId
      (fun ρ => (m_u ρ).bind fun | .inl dv' => .ret dv' | _ => ITree.panic) w
  | nextId, m_u, .right w _ =>
    toAbsITree? regions nextId
      (fun ρ => (m_u ρ).bind fun | .inr dv' => .ret dv' | _ => ITree.panic) w
  | nextId, m_u, .pair v_l v_r =>
    let m_l := fun ρ => (m_u ρ).bind fun | .pair dv_l _ => .ret dv_l | _ => ITree.panic
    let m_r := fun ρ => (m_u ρ).bind fun | .pair _ dv_r => .ret dv_r | _ => ITree.panic
    match toAbsITree? regions nextId m_l v_l with
    | some (As_l, nextId₁, K_l) =>
      match toAbsITree? regions nextId₁ m_r v_r with
      | some (As_r, nextId₂, K_r) =>
        some (As_l ++ As_r, nextId₂, fun k => K_l (K_r k))
      | none => none
    | none => none

theorem toAbsITree?_toAbsAuto? {E : Effect} {R : Type} {regions : List RegionVar}
    {nextId : AbsId} {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} :
    ((toAbsITree? (E := E) (R := R) regions nextId m_u v).map fun r => (r.1, r.2.1)) =
      toAbsAuto? nextId regions v := by
  induction v generalizing nextId m_u with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ | borrowRes _ _ => rfl
  | borrowShr _ _ | loanShr _ _ _ | loanMut _ _ | symB _ _ =>
    simp only [toAbsITree?, toAbsAuto?]
    split <;> rfl
  | borrowMut ℓ w _ =>
    simp only [toAbsITree?, toAbsAuto?]
    split
    · cases hto : toAbsAuto? (nextId + 1) regions w with
      | none => rfl
      | some p => rcases p with ⟨As, nextId'⟩; rfl
    · rfl
  | left w _ ih => exact ih
  | right w _ ih => exact ih
  | pair v_l v_r ih_l ih_r =>
    simp only [toAbsITree?, toAbsAuto?]
    rw [← ih_l]
    cases toAbsITree? (E := E) (R := R) regions nextId _ v_l with
    | none => rfl
    | some r =>
      rcases r with ⟨As_l, nextId₁, K_l⟩
      simp only [Option.map_some]
      rw [← ih_r]
      cases toAbsITree? (E := E) (R := R) regions nextId₁ _ v_r with
      | none => rfl
      | some r' => rcases r' with ⟨As_r, nextId₂, K_r⟩; rfl

theorem toAbsAuto?_of_toAbsITree? {E : Effect} {R : Type} {regions : List RegionVar}
    {nextId₀ nextId₁ : AbsId} {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    {v : Val} {As : List RegionAbs} {K : ContITreeT E R}
    (h : toAbsITree? regions nextId₀ m_u v = some (As, nextId₁, K)) :
    toAbsAuto? nextId₀ regions v = some (As, nextId₁) := by
  have hc := toAbsITree?_toAbsAuto? (E := E) (R := R) (regions := regions)
    (nextId := nextId₀) (m_u := m_u) (v := v)
  rw [h] at hc; exact hc.symm

theorem toAbsITree_of_toAbsITree? {E : Effect} {R : Type} {regions : List RegionVar}
    {nextId₀ nextId₁ : AbsId} {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    {v : Val} {As : List RegionAbs} {K : ContITreeT E R}
    (h : toAbsITree? regions nextId₀ m_u v = some (As, nextId₁, K)) (k : ContITree E R) :
    ToAbsITree m_u v As k (K k) := by
  induction v generalizing nextId₀ nextId₁ m_u As K k with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ =>
    simp only [toAbsITree?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact .empty rfl
  | symB σ τ =>
    simp only [toAbsITree?] at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .symB nextId₀ regions σ τ hcond.1.2 hcond.2 hcond.1.1.1 hcond.1.1.2
  | borrowRes _ _ => simp [toAbsITree?] at h
  | borrowShr ℓ τ =>
    simp only [toAbsITree?] at h
    split at h <;> try contradiction
    rename_i hnsr; simp only [Bool.not_eq_true'] at hnsr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact .sharedBorrow nextId₀ regions ℓ τ hnsr
  | loanShr ℓ w _ =>
    simp only [toAbsITree?] at h
    split at h <;> try contradiction
    rename_i hnsr; simp only [Bool.not_eq_true'] at hnsr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact .sharedLoan nextId₀ regions ℓ w hnsr
  | loanMut ℓ τ =>
    simp only [toAbsITree?] at h
    split at h <;> try contradiction
    rename_i hnsr; simp only [Bool.not_eq_true'] at hnsr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact .mutLoan nextId₀ regions ℓ τ hnsr
  | borrowMut ℓ w _ =>
    simp only [toAbsITree?] at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    split at h <;> try contradiction
    rename_i As_i nextId' hto
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨hinner, _, hcon⟩ := toAbsAuto?_spec hto
    have hnotMem : nextId₀ ∉ As_i.map RegionAbs.absId :=
      fun hmem => Nat.not_succ_le_self _ (hcon _ hmem).1
    exact .mutBorrow nextId₀ regions hcond.2 hinner hnotMem w.sizeof_ty.symm rfl hcond.1
  | left w _ ih => exact .sumLeft (ih h k)
  | right w _ ih => exact .sumRight (ih h k)
  | pair v_l v_r ih_l ih_r =>
    simp only [toAbsITree?] at h
    split at h <;> try contradiction
    rename_i As_l nextId_m K_l hl
    split at h <;> try contradiction
    rename_i As_r nextId₂ K_r hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hdisj : ∀ id ∈ As_l.map RegionAbs.absId, id ∉ As_r.map RegionAbs.absId := by
      intro id hid_l hid_r
      have h₁ := ((toAbsAuto?_spec (toAbsAuto?_of_toAbsITree? hl)).2.2 id hid_l).2
      have h₂ := ((toAbsAuto?_spec (toAbsAuto?_of_toAbsITree? hr)).2.2 id hid_r).1
      exact Nat.lt_irrefl id (Nat.lt_of_lt_of_le h₁ h₂)
    exact .pair (ih_l hl (K_r k)) (ih_r hr k) hdisj

/-! ## Derived `StateRelITree` Rules -/

theorem State.get_nextUnnamed_eq_none (Ω : State) : Ω (.unnamed Ω.nextUnnamed) = none := by
  cases hget : Ω (.unnamed Ω.nextUnnamed) with
  | none => rfl
  | some v =>
    exfalso
    have hmem : (Ident.unnamed Ω.nextUnnamed, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env)
        (k := .unnamed Ω.nextUnnamed) (v := v)).mpr hget
    have hbound : ∀ (xs : List (Ident × Val)) (u : Unnamed) (w : Val), (Ident.unnamed u, w) ∈ xs →
        u < xs.foldr (fun (id, _) acc => match id with | .unnamed u => max (u + 1) acc | .var _ => acc) 0 := by
      intro xs
      induction xs with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro u w h; rcases hd with ⟨id, w'⟩; simp only [List.foldr_cons]
        rcases List.mem_cons.mp h with hEq | htl
        · cases hEq; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self u) (Nat.le_max_left _ _)
        · have := ih u w htl
          cases id with
          | unnamed u' => exact Nat.lt_of_lt_of_le this (Nat.le_max_right _ _)
          | var _ => exact this
    exact Nat.lt_irrefl _ (hbound _ _ _ hmem)

theorem StateRelITree.eraseAnon {E : Effect} {R : Type} {Ω : State} {u : Unnamed} {v : Val}
    {k : ContITree E R} (hlook : Ω (.unnamed u) = some v) (hplain : v.hasNoLoansOrBorrows = Bool.true) :
    StateRelITree Ω (Ω.erase (.unnamed u)) k k := by
  have hstep := StateRelITree.toAbs (k_r := k) hlook (.empty hplain) List.nodup_nil (by nofun) (by nofun)
  have hnil : (Ω.erase (.unnamed u)).pushAbsList [] = Ω.erase (.unnamed u) := by
    cases Ω; simp [State.pushAbsList, State.erase]
  rw [hnil] at hstep; exact hstep

theorem StateRelITree.absPerm_append_comm {E : Effect} {R : Type} {Ω_l : State} {A : RegionAbs}
    {vs₁ vs₂ : List Val} {k : ContITree E R} (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = vs₁ ++ vs₂) (huniq : Ω_l.UniqueAbsAt A.absId) :
    StateRelITree Ω_l (Ω_l.updateAbsVals A.absId (vs₂ ++ vs₁)) k
      (synthesizeAbsPermITree A (vs₂ ++ vs₁) k) := by
  refine StateRelITree.absPerm hA ?_ huniq; rw [hvals]; exact List.perm_append_comm

theorem StateRelITree.le_intro_empty_abs {E : Effect} {R : Type} {Ω : State}
    {absId : AbsId} {regions : List RegionVar} {k : ContITree E R}
    (hfreshAbs : Ω.FreshAbsId absId)
    (hstaticReg : (!regions.contains staticRegion || regions == [staticRegion]) = Bool.true := by decide) :
    StateRelITree Ω (Ω.pushAbs { absId := absId, regions := regions, vals := [] }) k
      (fun ρ => k (ρ.setBack absId (fun _ => .ret []))) :=
  .introEmptyAbs hfreshAbs hstaticReg

def freshMutLoanTailITree {E : Effect} {R : Type} (h : Hole) (v : Val) (τ : Ty)
    (u : Unnamed) (k_r : ContITree E R) (dv : DataVal) : ContITree E R :=
  fun ρ =>
    let ρ' := ρ.setVar (.anon u) dv
    match h with
    | .id id_root =>
      if v.isBot then k_r (ρ'.setVar (identKey id_root) (defaultDataVal τ)) else k_r ρ'
    | _ => k_r ρ'

theorem StateRelITree.freshMutLoan' {E : Effect} {R : Type}
    {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    {k_r : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree Ω_l h v f_v) (hnotBot : v.isBot = Bool.false)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption)
    (hhasAddr : h.hasLLBCAddr = Bool.true := by decide) :
    StateRelITree Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) k_r
      (fun ρ => ITree.bind (f_v ρ) (fun dv => k_r (ρ.setVar (.anon u) dv))) := by
  refine .congr (.freshMutLoan hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr) ?_
  intro ρ; cases h <;> simp [hnotBot]

def reborrowAbsContITree {E : Effect} {R : Type} (u : Unnamed) (ℓ_loan : Loan) (τ : Ty)
    (absId : AbsId) (f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)
    (k : ContITree E R) : ContITree E R :=
  fun ρ =>
    ITree.bind (f_v ρ) fun dv =>
      let back : BackClosure E := fun inVals =>
        ITree.ret [lookupLoanDataVal ([(ℓ_loan, eraseTyData τ)].zip inVals) (ℓ_loan, eraseTyData τ)]
      k ((ρ.setVar (.anon u) dv).setBack absId back)

private theorem toAbs_mutBorrow_mutLoan {E : Effect} {R : Type} {Ω₁ : State} {u : Unnamed}
    {ℓ_outer ℓ_inner : Loan} {τ : Ty} {absId : AbsId} {regions : List RegionVar}
    (hfreshAnon : Ω₁ (.unnamed u) = none) (hfreshAbs : Ω₁.FreshAbsId absId)
    (hnonNested : (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false := by decide)
    (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide)
    (k : ContITree E R) :
    StateRelITree (Ω₁.set (.unnamed u) (.borrowMut ℓ_outer (.loanMut ℓ_inner τ)))
      (Ω₁.pushAbs { absId := absId, regions := regions,
                     vals := [.borrowMut ℓ_outer (.ignored τ), .loanMut ℓ_inner τ] })
      k (synthesizeToAbsMutBorrowITree
          (fun ρ => match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.panic)
          (.loanMut ℓ_inner τ) [{ absId := absId + 1, regions := [], vals := [.loanMut ℓ_inner τ] }] absId k) := by
  have ht := StateRelITree.toAbs (State.set_self Ω₁ (.unnamed u) (.borrowMut ℓ_outer (.loanMut ℓ_inner τ)))
    (ToAbsITree.mutBorrow absId regions rfl (.mutLoan (absId + 1) [] ℓ_inner τ) (by simp) rfl rfl hnoStaticReg (k := k))
    (by simp) (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hfreshAbs.set _ _)
    (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; simp [Val.noNestedMutSlots, Val.ty, hnonNested])
  rwa [State.erase_set_of_none hfreshAnon] at ht

private theorem congr_reborrowAbsContITree {E : Effect} {R : Type} (u : Unnamed) (ℓ_loan : Loan) (τ : Ty)
    (absId : AbsId) (f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) (k : ContITree E R) (ρ : SemEnv E) :
    reborrowAbsContITree u ℓ_loan τ absId f_v k ρ =
    (ITree.bind (f_v ρ) fun dv =>
      synthesizeToAbsMutBorrowITree
        (fun ρ => match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.panic)
        (.loanMut ℓ_loan τ) [{ absId := absId + 1, regions := [], vals := [.loanMut ℓ_loan τ] }]
        absId k (ρ.setVar (.anon u) dv)) := by
  symm
  congr 1; funext dv
  simp only [synthesizeToAbsMutBorrowITree, SemEnv.getVar_setVar, ↓reduceIte, ITree.bind_ret,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.activeLoansMutData]
  refine congrArg (fun b => k ((ρ.setVar (.anon u) dv).setBack absId b)) ?_
  funext inVals; simp [reconstructBorrowedValITree, ITree.bind_ret]

theorem StateRelITree.le_reborrow_mutBorrow_abs {E : Effect} {R : Type}
    {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ_new : Loan} {v : Val} {τ : Ty}
    {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    {k : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ_new)
    (hupd : Ω_l.update h (.borrowMut ℓ_new v) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hfreshAbs : Ω₁.FreshAbsId absId) (he : HoleOrValITree Ω_l h v f_v)
    (hsize : v.sizeof = τ.sizeof := by rfl) (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide)
    (hnonNested : (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false := by decide)
    (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
    StateRelITree Ω_l
      (Ω₁.pushAbs { absId := absId, regions := regions,
                     vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_new τ] })
      k (reborrowAbsContITree u ℓ_new τ absId f_v k) :=
  .congr (.trans
    (StateRelITree.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr hnotInAbs)
    (toAbs_mutBorrow_mutLoan hfreshAnon hfreshAbs hnonNested hnoStaticReg k))
    (congr_reborrowAbsContITree u ℓ_new τ absId f_v k)

theorem StateRelITree.le_reborrow_mutLoan_abs {E : Effect} {R : Type}
    {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ_new : Loan} {τ : Ty}
    {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    {k : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    (hlook : Ω_l.lookup h = some (.loanMut ℓ₀ τ)) (hfreshLoan : Ω_l.FreshLoan ℓ_new)
    (hupd : Ω_l.update h (.loanMut ℓ_new τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hfreshAbs : Ω₁.FreshAbsId absId) (he : HoleOrValITree Ω_l h (.loanMut ℓ₀ τ) f_v)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide)
    (hhasAddr : h.hasLLBCAddr = Bool.true := by decide)
    (hnonNested : (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false := by decide)
    (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
    StateRelITree Ω_l
      (Ω₁.pushAbs { absId := absId, regions := regions,
                     vals := [.borrowMut ℓ_new (.ignored τ), .loanMut ℓ₀ τ] })
      k (reborrowAbsContITree u ℓ₀ τ absId f_v k) :=
  .congr (.trans
    (StateRelITree.freshMutLoan' hlook hfreshLoan hupd hfreshAnon he rfl rfl hnotInShr hnotInAbs
      (eqUpToRegions_stateValTy_of_ty_eq Ω_l rfl) hhasAddr)
    (toAbs_mutBorrow_mutLoan hfreshAnon hfreshAbs hnonNested hnoStaticReg k))
    (congr_reborrowAbsContITree u ℓ₀ τ absId f_v k)

private theorem Val.activeLoansMutI_eq_nil_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.activeLoansMutI = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.activeLoansMutI]

private theorem Val.isBot_false_of_hasNoBorrowsOrBot {v : Val}
    (h : v.hasNoBorrowsOrBot = Bool.true) : v.isBot = Bool.false := by
  cases v <;> simp_all [Val.hasNoBorrowsOrBot, Val.isBot]

theorem StateRelITree.le_fresh_mutLoan_abs {E : Effect} {R : Type}
    {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ_new : Loan} {τ : Ty}
    {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    {k : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    (hlook : Ω_l.lookup h = some v) (hnoLoanBor : v.hasNoLoansOrBorrows = Bool.true)
    (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true) (hfreshLoan : Ω_l.FreshLoan ℓ_new)
    (hupd : Ω_l.update h (.loanMut ℓ_new τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hfreshAbs : Ω₁.FreshAbsId absId) (he : HoleOrValITree Ω_l h v f_v)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption)
    (hvty : v.ty = τ := by first | rfl | assumption)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide)
    (hhasAddr : h.hasLLBCAddr = Bool.true := by decide)
    (hnonNested : (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false := by decide)
    (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
    StateRelITree Ω_l
      (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ_new (.ignored τ)] })
      k (fun ρ => ITree.bind (f_v ρ) fun dv =>
          k ((ρ.setVar (.anon u) dv).setBack absId (fun _ => .ret [dv]))) := by
  have h2 : StateRelITree (Ω₁.set (.unnamed u) (.borrowMut ℓ_new v))
      (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ_new (.ignored τ)] })
      k (synthesizeToAbsMutBorrowITree
          (fun ρ => match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.panic)
          v [] absId k) := by
    have ht := StateRelITree.toAbs (State.set_self Ω₁ (.unnamed u) (.borrowMut ℓ_new v))
      (ToAbsITree.mutBorrow absId regions hnoBorBot (.empty hnoLoanBor) (by simp) hsize hvty hnoStaticReg (k := k))
      (by simp) (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hfreshAbs.set _ _)
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; simp [Val.noNestedMutSlots, Val.ty, hnonNested])
    rwa [State.erase_set_of_none hfreshAnon] at ht
  refine .congr (.trans
    (StateRelITree.freshMutLoan' hlook hfreshLoan hupd hfreshAnon he
      (Val.isBot_false_of_hasNoBorrowsOrBot hnoBorBot) hsize hnotInShr hnotInAbs hty hhasAddr) h2) ?_
  intro ρ; symm; congr 1; funext dv
  simp only [synthesizeToAbsMutBorrowITree, SemEnv.getVar_setVar, ↓reduceIte, ITree.bind_ret]
  refine congrArg (fun b => k ((ρ.setVar (.anon u) dv).setBack absId b)) ?_
  funext inVals
  have hnil : reconstructBorrowedValITree (E := E) v dv ([] : List ((Loan × DataTy) × DataVal)) = .ret dv := by
    cases v <;> simp_all [Val.hasNoLoansOrBorrows, reconstructBorrowedValITree,
      Val.activeLoansMutI_eq_nil_of_hasNoLoansOrBorrows]
  simp [hnil, ITree.bind_ret]

def unitBackContITree {E : Effect} {R : Type} (absId : AbsId) : ContITreeT E R :=
  fun k ρ => k (ρ.setBack absId (fun _ => .ret []))

theorem stateRelITree_of_eraseAnonStep? {E : Effect} {R : Type} {Ω Ω' : State} {u : Unnamed}
    (h : eraseAnonStep? Ω u = some Ω') (k : ContITree E R) :
    StateRelITree Ω Ω' k k := by
  simp only [eraseAnonStep?] at h
  split at h
  · rename_i v hlook
    split at h <;> try contradiction
    rename_i hplain
    injection h with hEq; subst hEq
    exact StateRelITree.eraseAnon hlook hplain
  · injection h with hEq; subst hEq; exact .refl Ω k

theorem stateRelITree_of_eraseAnons? {E : Effect} {R : Type} {Ω Ω' : State} {us : List Unnamed}
    (h : eraseAnons? Ω us = some Ω') (k : ContITree E R) :
    StateRelITree Ω Ω' k k := by
  induction us generalizing Ω Ω' with
  | nil => simp only [eraseAnons?, Option.some.injEq] at h; subst h; exact .refl Ω k
  | cons u us ih =>
    simp only [eraseAnons?] at h
    split at h <;> try contradiction
    rename_i Ω₁ h₁
    exact .trans (stateRelITree_of_eraseAnonStep? h₁ k) (ih h)

def clearVarStepITree? {E : Effect} {R : Type} (Ω : State) (x : Var) (τ : Ty) :
    Option (State × ContITreeT E R) :=
  match Ω (.var x) with
  | some v =>
    if v == .bot τ then some (Ω, fun k => k)
    else match v with
    | .bot τ' =>
      if decide (EqUpToRegions τ' τ) then some (Ω.set (.var x) (.bot τ), fun k => k) else none
    | _ =>
      let Ω₁ := Ω.set (.var x) (.bot τ)
      withNat Ω₁.nextUnnamed fun u =>
      if !v.hasOuterLoan && v.hasNoLoansOrBorrows && decide (v.sizeof = τ.sizeof) &&
         (Ω₁ (.unnamed u)).isNone && decide (EqUpToRegions (stateValTy Ω v) τ) then
        (holeOrValITree? Ω (.id (.var x)) v).map fun f_v =>
          (Ω₁, fun k ρ => (f_v ρ).bind fun dv => k (ρ.setVar (.anon u) dv))
      else none
  | none => none

def clearVarsITree? {E : Effect} {R : Type} (Ω : State) :
    List (Var × Ty) → Option (State × ContITreeT E R)
  | [] => some (Ω, fun k => k)
  | (x, τ) :: xs =>
    match clearVarStepITree? Ω x τ with
    | some (Ω₁, K₁) =>
      match clearVarsITree? Ω₁ xs with
      | some (Ω₂, K₂) => some (Ω₂, fun k => K₁ (K₂ k))
      | none => none
    | none => none

theorem stateRelITree_of_clearVarStepITree? {E : Effect} {R : Type} {Ω Ω' : State}
    {x : Var} {τ : Ty} {K : ContITreeT E R}
    (h : clearVarStepITree? Ω x τ = some (Ω', K)) (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) := by
  simp only [clearVarStepITree?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i v hlook
  split at h
  · injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK; exact .refl Ω k
  · split at h
    · rename_i τ'
      split at h <;> try contradiction
      rename_i hty
      simp only [decide_eq_true_eq] at hty
      injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
      exact .botCongr (h := .id (.var x)) hlook rfl hty trivial (fun h => by cases h)
    · rename_i hnotBotVal
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨hnoOut, hplain⟩, hsz⟩, hfresh⟩, hty⟩
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨f_v, hf_v, hEq⟩ := h
      injection hEq with hΩ hK; subst hΩ; subst hK
      have hnotBot : v.isBot = Bool.false := by
        cases v <;> simp_all [Val.isBot]
      let Ω₁ := Ω.set (.var x) (.bot τ)
      let u := Ω₁.nextUnnamed
      have hfresh' : Ω₁ (.unnamed u) = none := Option.isNone_iff_eq_none.mp hfresh
      have hmv := StateRelITree.moveValue (h := .id (.var x)) hlook hnoOut rfl rfl rfl hfresh'
        (holeOrValITree_of_holeOrValITree? hf_v) hsz hnotBot hty (k_r := k)
      have her := StateRelITree.eraseAnon (State.set_self Ω₁ (.unnamed u) v) hplain (k := k)
      rw [State.erase_set_of_none hfresh'] at her
      exact .trans hmv her

theorem stateRelITree_of_clearVarsITree? {E : Effect} {R : Type} {Ω Ω' : State}
    {vars : List (Var × Ty)} {K : ContITreeT E R}
    (h : clearVarsITree? Ω vars = some (Ω', K)) (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) := by
  induction vars generalizing Ω Ω' K with
  | nil =>
    simp only [clearVarsITree?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .refl Ω k
  | cons p xs ih =>
    rcases p with ⟨x, τ⟩
    simp only [clearVarsITree?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K₁ h₁
    split at h <;> try contradiction
    rename_i Ω₂ K₂ h₂
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .trans (stateRelITree_of_clearVarStepITree? h₁ (K₂ k)) (ih h₂)

private theorem val_mem_activeLoansMut_of_containsLoanMut {v : Val} {ℓ : Loan}
    (h : v.containsLoanMut ℓ = Bool.true) : ℓ ∈ v.activeLoansMut := by
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanMut, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · exact List.mem_append_left _ (ih₀ h₀)
    · exact List.mem_append_right _ (ih₁ h₁)
  | _ => simp_all [Val.containsLoanMut, Val.activeLoansMut, Val.activeLoansMutI]

private theorem noUncancMut_of_loansMut_any_false {A₀ A₁ A_new : RegionAbs}
    (h : (A₀.loansMut.any fun ℓ => A₁.containsBorrowMut ℓ && A_new.containsLoanMut ℓ) = Bool.false) :
    ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A_new.containsLoanMut ℓ = Bool.false := by
  intro ℓ h₀ h₁
  simp only [RegionAbs.containsLoanMut, List.any_eq_true] at h₀
  obtain ⟨v, hv, hcon⟩ := h₀
  have hf := List.any_eq_false.mp h ℓ
    (List.mem_flatMap.mpr ⟨v, hv, val_mem_activeLoansMut_of_containsLoanMut hcon⟩)
  simp only [h₁, Bool.true_and] at hf
  exact Bool.eq_false_iff.mpr hf

private theorem State.containsBorrowShrRes_of_hasBorrowShrRes_true {Ω : State} {ℓ : Loan}
    (h : Ω.hasBorrowShrRes ℓ = Bool.true) : Ω.containsBorrowShrRes ℓ := by
  simp only [State.hasBorrowShrRes, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨⟨id, v⟩, hmem, hbor⟩ | ⟨A, hA, hbor⟩
  · have hget : Ω id = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
    exact Or.inl ⟨id, v, hget, hbor⟩
  · exact Or.inr ⟨A, hA, hbor⟩

private theorem sharedReborrowVal_of_checkSharedReborrowVal {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : checkSharedReborrowVal Ω v v_k v_f splits = Bool.true) :
    SharedReborrowVal Ω v v_k v_f splits := by
  unfold checkSharedReborrowVal at h
  rcases Bool.or_eq_true_iff.mp h with hasSym | hrest
  · split at hasSym <;> try contradiction
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hasSym
    rcases hasSym with ⟨⟨⟨⟨rfl, hplain⟩, hfresh⟩, hsz⟩, hty⟩
    exact .sym hplain (State.freshSym_of_hasSym_false hfresh) hsz hty
  · cases v with
    | lit l =>
      cases v_k <;> cases v_f <;> cases splits <;> simp at hrest
      rcases hrest with ⟨rfl, rfl⟩; exact .lit l
    | rawPtr bi off τ =>
      cases v_k <;> cases v_f <;> cases splits <;> simp at hrest
      rcases hrest with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact .rawPtr bi off τ
    | borrowShr ℓ τ =>
      cases v_k <;> cases v_f <;> cases splits <;> simp at hrest
      rcases hrest with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact .borrowShr ℓ τ
    | left u τ =>
      cases v_k <;> cases v_f <;> simp at hrest
      rcases hrest with ⟨⟨rfl, rfl⟩, hu⟩
      exact .left τ (sharedReborrowVal_of_checkSharedReborrowVal hu)
    | right u τ =>
      cases v_k <;> cases v_f <;> simp at hrest
      rcases hrest with ⟨⟨rfl, rfl⟩, hu⟩
      exact .right τ (sharedReborrowVal_of_checkSharedReborrowVal hu)
    | pair a b =>
      cases v_k <;> cases v_f <;> simp at hrest
      rcases hrest with ⟨hdisj, k, _, ha, hb⟩
      rw [← List.take_append_drop k splits]
      refine .pair (sharedReborrowVal_of_checkSharedReborrowVal ha)
        (sharedReborrowVal_of_checkSharedReborrowVal hb) ?_
      intro σ
      cases hc : Val.containsSym σ _ with
      | false => exact Or.inl rfl
      | true => exact Or.inr (Val.containsSym_false_of_disjointSym hdisj hc)
    | loanShr ℓ u =>
      simp only [Bool.or_eq_true] at hrest
      rcases hrest with (hk | hf) | hsp
      · cases v_k <;> simp at hk
        rcases hk with ⟨rfl, hu⟩
        exact .loanShr_keep (sharedReborrowVal_of_checkSharedReborrowVal hu)
      · cases v_f <;> simp at hf
        rcases hf with ⟨rfl, hu⟩
        exact .loanShr_fresh (sharedReborrowVal_of_checkSharedReborrowVal hu)
      · cases v_k <;> cases v_f <;> cases splits <;> simp at hsp
        rcases hsp with ⟨⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩, hu⟩
        · exact .loanShr_split_keep (sharedReborrowVal_of_checkSharedReborrowVal hu)
        · exact .loanShr_split_fresh (sharedReborrowVal_of_checkSharedReborrowVal hu)
    | bot _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
      simp at hrest

private theorem RewriteBorrowShrRes.trans {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ Ω₂ : State}
    (h₁ : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (h₂ : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₂ := by
  induction h₂ with
  | refl => exact h₁
  | stepShr _ hlook hupd huniq ih => exact .stepShr ih hlook hupd huniq
  | stepRes _ hlook hupd huniq ih => exact .stepRes ih hlook hupd huniq

private theorem rewriteBorrowShrRes_of_runRewriteBorrowShrRes? {ℓ₀ ℓ₁ : Loan}
    {Ω Ω' : State} {hs : List Hole}
    (h : runRewriteBorrowShrRes? ℓ₀ ℓ₁ Ω hs = some Ω') :
    RewriteBorrowShrRes ℓ₀ ℓ₁ Ω Ω' := by
  induction hs generalizing Ω Ω' with
  | nil => simp only [runRewriteBorrowShrRes?, Option.some.injEq] at h; subst h; exact .refl Ω
  | cons hole hs ih =>
    simp only [runRewriteBorrowShrRes?] at h
    split at h <;> try contradiction
    · rename_i ℓ' τ hlook
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      split at h <;> try contradiction
      rename_i Ω₁ hupd
      exact .trans (.stepShr (.refl Ω) (hcond.1 ▸ hlook) hupd hcond.2) (ih h)
    · rename_i ℓ' τ hlook
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      split at h <;> try contradiction
      rename_i Ω₁ hupd
      exact .trans (.stepRes (.refl Ω) (hcond.1 ▸ hlook) hupd hcond.2) (ih h)

private theorem RewriteBorrowShr.trans {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ Ω₂ : State}
    (h₁ : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (h₂ : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₂ := by
  induction h₂ with
  | refl => exact h₁
  | step _ hlook hupd huniq ih => exact .step ih hlook hupd huniq

private theorem rewriteBorrowShr_of_runRewriteBorrowShr? {ℓ₀ ℓ₁ : Loan}
    {Ω Ω' : State} {hs : List Hole}
    (h : runRewriteBorrowShr? ℓ₀ ℓ₁ Ω hs = some Ω') :
    RewriteBorrowShr ℓ₀ ℓ₁ Ω Ω' := by
  induction hs generalizing Ω Ω' with
  | nil => simp only [runRewriteBorrowShr?, Option.some.injEq] at h; subst h; exact .refl Ω
  | cons hole hs ih =>
    simp only [runRewriteBorrowShr?] at h
    split at h <;> try contradiction
    rename_i ℓ' τ hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    exact .trans (.step (.refl Ω) (hcond.1 ▸ hlook) hupd hcond.2) (ih h)

private theorem rewriteBorrowShrList_of_runRewriteBorrowShrList? {Ω Ω' : State}
    {splits : List (Loan × Loan × List Hole)}
    (h : runRewriteBorrowShrList? Ω splits = some Ω') :
    RewriteBorrowShrList (splits.map (fun (a, b, _) => (a, b))) Ω Ω' := by
  induction splits generalizing Ω Ω' with
  | nil => simp only [runRewriteBorrowShrList?, Option.some.injEq] at h; subst h; exact .nil Ω
  | cons hd tl ih =>
    rcases hd with ⟨a, b, hs⟩
    simp only [runRewriteBorrowShrList?] at h
    split at h <;> try contradiction
    rename_i Ω₁ hrew
    exact .cons (rewriteBorrowShr_of_runRewriteBorrowShr? hrew) (ih h)

private theorem uniqInner_of_checkUniqInnerShr {Ω : State} {h_loan : Hole} {v : Val}
    (h : checkUniqInnerShr Ω h_loan v = Bool.true) :
    ∀ Ω_c, Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' := by
  intro Ω_c hupd ℓ' hmem
  simp only [checkUniqInnerShr, Bool.or_eq_true, List.isEmpty_iff] at h
  rcases h with hemp | hchk
  · rw [hemp] at hmem; cases hmem
  · rw [hupd] at hchk
    have hℓ := List.all_eq_true.mp hchk ℓ' hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hℓ
    exact ⟨State.not_containsLoanShr_of_hasLoanShr_false hℓ.1.1,
      State.not_containsLoanMut_of_hasLoanMut_false hℓ.1.2,
      State.not_containsBorrowMut_of_hasBorrowMut_false hℓ.2⟩

private theorem exists_of_findSome?_eq_some {α β : Type _} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases hfx : f x with
    | some b' =>
      rw [hfx] at h
      cases h
      exact ⟨x, List.mem_cons_self, hfx⟩
    | none =>
      rw [hfx] at h
      obtain ⟨a, ha, hfa⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

private theorem State.containsSym_of_hasSym_true {Ω : State} {σ : SymId}
    (h : Ω.hasSym σ = Bool.true) : Ω.containsSym σ := by
  simp only [State.hasSym, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨⟨id, v⟩, hmem, hsym⟩ | ⟨A, hA, hsym⟩
  · have hget : Ω id = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
    exact Or.inl ⟨id, v, hget, hsym⟩
  · exact Or.inr ⟨A, hA, hsym⟩

private def hasUncancProjITree (A₀ A₁ A_new : RegionAbs) : Bool :=
  A₀.projs.any fun p₀ =>
    match p₀ with
    | .projLoans σ _ _ =>
      A₁.projs.any fun p₁ =>
        match p₁ with
        | .projBorrows σ' _ _ =>
          σ' == σ && (A_new.projs.contains p₀ || A_new.projs.contains p₁)
        | _ => Bool.false
    | _ => Bool.false

private theorem noUncancProj_of_hasUncancProjITree_false {A₀ A₁ A_new : RegionAbs}
    (h : hasUncancProjITree A₀ A₁ A_new = Bool.false) :
    ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
      AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        AbsProj.projLoans σ τ₀ R₀ ∉ A_new.projs ∧
        AbsProj.projBorrows σ τ₁ R₁ ∉ A_new.projs := by
  intro σ τ₀ τ₁ R₀ R₁ h₀ h₁
  have h0f := List.any_eq_false.mp h (.projLoans σ τ₀ R₀) h₀
  dsimp only at h0f
  have h0f' : (A₁.projs.any fun p₁ => match p₁ with
    | .projBorrows σ' _ _ => σ' == σ && (A_new.projs.contains (.projLoans σ τ₀ R₀) || A_new.projs.contains p₁)
    | _ => Bool.false) = Bool.false := Bool.eq_false_iff.mpr h0f
  have h1f := List.any_eq_false.mp h0f' (AbsProj.projBorrows σ τ₁ R₁) h₁
  dsimp only at h1f
  simp only [beq_self_eq_true, Bool.true_and, List.contains_eq_mem,
    Bool.or_eq_true, decide_eq_true_eq, not_or] at h1f
  exact h1f

private theorem mergeAbs_of_cancelMatchingProjsAux {n : Nat} {A₀ A₁ A : RegionAbs}
    {ps₀' ps₁' : List AbsProj}
    (hcancel : cancelMatchingProjsAux n A₀.projs A₁.projs = (ps₀', ps₁'))
    (hmerge : MergeAbs { A₀ with projs := ps₀' } { A₁ with projs := ps₁' } A) :
    MergeAbs A₀ A₁ A := by
  induction n generalizing A₀ A₁ with
  | zero =>
    simp only [cancelMatchingProjsAux, Prod.mk.injEq] at hcancel
    obtain ⟨rfl, rfl⟩ := hcancel
    exact hmerge
  | succ n ih =>
    simp only [cancelMatchingProjsAux] at hcancel
    cases hstep : cancelMatchingProjsStep? A₀.projs A₁.projs with
    | none =>
      rw [hstep] at hcancel
      simp only [Prod.mk.injEq] at hcancel
      obtain ⟨rfl, rfl⟩ := hcancel
      exact hmerge
    | some pair =>
      rw [hstep] at hcancel
      have hih := ih (A₀ := { A₀ with projs := pair.1 }) (A₁ := { A₁ with projs := pair.2 }) hcancel hmerge
      simp only [cancelMatchingProjsStep?] at hstep
      obtain ⟨p₀, _, hp₀_res⟩ := exists_of_findSome?_eq_some hstep
      cases p₀ with
      | projLoans σ τ R =>
        obtain ⟨p₁, _, hp₁_res⟩ := exists_of_findSome?_eq_some hp₀_res
        cases p₁ with
        | projBorrows σ' τ' R' =>
          dsimp only at hp₁_res
          split at hp₁_res <;> try contradiction
          rename_i hcond1
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond1
          rcases hcond1 with ⟨⟨rfl, hmask⟩, hnr⟩
          split at hp₁_res <;> try contradiction
          rename_i hcond2
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond2
          injection hp₁_res with hEq
          subst hEq
          exact .projCancel hcond2.1 hcond2.2 hmask hnr hih
        | _ => simp at hp₁_res
      | _ => simp at hp₀_res

private theorem mergeAbs_of_cancelMatchingProjs {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs { A₀ with projs := (cancelMatchingProjs A₀.projs A₁.projs).1 }
      { A₁ with projs := (cancelMatchingProjs A₀.projs A₁.projs).2 } A) :
    MergeAbs A₀ A₁ A :=
  mergeAbs_of_cancelMatchingProjsAux rfl hmerge

private theorem mergeAbs_of_cancelMatchingMutBorrowsAux
    {Ω_rem : State} {ps₀ ps₁ : List AbsProj} {n : Nat} {A₀ A₁ A : RegionAbs}
    {vs₀' vs₁' : List Val}
    (hcancel : cancelMatchingMutBorrowsAux Ω_rem ps₀ ps₁ n A₀.vals A₁.vals = (vs₀', vs₁'))
    (hmerge : MergeAbs { A₀ with vals := vs₀' } { A₁ with vals := vs₁' } A) :
    MergeAbs A₀ A₁ A := by
  induction n generalizing A₀ A₁ with
  | zero =>
    simp only [cancelMatchingMutBorrowsAux, Prod.mk.injEq] at hcancel
    obtain ⟨rfl, rfl⟩ := hcancel
    exact hmerge
  | succ n ih =>
    simp only [cancelMatchingMutBorrowsAux] at hcancel
    cases hstep : cancelMatchingMutBorrowsStep? Ω_rem ps₀ ps₁ A₀.vals A₁.vals with
    | none =>
      rw [hstep] at hcancel
      simp only [Prod.mk.injEq] at hcancel
      obtain ⟨rfl, rfl⟩ := hcancel
      exact hmerge
    | some pair =>
      rw [hstep] at hcancel
      have hih := ih (A₀ := { A₀ with vals := pair.1 }) (A₁ := { A₁ with vals := pair.2 }) hcancel hmerge
      simp only [cancelMatchingMutBorrowsStep?] at hstep
      obtain ⟨v₀, _, hv₀_res⟩ := exists_of_findSome?_eq_some hstep
      cases v₀ with
      | loanMut ℓ τ =>
        dsimp only at hv₀_res
        split at hv₀_res <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        injection hv₀_res with hEq
        subst hEq
        exact .mutCancel hcond.1.1.1.1.1.1 hcond.1.1.1.1.1.2 hih
      | _ => simp at hv₀_res

private theorem mergeAbs_of_cancelMatchingMutBorrows
    {Ω_rem : State} {ps₀ ps₁ : List AbsProj} {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs
      { A₀ with vals := (cancelMatchingMutBorrows Ω_rem ps₀ ps₁ A₀.vals A₁.vals).1 }
      { A₁ with vals := (cancelMatchingMutBorrows Ω_rem ps₀ ps₁ A₀.vals A₁.vals).2 } A) :
    MergeAbs A₀ A₁ A :=
  mergeAbs_of_cancelMatchingMutBorrowsAux rfl hmerge

private theorem mergeAbs_of_cancelMatchingShrBorrowsAux
    {Ω_rem : State} {n : Nat} {A₀ A₁ A : RegionAbs} {vs₁' : List Val}
    (hcancel : cancelMatchingShrBorrowsAux Ω_rem A₀.vals n A₁.vals = vs₁')
    (hmerge : MergeAbs A₀ { A₁ with vals := vs₁' } A) :
    MergeAbs A₀ A₁ A := by
  induction n generalizing A₁ with
  | zero =>
    simp only [cancelMatchingShrBorrowsAux] at hcancel
    subst hcancel; exact hmerge
  | succ n ih =>
    simp only [cancelMatchingShrBorrowsAux] at hcancel
    cases hstep : cancelMatchingShrBorrowsStep? Ω_rem A₀.vals A₁.vals with
    | none =>
      rw [hstep] at hcancel; subst hcancel; exact hmerge
    | some vs₁'' =>
      rw [hstep] at hcancel
      have hih := ih (A₁ := { A₁ with vals := vs₁'' }) hcancel hmerge
      simp only [cancelMatchingShrBorrowsStep?] at hstep
      obtain ⟨v₁, _, hv₁_res⟩ := exists_of_findSome?_eq_some hstep
      cases v₁ with
      | borrowShr ℓ τ =>
        dsimp only at hv₁_res
        split at hv₁_res <;> try contradiction
        rename_i hcond
        cases hfl : findLoanShrVal? ℓ A₀.vals with
        | none => simp [hfl] at hcond
        | some w =>
          split at hv₁_res <;> try contradiction
          rename_i pre₁ τ' suf₁ hsp
          split at hv₁_res <;> try contradiction
          rename_i hv₁_eq
          injection hv₁_res with hEq; subst hEq
          exact .sharedCancel (mem_loanShr_of_findLoanShrVal? hfl) (beq_iff_eq.mp hv₁_eq) hih
      | _ => simp at hv₁_res

private theorem mergeAbs_of_cancelMatchingShrBorrows
    {Ω_rem : State} {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ { A₁ with vals := cancelMatchingShrBorrows Ω_rem A₀.vals A₁.vals } A) :
    MergeAbs A₀ A₁ A :=
  mergeAbs_of_cancelMatchingShrBorrowsAux rfl hmerge

private theorem mergeAbs_of_applyMultiCancel
    {Ω_rem : State} {A₀ A₁ : RegionAbs} {newAbsId : AbsId}
    (hwaits : A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn)
    (hstatic : ((!A₀.regions.contains staticRegion && !A₁.regions.contains staticRegion) ||
      (A₀.isStatic && A₁.isStatic)) = Bool.true) :
    let res := applyMultiCancel Ω_rem A₀.vals A₁.vals A₀.projs A₁.projs
    MergeAbs A₀ A₁
      { absId := newAbsId
        regions := (A₀.regions ++ A₁.regions).eraseDups
        vals := res.1 ++ res.2.1
        projs := res.2.2.1 ++ res.2.2.2
        waitsOn := dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
          (fun id => id != A₀.absId && id != A₁.absId && id != newAbsId))
        edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
        noPureShr := A₀.noPureShr || A₁.noPureShr } := by
  dsimp only [applyMultiCancel]
  refine mergeAbs_of_cancelMatchingProjs ?_
  refine mergeAbs_of_cancelMatchingMutBorrows (Ω_rem := Ω_rem)
    (ps₀ := (cancelMatchingProjs A₀.projs A₁.projs).1)
    (ps₁ := (cancelMatchingProjs A₀.projs A₁.projs).2) ?_
  refine mergeAbs_of_cancelMatchingShrBorrows (Ω_rem := Ω_rem) ?_
  exact .union _ _ newAbsId hwaits hstatic

private theorem mem_of_cancelMatchingMutBorrowsAux
    {Ω_rem : State} {ps₀ ps₁ : List AbsProj} {n : Nat} {vs₀ vs₁ remV₀ remV₁ : List Val}
    (h : cancelMatchingMutBorrowsAux Ω_rem ps₀ ps₁ n vs₀ vs₁ = (remV₀, remV₁)) :
    (∀ v ∈ remV₀, v ∈ vs₀) ∧ (∀ v ∈ remV₁, v ∈ vs₁) := by
  induction n generalizing vs₀ vs₁ with
  | zero =>
    simp only [cancelMatchingMutBorrowsAux, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ hv => hv, fun _ hv => hv⟩
  | succ n ih =>
    simp only [cancelMatchingMutBorrowsAux] at h
    cases hstep : cancelMatchingMutBorrowsStep? Ω_rem ps₀ ps₁ vs₀ vs₁ with
    | none =>
      rw [hstep] at h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ hv => hv, fun _ hv => hv⟩
    | some pair =>
      rw [hstep] at h
      obtain ⟨ih₀, ih₁⟩ := ih h
      simp only [cancelMatchingMutBorrowsStep?] at hstep
      obtain ⟨v₀, _, hv₀_res⟩ := exists_of_findSome?_eq_some hstep
      cases v₀ with
      | loanMut ℓ τ =>
        dsimp only at hv₀_res
        split at hv₀_res <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        injection hv₀_res with hEq; subst hEq
        refine ⟨fun v hv => ?_, fun v hv => ?_⟩
        · have hm := ih₀ v hv
          rw [hcond.1.1.1.1.1.1]
          rcases List.mem_append.mp hm with hp | hs
          · exact List.mem_append_left _ (List.mem_append_left _ hp)
          · exact List.mem_append_right _ hs
        · have hm := ih₁ v hv
          rw [hcond.1.1.1.1.1.2]
          rcases List.mem_append.mp hm with hp | hs
          · exact List.mem_append_left _ (List.mem_append_left _ hp)
          · exact List.mem_append_right _ hs
      | _ => simp at hv₀_res

private theorem fresh_of_cancelMatchingMutBorrowsAux
    {Ω_rem : State} {ps₀ ps₁ : List AbsProj} {n : Nat} {vs₀ vs₁ remV₀ remV₁ : List Val}
    (h : cancelMatchingMutBorrowsAux Ω_rem ps₀ ps₁ n vs₀ vs₁ = (remV₀, remV₁)) :
    ∀ ℓ, vs₀.any (·.containsLoanMut ℓ) = Bool.true →
      remV₀.any (·.containsLoanMut ℓ) = Bool.false →
      Ω_rem.hasLoan ℓ = Bool.false ∧
      remV₀.any (·.containsLoan ℓ) = Bool.false ∧
      remV₁.any (·.containsLoan ℓ) = Bool.false ∧
      ps₀.any (·.containsLoan ℓ) = Bool.false ∧
      ps₁.any (·.containsLoan ℓ) = Bool.false := by
  induction n generalizing vs₀ vs₁ with
  | zero =>
    simp only [cancelMatchingMutBorrowsAux, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro ℓ h1 h2; rw [h1] at h2; cases h2
  | succ n ih =>
    simp only [cancelMatchingMutBorrowsAux] at h
    cases hstep : cancelMatchingMutBorrowsStep? Ω_rem ps₀ ps₁ vs₀ vs₁ with
    | none =>
      rw [hstep] at h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro ℓ h1 h2; rw [h1] at h2; cases h2
    | some pair =>
      rw [hstep] at h
      intro ℓ hvs₀ hrem₀
      have hstep_copy := hstep
      simp only [cancelMatchingMutBorrowsStep?] at hstep
      obtain ⟨v₀, _, hv₀_res⟩ := exists_of_findSome?_eq_some hstep
      cases v₀ with
      | loanMut ℓ' τ =>
        dsimp only at hv₀_res
        split at hv₀_res <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨hvs₀_eq, hvs₁_eq⟩, hfresh⟩, hnoV₀⟩, hnoV₁⟩, hnoP₀⟩, hnoP₁⟩
        injection hv₀_res with hEq; subst hEq
        cases hpair₀ : (splitAtVal (.loanMut ℓ' τ) vs₀).1 ++ (splitAtVal (.loanMut ℓ' τ) vs₀).2 |>.any (·.containsLoanMut ℓ) with
        | true => exact ih h ℓ hpair₀ hrem₀
        | false =>
          obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hvs₀
          rw [hvs₀_eq] at hw
          simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
          rcases hw with hp | rfl | hs
          · exact absurd hcw (by simp [List.any_eq_false.mp hpair₀ w (List.mem_append_left _ hp)])
          · simp only [Val.containsLoanMut, beq_iff_eq] at hcw; subst hcw
            obtain ⟨hm₀, hm₁⟩ := mem_of_cancelMatchingMutBorrowsAux h
            refine ⟨hfresh, ?_, ?_, hnoP₀, hnoP₁⟩
            · exact List.any_eq_false.mpr fun v hv => List.any_eq_false.mp hnoV₀ v (hm₀ v hv)
            · exact List.any_eq_false.mpr fun v hv => List.any_eq_false.mp hnoV₁ v (hm₁ v hv)
          · exact absurd hcw (by simp [List.any_eq_false.mp hpair₀ w (List.mem_append_right _ hs)])
      | _ => simp at hv₀_res

private theorem any_borrowShrRes_of_cancelMatchingMutBorrowsAux
    {Ω_rem : State} {ps₀ ps₁ : List AbsProj} {n : Nat} {vs₀ vs₁ remV₀ remV₁ : List Val}
    (h : cancelMatchingMutBorrowsAux Ω_rem ps₀ ps₁ n vs₀ vs₁ = (remV₀, remV₁)) :
    ∀ ℓ, vs₁.any (·.containsBorrowShrRes ℓ) = Bool.true →
      remV₁.any (·.containsBorrowShrRes ℓ) = Bool.true := by
  induction n generalizing vs₀ vs₁ with
  | zero =>
    simp only [cancelMatchingMutBorrowsAux, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact fun _ h1 => h1
  | succ n ih =>
    simp only [cancelMatchingMutBorrowsAux] at h
    cases hstep : cancelMatchingMutBorrowsStep? Ω_rem ps₀ ps₁ vs₀ vs₁ with
    | none =>
      rw [hstep] at h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact fun _ h1 => h1
    | some pair =>
      rw [hstep] at h
      intro ℓ hvs₁
      refine ih h ℓ ?_
      simp only [cancelMatchingMutBorrowsStep?] at hstep
      obtain ⟨v₀, _, hv₀_res⟩ := exists_of_findSome?_eq_some hstep
      cases v₀ with
      | loanMut ℓ' τ =>
        dsimp only at hv₀_res
        split at hv₀_res <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        injection hv₀_res with hEq; subst hEq
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hvs₁
        rw [hcond.1.1.1.1.1.2] at hw
        simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
        rcases hw with hp | rfl | hs
        · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hp, hcw⟩
        · simp [Val.containsBorrowShrRes] at hcw
        · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hs, hcw⟩
      | _ => simp at hv₀_res

private theorem mem_of_cancelMatchingShrBorrowsAux
    {Ω_rem : State} {vs₀ : List Val} {n : Nat} {vs₁ remV₁ : List Val}
    (h : cancelMatchingShrBorrowsAux Ω_rem vs₀ n vs₁ = remV₁) :
    ∀ v ∈ remV₁, v ∈ vs₁ := by
  induction n generalizing vs₁ with
  | zero =>
    simp only [cancelMatchingShrBorrowsAux] at h; subst h; exact fun _ hv => hv
  | succ n ih =>
    simp only [cancelMatchingShrBorrowsAux] at h
    cases hstep : cancelMatchingShrBorrowsStep? Ω_rem vs₀ vs₁ with
    | none =>
      rw [hstep] at h; subst h; exact fun _ hv => hv
    | some vs₁' =>
      rw [hstep] at h
      intro v hv
      have hm := ih h v hv
      simp only [cancelMatchingShrBorrowsStep?] at hstep
      obtain ⟨v₁, _, hv₁_res⟩ := exists_of_findSome?_eq_some hstep
      cases v₁ with
      | borrowShr ℓ τ =>
        dsimp only at hv₁_res
        split at hv₁_res <;> try contradiction
        split at hv₁_res <;> try contradiction
        rename_i pre₁ τ' suf₁ _
        split at hv₁_res <;> try contradiction
        rename_i hvs₁_eq
        injection hv₁_res with hEq; subst hEq
        rw [beq_iff_eq.mp hvs₁_eq]
        rcases List.mem_append.mp hm with hp | hs
        · exact List.mem_append_left _ (List.mem_append_left _ hp)
        · exact List.mem_append_right _ hs
      | _ => simp at hv₁_res

private theorem not_hasLoanShr_of_cancelMatchingShrBorrowsAux
    {Ω_rem : State} {vs₀ : List Val} {n : Nat} {vs₁ remV₁ : List Val}
    (h : cancelMatchingShrBorrowsAux Ω_rem vs₀ n vs₁ = remV₁) :
    ∀ ℓ, vs₁.any (·.containsBorrowShrRes ℓ) = Bool.true →
      remV₁.any (·.containsBorrowShrRes ℓ) = Bool.false →
      Ω_rem.hasLoanShr ℓ = Bool.false := by
  induction n generalizing vs₁ with
  | zero =>
    simp only [cancelMatchingShrBorrowsAux] at h; subst h
    intro ℓ h1 h2; rw [h1] at h2; cases h2
  | succ n ih =>
    simp only [cancelMatchingShrBorrowsAux] at h
    cases hstep : cancelMatchingShrBorrowsStep? Ω_rem vs₀ vs₁ with
    | none =>
      rw [hstep] at h; subst h
      intro ℓ h1 h2; rw [h1] at h2; cases h2
    | some vs₁' =>
      rw [hstep] at h
      intro ℓ hvs₁ hrem₁
      simp only [cancelMatchingShrBorrowsStep?] at hstep
      obtain ⟨v₁, _, hv₁_res⟩ := exists_of_findSome?_eq_some hstep
      cases v₁ with
      | borrowShr ℓ' τ =>
        dsimp only at hv₁_res
        split at hv₁_res <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        split at hv₁_res <;> try contradiction
        rename_i pre₁ τ' suf₁ _
        split at hv₁_res <;> try contradiction
        rename_i hvs₁_eq
        injection hv₁_res with hEq; subst hEq
        cases hmid : (pre₁ ++ suf₁).any (·.containsBorrowShrRes ℓ) with
        | true => exact ih h ℓ hmid hrem₁
        | false =>
          obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hvs₁
          rw [beq_iff_eq.mp hvs₁_eq] at hw
          simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
          rcases hw with hp | rfl | hs
          · exact absurd hcw (by simp [List.any_eq_false.mp hmid w (List.mem_append_left _ hp)])
          · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hcw; subst hcw
            exact hcond.2
          · exact absurd hcw (by simp [List.any_eq_false.mp hmid w (List.mem_append_right _ hs)])
      | _ => simp at hv₁_res

private theorem noDupShr_of_applyMultiCancel
    {Ω_rem : State} {vs₀ vs₁ : List Val} {ps₀ ps₁ : List AbsProj}
    {remV₀ remV₁ : List Val} {remP₀ remP₁ : List AbsProj}
    (hmc : applyMultiCancel Ω_rem vs₀ vs₁ ps₀ ps₁ = (remV₀, remV₁, remP₀, remP₁))
    {ℓ : Loan}
    (h1 : vs₁.any (·.containsBorrowShrRes ℓ) = Bool.true)
    (h2 : (remV₀ ++ remV₁).any (·.containsBorrowShrRes ℓ) = Bool.false) :
    ¬ Ω_rem.containsLoanShr ℓ := by
  dsimp only [applyMultiCancel] at hmc
  cases hmut : cancelMatchingMutBorrows Ω_rem (cancelMatchingProjs ps₀ ps₁).1 (cancelMatchingProjs ps₀ ps₁).2 vs₀ vs₁ with
  | mk remV₀' remV₁_mut =>
    rw [hmut] at hmc
    injection hmc with hEq0 hEqRest
    have hEq1 : cancelMatchingShrBorrows Ω_rem remV₀' remV₁_mut = remV₁ := congrArg Prod.fst hEqRest
    have h2' : remV₁.any (·.containsBorrowShrRes ℓ) = Bool.false :=
      List.any_eq_false.mpr fun v hv => List.any_eq_false.mp h2 v (List.mem_append_right _ hv)
    have h1' : remV₁_mut.any (·.containsBorrowShrRes ℓ) = Bool.true :=
      any_borrowShrRes_of_cancelMatchingMutBorrowsAux hmut ℓ h1
    exact State.not_containsLoanShr_of_hasLoanShr_false
      (not_hasLoanShr_of_cancelMatchingShrBorrowsAux hEq1 ℓ h1' h2')

private theorem noDupMut_of_applyMultiCancel
    {Ω_rem : State} {vs₀ vs₁ : List Val} {ps₀ ps₁ : List AbsProj}
    {remV₀ remV₁ : List Val} {remP₀ remP₁ : List AbsProj}
    (hmc : applyMultiCancel Ω_rem vs₀ vs₁ ps₀ ps₁ = (remV₀, remV₁, remP₀, remP₁))
    {ℓ : Loan}
    (h1 : vs₀.any (·.containsLoanMut ℓ) = Bool.true)
    (h2 : (remV₀ ++ remV₁).any (·.containsLoanMut ℓ) = Bool.false) :
    Ω_rem.FreshLoan ℓ ∧
    ((remV₀ ++ remV₁).any (·.containsLoan ℓ) || (remP₀ ++ remP₁).any (·.containsLoan ℓ)) = Bool.false := by
  dsimp only [applyMultiCancel] at hmc
  cases hproj : cancelMatchingProjs ps₀ ps₁ with
  | mk rp₀ rp₁ =>
    rw [hproj] at hmc
    cases hmut : cancelMatchingMutBorrows Ω_rem rp₀ rp₁ vs₀ vs₁ with
    | mk rv₀ rv₁_mut =>
      rw [hmut] at hmc
      simp only [Prod.mk.injEq] at hmc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hmc
      have h2' : rv₀.any (·.containsLoanMut ℓ) = Bool.false :=
        List.any_eq_false.mpr fun v hv => List.any_eq_false.mp h2 v (List.mem_append_left _ hv)
      obtain ⟨hfr, hrv₀, hrv₁_mut, hrp₀, hrp₁⟩ := fresh_of_cancelMatchingMutBorrowsAux hmut ℓ h1 h2'
      refine ⟨State.freshLoan_of_hasLoan_false hfr, ?_⟩
      have hrv₁ : (cancelMatchingShrBorrows Ω_rem rv₀ rv₁_mut).any (·.containsLoan ℓ) = Bool.false :=
        List.any_eq_false.mpr fun v hv =>
          List.any_eq_false.mp hrv₁_mut v (mem_of_cancelMatchingShrBorrowsAux rfl v hv)
      simp only [Bool.or_eq_false_iff, List.any_append]
      exact ⟨⟨hrv₀, hrv₁⟩, ⟨hrp₀, hrp₁⟩⟩

private def anonReaderITree {E : Effect} (u : Unnamed) : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal :=
  fun ρ => match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.panic

private def runStateRelStepPart1ITree? {E : Effect} {R : Type} (Ω : State) :
    StateRelStep → Option (State × ContITreeT E R)
  | .clearVar x τ => clearVarStepITree? Ω x τ
  | .clearVars vars => clearVarsITree? Ω vars
  | .toSym h σ τ =>
    match Ω.lookup h, Ω.update h (.sym σ τ) with
    | some v, some Ω' =>
      if v.isPlainVal && !Ω.hasSym σ && decide (v.sizeof = τ.sizeof) && decide (v.ty = τ) &&
         decide (h.UniqueAbsIn Ω) then
        (holeOrValITree? Ω h v).map fun f_v =>
          (Ω', fun k ρ => (f_v ρ).bind fun dv => k (ρ.setVar (.sym σ) dv))
      else none
    | _, _ => none
  | .toSymWithBorrows h σ τ absId regions =>
    match Ω.lookup h, Ω.update h (.symB σ τ) with
    | some v, some Ω_mid =>
      match toAbsAuto? (absId + 1) [] v with
      | some (As, _) =>
        if v.canMove && v.mutBorrowPayloadsPlain && τ.flatMut && τ.hasBorrows &&
           !h.insideBorrowedValue && !h.insideAbs &&
           !Ω.hasSym σ && !Ω.hasAbsId absId &&
           decide (v.sizeof = τ.sizeof) &&
           decide (EqUpToRegions (stateValTy Ω v) τ) &&
           decide (h.UniqueAbsIn Ω) &&
           τ.noRefInRef && v.hasNoSymB && h.hasLLBCAddr && τ.noRawPtrRegions &&
           !regions.contains staticRegion && !τ.containsRegion staticRegion then
          (holeOrValITree? Ω h v).map fun f_v =>
            (Ω_mid.pushAbs
              { absId := absId
                regions := regions
                vals := As.flatMap RegionAbs.vals
                projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) },
             fun k => synthesizeToAbsWithBorrowsITree σ τ absId v As f_v k regions)
        else none
      | none => none
    | _, _ => none
  | .substSymB σ_new σ_old =>
    if Ω.hasSym σ_old && !Ω.hasSym σ_new && Ω.hasValsSym σ_old then
      some (Ω.substSymBFast σ_new σ_old, fun k ρ =>
        match ρ.getVar (.sym σ_old) with
        | some dv => k (ρ.setVar (.sym σ_new) dv)
        | none => k ρ)
    else none
  | .moveVarToAnon x τ u =>
    match Ω (.var x) with
    | some v =>
      let Ω₁ := Ω.set (.var x) (.bot τ)
      if !v.hasOuterLoan && decide (v.sizeof = τ.sizeof) && (Ω₁ (.unnamed u)).isNone &&
         !v.isBot && decide (EqUpToRegions (stateValTy Ω v) τ) then
        (holeOrValITree? Ω (.id (.var x)) v).map fun f_v =>
          (Ω₁.set (.unnamed u) v, fun k ρ => (f_v ρ).bind fun dv => k (ρ.setVar (.anon u) dv))
      else none
    | none => none
  | .moveHoleToAnon h τ u =>
    match Ω.lookup h, Ω.update h (.bot τ) with
    | some v, some Ω₁ =>
      if !v.hasOuterLoan && !h.insideBorrowedValue && !h.insideAbs &&
         decide (v.sizeof = τ.sizeof) && (Ω₁ (.unnamed u)).isNone &&
         !v.isBot && decide (EqUpToRegions (stateValTy Ω v) τ) then
        (holeOrValITree? Ω h v).map fun f_v =>
          (Ω₁.set (.unnamed u) v, fun k ρ => (f_v ρ).bind fun dv => k (ρ.setVar (.anon u) dv))
      else none
    | _, _ => none
  | .anonToAbs u regions =>
    match Ω (.unnamed u) with
    | some v =>
      withNat Ω.nextAbsId fun nextId =>
      match toAbsITree? regions nextId (anonReaderITree u) v with
      | some (As, _, K) =>
        if As.all (fun A => !Ω.hasAbsId A.absId && A.vals.all Val.noNestedMutSlots) then
          some ((Ω.erase (.unnamed u)).pushAbsList As, K)
        else none
      | none => none
    | none => none
  | .anonMutBorToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ v) =>
      if v.hasNoBorrowsOrBot && v.hasNoLoansOrBorrows && !Ω.hasAbsId absId &&
         !(v.ty.hasBorrows && v.ty.nestedMutShapeOk) && !regions.contains staticRegion then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored v.ty)] }],
          fun k => synthesizeToAbsMutBorrowITree (anonReaderITree u) v [] absId k)
      else none
    | _ => none
  | .anonMutBorMutLoanToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) =>
      if !Ω.hasAbsId absId && !(τ.hasBorrows && τ.nestedMutShapeOk) && !regions.contains staticRegion then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }],
          fun k => synthesizeToAbsMutBorrowITree (anonReaderITree u) (.loanMut ℓ₁ τ)
            [{ absId := absId + 1, regions := [], vals := [.loanMut ℓ₁ τ] }] absId k)
      else none
    | _ => none
  | .anonMutBorShrLoanToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ₀ (.loanShr ℓ₁ v)) =>
      if v.hasNoBorrowsOrBot && !Ω.hasAbsId absId &&
         !(v.ty.hasBorrows && v.ty.nestedMutShapeOk) && v.noNestedMutSlots &&
         !regions.contains staticRegion then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored v.ty), .loanShr ℓ₁ v] }],
          fun k => synthesizeToAbsMutBorrowITree (anonReaderITree u) (.loanShr ℓ₁ v)
            [{ absId := absId + 1, regions := [], vals := [.loanShr ℓ₁ v] }] absId k)
      else none
    | _ => none
  | .anonShrBorToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowShr ℓ τ) =>
      if !Ω.hasAbsId absId && !regions.contains staticRegion then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }],
          unitBackContITree absId)
      else none
    | _ => none
  | _ => none

private def runStateRelStepPart2ITree? {E : Effect} {R : Type} (Ω : State) :
    StateRelStep → Option (State × ContITreeT E R)
  | .reborrowMutBorAbs h ℓ_new absId regions =>
    match Ω.lookup h with
    | some (.borrowMut ℓ₀ v) =>
      match Ω.update h (.borrowMut ℓ_new v) with
      | some Ω₁ =>
        withNat Ω₁.nextUnnamed fun u =>
        if !Ω.hasLoan ℓ_new && (Ω₁ (.unnamed u)).isNone && !Ω₁.hasAbsId absId &&
           decide (h.UniqueAbsIn Ω) && !h.insideSharedValue && !h.insideAbs &&
           !(v.ty.hasBorrows && v.ty.nestedMutShapeOk) && !regions.contains staticRegion then
          (holeOrValITree? Ω h v).map fun f_v =>
            (Ω₁.pushAbs { absId := absId, regions := regions,
                           vals := [.borrowMut ℓ₀ (.ignored v.ty), .loanMut ℓ_new v.ty] },
             fun k => reborrowAbsContITree u ℓ_new v.ty absId f_v k)
        else none
      | none => none
    | _ => none
  | .reborrowMutLoanAbs h ℓ_new absId regions =>
    match Ω.lookup h with
    | some (.loanMut ℓ₀ τ) =>
      match Ω.update h (.loanMut ℓ_new τ) with
      | some Ω₁ =>
        withNat Ω₁.nextUnnamed fun u =>
        if !Ω.hasLoan ℓ_new && (Ω₁ (.unnamed u)).isNone && !Ω₁.hasAbsId absId &&
           !h.insideSharedValue && !h.insideAbs && h.hasLLBCAddr &&
           !(τ.hasBorrows && τ.nestedMutShapeOk) && !regions.contains staticRegion then
          (holeOrValITree? Ω h (.loanMut ℓ₀ τ)).map fun f_v =>
            (Ω₁.pushAbs { absId := absId, regions := regions,
                           vals := [.borrowMut ℓ_new (.ignored τ), .loanMut ℓ₀ τ] },
             fun k => reborrowAbsContITree u ℓ₀ τ absId f_v k)
        else none
      | none => none
    | _ => none
  | .freshMutLoanAbs h ℓ_new absId regions =>
    match Ω.lookup h with
    | some v =>
      match Ω.update h (.loanMut ℓ_new v.ty) with
      | some Ω₁ =>
        withNat Ω₁.nextUnnamed fun u =>
        if v.hasNoLoansOrBorrows && v.hasNoBorrowsOrBot && !Ω.hasLoan ℓ_new &&
           (Ω₁ (.unnamed u)).isNone && !Ω₁.hasAbsId absId &&
           !h.insideSharedValue && !h.insideAbs && h.hasLLBCAddr &&
           !(v.ty.hasBorrows && v.ty.nestedMutShapeOk) && !regions.contains staticRegion then
          (holeOrValITree? Ω h v).map fun f_v =>
            (Ω₁.pushAbs { absId := absId, regions := regions,
                           vals := [.borrowMut ℓ_new (.ignored v.ty)] },
             fun k ρ => (f_v ρ).bind fun dv =>
               k ((ρ.setVar (.anon u) dv).setBack absId (fun _ => .ret [dv])))
        else none
      | none => none
    | _ => none
  | .reborrowSharedLoan h_loan ℓ₁ v_keep v_fresh rewHoles splits absId regions =>
    let splitPairs := splits.map (fun (a, b, _) => (a, b))
    match Ω.lookup h_loan with
    | some (.loanShr ℓ₀ v) =>
      if checkSharedReborrowVal Ω v v_keep v_fresh splitPairs && !Ω.hasLoan ℓ₁ &&
         !Ω.hasAbsId absId && v.allLoansShr.Nodup && checkUniqInnerShr Ω h_loan v &&
         decide (h_loan.UniqueAbsIn Ω) && splitPairs.all (fun p => !Ω.hasLoan p.2) &&
         splitPairs.all (fun p => p.2 != ℓ₁) && (splitPairs.map Prod.snd).Nodup &&
         !regions.contains staticRegion then
        match Ω.update h_loan (.loanShr ℓ₁ v_fresh) with
        | some Ω₁ =>
          if !Ω₁.hasLoanShr ℓ₀ then
            match runRewriteBorrowShrRes? ℓ₀ ℓ₁ Ω₁ rewHoles with
            | some Ω₂ =>
              if rewHoles.isEmpty || Ω₂.hasBorrowShrRes ℓ₀ || !Ω₂.hasLoan ℓ₀ then
                match runRewriteBorrowShrList? Ω₂ splits with
                | some Ω₃ =>
                  (holeOrValITree? Ω h_loan v).map fun f_v =>
                    (Ω₃.pushAbs { absId := absId, regions := regions,
                                   vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] },
                     fun k => bindValSymsITree v_fresh f_v (unitBackContITree absId k))
                | none => none
              else none
            | none => none
          else none
        | none => none
      else none
    | _ => none
  | .reborrowSharedBorrow h_loan ℓ₁ v_keep v_fresh rewHoles splits absId regions =>
    let splitPairs := splits.map (fun (a, b, _) => (a, b))
    match Ω.lookup h_loan with
    | some (.loanShr ℓ₀ v) =>
      if checkSharedReborrowVal Ω v v_keep v_fresh splitPairs && !Ω.hasLoan ℓ₁ &&
         !Ω.hasAbsId absId && v.allLoansShr.Nodup && checkUniqInnerShr Ω h_loan v &&
         decide (h_loan.UniqueAbsIn Ω) && splitPairs.all (fun p => !Ω.hasLoan p.2) &&
         splitPairs.all (fun p => p.2 != ℓ₁) && (splitPairs.map Prod.snd).Nodup &&
         !regions.contains staticRegion then
        match Ω.update h_loan (.loanShr ℓ₀ v_keep) with
        | some Ω₁ =>
          match runRewriteBorrowShr? ℓ₀ ℓ₁ Ω₁ rewHoles with
          | some Ω₂ =>
            match runRewriteBorrowShrList? Ω₂ splits with
            | some Ω_r =>
              (holeOrValITree? Ω h_loan v).map fun f_v =>
                (Ω_r.pushAbs { absId := absId, regions := regions,
                               vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] },
                 fun k => bindValSymsITree v_fresh f_v (unitBackContITree absId k))
            | none => none
          | none => none
        | none => none
      else none
    | _ => none
  | _ => none

private def updateAbsValsList (absId : AbsId) (vals' : List Val) : List RegionAbs → List RegionAbs
  | [] => []
  | ⟨id, regs, vs, ps, ws, edges, nps⟩ :: rest =>
    if id == absId then
      { absId := id, regions := regs, vals := vals', projs := ps, waitsOn := ws,
        edgeOutTys := edges, noPureShr := nps } :: updateAbsValsList absId vals' rest
    else
      { absId := id, regions := regs, vals := vs, projs := ps, waitsOn := ws,
        edgeOutTys := edges, noPureShr := nps } :: updateAbsValsList absId vals' rest

private theorem updateAbsValsList_eq (absId : AbsId) (vals' : List Val) (xs : List RegionAbs) :
    updateAbsValsList absId vals' xs =
      xs.map (fun A => if A.absId == absId then { A with vals := vals' } else A) := by
  induction xs with
  | nil => rfl
  | cons A rest ih =>
    cases A with | mk id regs vs ps ws edges nps =>
    simp only [updateAbsValsList, List.map_cons, ih]
    split <;> rfl

private def updateAbsValsStrict (Ω : State) (absId : AbsId) (vals' : List Val) : State :=
  { Ω with abs := updateAbsValsList absId vals' Ω.abs }

private theorem updateAbsValsStrict_eq (Ω : State) (absId : AbsId) (vals' : List Val) :
    updateAbsValsStrict Ω absId vals' = Ω.updateAbsVals absId vals' := by
  simp [updateAbsValsStrict, State.updateAbsVals, updateAbsValsList_eq]

private def updateAbsProjsList (absId : AbsId) (projs' : List AbsProj) : List RegionAbs → List RegionAbs
  | [] => []
  | ⟨id, regs, vs, ps, ws, edges, nps⟩ :: rest =>
    if id == absId then
      { absId := id, regions := regs, vals := vs, projs := projs', waitsOn := ws,
        edgeOutTys := edges, noPureShr := nps } :: updateAbsProjsList absId projs' rest
    else
      { absId := id, regions := regs, vals := vs, projs := ps, waitsOn := ws,
        edgeOutTys := edges, noPureShr := nps } :: updateAbsProjsList absId projs' rest

private theorem updateAbsProjsList_eq (absId : AbsId) (projs' : List AbsProj) (xs : List RegionAbs) :
    updateAbsProjsList absId projs' xs =
      xs.map (fun A => if A.absId == absId then { A with projs := projs' } else A) := by
  induction xs with
  | nil => rfl
  | cons A rest ih =>
    cases A with | mk id regs vs ps ws edges nps =>
    simp only [updateAbsProjsList, List.map_cons, ih]
    split <;> rfl

private def updateAbsProjsStrict (Ω : State) (absId : AbsId) (projs' : List AbsProj) : State :=
  { Ω with abs := updateAbsProjsList absId projs' Ω.abs }

private theorem updateAbsProjsStrict_eq (Ω : State) (absId : AbsId) (projs' : List AbsProj) :
    updateAbsProjsStrict Ω absId projs' = Ω.updateAbsProjs absId projs' := by
  simp [updateAbsProjsStrict, State.updateAbsProjs, updateAbsProjsList_eq]

private def runAbsUpdateStepStrict? (Ω : State) : StateRelStep → Option State
  | .absEndDupSharedBorrow absId idx h_loan =>
    match Ω.findAbs? absId, Ω.lookup h_loan with
    | some A, some (.loanShr ℓ _) =>
      match A.vals[idx]?, A.vals[idx + 1]? with
      | some (.borrowShr ℓ₁ τ₁), some (.borrowShr ℓ₂ τ₂) =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 2)
        if A.absId == absId && ℓ₁ == ℓ && ℓ₂ == ℓ &&
           A.vals == pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf &&
           decide (Ω.UniqueAbsAt absId) then
          some (updateAbsValsStrict Ω absId (pre ++ [.borrowShr ℓ τ₁] ++ suf))
        else none
      | _, _ => none
    | _, _ => none
  | .absClearValue absId idx =>
    match Ω.findAbs? absId with
    | some A =>
      match A.vals[idx]? with
      | some v =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 1)
        if A.absId == absId && v.hasNoLoansOrBorrows &&
           A.vals == pre ++ [v] ++ suf && decide (Ω.UniqueAbsAt absId) then
          some (updateAbsValsStrict Ω absId (pre ++ suf))
        else none
      | none => none
    | none => none
  | .absClearSymB absId idx =>
    match Ω.findAbs? absId with
    | some A =>
      match A.vals[idx]? with
      | some (.symB σ τ) =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 1)
        if A.absId == absId &&
           A.vals == pre ++ [.symB σ τ] ++ suf && decide (Ω.UniqueAbsAt absId) then
          some (updateAbsValsStrict Ω absId (pre ++ suf))
        else none
      | _ => none
    | none => none
  | .absDeconstructPair absId idx =>
    match Ω.findAbs? absId with
    | some A =>
      match A.vals[idx]? with
      | some (.pair v₀ v₁) =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 1)
        if A.absId == absId && v₀.hasNoBorrows && v₁.hasNoBorrows &&
           A.vals == pre ++ [.pair v₀ v₁] ++ suf && decide (Ω.UniqueAbsAt absId) then
          some (updateAbsValsStrict Ω absId (pre ++ [v₀, v₁] ++ suf))
        else none
      | _ => none
    | none => none
  | .absDeconstructSum absId idx =>
    match Ω.findAbs? absId with
    | some A =>
      match A.vals[idx]? with
      | some (.left v τ) =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 1)
        if A.absId == absId && v.hasNoBorrows &&
           A.vals == pre ++ [.left v τ] ++ suf && decide (Ω.UniqueAbsAt absId) then
          some (updateAbsValsStrict Ω absId (pre ++ [v] ++ suf))
        else none
      | some (.right v τ) =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 1)
        if A.absId == absId && v.hasNoBorrows &&
           A.vals == pre ++ [.right v τ] ++ suf && decide (Ω.UniqueAbsAt absId) then
          some (updateAbsValsStrict Ω absId (pre ++ [v] ++ suf))
        else none
      | _ => none
    | none => none
  | s => runStateRelStep? Ω s

private theorem runAbsUpdateStepStrict?_eq (Ω : State) (s : StateRelStep) :
    runAbsUpdateStepStrict? Ω s = runStateRelStep? Ω s := by
  cases s <;> simp only [runAbsUpdateStepStrict?, runStateRelStep?, updateAbsValsStrict_eq] <;> rfl

private def evalMultiCancelBranch {α : Type _} (Ω_rem : State)
    (vs₀ vs₁ : List Val) (ps₀ ps₁ : List AbsProj)
    (body : List Val → List Val → List AbsProj → List AbsProj → Option α) : Option α :=
  if (cancelMatchingProjsStep? ps₀ ps₁).isNone &&
     (cancelMatchingMutBorrowsStep? Ω_rem ps₀ ps₁ vs₀ vs₁).isNone &&
     (cancelMatchingShrBorrowsStep? Ω_rem vs₀ vs₁).isNone then
    body vs₀ vs₁ ps₀ ps₁
  else
    let (remV₀, remV₁, remP₀, remP₁) := applyMultiCancel Ω_rem vs₀ vs₁ ps₀ ps₁
    body remV₀ remV₁ remP₀ remP₁

private theorem applyMultiCancel_eq_self_of_none {Ω_rem : State}
    {vs₀ vs₁ : List Val} {ps₀ ps₁ : List AbsProj}
    (hP : (cancelMatchingProjsStep? ps₀ ps₁).isNone = Bool.true)
    (hM : (cancelMatchingMutBorrowsStep? Ω_rem ps₀ ps₁ vs₀ vs₁).isNone = Bool.true)
    (hS : (cancelMatchingShrBorrowsStep? Ω_rem vs₀ vs₁).isNone = Bool.true) :
    applyMultiCancel Ω_rem vs₀ vs₁ ps₀ ps₁ = (vs₀, vs₁, ps₀, ps₁) := by
  have hPn : cancelMatchingProjsStep? ps₀ ps₁ = none := Option.isNone_iff_eq_none.mp hP
  have hMn : cancelMatchingMutBorrowsStep? Ω_rem ps₀ ps₁ vs₀ vs₁ = none := Option.isNone_iff_eq_none.mp hM
  have hSn : cancelMatchingShrBorrowsStep? Ω_rem vs₀ vs₁ = none := Option.isNone_iff_eq_none.mp hS
  have hcP : cancelMatchingProjs ps₀ ps₁ = (ps₀, ps₁) := by
    dsimp [cancelMatchingProjs]
    cases ps₀.length <;> simp [cancelMatchingProjsAux, hPn]
  have hcM : cancelMatchingMutBorrows Ω_rem ps₀ ps₁ vs₀ vs₁ = (vs₀, vs₁) := by
    dsimp [cancelMatchingMutBorrows]
    cases vs₀.length <;> simp [cancelMatchingMutBorrowsAux, hMn]
  have hcS : cancelMatchingShrBorrows Ω_rem vs₀ vs₁ = vs₁ := by
    dsimp [cancelMatchingShrBorrows]
    cases vs₁.length <;> simp [cancelMatchingShrBorrowsAux, hSn]
  simp [applyMultiCancel, hcP, hcM, hcS]

private theorem evalMultiCancelBranch_eq_some {α : Type _} {Ω_rem : State}
    {vs₀ vs₁ : List Val} {ps₀ ps₁ : List AbsProj}
    {body : List Val → List Val → List AbsProj → List AbsProj → Option α} {x : α}
    (h : evalMultiCancelBranch Ω_rem vs₀ vs₁ ps₀ ps₁ body = some x) :
    let (remV₀, remV₁, remP₀, remP₁) := applyMultiCancel Ω_rem vs₀ vs₁ ps₀ ps₁
    body remV₀ remV₁ remP₀ remP₁ = some x := by
  unfold evalMultiCancelBranch at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    rw [applyMultiCancel_eq_self_of_none hcond.1.1 hcond.1.2 hcond.2]
    exact h
  · exact h

def runStateRelStepITree? {E : Effect} {R : Type} (Ω : State) (s : StateRelStep) :
    Option (State × ContITreeT E R) :=
  match s with
  | .eraseAnon _ | .eraseAllAnons | .freshSharedLoan _ _ | .absEndSharedLoan _
  | .absEndSharedLoanDrop _ _ | .absEndDupSharedBorrow _ _ _ | .absClearValue _ _
  | .absClearSymB _ _ | .absDeconstructPair _ _ | .absDeconstructSum _ _
  | .absTaintNoPureShr _ | .clearAbs _ | .substLoan _ _
  | .dropStaticMut _ | .dropStaticLoanMut _ _ | .dropStaticShr _ | .botCongr _ _ =>
    (runAbsUpdateStepStrict? Ω s).map (fun Ω' => (Ω', fun k => k))
  | .mergeUnion absId₀ absId₁ newAbsId =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let A_new : RegionAbs :=
        { absId := newAbsId
          regions := (A₀.regions ++ A₁.regions).eraseDups
          vals := A₀.vals ++ A₁.vals
          projs := A₀.projs ++ A₁.projs
          waitsOn := dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
            (fun id => id != absId₀ && id != absId₁ && id != newAbsId))
          edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
          noPureShr := A₀.noPureShr || A₁.noPureShr }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         !A₁.waitsOn.contains absId₀ && !A₀.waitsOn.contains absId₁ &&
         Ω.abs.all (fun C => C.absId == absId₀ || C.absId == absId₁ ||
           (!C.waitsOn.contains absId₀ && !C.waitsOn.contains absId₁)) &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         !Ω_rem.hasAbsId newAbsId &&
         !(A₀.loansMut.any fun ℓ => A₁.containsBorrowMut ℓ && A_new.containsLoanMut ℓ) &&
         !(A₁.loansMut.any fun ℓ => A₀.containsBorrowMut ℓ) &&
         !hasUncancProjITree A₀ A₁ A_new && !hasUncancProjITree A₁ A₀ A_new &&
         !hasUncancShr Ω_rem A₀.vals A₁.vals &&
         A₀.projBorrowsData.all (fun p => A₁.projBorrowsData.all (fun q => p.1 != q.1)) &&
         RegionAbs.uniqProjCancel A₀ A₁ &&
         A₀.waitsOn.isEmpty && A₁.waitsOn.isEmpty &&
         A₀.projs.all (fun p => !p.isPending) && A₁.projs.all (fun p => !p.isPending) &&
         A₀.childOutTys.isEmpty && A₁.childOutTys.isEmpty &&
         mergeStaticCompatBool A₀ A₁ then
        some (Ω_rem.pushAbs A_new, fun k => synthesizeMergeAbsITree A₀ A₁ A_new k)
      else none
    | _, _ => none
  | .mergeMutCancel absId₀ absId₁ newAbsId ℓ τ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let (pre₀, suf₀) := splitAtVal (.loanMut ℓ τ) A₀.vals
      let (pre₁, suf₁) := splitAtVal (.borrowMut ℓ (.ignored τ)) A₁.vals
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      evalMultiCancelBranch Ω_rem (pre₀ ++ suf₀) (pre₁ ++ suf₁) A₀.projs A₁.projs
        fun remV₀ remV₁ remP₀ remP₁ =>
        let A_new : RegionAbs :=
          { absId := newAbsId
            regions := (A₀.regions ++ A₁.regions).eraseDups
            vals := remV₀ ++ remV₁
            projs := remP₀ ++ remP₁
            waitsOn := dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
              (fun id => id != absId₀ && id != absId₁ && id != newAbsId))
            edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
            noPureShr := A₀.noPureShr || A₁.noPureShr }
        if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
           !A₁.waitsOn.contains absId₀ && !A₀.waitsOn.contains absId₁ &&
           Ω.abs.all (fun C => C.absId == absId₀ || C.absId == absId₁ ||
             (!C.waitsOn.contains absId₀ && !C.waitsOn.contains absId₁)) &&
           A₀.vals == pre₀ ++ [.loanMut ℓ τ] ++ suf₀ &&
           A₁.vals == pre₁ ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁ &&
           decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
           !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoan ℓ && !A_new.containsLoan ℓ &&
           !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') &&
           !(A₁.loansMut.any fun ℓ' => A₀.containsBorrowMut ℓ') &&
           !hasUncancProjITree A₀ A₁ A_new && !hasUncancProjITree A₁ A₀ A_new &&
           !hasUncancShr Ω_rem remV₀ remV₁ &&
           A₀.projBorrowsData.all (fun p => A₁.projBorrowsData.all (fun q => p.1 != q.1)) &&
           RegionAbs.uniqProjCancel A₀ A₁ &&
           mergeNoCancelBorrowBool Ω A₀ A₁ A_new && mergeNoCancelLoanBool Ω A₀ A₁ A_new &&
           A₀.waitsOn.isEmpty && A₁.waitsOn.isEmpty &&
           A₀.projs.all (fun p => !p.isPending) && A₁.projs.all (fun p => !p.isPending) &&
           A₀.childOutTys.isEmpty && A₁.childOutTys.isEmpty &&
           mergeStaticCompatBool A₀ A₁ then
          some (Ω_rem.pushAbs A_new, fun k => synthesizeMergeAbsITree A₀ A₁ A_new k)
        else none
    | _, _ => none
  | .mergeShrCancel absId₀ absId₁ newAbsId ℓ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      match findLoanShrVal? ℓ A₀.vals, splitAtBorrowShr ℓ A₁.vals with
      | some _, some (pre₁, τ, suf₁) =>
        let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
        evalMultiCancelBranch Ω_rem A₀.vals (pre₁ ++ suf₁) A₀.projs A₁.projs
          fun remV₀ remV₁ remP₀ remP₁ =>
          let A_new : RegionAbs :=
            { absId := newAbsId
              regions := (A₀.regions ++ A₁.regions).eraseDups
              vals := remV₀ ++ remV₁
              projs := remP₀ ++ remP₁
              waitsOn := dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
                (fun id => id != absId₀ && id != absId₁ && id != newAbsId))
              edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
              noPureShr := A₀.noPureShr || A₁.noPureShr }
          if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
             !A₁.waitsOn.contains absId₀ && !A₀.waitsOn.contains absId₁ &&
             Ω.abs.all (fun C => C.absId == absId₀ || C.absId == absId₁ ||
               (!C.waitsOn.contains absId₀ && !C.waitsOn.contains absId₁)) &&
             A₁.vals == pre₁ ++ [.borrowShr ℓ τ] ++ suf₁ &&
             decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
             !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoanShr ℓ &&
             !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') &&
             !(A₁.loansMut.any fun ℓ' => A₀.containsBorrowMut ℓ') &&
             !hasUncancProjITree A₀ A₁ A_new && !hasUncancProjITree A₁ A₀ A_new &&
             !hasUncancShr Ω_rem remV₀ remV₁ &&
             A₀.projBorrowsData.all (fun p => A₁.projBorrowsData.all (fun q => p.1 != q.1)) &&
             RegionAbs.uniqProjCancel A₀ A₁ &&
             mergeNoCancelBorrowBool Ω A₀ A₁ A_new && mergeNoCancelLoanBool Ω A₀ A₁ A_new &&
             A₀.waitsOn.isEmpty && A₁.waitsOn.isEmpty &&
             A₀.projs.all (fun p => !p.isPending) && A₁.projs.all (fun p => !p.isPending) &&
             A₀.childOutTys.isEmpty && A₁.childOutTys.isEmpty &&
             mergeStaticCompatBool A₀ A₁ then
            some (Ω_rem.pushAbs A_new, fun k => synthesizeMergeAbsITree A₀ A₁ A_new k)
          else none
      | _, _ => none
    | _, _ => none
  | .mergeProjCancel absId₀ absId₁ newAbsId σ τ τ' R R' =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let (pre₀, suf₀) := splitAtAbsProj (.projLoans σ τ R) A₀.projs
      let (pre₁, suf₁) := splitAtAbsProj (.projBorrows σ τ' R') A₁.projs
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      evalMultiCancelBranch Ω_rem A₀.vals A₁.vals (pre₀ ++ suf₀) (pre₁ ++ suf₁)
        fun remV₀ remV₁ remP₀ remP₁ =>
        let A_new : RegionAbs :=
          { absId := newAbsId
            regions := (A₀.regions ++ A₁.regions).eraseDups
            vals := remV₀ ++ remV₁
            projs := remP₀ ++ remP₁
            waitsOn := dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
              (fun id => id != absId₀ && id != absId₁ && id != newAbsId))
            edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
            noPureShr := A₀.noPureShr || A₁.noPureShr }
        if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
           !A₁.waitsOn.contains absId₀ && !A₀.waitsOn.contains absId₁ &&
           Ω.abs.all (fun C => C.absId == absId₀ || C.absId == absId₁ ||
             (!C.waitsOn.contains absId₀ && !C.waitsOn.contains absId₁)) &&
           A₀.projs == pre₀ ++ [.projLoans σ τ R] ++ suf₀ &&
           A₁.projs == pre₁ ++ [.projBorrows σ τ' R'] ++ suf₁ &&
           projMaskMatch τ R τ' R' &&
           τ.noRawPtrRegions &&
           decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
           !Ω_rem.hasAbsId newAbsId &&
           !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') &&
           !(A₁.loansMut.any fun ℓ' => A₀.containsBorrowMut ℓ') &&
           !hasUncancProjITree A₀ A₁ A_new && !hasUncancProjITree A₁ A₀ A_new &&
           !hasUncancShr Ω_rem remV₀ remV₁ &&
           A₀.projBorrowsData.all (fun p => A₁.projBorrowsData.all (fun q => p.1 != q.1)) &&
           RegionAbs.uniqProjCancel A₀ A₁ &&
           mergeNoCancelBorrowBool Ω A₀ A₁ A_new && mergeNoCancelLoanBool Ω A₀ A₁ A_new &&
           A₀.waitsOn.isEmpty && A₁.waitsOn.isEmpty &&
           A₀.projs.all (fun p => !p.isPending) && A₁.projs.all (fun p => !p.isPending) &&
           A₀.childOutTys.isEmpty && A₁.childOutTys.isEmpty &&
           mergeStaticCompatBool A₀ A₁ then
          some (Ω_rem.pushAbs A_new, fun k => synthesizeMergeAbsITree A₀ A₁ A_new k)
        else none
    | _, _ => none
  | .mergeUnionWaits absId₀ absId₁ newAbsId =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let A_new : RegionAbs :=
        { absId := newAbsId
          regions := (A₀.regions ++ A₁.regions).eraseDups
          vals := A₀.vals ++ A₁.vals
          projs := A₀.projs ++ A₁.projs
          waitsOn := dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
            (fun id => id != absId₀ && id != absId₁ && id != newAbsId))
          edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
          noPureShr := A₀.noPureShr || A₁.noPureShr }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         !A₁.waitsOn.contains absId₀ && !A₀.waitsOn.contains absId₁ &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         !Ω_rem.hasAbsId newAbsId &&
         !(A₀.loansMut.any fun ℓ => A₁.containsBorrowMut ℓ && A_new.containsLoanMut ℓ) &&
         !(A₁.loansMut.any fun ℓ => A₀.containsBorrowMut ℓ) &&
         !hasUncancProjITree A₀ A₁ A_new && !hasUncancProjITree A₁ A₀ A_new &&
         !hasUncancShr Ω_rem A₀.vals A₁.vals &&
         A₀.projBorrowsData.all (fun p => A₁.projBorrowsData.all (fun q => p.1 != q.1)) &&
         RegionAbs.uniqProjCancel A₀ A₁ &&
         (Ω.abs.all fun C => (C.absId == absId₀) || (C.absId == absId₁) || !(C.waitsOn.contains absId₀ && C.waitsOn.contains absId₁)) &&
         (A₀.waitsOn.all fun w => !A₁.waitsOn.contains w) &&
         (A₀.pendingProjLoansData.all fun p => A₁.pendingProjLoansData.all fun q => p.1 != q.1) &&
         (A₀.pendingProjBorrowsData.all fun p => A₁.pendingProjBorrowsData.all fun q => p.1 != q.1) &&
         !Ω.waitsReachable absId₀ absId₁ && !Ω.waitsReachable absId₁ absId₀ &&
         mergeStaticCompatBool A₀ A₁ then
        some (((Ω_rem.rewriteWaitsOnAll newAbsId absId₀).rewriteWaitsOnAll newAbsId absId₁).pushAbs A_new,
          fun k => synthesizeMergeAbsWaitsITree Ω A₀ A₁ A_new k)
      else none
    | _, _ => none
  | .mergeMutCancelWaits absId₀ absId₁ newAbsId ℓ τ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let (pre₀, suf₀) := splitAtVal (.loanMut ℓ τ) A₀.vals
      let (pre₁, suf₁) := splitAtVal (.borrowMut ℓ (.ignored τ)) A₁.vals
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      evalMultiCancelBranch Ω_rem (pre₀ ++ suf₀) (pre₁ ++ suf₁) A₀.projs A₁.projs
        fun remV₀ remV₁ remP₀ remP₁ =>
        let A_new : RegionAbs :=
          { absId := newAbsId
            regions := (A₀.regions ++ A₁.regions).eraseDups
            vals := remV₀ ++ remV₁
            projs := remP₀ ++ remP₁
            waitsOn := dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
              (fun id => id != absId₀ && id != absId₁ && id != newAbsId))
            edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
            noPureShr := A₀.noPureShr || A₁.noPureShr }
        if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
           !A₁.waitsOn.contains absId₀ && !A₀.waitsOn.contains absId₁ &&
           A₀.vals == pre₀ ++ [.loanMut ℓ τ] ++ suf₀ &&
           A₁.vals == pre₁ ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁ &&
           decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
           !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoan ℓ && !A_new.containsLoan ℓ &&
           !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') &&
           !(A₁.loansMut.any fun ℓ' => A₀.containsBorrowMut ℓ') &&
           !hasUncancProjITree A₀ A₁ A_new && !hasUncancProjITree A₁ A₀ A_new &&
           !hasUncancShr Ω_rem remV₀ remV₁ &&
           A₀.projBorrowsData.all (fun p => A₁.projBorrowsData.all (fun q => p.1 != q.1)) &&
           RegionAbs.uniqProjCancel A₀ A₁ &&
           (Ω.abs.all fun C => (C.absId == absId₀) || (C.absId == absId₁) || !(C.waitsOn.contains absId₀ && C.waitsOn.contains absId₁)) &&
           (A₀.waitsOn.all fun w => !A₁.waitsOn.contains w) &&
           (A₀.pendingProjLoansData.all fun p => A₁.pendingProjLoansData.all fun q => p.1 != q.1) &&
           (A₀.pendingProjBorrowsData.all fun p => A₁.pendingProjBorrowsData.all fun q => p.1 != q.1) &&
           !Ω.waitsReachable absId₀ absId₁ && !Ω.waitsReachable absId₁ absId₀ &&
           mergeNoCancelBorrowBool Ω A₀ A₁ A_new && mergeNoCancelLoanBool Ω A₀ A₁ A_new &&
           mergeStaticCompatBool A₀ A₁ then
          some (((Ω_rem.rewriteWaitsOnAll newAbsId absId₀).rewriteWaitsOnAll newAbsId absId₁).pushAbs A_new,
            fun k => synthesizeMergeAbsWaitsITree Ω A₀ A₁ A_new k)
        else none
    | _, _ => none
  | .mergeShrCancelWaits absId₀ absId₁ newAbsId ℓ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      match findLoanShrVal? ℓ A₀.vals, splitAtBorrowShr ℓ A₁.vals with
      | some _, some (pre₁, τ, suf₁) =>
        let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
        evalMultiCancelBranch Ω_rem A₀.vals (pre₁ ++ suf₁) A₀.projs A₁.projs
          fun remV₀ remV₁ remP₀ remP₁ =>
          let A_new : RegionAbs :=
            { absId := newAbsId
              regions := (A₀.regions ++ A₁.regions).eraseDups
              vals := remV₀ ++ remV₁
              projs := remP₀ ++ remP₁
              waitsOn := dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
                (fun id => id != absId₀ && id != absId₁ && id != newAbsId))
              edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
              noPureShr := A₀.noPureShr || A₁.noPureShr }
          if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
             !A₁.waitsOn.contains absId₀ && !A₀.waitsOn.contains absId₁ &&
             A₁.vals == pre₁ ++ [.borrowShr ℓ τ] ++ suf₁ &&
             decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
             !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoanShr ℓ &&
             !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') &&
             !(A₁.loansMut.any fun ℓ' => A₀.containsBorrowMut ℓ') &&
             !hasUncancProjITree A₀ A₁ A_new && !hasUncancProjITree A₁ A₀ A_new &&
             !hasUncancShr Ω_rem remV₀ remV₁ &&
             A₀.projBorrowsData.all (fun p => A₁.projBorrowsData.all (fun q => p.1 != q.1)) &&
             RegionAbs.uniqProjCancel A₀ A₁ &&
             (Ω.abs.all fun C => (C.absId == absId₀) || (C.absId == absId₁) || !(C.waitsOn.contains absId₀ && C.waitsOn.contains absId₁)) &&
             (A₀.waitsOn.all fun w => !A₁.waitsOn.contains w) &&
             (A₀.pendingProjLoansData.all fun p => A₁.pendingProjLoansData.all fun q => p.1 != q.1) &&
             (A₀.pendingProjBorrowsData.all fun p => A₁.pendingProjBorrowsData.all fun q => p.1 != q.1) &&
             !Ω.waitsReachable absId₀ absId₁ && !Ω.waitsReachable absId₁ absId₀ &&
             mergeNoCancelBorrowBool Ω A₀ A₁ A_new && mergeNoCancelLoanBool Ω A₀ A₁ A_new &&
             mergeStaticCompatBool A₀ A₁ then
            some (((Ω_rem.rewriteWaitsOnAll newAbsId absId₀).rewriteWaitsOnAll newAbsId absId₁).pushAbs A_new,
              fun k => synthesizeMergeAbsWaitsITree Ω A₀ A₁ A_new k)
          else none
      | _, _ => none
    | _, _ => none
  | .mergeProjCancelWaits absId₀ absId₁ newAbsId σ τ τ' R R' =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let (pre₀, suf₀) := splitAtAbsProj (.projLoans σ τ R) A₀.projs
      let (pre₁, suf₁) := splitAtAbsProj (.projBorrows σ τ' R') A₁.projs
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      evalMultiCancelBranch Ω_rem A₀.vals A₁.vals (pre₀ ++ suf₀) (pre₁ ++ suf₁)
        fun remV₀ remV₁ remP₀ remP₁ =>
        let A_new : RegionAbs :=
          { absId := newAbsId
            regions := (A₀.regions ++ A₁.regions).eraseDups
            vals := remV₀ ++ remV₁
            projs := remP₀ ++ remP₁
            waitsOn := dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
              (fun id => id != absId₀ && id != absId₁ && id != newAbsId))
            edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
            noPureShr := A₀.noPureShr || A₁.noPureShr }
        if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
           !A₁.waitsOn.contains absId₀ && !A₀.waitsOn.contains absId₁ &&
           A₀.projs == pre₀ ++ [.projLoans σ τ R] ++ suf₀ &&
           A₁.projs == pre₁ ++ [.projBorrows σ τ' R'] ++ suf₁ &&
           projMaskMatch τ R τ' R' &&
           τ.noRawPtrRegions &&
           decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
           !Ω_rem.hasAbsId newAbsId &&
           !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') &&
           !(A₁.loansMut.any fun ℓ' => A₀.containsBorrowMut ℓ') &&
           !hasUncancProjITree A₀ A₁ A_new && !hasUncancProjITree A₁ A₀ A_new &&
           !hasUncancShr Ω_rem remV₀ remV₁ &&
           A₀.projBorrowsData.all (fun p => A₁.projBorrowsData.all (fun q => p.1 != q.1)) &&
           RegionAbs.uniqProjCancel A₀ A₁ &&
           (Ω.abs.all fun C => (C.absId == absId₀) || (C.absId == absId₁) || !(C.waitsOn.contains absId₀ && C.waitsOn.contains absId₁)) &&
           (A₀.waitsOn.all fun w => !A₁.waitsOn.contains w) &&
           (A₀.pendingProjLoansData.all fun p => A₁.pendingProjLoansData.all fun q => p.1 != q.1) &&
           (A₀.pendingProjBorrowsData.all fun p => A₁.pendingProjBorrowsData.all fun q => p.1 != q.1) &&
           !Ω.waitsReachable absId₀ absId₁ && !Ω.waitsReachable absId₁ absId₀ &&
           mergeNoCancelBorrowBool Ω A₀ A₁ A_new && mergeNoCancelLoanBool Ω A₀ A₁ A_new &&
           mergeStaticCompatBool A₀ A₁ then
          some (((Ω_rem.rewriteWaitsOnAll newAbsId absId₀).rewriteWaitsOnAll newAbsId absId₁).pushAbs A_new,
            fun k => synthesizeMergeAbsWaitsITree Ω A₀ A₁ A_new k)
        else none
    | _, _ => none
  | .mergeParentChild absId₀ absId₁ newAbsId =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let waits₀ := A₀.waitsOn.erase absId₁
      let A' : RegionAbs :=
        { absId := newAbsId
          regions := (A₀.regions ++ A₁.regions).eraseDups
          vals := A₀.vals ++ A₁.vals
          projs := A₀.projs ++ A₁.projs
          waitsOn := dedupAbsIdsAux [] ((waits₀ ++ A₁.waitsOn).filter
            (fun id => id != absId₀ && id != absId₁ && id != newAbsId))
          edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
          noPureShr := A₀.noPureShr || A₁.noPureShr }
      let A_res : RegionAbs := { A' with edgeOutTys := A₀.edgeOutTys }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         A₀.waitsOn.contains absId₁ && decide A₀.waitsOn.Nodup &&
         A₀.projs.all (fun p => !p.isPending) && A₁.projs.all (fun p => !p.isPending) &&
         !A₁.waitsOn.contains absId₀ &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         !Ω_rem.hasAbsId newAbsId &&
         !(A₀.loansMut.any fun ℓ => A₁.containsBorrowMut ℓ && A'.containsLoanMut ℓ) &&
         !hasUncancProjITree A₀ A₁ A' &&
         A₀.projBorrowsData.all (fun p => A₁.projBorrowsData.all (fun q => p.1 != q.1)) &&
         RegionAbs.uniqProjCancel A₀ A₁ &&
         (Ω.abs.all fun C => C.absId == absId₀ || C.absId == absId₁ || !C.waitsOn.contains absId₁) &&
         (A₀.waitsOn.all fun w => w == absId₁ || !A₁.waitsOn.contains w) &&
         !Ω.waitsReachable absId₁ absId₀ &&
         mergeStaticCompatBool A₀ A₁ then
        some (((Ω_rem.rewriteWaitsOnAll newAbsId absId₀).rewriteWaitsOnAll newAbsId absId₁).pushAbs A_res,
          fun k => synthesizeMergeParentChildITree Ω A₀ A₁ A_res k)
      else none
    | _, _ => none
  | .joinNestedMutBor h ℓ₀ ℓ_pp σ_pp τ_in id_outer id_pipe id_main regions_outer =>
    match Ω.lookup h, Ω.update h (.borrowMut ℓ_pp (.symB σ_pp τ_in)) with
    | some (.borrowMut ℓ' v₀), some Ω_mid =>
      match toAbsAuto? (id_main + 1) [] v₀ with
      | some (As, _) =>
        if ℓ' == ℓ₀ && τ_in.hasBorrows && τ_in.flatMut &&
           !h.insideBorrowedValue && !h.insideAbs &&
           v₀.mutBorrowPayloadsPlain &&
           !Ω.hasLoan ℓ_pp && !Ω.hasSym σ_pp &&
           !Ω_mid.hasAbsId id_outer && !Ω_mid.hasAbsId id_pipe && !Ω_mid.hasAbsId id_main &&
           id_outer != id_pipe && id_outer != id_main && id_pipe != id_main &&
           decide (v₀.sizeof = τ_in.sizeof) &&
           decide (EqUpToRegions (stateValTy Ω v₀) τ_in) &&
           decide (h.UniqueAbsIn Ω) &&
           τ_in.noRefInRef && v₀.hasNoSymB && h.hasLLBCAddr && τ_in.noRawPtrRegions && v₀.canMove &&
           !regions_outer.contains staticRegion && !τ_in.containsRegion staticRegion then
          let A_outer : RegionAbs :=
            { absId := id_outer
              regions := regions_outer
              vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in]
              projs := []
              waitsOn := []
              edgeOutTys := [(id_pipe, [])] }
          let A_pipe : RegionAbs :=
            { absId := id_pipe
              regions := τ_in.distinctRegions
              vals := []
              projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                       τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r])
              waitsOn := [id_outer]
              edgeOutTys := [(id_main, [])] }
          let A_main : RegionAbs :=
            { absId := id_main
              regions := τ_in.distinctRegions
              vals := As.flatMap RegionAbs.vals
              projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r])
              waitsOn := [id_pipe]
              edgeOutTys := [] }
          (holeOrValITree? Ω h v₀).map fun f_v =>
            (((Ω_mid.pushAbs A_outer).pushAbs A_pipe).pushAbs A_main,
              fun k => synthesizeJoinNestedMutBorITree ℓ₀ ℓ_pp σ_pp τ_in id_outer id_pipe id_main
                regions_outer v₀ As f_v k)
        else none
      | none => none
    | _, _ => none
  | .absCommAppend absId n =>
    match Ω.findAbs? absId with
    | some A =>
      let vs₁ := A.vals.take n
      let vs₂ := A.vals.drop n
      if A.absId == absId && A.vals == vs₁ ++ vs₂ && decide (Ω.UniqueAbsAt absId) then
        some (updateAbsValsStrict Ω absId (vs₂ ++ vs₁), fun k => synthesizeAbsPermITree A (vs₂ ++ vs₁) k)
      else none
    | none => none
  | .absPerm absId vals' =>
    match Ω.findAbs? absId with
    | some A =>
      if A.absId == absId && decide (A.vals.Perm vals') && decide (Ω.UniqueAbsAt absId) then
        some (updateAbsValsStrict Ω absId vals', fun k => synthesizeAbsPermITree A vals' k)
      else none
    | none => none
  | .absPermProjs absId projs' =>
    match Ω.findAbs? absId with
    | some A =>
      if A.absId == absId && decide (A.projs.Perm projs') &&
         decide (A.pendingProjLoansData.Nodup ∧ A.pendingProjBorrowsData.Nodup) &&
         decide (Ω.UniqueAbsAt absId) then
        some (updateAbsProjsStrict Ω absId projs', fun k => synthesizeAbsPermProjsITree A projs' k)
      else none
    | none => none
  | .splitProjLoans absId idx σ τ τ₁ τ₂ Rs R₁ R₂ =>
    match Ω.findAbs? absId with
    | some A =>
      let pre := A.projs.take idx
      let suf := A.projs.drop (idx + 1)
      if A.absId == absId &&
         decide (Ω.UniqueAbsAt absId) &&
         (A.projs == pre ++ [.projLoans σ τ Rs] ++ suf) &&
         isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ &&
         τ.noRawPtrRegions &&
         τ.flatMut &&
         !Ω.hasSymBInVals σ &&
         !R₁.isEmpty && !R₂.isEmpty &&
         decide (R₁ ++ R₂).Nodup &&
         ((R₁ ++ R₂).all fun r => Ω.abs.all fun B =>
           (if B.absId == absId then pre ++ suf else B.projs).all fun p =>
             !(p.isProjLoans && (p.symId == σ) && p.regions.contains r)) then
        some (updateAbsProjsStrict Ω absId (pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf),
          fun k => synthesizeSplitProjLoansITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k)
      else none
    | none => none
  | .splitProjBorrows absId idx σ τ τ₁ τ₂ Rs R₁ R₂ =>
    match Ω.findAbs? absId with
    | some A =>
      let pre := A.projs.take idx
      let suf := A.projs.drop (idx + 1)
      if A.absId == absId &&
         decide (Ω.UniqueAbsAt absId) &&
         (A.projs == pre ++ [.projBorrows σ τ Rs] ++ suf) &&
         isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ &&
         τ.noRawPtrRegions &&
         τ.flatMut &&
         !R₁.isEmpty && !R₂.isEmpty &&
         (R₁ != R₂) &&
         ((pre ++ suf).all fun p =>
           !(p.isProjBorrows && (p.symId == σ)) || (p.regions != R₁ && p.regions != R₂)) then
        some (updateAbsProjsStrict Ω absId (pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf),
          fun k => synthesizeSplitProjBorrowsITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k)
      else none
    | none => none
  | .pushEmptyAbs absId regions =>
    if !Ω.hasAbsId absId && (!regions.contains staticRegion || regions == [staticRegion]) then
      some (Ω.pushAbs { absId := absId, regions := regions, vals := [] },
        unitBackContITree absId)
    else none
  | s => (runStateRelStepPart1ITree? Ω s).orElse fun _ => runStateRelStepPart2ITree? Ω s

private theorem stateRelITree_of_runStateRelStepPart1ITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {step : StateRelStep} {K : ContITreeT E R}
    (h : runStateRelStepPart1ITree? Ω step = some (Ω', K)) (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) := by
  cases step with
  | clearVar x τ => exact stateRelITree_of_clearVarStepITree? h k
  | clearVars vars => exact stateRelITree_of_clearVarsITree? h k
  | toSym h_hole σ τ =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i v Ω₁ hlook hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hplain, hfresh⟩, hsz⟩, hty⟩, huniq⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .toSymbolic hlook hplain (State.freshSym_of_hasSym_false hfresh) hupd
      (holeOrValITree_of_holeOrValITree? hf_v) hsz hty huniq
  | toSymWithBorrows h_hole σ τ absId regions =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i v Ω_mid hlook hupd
    split at h <;> try contradiction
    rename_i As nextId' hto
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmove, hmut⟩, hflat⟩, hhb⟩, hnb⟩, hna⟩, hfSym⟩, hfAbs⟩, hsz⟩, hty⟩, huniq⟩, hnoRef⟩, hnoSymB⟩, haddr⟩, hnr⟩, hnsr⟩, hnst⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .toSymbolicWithBorrows hlook hmove hmut hflat hhb hnb hna
      (State.freshSym_of_hasSym_false hfSym) (State.freshAbsId_of_hasAbsId_false hfAbs) hupd
      (toAbsAuto?_spec hto).1 (holeOrValITree_of_holeOrValITree? hf_v) hsz hty huniq hnoRef hnoSymB haddr hnr hnsr hnst
  | substSymB σ_new σ_old =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    rw [State.substSymBFast_eq_substSymB]
    exact .substSymB (by simp [State.containsSym_of_hasSym_true hcond.1.1])
      (State.freshSym_of_hasSym_false hcond.1.2) hcond.2
  | moveVarToAnon x τ u =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hnoOut, hsz⟩, hfresh⟩, hnotBot⟩, hty⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .moveValue (h := .id (.var x)) hlook hnoOut rfl rfl rfl
      (Option.isNone_iff_eq_none.mp hfresh) (holeOrValITree_of_holeOrValITree? hf_v) hsz hnotBot hty
  | moveHoleToAnon h_hole τ u =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i v Ω₁ hlook hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨hnoOut, hnotBor⟩, hnotAbs⟩, hsz⟩, hfresh⟩, hnotBot⟩, hty⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .moveValue hlook hnoOut hnotBor hnotAbs hupd
      (Option.isNone_iff_eq_none.mp hfresh) (holeOrValITree_of_holeOrValITree? hf_v) hsz hnotBot hty
  | anonToAbs u regions =>
    simp only [runStateRelStepPart1ITree?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i As nextId' K' hto
    split at h <;> try contradiction
    rename_i hall
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    refine .toAbs hlook (toAbsITree_of_toAbsITree? hto k) (toAbsITree_of_toAbsITree? hto k).nodup_absId ?_ ?_
    · intro A hA
      have hfa := List.all_eq_true.mp hall A hA
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfa
      exact State.freshAbsId_of_hasAbsId_false hfa.1
    · intro A hA
      have hfa := List.all_eq_true.mp hall A hA
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfa
      exact hfa.2
  | anonMutBorToAbs u absId regions =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hnbb, hnlb⟩, hf⟩, hnon⟩, hnsr⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .toAbs hlook
      (.mutBorrow absId regions hnbb (.empty hnlb) (by simp) v.sizeof_ty.symm rfl hnsr)
      (by simp) (fun A hA => by simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hf)
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; simp [Val.noNestedMutSlots, Val.ty, hnon])
  | anonMutBorMutLoanToAbs u absId regions =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ ℓ₁ τ hlook
    split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨hf, hnon⟩, hnsr⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .toAbs hlook
      (.mutBorrow absId regions rfl (.mutLoan (absId + 1) [] ℓ₁ τ) (by simp) rfl rfl hnsr)
      (by simp) (fun A hA => by simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hf)
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; simp [Val.noNestedMutSlots, Val.ty, hnon])
  | anonMutBorShrLoanToAbs u absId regions =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ ℓ₁ v hlook
    split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hnbb, hf⟩, hnon⟩, hnv⟩, hnsr⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .toAbs hlook
      (.mutBorrow (v := .loanShr ℓ₁ v) absId regions hnbb (.sharedLoan (absId + 1) [] ℓ₁ v)
        (by simp) v.sizeof_ty.symm rfl hnsr)
      (by simp) (fun A hA => by simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hf)
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; simp [Val.noNestedMutSlots, Val.ty, hnon, hnv])
  | anonShrBorToAbs u absId regions =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ τ hlook
    split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨hf, hnsr⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .toAbs hlook (.sharedBorrow absId regions ℓ τ hnsr) (by simp)
      (fun A hA => by simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hf)
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; simp [Val.noNestedMutSlots])
  | _ => simp [runStateRelStepPart1ITree?] at h

private theorem stateRelITree_of_runStateRelStepPart2ITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {step : StateRelStep} {K : ContITreeT E R}
    (h : runStateRelStepPart2ITree? Ω step = some (Ω', K)) (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) := by
  cases step with
  | reborrowMutBorAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStepPart2ITree?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i ℓ₀ v hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hfL, hfA⟩, hfAbs⟩, huniq⟩, hns⟩, hna⟩, hnon⟩, hnsr⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .le_reborrow_mutBorrow_abs hlook (State.freshLoan_of_hasLoan_false hfL) hupd
      (Option.isNone_iff_eq_none.mp hfA) (State.freshAbsId_of_hasAbsId_false hfAbs)
      (holeOrValITree_of_holeOrValITree? hf_v) v.sizeof_ty.symm huniq
      (eqUpToRegions_stateValTy_of_ty_eq Ω rfl) hns hna hnon hnsr
  | reborrowMutLoanAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStepPart2ITree?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i ℓ₀ τ hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hfL, hfA⟩, hfAbs⟩, hns⟩, hna⟩, haddr⟩, hnon⟩, hnsr⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .le_reborrow_mutLoan_abs hlook (State.freshLoan_of_hasLoan_false hfL) hupd
      (Option.isNone_iff_eq_none.mp hfA) (State.freshAbsId_of_hasAbsId_false hfAbs)
      (holeOrValITree_of_holeOrValITree? hf_v) hns hna haddr hnon hnsr
  | freshMutLoanAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStepPart2ITree?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnlb, hnbb⟩, hfL⟩, hfA⟩, hfAbs⟩, hns⟩, hna⟩, haddr⟩, hnon⟩, hnsr⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .le_fresh_mutLoan_abs hlook hnlb hnbb (State.freshLoan_of_hasLoan_false hfL) hupd
      (Option.isNone_iff_eq_none.mp hfA) (State.freshAbsId_of_hasAbsId_false hfAbs)
      (holeOrValITree_of_holeOrValITree? hf_v) v.sizeof_ty.symm
      (eqUpToRegions_stateValTy_of_ty_eq Ω rfl) rfl hns hna haddr hnon hnsr
  | reborrowSharedLoan h_loan ℓ₁ v_keep v_fresh rewHoles splits absId regions =>
    simp only [runStateRelStepPart2ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hfL⟩, hfAbs⟩, hnd⟩, hui⟩, hu⟩, hfs⟩, hnes⟩, hnds⟩, hnsr⟩
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hnoLS
    simp only [Bool.not_eq_true'] at hnoLS
    split at h <;> try contradiction
    rename_i Ω₂ hrew
    split at h <;> try contradiction
    rename_i hnoMut
    split at h <;> try contradiction
    rename_i Ω₃ hrewSp
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    have hnoMut' : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by
      simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hnoMut
      rcases hnoMut with (rfl | hb) | hnl
      · simp [runRewriteBorrowShrRes?] at hrew; exact Or.inl hrew
      · exact Or.inr fun hc => absurd (State.containsBorrowShrRes_of_hasBorrowShrRes_true hb) hc
      · exact Or.inr fun _ => State.freshLoan_of_hasLoan_false hnl
    exact .reborrowSharedLoan hlook (sharedReborrowVal_of_checkSharedReborrowVal hp)
      (State.freshLoan_of_hasLoan_false hfL) (State.freshAbsId_of_hasAbsId_false hfAbs)
      hupd (State.not_containsLoanShr_of_hasLoanShr_false hnoLS)
      (rewriteBorrowShrRes_of_runRewriteBorrowShrRes? hrew) (holeOrValITree_of_holeOrValITree? hf_v)
      hnoMut' hnd (uniqInner_of_checkUniqInnerShr hui) hu
      (fun p hp => State.freshLoan_of_hasLoan_false (by have t := List.all_eq_true.mp hfs p hp; simpa using t))
      (fun p hp => bne_iff_ne.mp (List.all_eq_true.mp hnes p hp))
      hnds (rewriteBorrowShrList_of_runRewriteBorrowShrList? hrewSp) hnsr
  | reborrowSharedBorrow h_loan ℓ₁ v_keep v_fresh rewHoles splits absId regions =>
    simp only [runStateRelStepPart2ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hfL⟩, hfAbs⟩, hnd⟩, hui⟩, hu⟩, hfs⟩, hnes⟩, hnds⟩, hnsr⟩
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i Ω₂ hrew
    split at h <;> try contradiction
    rename_i Ω_r hrewSp
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .reborrowSharedBorrow hlook (sharedReborrowVal_of_checkSharedReborrowVal hp)
      (State.freshLoan_of_hasLoan_false hfL) (State.freshAbsId_of_hasAbsId_false hfAbs)
      hupd (rewriteBorrowShr_of_runRewriteBorrowShr? hrew) (holeOrValITree_of_holeOrValITree? hf_v)
      hnd (uniqInner_of_checkUniqInnerShr hui) hu
      (fun p hp => State.freshLoan_of_hasLoan_false (by have t := List.all_eq_true.mp hfs p hp; simpa using t))
      (fun p hp => bne_iff_ne.mp (List.all_eq_true.mp hnes p hp))
      hnds (rewriteBorrowShrList_of_runRewriteBorrowShrList? hrewSp) hnsr
  | _ => simp [runStateRelStepPart2ITree?] at h

private theorem findStaticLoanMut?_spec {Ω : State} {ℓ : Loan} {A : RegionAbs} {τ : Ty}
    (h : findStaticLoanMut? Ω ℓ = some (A, τ)) :
    A ∈ Ω.abs ∧ A.isStatic = Bool.true ∧ .loanMut ℓ τ ∈ A.vals ∧
    τ.hasBorrows = Bool.false ∧ τ.noRawPtrRegions = Bool.true := by
  obtain ⟨A', hA', hres⟩ := exists_of_findSome?_eq_some h
  split at hres <;> try contradiction
  rename_i hst
  obtain ⟨w, hw, hwres⟩ := exists_of_findSome?_eq_some hres
  cases w <;> try contradiction
  rename_i ℓ' τ'
  dsimp only at hwres
  split at hwres <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
  injection hwres with hEq; rcases hEq with ⟨rfl, rfl⟩
  rw [hcond.1.1] at hw
  exact ⟨hA', hst, hw, hcond.1.2, hcond.2⟩

private theorem stateRelITree_of_noopStep {E : Effect} {R : Type}
    {Ω Ω' : State} {step : StateRelStep}
    (h : runStateRelStep? Ω step = some Ω') (k : ContITree E R)
    (hnoop : (match step with
      | .eraseAnon _ | .eraseAllAnons | .freshSharedLoan _ _ | .absEndSharedLoan _
      | .absEndSharedLoanDrop _ _ | .absEndDupSharedBorrow _ _ _ | .absClearValue _ _
      | .absClearSymB _ _ | .absDeconstructPair _ _ | .absDeconstructSum _ _
      | .absTaintNoPureShr _ | .clearAbs _ | .substLoan _ _
      | .dropStaticMut _ | .dropStaticLoanMut _ _ | .dropStaticShr _ | .botCongr _ _ => True
      | _ => False)) :
    StateRelITree Ω Ω' k k := by
  cases step with
  | eraseAnon u => exact stateRelITree_of_eraseAnonStep? h k
  | eraseAllAnons => exact stateRelITree_of_eraseAnons? h k
  | freshSharedLoan h_hole ℓ =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hnl, hfL⟩, hu⟩, hns⟩, hcan⟩, hniS⟩, hniA⟩, haddr⟩
    exact .freshSharedLoan hlook (State.freshLoan_of_hasLoan_false hfL) h
      (fun _ _ hEq => by subst hEq; simp [Val.isLoanShr] at hnl) hu
      (fun _ hEq => by subst hEq; simp [Hole.isStepLoanShr] at hns) hcan hniS hniA haddr
  | absEndSharedLoan h_hole =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hf
    simp only [Bool.not_eq_true'] at hf
    injection h with hEq; subst hEq
    exact .absEndSharedLoan hcond.1.1.1.1 hlook
      (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hcond.1.1.1.2)
      hupd (State.freshLoan_of_hasLoan_false hf) hcond.1.2 hcond.1.1.2
      (fun hst => by simpa [hst] using hcond.2)
  | absEndSharedLoanDrop absId idx =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i ℓ v _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, hnb⟩, hdrop⟩, hvals⟩, hfl⟩, hu⟩, hall⟩
    injection h with hEq; subst hEq
    exact .absEndSharedLoanDrop hA hvals
      (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hnb)
      hdrop (State.freshLoan_of_hasLoan_false hfl) hu
      (fun ℓ' hℓ' => State.containsLoanShr_of_hasLoanShr_true
        (Val.allBorrowShrRes_eq_true_iff.mp hall ℓ' hℓ'))
  | absEndDupSharedBorrow absId idx h_loan =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A ℓ v_l hA hlook
    split at h <;> try contradiction
    rename_i ℓ₁ τ₁ ℓ₂ τ₂ _ _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨rfl, _⟩, _⟩, hv⟩, hu⟩
    injection h with hEq; subst hEq
    exact .absEndDupSharedBorrow hA hv ⟨h_loan, v_l, hlook⟩ hu
  | absClearValue absId idx =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i v _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨rfl, hpl⟩, hv⟩, hu⟩
    injection h with hEq; subst hEq
    exact .absClearValue hA hpl hv hu
  | absClearSymB absId idx =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i σ τ _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨rfl, hv⟩, hu⟩
    injection h with hEq; subst hEq
    exact .absClearSymB hA hv hu
  | absTaintNoPureShr absId =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem] at hcond
    rcases hcond with ⟨⟨⟨⟨rfl, hfalse⟩, hu⟩, hnoPure⟩, hnotSt⟩
    injection h with hEq; subst hEq
    refine .absTaintNoPureShr hA hfalse hu (fun C hC hmem => ?_) hnotSt
    rcases hnoPure C hC with hnot | hpure
    · exact absurd (decide_eq_true hmem) (by simp [hnot])
    · exact hpure
  | absDeconstructPair absId idx =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i v₀ v₁ _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨rfl, hp₀⟩, hp₁⟩, hv⟩, hu⟩
    injection h with hEq; subst hEq
    exact .absDeconstructPair hA hv hp₀ hp₁ hu
  | absDeconstructSum absId idx =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    · rename_i v τ _
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨rfl, hp⟩, hv⟩, hu⟩
      injection h with hEq; subst hEq
      exact .absDeconstructSum hA (Or.inl rfl) hv hp hu
    · rename_i v τ _
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨rfl, hp⟩, hv⟩, hu⟩
      injection h with hEq; subst hEq
      exact .absDeconstructSum hA (Or.inr rfl) hv hp hu
  | clearAbs absId =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.isEmpty_iff] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨rfl, hv⟩, hp⟩, hwaits⟩, hnoWait⟩, hu⟩
    injection h with hEq; subst hEq
    refine .clearAbs hA ⟨hv, hp⟩ hwaits ?_ hu
    intro C hC hmem
    have hC' := List.all_eq_true.mp hnoWait C hC
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hC'
    exact hC' hmem
  | substLoan ℓ_new ℓ_old =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h with hEq; subst hEq
    rw [State.substLoanFast_eq_substLoan]
    exact .substLoan (State.freshLoan_of_hasLoan_false hcond.1)
      (State.validSubstLoan_of_validSubstLoanAnyBool hcond.2)
  | dropStaticMut h_bor =>
    simp only [runStateRelStep?, reorgDropStaticMut?] at h
    split at h <;> try contradiction
    rename_i ℓ v_plain hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at hcond
    rcases hcond with ⟨⟨⟨hnb, hna⟩, hpl⟩, ⟨A, τ⟩, hfind⟩
    obtain ⟨hA, hst, hloan, hnoBor, hnr⟩ := findStaticLoanMut?_spec hfind
    exact .dropStaticMut hlook hnb hna hpl hA hst hloan hnoBor hnr h
  | dropStaticLoanMut absId idx =>
    simp only [runStateRelStep?, dropStaticLoanMut?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i ℓ τ _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨rfl, hst⟩, hv⟩, hnb⟩, hfl⟩, hu⟩
    injection h with hEq; subst hEq
    exact .dropStaticLoanMut hA hst hv
      (State.not_containsBorrowMut_of_hasBorrowMut_false hnb)
      (State.freshLoan_of_hasLoan_false hfl) hu
  | dropStaticShr h_hole =>
    simp only [runStateRelStep?, dropStaticShr?] at h
    split at h <;> try contradiction
    rename_i ℓ_s τ hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at hcond
    rcases hcond with ⟨⟨hnb, hna⟩, A, hfind⟩
    obtain ⟨hA, hst, hloan⟩ := findStaticLoanShrAbs?_spec hfind
    exact .dropStaticShr hlook hnb hna hA hst hloan h
  | botCongr h_hole τ₂ =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i τ₁ Ω₁ hlook hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    injection h with hEq; subst hEq
    exact .botCongr hlook hupd hcond.1.1 hcond.1.2 (fun hin => by simpa [hin] using hcond.2)
  | _ => cases hnoop

private theorem waits_pair_of_not_contains {A₀ A₁ : RegionAbs}
    (h : ((!A₁.waitsOn.contains A₀.absId) && (!A₀.waitsOn.contains A₁.absId)) = Bool.true) :
    A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  exact h

private theorem noWaiter_of_absAll {Ω : State} {absId₀ absId₁ : AbsId}
    (h : (Ω.abs.all (fun C => C.absId == absId₀ || C.absId == absId₁ ||
      (!C.waitsOn.contains absId₀ && !C.waitsOn.contains absId₁))) = Bool.true) :
    ∀ C ∈ Ω.abs, C.absId ≠ absId₀ → C.absId ≠ absId₁ →
      absId₀ ∉ C.waitsOn ∧ absId₁ ∉ C.waitsOn := by
  intro C hC hne₀ hne₁
  have hC' := List.all_eq_true.mp h C hC
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    hne₀, hne₁, false_or, List.contains_eq_mem, decide_eq_false_iff_not] at hC'
  exact hC'

private theorem noCancelBorrow_of_vals_append {Ω : State} {A₀ A₁ A_new : RegionAbs}
    (hvals : A_new.vals = A₀.vals ++ A₁.vals) :
    ∀ ℓ τ R, (∃ C ∈ Ω.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
        Val.borrowMut ℓ (.ignored τ) ∈ A_new.vals := by
  rintro ℓ τ R _ (hm | hm) <;> rw [hvals]
  · exact List.mem_append_left _ hm
  · exact List.mem_append_right _ hm

private theorem noCancelLoan_of_vals_append {Ω : State} {A₀ A₁ A_new : RegionAbs}
    (hvals : A_new.vals = A₀.vals ++ A₁.vals) :
    ∀ ℓ τ R, (∃ C ∈ Ω.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
        A_new.containsLoanMut ℓ = Bool.true := by
  rintro ℓ τ R _ (hl | hl) <;>
    obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp hl <;>
    refine List.any_eq_true.mpr ⟨w, ?_, hc⟩ <;> rw [hvals]
  · exact List.mem_append_left _ hw
  · exact List.mem_append_right _ hw

private theorem noCancelBorrow_sharedCancel {Ω : State} {A₀ A₁ A_new : RegionAbs}
    {pre₁ suf₁ : List Val} {ℓ₀ : Loan} {τ₀ : Ty}
    (hv₁ : A₁.vals = pre₁ ++ [.borrowShr ℓ₀ τ₀] ++ suf₁)
    (hvals : A_new.vals = A₀.vals ++ (pre₁ ++ suf₁)) :
    ∀ ℓ τ R, (∃ C ∈ Ω.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
        Val.borrowMut ℓ (.ignored τ) ∈ A_new.vals := by
  rintro ℓ τ R _ (hm | hm) <;> rw [hvals]
  · exact List.mem_append_left _ hm
  · rw [hv₁] at hm
    simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hm
    rcases hm with hp | hmid | hs
    · exact List.mem_append_right _ (List.mem_append_left _ hp)
    · cases hmid
    · exact List.mem_append_right _ (List.mem_append_right _ hs)

private theorem noCancelLoan_sharedCancel {Ω : State} {A₀ A₁ A_new : RegionAbs}
    {pre₁ suf₁ : List Val} {ℓ₀ : Loan} {τ₀ : Ty}
    (hv₁ : A₁.vals = pre₁ ++ [.borrowShr ℓ₀ τ₀] ++ suf₁)
    (hvals : A_new.vals = A₀.vals ++ (pre₁ ++ suf₁)) :
    ∀ ℓ τ R, (∃ C ∈ Ω.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
        A_new.containsLoanMut ℓ = Bool.true := by
  rintro ℓ τ R _ (hl | hl) <;>
    obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp hl
  · exact List.any_eq_true.mpr ⟨w, by rw [hvals]; exact List.mem_append_left _ hw, hc⟩
  · rw [hv₁] at hw
    simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
    rcases hw with hp | rfl | hs
    · exact List.any_eq_true.mpr ⟨w, by rw [hvals]; exact List.mem_append_right _ (List.mem_append_left _ hp), hc⟩
    · simp [Val.containsLoanMut] at hc
    · exact List.any_eq_true.mpr ⟨w, by rw [hvals]; exact List.mem_append_right _ (List.mem_append_right _ hs), hc⟩

theorem stateRelITree_of_runStateRelStepITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {step : StateRelStep} {K : ContITreeT E R}
    (h : runStateRelStepITree? Ω step = some (Ω', K)) (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) := by
  cases step with
  | mergeUnion absId₀ absId₁ newAbsId =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
      List.isEmpty_iff] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hw₁⟩, hw₀⟩, hnoW⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnoUnc⟩, _hnoUncRev⟩, hnoProj⟩, _hnoProjRev⟩, _hnoShr⟩, hdisj⟩, huniqPC⟩, hwe₀⟩, hwe₁⟩, hnp₀⟩, hnp₁⟩, hce₀⟩, hce₁⟩, hst⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have hwPair : A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn :=
      ⟨by simpa [List.contains_eq_mem] using hw₁, by simpa [List.contains_eq_mem] using hw₀⟩
    have hmerge := MergeAbs.union A₀ A₁ newAbsId hwPair (mergeStaticCompat_of_bool hst)
    refine .mergeAbs hA₀ hA₁ hne (.mk hmerge) hu₀ hu₁
      (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_
      (noUncancMut_of_loansMut_any_false hnoUnc)
      (noUncancProj_of_hasUncancProjITree_false hnoProj)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisj)
      huniqPC (noWaiter_of_absAll hnoW)
      (noCancelBorrow_of_vals_append rfl) (noCancelLoan_of_vals_append rfl)
      hwe₀ hwe₁
      (fun p hp => by simpa using List.all_eq_true.mp hnp₀ p hp)
      (fun p hp => by simpa using List.all_eq_true.mp hnp₁ p hp)
      hce₀ hce₁
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁
      exact absurd hc (by simp [List.any_eq_false.mp h₂ w (List.mem_append_right _ hw)])
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁
      exact absurd hc (by simp [List.any_eq_false.mp h₂ w (List.mem_append_left _ hw)])
  | mergeMutCancel absId₀ absId₁ newAbsId ℓ τ =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    replace h := evalMultiCancelBranch_eq_some h
    dsimp only at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
      List.isEmpty_iff] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hw₁⟩, hw₀⟩, hnoW⟩, hv₀⟩, hv₁⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnlR⟩, hnlA⟩, hnoUnc⟩, _hnoUncRev⟩, hnoProj⟩, _hnoProjRev⟩, _hnoShr⟩, hdisj⟩, huniqPC⟩, hncb⟩, hncl⟩, hwe₀⟩, hwe₁⟩, hnp₀⟩, hnp₁⟩, hce₀⟩, hce₁⟩, hst⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have hwPair : A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn :=
      ⟨by simpa [List.contains_eq_mem] using hw₁, by simpa [List.contains_eq_mem] using hw₀⟩
    refine .mergeAbs hA₀ hA₁ hne
      (.mk (.mutCancel hv₀ hv₁
        (mergeAbs_of_applyMultiCancel (Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId) (newAbsId := newAbsId) hwPair (mergeStaticCompat_of_bool hst))))
      hu₀ hu₁
      (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_
      (noUncancMut_of_loansMut_any_false hnoUnc)
      (noUncancProj_of_hasUncancProjITree_false hnoProj)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisj)
      huniqPC (noWaiter_of_absAll hnoW)
      (mergeNoCancelBorrow_of_bool hncb) (mergeNoCancelLoan_of_bool hncl)
      hwe₀ hwe₁
      (fun p hp => by simpa using List.all_eq_true.mp hnp₀ p hp)
      (fun p hp => by simpa using List.all_eq_true.mp hnp₁ p hp)
      hce₀ hce₁
    · intro ℓ' h₁ h₂
      have h1' : ((splitAtVal (.borrowMut ℓ (.ignored τ)) A₁.vals).1 ++
          (splitAtVal (.borrowMut ℓ (.ignored τ)) A₁.vals).2).any (·.containsBorrowShrRes ℓ') = Bool.true := by
        obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁; rw [hv₁] at hw
        simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
        rcases hw with hp | rfl | hs
        · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hp, hc⟩
        · simp [Val.containsBorrowShrRes] at hc
        · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hs, hc⟩
      exact noDupShr_of_applyMultiCancel rfl h1' h₂
    · intro ℓ' h₁ h₂
      by_cases heq : ℓ' = ℓ
      · subst heq; exact ⟨State.freshLoan_of_hasLoan_false hnlR, hnlA⟩
      · have h1' : ((splitAtVal (.loanMut ℓ τ) A₀.vals).1 ++
            (splitAtVal (.loanMut ℓ τ) A₀.vals).2).any (·.containsLoanMut ℓ') = Bool.true := by
          obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁; rw [hv₀] at hw
          simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
          rcases hw with hp | rfl | hs
          · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hp, hc⟩
          · simp only [Val.containsLoanMut, beq_iff_eq] at hc; exact absurd hc heq
          · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hs, hc⟩
        exact noDupMut_of_applyMultiCancel rfl h1' h₂
  | mergeShrCancel absId₀ absId₁ newAbsId ℓ =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i v_l pre₁ τ suf₁ hfL _
    replace h := evalMultiCancelBranch_eq_some h
    dsimp only at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
      List.isEmpty_iff] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hw₁⟩, hw₀⟩, hnoW⟩, hv₁⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnlS⟩, hnoUnc⟩, _hnoUncRev⟩, hnoProj⟩, _hnoProjRev⟩, _hnoShr⟩, hdisj⟩, huniqPC⟩, hncb⟩, hncl⟩, hwe₀⟩, hwe₁⟩, hnp₀⟩, hnp₁⟩, hce₀⟩, hce₁⟩, hst⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have hwPair : A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn :=
      ⟨by simpa [List.contains_eq_mem] using hw₁, by simpa [List.contains_eq_mem] using hw₀⟩
    refine .mergeAbs hA₀ hA₁ hne
      (.mk (.sharedCancel (mem_loanShr_of_findLoanShrVal? hfL) hv₁
        (mergeAbs_of_applyMultiCancel (Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId) (newAbsId := newAbsId) hwPair (mergeStaticCompat_of_bool hst))))
      hu₀ hu₁ (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_
      (noUncancMut_of_loansMut_any_false hnoUnc)
      (noUncancProj_of_hasUncancProjITree_false hnoProj)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisj)
      huniqPC (noWaiter_of_absAll hnoW)
      (mergeNoCancelBorrow_of_bool hncb) (mergeNoCancelLoan_of_bool hncl)
      hwe₀ hwe₁
      (fun p hp => by simpa using List.all_eq_true.mp hnp₀ p hp)
      (fun p hp => by simpa using List.all_eq_true.mp hnp₁ p hp)
      hce₀ hce₁
    · intro ℓ' h₁ h₂
      by_cases heq : ℓ' = ℓ
      · subst heq; exact State.not_containsLoanShr_of_hasLoanShr_false hnlS
      · have h1' : (pre₁ ++ suf₁).any (·.containsBorrowShrRes ℓ') = Bool.true := by
          obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁; rw [hv₁] at hw
          simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
          rcases hw with hp | rfl | hs
          · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hp, hc⟩
          · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc; exact absurd hc heq
          · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hs, hc⟩
        exact noDupShr_of_applyMultiCancel rfl h1' h₂
    · intro ℓ' h₁ h₂
      exact noDupMut_of_applyMultiCancel rfl h₁ h₂
  | mergeProjCancel absId₀ absId₁ newAbsId σ τ τ' R R' =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    replace h := evalMultiCancelBranch_eq_some h
    dsimp only at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
      List.isEmpty_iff] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hw₁⟩, hw₀⟩, hnoW⟩, hp₀⟩, hp₁⟩, hmask⟩, hnr⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnoUnc⟩, _hnoUncRev⟩, hnoProj⟩, _hnoProjRev⟩, _hnoShr⟩, hdisj⟩, huniqPC⟩, hncb⟩, hncl⟩, hwe₀⟩, hwe₁⟩, hnp₀⟩, hnp₁⟩, hce₀⟩, hce₁⟩, hst⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have hwPair : A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn :=
      ⟨by simpa [List.contains_eq_mem] using hw₁, by simpa [List.contains_eq_mem] using hw₀⟩
    refine .mergeAbs hA₀ hA₁ hne
      (.mk (.projCancel hp₀ hp₁ hmask hnr
        (mergeAbs_of_applyMultiCancel (Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId) (newAbsId := newAbsId) hwPair (mergeStaticCompat_of_bool hst))))
      hu₀ hu₁ (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_
      (noUncancMut_of_loansMut_any_false hnoUnc)
      (noUncancProj_of_hasUncancProjITree_false hnoProj)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisj)
      huniqPC (noWaiter_of_absAll hnoW)
      (mergeNoCancelBorrow_of_bool hncb) (mergeNoCancelLoan_of_bool hncl)
      hwe₀ hwe₁
      (fun p hp => by simpa using List.all_eq_true.mp hnp₀ p hp)
      (fun p hp => by simpa using List.all_eq_true.mp hnp₁ p hp)
      hce₀ hce₁
    · intro ℓ' h₁ h₂
      exact noDupShr_of_applyMultiCancel rfl h₁ h₂
    · intro ℓ' h₁ h₂
      exact noDupMut_of_applyMultiCancel rfl h₁ h₂
  | mergeUnionWaits absId₀ absId₁ newAbsId =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hw₁⟩, hw₀⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnoUnc⟩, _hnoUncRev⟩, hnoProj⟩, _hnoProjRev⟩, _hnoShr⟩, hdisj⟩, huniqPC⟩, hnoBoth⟩, hdisjWaits⟩, hdisjPL⟩, hdisjPB⟩, hnr₀⟩, hnr₁⟩, hst⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have hwPair : A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn :=
      ⟨by simpa [List.contains_eq_mem] using hw₁, by simpa [List.contains_eq_mem] using hw₀⟩
    refine .mergeAbsWaits hA₀ hA₁ hne (.union A₀ A₁ newAbsId hwPair (mergeStaticCompat_of_bool hst)) hu₀ hu₁
      (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_
      (noUncancMut_of_loansMut_any_false hnoUnc)
      (noUncancProj_of_hasUncancProjITree_false hnoProj)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisj)
      huniqPC
      (fun C hC hne₀ hne₁ ⟨hm₀, hm₁⟩ => by
        have hC' := List.all_eq_true.mp hnoBoth C hC
        simp [hne₀, hne₁, List.contains_eq_mem, hm₀, hm₁] at hC')
      (fun w hw hm₁ => by
        have hw' := List.all_eq_true.mp hdisjWaits w hw
        simp [List.contains_eq_mem, hm₁] at hw')
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisjPL)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisjPB)
      ⟨hnr₀, hnr₁⟩
      (noCancelBorrow_of_vals_append rfl) (noCancelLoan_of_vals_append rfl)
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁
      exact absurd hc (by simp [List.any_eq_false.mp h₂ w (List.mem_append_right _ hw)])
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁
      exact absurd hc (by simp [List.any_eq_false.mp h₂ w (List.mem_append_left _ hw)])
  | mergeMutCancelWaits absId₀ absId₁ newAbsId ℓ τ =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    replace h := evalMultiCancelBranch_eq_some h
    dsimp only at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hw₁⟩, hw₀⟩, hv₀⟩, hv₁⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnlR⟩, hnlA⟩, hnoUnc⟩, _hnoUncRev⟩, hnoProj⟩, _hnoProjRev⟩, _hnoShr⟩, hdisj⟩, huniqPC⟩, hnoBoth⟩, hdisjWaits⟩, hdisjPL⟩, hdisjPB⟩, hnr₀⟩, hnr₁⟩, hncb⟩, hncl⟩, hst⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have hwPair : A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn :=
      ⟨by simpa [List.contains_eq_mem] using hw₁, by simpa [List.contains_eq_mem] using hw₀⟩
    refine .mergeAbsWaits hA₀ hA₁ hne
      (.mutCancel hv₀ hv₁
        (mergeAbs_of_applyMultiCancel (Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId) (newAbsId := newAbsId) hwPair (mergeStaticCompat_of_bool hst)))
      hu₀ hu₁
      (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_
      (noUncancMut_of_loansMut_any_false hnoUnc)
      (noUncancProj_of_hasUncancProjITree_false hnoProj)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisj)
      huniqPC
      (fun C hC hne₀ hne₁ ⟨hm₀, hm₁⟩ => by
        have hC' := List.all_eq_true.mp hnoBoth C hC
        simp [hne₀, hne₁, List.contains_eq_mem, hm₀, hm₁] at hC')
      (fun w hw hm₁ => by
        have hw' := List.all_eq_true.mp hdisjWaits w hw
        simp [List.contains_eq_mem, hm₁] at hw')
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisjPL)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisjPB)
      ⟨hnr₀, hnr₁⟩
      (mergeNoCancelBorrow_of_bool hncb) (mergeNoCancelLoan_of_bool hncl)
    · intro ℓ' h₁ h₂
      have h1' : ((splitAtVal (.borrowMut ℓ (.ignored τ)) A₁.vals).1 ++
          (splitAtVal (.borrowMut ℓ (.ignored τ)) A₁.vals).2).any (·.containsBorrowShrRes ℓ') = Bool.true := by
        obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁; rw [hv₁] at hw
        simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
        rcases hw with hp | rfl | hs
        · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hp, hc⟩
        · simp [Val.containsBorrowShrRes] at hc
        · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hs, hc⟩
      exact noDupShr_of_applyMultiCancel rfl h1' h₂
    · intro ℓ' h₁ h₂
      by_cases heq : ℓ' = ℓ
      · subst heq; exact ⟨State.freshLoan_of_hasLoan_false hnlR, hnlA⟩
      · have h1' : ((splitAtVal (.loanMut ℓ τ) A₀.vals).1 ++
            (splitAtVal (.loanMut ℓ τ) A₀.vals).2).any (·.containsLoanMut ℓ') = Bool.true := by
          obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁; rw [hv₀] at hw
          simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
          rcases hw with hp | rfl | hs
          · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hp, hc⟩
          · simp only [Val.containsLoanMut, beq_iff_eq] at hc; exact absurd hc heq
          · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hs, hc⟩
        exact noDupMut_of_applyMultiCancel rfl h1' h₂
  | mergeShrCancelWaits absId₀ absId₁ newAbsId ℓ =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i v_l pre₁ τ suf₁ hfL _
    replace h := evalMultiCancelBranch_eq_some h
    dsimp only at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hw₁⟩, hw₀⟩, hv₁⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnlS⟩, hnoUnc⟩, _hnoUncRev⟩, hnoProj⟩, _hnoProjRev⟩, _hnoShr⟩, hdisj⟩, huniqPC⟩, hnoBoth⟩, hdisjWaits⟩, hdisjPL⟩, hdisjPB⟩, hnr₀⟩, hnr₁⟩, hncb⟩, hncl⟩, hst⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have hwPair : A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn :=
      ⟨by simpa [List.contains_eq_mem] using hw₁, by simpa [List.contains_eq_mem] using hw₀⟩
    refine .mergeAbsWaits hA₀ hA₁ hne
      (.sharedCancel (mem_loanShr_of_findLoanShrVal? hfL) hv₁
        (mergeAbs_of_applyMultiCancel (Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId) (newAbsId := newAbsId) hwPair (mergeStaticCompat_of_bool hst)))
      hu₀ hu₁ (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_
      (noUncancMut_of_loansMut_any_false hnoUnc)
      (noUncancProj_of_hasUncancProjITree_false hnoProj)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisj)
      huniqPC
      (fun C hC hne₀ hne₁ ⟨hm₀, hm₁⟩ => by
        have hC' := List.all_eq_true.mp hnoBoth C hC
        simp [hne₀, hne₁, List.contains_eq_mem, hm₀, hm₁] at hC')
      (fun w hw hm₁ => by
        have hw' := List.all_eq_true.mp hdisjWaits w hw
        simp [List.contains_eq_mem, hm₁] at hw')
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisjPL)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisjPB)
      ⟨hnr₀, hnr₁⟩
      (mergeNoCancelBorrow_of_bool hncb) (mergeNoCancelLoan_of_bool hncl)
    · intro ℓ' h₁ h₂
      by_cases heq : ℓ' = ℓ
      · subst heq; exact State.not_containsLoanShr_of_hasLoanShr_false hnlS
      · have h1' : (pre₁ ++ suf₁).any (·.containsBorrowShrRes ℓ') = Bool.true := by
          obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁; rw [hv₁] at hw
          simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
          rcases hw with hp | rfl | hs
          · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hp, hc⟩
          · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc; exact absurd hc heq
          · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hs, hc⟩
        exact noDupShr_of_applyMultiCancel rfl h1' h₂
    · intro ℓ' h₁ h₂
      exact noDupMut_of_applyMultiCancel rfl h₁ h₂
  | mergeProjCancelWaits absId₀ absId₁ newAbsId σ τ τ' R R' =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    replace h := evalMultiCancelBranch_eq_some h
    dsimp only at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hw₁⟩, hw₀⟩, hp₀⟩, hp₁⟩, hmask⟩, hnr⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnoUnc⟩, _hnoUncRev⟩, hnoProj⟩, _hnoProjRev⟩, _hnoShr⟩, hdisj⟩, huniqPC⟩, hnoBoth⟩, hdisjWaits⟩, hdisjPL⟩, hdisjPB⟩, hnr₀⟩, hnr₁⟩, hncb⟩, hncl⟩, hst⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have hwPair : A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn :=
      ⟨by simpa [List.contains_eq_mem] using hw₁, by simpa [List.contains_eq_mem] using hw₀⟩
    refine .mergeAbsWaits hA₀ hA₁ hne
      (.projCancel hp₀ hp₁ hmask hnr
        (mergeAbs_of_applyMultiCancel (Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId) (newAbsId := newAbsId) hwPair (mergeStaticCompat_of_bool hst)))
      hu₀ hu₁ (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_
      (noUncancMut_of_loansMut_any_false hnoUnc)
      (noUncancProj_of_hasUncancProjITree_false hnoProj)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisj)
      huniqPC
      (fun C hC hne₀ hne₁ ⟨hm₀, hm₁⟩ => by
        have hC' := List.all_eq_true.mp hnoBoth C hC
        simp [hne₀, hne₁, List.contains_eq_mem, hm₀, hm₁] at hC')
      (fun w hw hm₁ => by
        have hw' := List.all_eq_true.mp hdisjWaits w hw
        simp [List.contains_eq_mem, hm₁] at hw')
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisjPL)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisjPB)
      ⟨hnr₀, hnr₁⟩
      (mergeNoCancelBorrow_of_bool hncb) (mergeNoCancelLoan_of_bool hncl)
    · intro ℓ' h₁ h₂
      exact noDupShr_of_applyMultiCancel rfl h₁ h₂
    · intro ℓ' h₁ h₂
      exact noDupMut_of_applyMultiCancel rfl h₁ h₂
  | mergeParentChild absId₀ absId₁ newAbsId =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hchild⟩, huniqW⟩, hnp₀⟩, hnp₁⟩, hw₁⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnoUnc⟩, hnoProj⟩, hdisj⟩, huniqPC⟩, hnoOther⟩, hdisjWaits⟩, hnr₁₀⟩, hst⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have hchild' : A₁.absId ∈ A₀.waitsOn := by simpa using hchild
    have hwPair : ({ A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } : RegionAbs).absId ∉ A₁.waitsOn ∧
        A₁.absId ∉ ({ A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } : RegionAbs).waitsOn :=
      ⟨by simpa using hw₁,
       huniqW.not_mem_erase⟩
    refine .mergeParentChildWaits hA₀ hA₁ hne hchild' huniqW
      (fun p hp => by simpa using List.all_eq_true.mp hnp₀ p hp)
      (fun p hp => by simpa using List.all_eq_true.mp hnp₁ p hp)
      (.union _ _ newAbsId hwPair (mergeStaticCompat_of_bool hst)) hu₀ hu₁
      (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_
      (noUncancMut_of_loansMut_any_false hnoUnc)
      (noUncancProj_of_hasUncancProjITree_false hnoProj)
      (by simpa [List.all_eq_true, bne_iff_ne] using hdisj)
      huniqPC
      (fun C hC hne₀ hne₁ hm₁ => by
        have hC' := List.all_eq_true.mp hnoOther C hC
        simp [hne₀, hne₁, hm₁] at hC')
      (fun w hw hne₁ => by
        have hw' := List.all_eq_true.mp hdisjWaits w hw
        rcases Bool.or_eq_true_iff.mp hw' with h_eq | h_notin
        · exact absurd (beq_iff_eq.mp h_eq) hne₁
        · simpa [Bool.not_eq_true'] using h_notin)
      hnr₁₀
      (noCancelBorrow_of_vals_append rfl) (noCancelLoan_of_vals_append rfl)
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁
      exact absurd hc (by simp [List.any_eq_false.mp h₂ w (List.mem_append_right _ hw)])
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁
      exact absurd hc (by simp [List.any_eq_false.mp h₂ w (List.mem_append_left _ hw)])
  | joinNestedMutBor h_hole ℓ₀ ℓ_pp σ_pp τ_in id_outer id_pipe id_main regions_outer =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i ℓ' v₀ Ω_mid hlook hupd
    split at h <;> try contradiction
    rename_i As _ hto
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hbor⟩, hflat⟩, hnb⟩, hna⟩, hmutPlain⟩, hfL⟩, hfS⟩, hfO⟩, hfP⟩, hfM⟩, hneOP⟩, hneOM⟩, hnePM⟩, hsz⟩, hty⟩, huniq⟩, hnoRef⟩, hnoSymB⟩, haddr⟩, hnr⟩, hmove⟩, hnsr⟩, hnst⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .joinNestedMutBor hlook hbor hflat hnb hna hmutPlain
      (State.freshLoan_of_hasLoan_false hfL) (State.freshSym_of_hasSym_false hfS) hupd
      (toAbsAuto?_spec hto).1 (holeOrValITree_of_holeOrValITree? hf_v)
      (State.freshAbsId_of_hasAbsId_false hfO) (State.freshAbsId_of_hasAbsId_false hfP)
      (State.freshAbsId_of_hasAbsId_false hfM) hneOP hneOM hnePM hsz hty huniq hnoRef hnoSymB haddr hnr hmove hnsr hnst
  | absCommAppend absId n =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨rfl, hv⟩, hu⟩
    injection h with hEq; injection hEq with hΩ hK; rw [updateAbsValsStrict_eq] at hΩ; subst hΩ; subst hK
    exact .absPerm_append_comm hA hv hu
  | absPerm absId vals' =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨rfl, hp⟩, hu⟩
    injection h with hEq; injection hEq with hΩ hK; rw [updateAbsValsStrict_eq] at hΩ; subst hΩ; subst hK
    exact .absPerm hA hp hu
  | absPermProjs absId projs' =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨rfl, hp⟩, hpend⟩, hu⟩
    injection h with hEq; injection hEq with hΩ hK; rw [updateAbsProjsStrict_eq] at hΩ; subst hΩ; subst hK
    exact .absPermProjs hA hp hpend hu
  | splitProjLoans absId idx σ τ τ₁ τ₂ Rs R₁ R₂ =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hu⟩, hp⟩, hsplit⟩, hnr⟩, hflat⟩, hnotSymB⟩, hne₁⟩, hne₂⟩, hndR⟩, hfresh⟩
    injection h with hEq; injection hEq with hΩ hK
    rw [updateAbsProjsStrict_eq] at hΩ; subst hΩ; subst hK
    refine .splitProjLoans hA hu hp hsplit hnr hflat ?_ (fun he => by subst he; cases hne₁)
      (fun he => by subst he; cases hne₂) hndR ?_
    · intro hc
      have ht := State.hasSymBInVals_iff_containsSymBInVals.mpr hc
      rw [hnotSymB] at ht
      cases ht
    · intro r hr B hB p hp' hpl hsym hmem
      have h1 := List.all_eq_true.mp hfresh r hr
      have h2 := List.all_eq_true.mp h1 B hB
      have h3 := List.all_eq_true.mp h2 p (by simpa [beq_iff_eq] using hp')
      simp [hpl, hsym] at h3
      exact h3 hmem
  | splitProjBorrows absId idx σ τ τ₁ τ₂ Rs R₁ R₂ =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hu⟩, hp⟩, hsplit⟩, hnr⟩, hflat⟩, hne₁⟩, hne₂⟩, hneR⟩, hlocal⟩
    injection h with hEq; injection hEq with hΩ hK
    rw [updateAbsProjsStrict_eq] at hΩ; subst hΩ; subst hK
    refine .splitProjBorrows hA hu hp hsplit hnr hflat (fun he => by subst he; cases hne₁)
      (fun he => by subst he; cases hne₂) hneR ?_
    intro p hp' hpb hsym
    have h1 := List.all_eq_true.mp hlocal p hp'
    simp [hpb, hsym] at h1
    exact h1
  | pushEmptyAbs absId regions =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i hcond
    rcases (Bool.and_eq_true _ _).mp hcond with ⟨hf, hstReg⟩
    simp only [Bool.not_eq_true'] at hf
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .introEmptyAbs (State.freshAbsId_of_hasAbsId_false hf) hstReg
  | _ =>
    simp only [runStateRelStepITree?] at h
    first
    | (simp only [Option.map_eq_some_iff] at h
       obtain ⟨Ω₁, h₁, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
       rw [runAbsUpdateStepStrict?_eq] at h₁
       exact stateRelITree_of_noopStep h₁ k trivial)
    | (cases h1 : runStateRelStepPart1ITree? Ω _ with
       | some p => rw [h1] at h; cases h; exact stateRelITree_of_runStateRelStepPart1ITree? h1 k
       | none =>
         rw [h1] at h
         simp only [Option.orElse] at h
         exact stateRelITree_of_runStateRelStepPart2ITree? h k)

def runStateRelStepsITree? {E : Effect} {R : Type} (Ω : State)
    (steps : List StateRelStep) :
    Option (State × ContITreeT E R) :=
  match steps with
  | [] => some (Ω, fun k => k)
  | s :: ss =>
    match runStateRelStepITree? Ω s with
    | some (Ω₁, K₁) =>
      match runStateRelStepsITree? Ω₁ ss with
      | some (Ω₂, K₂) => some (Ω₂, fun k => K₁ (K₂ k))
      | none => none
    | none => none

theorem stateRelITree_of_runStateRelStepsITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {steps : List StateRelStep} {K : ContITreeT E R}
    (h : runStateRelStepsITree? Ω steps = some (Ω', K)) (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) := by
  induction steps generalizing Ω Ω' K with
  | nil =>
    simp only [runStateRelStepsITree?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .refl Ω k
  | cons s ss ih =>
    simp only [runStateRelStepsITree?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K₁ h₁
    split at h <;> try contradiction
    rename_i Ω₂ K₂ h₂
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .trans (stateRelITree_of_runStateRelStepITree? h₁ (K₂ k)) (ih h₂)

def stateRelToTargetITree? {E : Effect} {R : Type}
    (Ω : State) (steps : List StateRelStep) (Ω_target : State) : Option (ContITreeT E R) :=
  match runStateRelStepsITree? Ω steps with
  | some (Ω', K) => if Ω'.stateBeq Ω_target then some K else none
  | none => none

theorem stateRelITree_of_stateRelToTargetITree? {E : Effect} {R : Type}
    {Ω Ω_target : State} {steps : List StateRelStep}
    {K : ContITreeT E R} (h : stateRelToTargetITree? Ω steps Ω_target = some K)
    (k : ContITree E R) :
    StateRelITree Ω Ω_target k (K k) := by
  simp only [stateRelToTargetITree?] at h
  split at h <;> try contradiction
  rename_i Ω' K' hsteps
  split at h <;> try contradiction
  rename_i hbeq
  injection h with hEq; subst hEq
  rw [← State.eq_of_stateBeq hbeq]
  exact stateRelITree_of_runStateRelStepsITree? hsteps k

/-! ## Proof-Producing Split-Projector Helpers (`splitProjLoansITree?`, `splitProjBorrowsITree?`) -/

/-- Computable `StateRelITree.splitProjLoans` step wrapper. -/
def splitProjLoansITree? {E : Effect} {R : Type} (Ω : State) (absId : AbsId) (idx : Nat)
    (σ : SymId) (τ τ₁ τ₂ : Ty) (Rs R₁ R₂ : List RegionVar) :
    Option (State × ContITreeT E R) :=
  runStateRelStepITree? Ω (.splitProjLoans absId idx σ τ τ₁ τ₂ Rs R₁ R₂)

theorem stateRelITree_of_splitProjLoansITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {absId : AbsId} {idx : Nat} {σ : SymId} {τ τ₁ τ₂ : Ty}
    {Rs R₁ R₂ : List RegionVar} {K : ContITreeT E R}
    (h : splitProjLoansITree? Ω absId idx σ τ τ₁ τ₂ Rs R₁ R₂ = some (Ω', K))
    (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) :=
  stateRelITree_of_runStateRelStepITree? h k

/-- Computable `StateRelITree.splitProjBorrows` step wrapper. -/
def splitProjBorrowsITree? {E : Effect} {R : Type} (Ω : State) (absId : AbsId) (idx : Nat)
    (σ : SymId) (τ τ₁ τ₂ : Ty) (Rs R₁ R₂ : List RegionVar) :
    Option (State × ContITreeT E R) :=
  runStateRelStepITree? Ω (.splitProjBorrows absId idx σ τ τ₁ τ₂ Rs R₁ R₂)

theorem stateRelITree_of_splitProjBorrowsITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {absId : AbsId} {idx : Nat} {σ : SymId} {τ τ₁ τ₂ : Ty}
    {Rs R₁ R₂ : List RegionVar} {K : ContITreeT E R}
    (h : splitProjBorrowsITree? Ω absId idx σ τ τ₁ τ₂ Rs R₁ R₂ = some (Ω', K))
    (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) :=
  stateRelITree_of_runStateRelStepITree? h k

/-- Search `Ω.abs` for a `.projLoans σ τ₀ R₀` mismatched with another abstraction's `.projBorrows σ τ₁ R₁`
    whose mask is a strict submask (or strict overlap) of `projPosMask τ₀ R₀`, and produce a certified
    `StateRelITree.splitProjLoans` step. -/
def trySplitProjLoansStep? {E : Effect} {R : Type} (Ω : State) :
    Option (State × ContITreeT E R) :=
  Ω.abs.findSome? fun (A₀ : RegionAbs) =>
    (List.range A₀.projs.length).findSome? fun idx₀ =>
      match (A₀.projs[idx₀]? : Option AbsProj) with
      | some (.projLoans σ τ₀ R₀) =>
        Ω.abs.findSome? fun (A₁ : RegionAbs) =>
          if A₁.absId == A₀.absId then none
          else
            A₁.projs.findSome? fun
              | .projBorrows σ' τ₁ R₁ =>
                if σ' == σ && !projMaskMatch τ₀ R₀ τ₁ R₁ && decide (EqUpToRegions τ₀ τ₁) then
                  match splitMaskPair? (projPosMask τ₀ R₀) (projPosMask τ₁ R₁) with
                  | some (m₁, m₂) =>
                    withNat (max Ω.nextRegionBound τ₀.nextRegionBound) fun r₁ =>
                    withNat (r₁ + 1) fun r₂ =>
                    let τ' := replaceTyByMasks τ₀ m₁ m₂ r₁ r₂
                    splitProjLoansITree? Ω A₀.absId idx₀ σ τ₀ τ' τ' R₀ [r₁] [r₂]
                  | none => none
                else none
              | _ => none
      | _ => none

theorem stateRelITree_of_trySplitProjLoansStep? {E : Effect} {R : Type}
    {Ω Ω' : State} {K : ContITreeT E R}
    (h : trySplitProjLoansStep? Ω = some (Ω', K)) (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) := by
  simp only [trySplitProjLoansStep?, withNat_eq] at h
  obtain ⟨A₀, _, hA₀⟩ := exists_of_findSome?_eq_some h
  obtain ⟨idx₀, _, hidx₀⟩ := exists_of_findSome?_eq_some hA₀
  split at hidx₀ <;> try contradiction
  obtain ⟨A₁, _, hA₁⟩ := exists_of_findSome?_eq_some hidx₀
  split at hA₁ <;> try contradiction
  obtain ⟨p₁, _, hp₁⟩ := exists_of_findSome?_eq_some hA₁
  split at hp₁ <;> try contradiction
  split at hp₁ <;> try contradiction
  split at hp₁ <;> try contradiction
  exact stateRelITree_of_splitProjLoansITree? hp₁ k

/-- Search `Ω.abs` for a `.projBorrows σ τ₁ R₁` mismatched with another abstraction's `.projLoans σ τ₀ R₀`
    whose mask is a strict submask (or strict overlap) of `projPosMask τ₁ R₁`, and produce a certified
    `StateRelITree.splitProjBorrows` step. -/
def trySplitProjBorrowsStep? {E : Effect} {R : Type} (Ω : State) :
    Option (State × ContITreeT E R) :=
  Ω.abs.findSome? fun (A₁ : RegionAbs) =>
    (List.range A₁.projs.length).findSome? fun idx₁ =>
      match (A₁.projs[idx₁]? : Option AbsProj) with
      | some (.projBorrows σ τ₁ R₁) =>
        Ω.abs.findSome? fun (A₀ : RegionAbs) =>
          if A₀.absId == A₁.absId then none
          else
            A₀.projs.findSome? fun
              | .projLoans σ' τ₀ R₀ =>
                if σ' == σ && !projMaskMatch τ₁ R₁ τ₀ R₀ && decide (EqUpToRegions τ₁ τ₀) then
                  match splitMaskPair? (projPosMask τ₁ R₁) (projPosMask τ₀ R₀) with
                  | some (m₁, m₂) =>
                    withNat (max Ω.nextRegionBound τ₁.nextRegionBound) fun r₁ =>
                    withNat (r₁ + 1) fun r₂ =>
                    let τ' := replaceTyByMasks τ₁ m₁ m₂ r₁ r₂
                    splitProjBorrowsITree? Ω A₁.absId idx₁ σ τ₁ τ' τ' R₁ [r₁] [r₂]
                  | none => none
                else none
              | _ => none
      | _ => none

theorem stateRelITree_of_trySplitProjBorrowsStep? {E : Effect} {R : Type}
    {Ω Ω' : State} {K : ContITreeT E R}
    (h : trySplitProjBorrowsStep? Ω = some (Ω', K)) (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) := by
  simp only [trySplitProjBorrowsStep?, withNat_eq] at h
  obtain ⟨A₁, _, hA₁⟩ := exists_of_findSome?_eq_some h
  obtain ⟨idx₁, _, hidx₁⟩ := exists_of_findSome?_eq_some hA₁
  split at hidx₁ <;> try contradiction
  obtain ⟨A₀, _, hA₀⟩ := exists_of_findSome?_eq_some hidx₁
  split at hA₀ <;> try contradiction
  obtain ⟨p₀, _, hp₀⟩ := exists_of_findSome?_eq_some hA₀
  split at hp₀ <;> try contradiction
  split at hp₀ <;> try contradiction
  split at hp₀ <;> try contradiction
  exact stateRelITree_of_splitProjBorrowsITree? hp₀ k

/-! ## Computable `ReorgITree` Steps (`runReorgStepITree?`, `reorgAutoITree?`) -/

theorem releaseAbsValsI_of_releaseAbsVals? {Ω Ω' : State}
    {nextU : Unnamed} {nextS : SymId} {vals : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : releaseAbsVals? Ω nextU nextS vals = some (Ω', pairs, shrPairs)) :
    ReleaseAbsValsI Ω vals Ω' pairs shrPairs := by
  induction vals generalizing Ω Ω' nextU nextS pairs shrPairs with
  | nil =>
    simp only [releaseAbsVals?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact .nil Ω
  | cons v vs ih =>
    simp only [releaseAbsVals?] at h
    split at h
    · rename_i hplain; exact .plain hplain (ih h)
    · cases v with
      | borrowShr ℓ τ =>
        simp only at h
        split at h <;> try contradiction
        rename_i hnone
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨Ω₁, ps, sps⟩, hrest, rfl, rfl, rfl⟩ := h
        exact .sharedBorrow (Option.isNone_iff_eq_none.mp hnone) (ih hrest)
      | borrowMut ℓ v' =>
        simp only at h
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨Ω₁, ps, sps⟩, hrest, rfl, rfl, rfl⟩ := h
        exact .mutBorrow (Option.isNone_iff_eq_none.mp hcond.1.2)
          (State.freshSym_of_hasSym_false hcond.2) (ih hrest) v'.sizeof_ty.symm rfl
          hcond.1.1.1 hcond.1.1.2
      | _ => contradiction

theorem releaseAbsProjsI_of_releaseAbsProjs? {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (h : releaseAbsProjs? Ω ps = some (Ω', links)) :
    ReleaseAbsProjsI Ω ps Ω' links := by
  induction ps generalizing Ω Ω' links with
  | nil =>
    simp only [releaseAbsProjs?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact .nil Ω
  | cons p ps ih =>
    cases p with
    | projBorrows σ τ R =>
      simp only [releaseAbsProjs?] at h
      obtain ⟨A_anc, hA_mem, hA_res⟩ := exists_of_findSome?_eq_some h
      obtain ⟨idx, _, hidx_res⟩ := exists_of_findSome?_eq_some hA_res
      split at hidx_res <;> try contradiction
      rename_i σ' τ' R' helem
      split at hidx_res <;> try contradiction
      rename_i hmask
      simp only [Bool.and_eq_true, beq_iff_eq] at hmask
      have hσ : σ' = σ := hmask.1.1
      subst hσ
      have hmatch : projMaskMatch τ R τ' R' = Bool.true := hmask.1.2
      have hnr : τ.noRawPtrRegions = Bool.true := hmask.2
      split at hidx_res <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨hanc, huniq⟩, hprojs⟩, hslot⟩, hall⟩
      have huniqSlot : ∀ q ∈ A_anc.projs.take idx ++ A_anc.projs.drop (idx + 1),
          ¬ (q.isProjLoans = Bool.true ∧ q.symId = σ' ∧ q.regions = R') := by
        intro q hq ⟨hpl, hsym, hreg⟩
        have hq' := List.all_eq_true.mp hslot q hq
        simp [hpl, hsym, hreg] at hq'
      have huniqLender : ∀ B ∈ Ω.abs, B.absId ≠ A_anc.absId → ∀ q ∈ B.projs,
          ¬ (q.isProjLoans = Bool.true ∧ q.symId = σ' ∧ q.regions = R') := by
        intro B hB hne q hq ⟨hpl, hsym, hreg⟩
        have hB' := List.all_eq_true.mp hall B hB
        simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at hB'
        have hq' := List.all_eq_true.mp hB' q hq
        simp [hpl, hsym, hreg] at hq'
      split at hidx_res
      · rename_i dty dty' hdtyC hdtyA
        split at hidx_res <;> try contradiction
        rename_i hdtyEq
        simp only [beq_iff_eq] at hdtyEq; subst hdtyEq
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hidx_res
        obtain ⟨⟨Ω₁, links₁⟩, hrest, rfl, rfl⟩ := hidx_res
        exact .projBorrows hanc huniq hprojs huniqSlot huniqLender hmatch hnr hdtyC hdtyA (ih hrest)
      · rename_i hdtyC hdtyA
        exact .projBorrowsEmpty hanc huniq hprojs huniqSlot huniqLender hmatch hnr hdtyC hdtyA (ih hidx_res)
      · contradiction
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [releaseAbsProjs?] at h

def bindShrReleasesITree? {E : Effect} {R : Type} (Ω_rem : State) :
    List (Unnamed × Loan × Ty) → Option (ContITreeT E R)
  | [] => some (fun k => k)
  | (u, ℓ, τ) :: rest =>
    match translateValITree? Ω_rem (.borrowShr ℓ τ), bindShrReleasesITree? Ω_rem rest with
    | some f_shr, some K_rest =>
      some (fun k ρ => (f_shr ρ).bind fun dv => K_rest k (ρ.setVar (.anon u) dv))
    | _, _ => none

theorem bindShrReleasesITree_of_bindShrReleasesITree? {E : Effect} {R : Type} {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {K : ContITreeT E R}
    (h : bindShrReleasesITree? Ω_rem shrPairs = some K) (k : ContITree E R) :
    BindShrReleasesITree Ω_rem shrPairs k (K k) := by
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

def reorgEndAbsITree? {E : Effect} {R : Type} (Ω : State) (absId : AbsId) :
    Option (State × ContITreeT E R) :=
  match Ω.findAbs? absId with
  | some A =>
    if A.absId == absId && A.hasNoActiveLoans && A.waitsOn.isEmpty &&
       Ω.abs.all (fun C => !C.waitsOn.contains absId) &&
       decide (Ω.UniqueAbsAt absId) && !A.isStatic then
      let Ω_rem := Ω.removeAbs absId
      withNat Ω_rem.nextUnnamed fun nextU =>
      withNat Ω.nextSym fun nextS =>
      match releaseAbsVals? Ω_rem nextU nextS A.vals with
      | some (Ω_mid, pairs, shrPairs) =>
        match releaseAbsProjs? Ω_mid A.projs with
        | some (Ω', links) =>
          (bindShrReleasesITree? Ω_rem shrPairs).map fun K_shr =>
            (Ω', fun k => applyReorgEndAbsITree A links pairs (K_shr k))
        | none => none
      | none => none
    else none
  | none => none

theorem reorgITree_of_reorgEndAbsITree? {E : Effect} {R : Type} {Ω Ω' : State} {absId : AbsId}
    {K : ContITreeT E R} (h : reorgEndAbsITree? Ω absId = some (Ω', K)) (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  simp only [reorgEndAbsITree?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i A hA
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
    List.isEmpty_iff] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨rfl, hnoLoans⟩, hwaits⟩, hnoW⟩, huniq⟩, hnotSt⟩
  split at h <;> try contradiction
  rename_i Ω_mid pairs shrPairs hrel
  split at h <;> try contradiction
  rename_i Ω_fin links hrelP
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨K_shr, hshr, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
  refine .endAbstraction (Or.inr rfl) hA hnoLoans hwaits ?_
    (releaseAbsValsI_of_releaseAbsVals? hrel)
    (releaseAbsProjsI_of_releaseAbsProjs? hrelP)
    (bindShrReleasesITree_of_bindShrReleasesITree? hshr k) huniq hnotSt
  intro C hC hmem
  have hC' := List.all_eq_true.mp hnoW C hC
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hC'
  exact hC' hmem

def reorgExpandPairITree? {E : Effect} {R : Type} (Ω : State) (h : Hole) :
    Option (State × ContITreeT E R) :=
  match Ω.lookup h with
  | some (.sym _ (.pair τ₀ τ₁)) =>
    withNat Ω.nextSym fun σ₀ =>
    withNat (σ₀ + 1) fun σ₁ =>
    if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ && decide (h.UniqueAbsIn Ω) then
      (Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))).map fun Ω' =>
        (Ω', fun k => applyReorgExpandPairITree Ω h σ₀ σ₁ k)
    else none
  | _ => none

theorem reorgITree_of_reorgExpandPairITree? {E : Effect} {R : Type} {Ω Ω' : State} {h_hole : Hole}
    {K : ContITreeT E R} (h : reorgExpandPairITree? Ω h_hole = some (Ω', K)) (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  simp only [reorgExpandPairITree?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i σ τ₀ τ₁ hlook
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨Ω₁, hupd, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
  exact .expandPair (Or.inr rfl) hlook (State.freshSym_of_hasSym_false hcond.1.1)
    (State.freshSym_of_hasSym_false hcond.1.2) (Nat.ne_of_lt (Nat.lt_succ_self _)) hupd hcond.2

private theorem reorgITree_of_endMutHole? {E : Effect} {R : Type}
    {Ω Ω' : State} {h_loan h_bor : Hole} (h : reorgEndMutHole? Ω h_loan h_bor = some Ω')
    (k : ContITree E R) : ReorgITree Ω Ω' k (applyReorgEndMutITree Ω h_loan h_bor k) := by
  simp only [reorgEndMutHole?] at h
  split at h <;> try contradiction
  rename_i ℓ τ ℓ' v hloan hbor
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hnb⟩, hna⟩, hv⟩, hsz⟩, hpa⟩, hu⟩, hty⟩, hnon⟩, hnotSt⟩, hnoPend⟩
  split at h <;> try contradiction
  rename_i Ω₁ hu₁
  refine .endMutBorrow hloan hbor hnb hna hv hu₁ h hsz (fun hin => by simpa [hin] using hpa)
    hu hty ?_ (fun hin => by simpa [hin] using hnon) hnotSt
  intro B hB p hp ⟨hpb, hcl⟩
  have hB' := List.all_eq_true.mp hnoPend B hB
  have hp' := List.all_eq_true.mp hB' p hp
  simp [hpb, hcl] at hp'

private theorem reorgITree_of_endShrBorHole? {E : Effect} {R : Type}
    {Ω Ω' : State} {h_bor h_loan : Hole} (h : reorgEndShrBorHole? Ω h_bor h_loan = some Ω')
    (k : ContITree E R) : ReorgITree Ω Ω' k k := by
  simp only [reorgEndShrBorHole?] at h
  split at h <;> try contradiction
  · rename_i ℓ τ_b ℓ' v' hlook hloan
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    exact .endSharedReservedBorrow hlook ⟨τ_b, Or.inl rfl⟩ hcond.1.2 hcond.2 (hcond.1.1 ▸ hloan) h
  · rename_i ℓ τ_b ℓ' v' hlook hloan
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    exact .endSharedReservedBorrow hlook ⟨τ_b, Or.inr rfl⟩ hcond.1.2 hcond.2 (hcond.1.1 ▸ hloan) h

private theorem reorgITree_of_activateReservedHole? {E : Effect} {R : Type}
    {Ω Ω' : State} {h_loan h_bor : Hole} (h : reorgActivateReservedHole? Ω h_loan h_bor = some Ω')
    (k : ContITree E R) : ReorgITree Ω Ω' k k := by
  simp only [reorgActivateReservedHole?] at h
  split at h <;> try contradiction
  rename_i ℓ v ℓ' τ_b hloan hbor
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨rfl, hlna⟩, hbna⟩, hv⟩, hns⟩
  split at h <;> try contradiction
  rename_i Ω₁ hc₁
  split at h <;> try contradiction
  rename_i Ω₂ hc₂
  split at h <;> try contradiction
  rename_i hnl
  simp only [Bool.not_eq_true'] at hnl
  split at h <;> try contradiction
  rename_i Ω₃ hu₁
  exact .activateReserved hloan hbor hlna hbna hv hns hc₁ hc₂
    (State.freshLoan_of_hasLoan_false hnl) hu₁ h v.sizeof_ty.symm (eqUpToRegions_stateValTy_of_ty_eq Ω rfl)

private theorem reorgITree_of_endShrLoanHole? {E : Effect} {R : Type}
    {Ω Ω' : State} {h_loan : Hole} (h : reorgEndShrLoanHole? Ω h_loan = some Ω')
    (k : ContITree E R) : ReorgITree Ω Ω' k (applyReorgEndShrLoanITree Ω h_loan k) := by
  simp only [reorgEndShrLoanHole?] at h
  split at h <;> try contradiction
  rename_i ℓ v hlook
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  split at h <;> try contradiction
  rename_i Ω₁ hupd
  split at h <;> try contradiction
  rename_i hf
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hf
  injection h with hEq; subst hEq
  exact .endSharedLoan hlook (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hcond.1.1.1)
    hupd (fun hin => State.freshLoan_of_hasLoan_false (by simpa [hin] using hf)) hcond.1.1.2
    (fun hin => by simpa [hin] using hcond.1.2)
    (fun hst => by simpa [hst] using hcond.2)

def reorgExpandSymPairITree? {E : Effect} {R : Type} (Ω : State) (h : Hole) :
    Option (State × ContITreeT E R) :=
  match Ω.lookup h with
  | some (.symB σ (.pair τ₀ τ₁)) =>
    withNat Ω.nextSym fun σ₀ =>
    withNat (σ₀ + 1) fun σ₁ =>
    if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ && decide (h.UniqueAbsIn Ω) &&
        (!h.insideAbs || h.insideSharedValue) then
      (Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁))).map fun Ω₁ =>
        (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁,
         fun k => applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ k)
    else none
  | _ => none

theorem reorgITree_of_reorgExpandSymPairITree? {E : Effect} {R : Type} {Ω Ω' : State} {h_hole : Hole}
    {K : ContITreeT E R} (h : reorgExpandSymPairITree? Ω h_hole = some (Ω', K)) (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  simp only [reorgExpandSymPairITree?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i σ τ₀ τ₁ hlook
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨Ω₁, hupd, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
  exact .expandSymPair (Or.inr rfl) hlook (State.freshSym_of_hasSym_false hcond.1.1.1)
    (State.freshSym_of_hasSym_false hcond.1.1.2) (Nat.ne_of_lt (Nat.lt_succ_self _)) hupd hcond.1.2
    (fun ha => by simpa [ha] using hcond.2)

def reorgExpandSymRefMutITree? {E : Effect} {R_eff : Type} (Ω : State) (h : Hole) :
    Option (State × ContITreeT E R_eff) :=
  (reorgExpandSymRefMutInfo? Ω h).map fun (Ω', ownerId, ℓ, σ, σ₀, R_reg, τ₀) =>
    (Ω', fun k => applyReorgExpandSymRefMutITree Ω h ownerId ℓ σ σ₀ R_reg τ₀ k)

theorem reorgITree_of_reorgExpandSymRefMutITree? {E : Effect} {R_eff : Type} {Ω Ω' : State}
    {h_hole : Hole} {K : ContITreeT E R_eff}
    (h : reorgExpandSymRefMutITree? Ω h_hole = some (Ω', K)) (k : ContITree E R_eff) :
    ReorgITree Ω Ω' k (K k) := by
  simp only [reorgExpandSymRefMutITree?, Option.map_eq_some_iff] at h
  obtain ⟨⟨Ω₁, ownerId, ℓ, σ, σ₀, R_reg, τ₀⟩, hinfo, hEq⟩ := h
  injection hEq with hΩ hK; subst hΩ; subst hK
  simp only [reorgExpandSymRefMutInfo?, withNat_eq] at hinfo
  split at hinfo <;> try contradiction
  rename_i σ' r τ₀' hlook
  split at hinfo <;> try contradiction
  rename_i hnoBor
  simp only [Bool.not_eq_true'] at hnoBor
  split at hinfo <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  split at hinfo <;> try contradiction
  rename_i Ω_mid hupd
  obtain ⟨A_owner, hA_mem, hA_res⟩ := exists_of_findSome?_eq_some hinfo
  obtain ⟨idx, _, hidx_res⟩ := exists_of_findSome?_eq_some hA_res
  split at hidx_res <;> try contradiction
  rename_i σ'' r' τ₀'' R_reg' helem
  split at hidx_res <;> try contradiction
  rename_i hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hσ, hr⟩, hτ⟩, hmemReg⟩
  subst hσ hr hτ
  split at hidx_res <;> try contradiction
  rename_i hcond2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond2
  rcases hcond2 with ⟨⟨⟨howner, huniqOwner⟩, hprojs⟩, hnoOther⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hidx_res
  rcases hidx_res with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnoOther' : ∀ B ∈ Ω_mid.abs, ∀ p ∈ (if B.absId == A_owner.absId
      then A_owner.projs.take idx ++ A_owner.projs.drop (idx + 1) else B.projs),
      ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ'') := by
    intro B hB p hp ⟨hpl, hsym⟩
    have hB' := List.all_eq_true.mp hnoOther B hB
    by_cases hba : B.absId = A_owner.absId
    · have hba' : (B.absId == A_owner.absId) = true := beq_iff_eq.mpr hba
      simp only [hba'] at hp
      simp only [hba] at hB'
      have hp' := List.all_eq_true.mp hB' p hp
      simp [hpl, hsym] at hp'
    · have hba' : (B.absId == A_owner.absId) = false := beq_false_of_ne hba
      simp only [hba', Bool.false_eq_true, ↓reduceIte] at hp
      simp only [hba, ↓reduceIte] at hB'
      have hp' := List.all_eq_true.mp hB' p hp
      simp [hpl, hsym] at hp'
  exact .expandSymRefMut (Or.inr rfl) hlook hnoBor
    (State.freshLoan_of_hasLoan_false hcond.1.1.1) (State.freshSym_of_hasSym_false hcond.1.1.2)
    hupd hcond.1.2 howner huniqOwner hprojs (List.contains_iff_mem.mp hmemReg) hnoOther'
    hcond.2

def reorgExpandSymRefMutNestedITree? {E : Effect} {R_eff : Type} (Ω : State) (h : Hole) :
    Option (State × ContITreeT E R_eff) :=
  (reorgExpandSymRefMutNestedInfo? Ω h).map fun (Ω', ownerId, ℓ, σ, σ₀, r, τ₀) =>
    (Ω', fun k => applyReorgExpandSymRefMutNestedITree Ω h ownerId ℓ σ σ₀ r τ₀ k)

theorem reorgITree_of_reorgExpandSymRefMutNestedITree? {E : Effect} {R_eff : Type} {Ω Ω' : State}
    {h_hole : Hole} {K : ContITreeT E R_eff}
    (h : reorgExpandSymRefMutNestedITree? Ω h_hole = some (Ω', K)) (k : ContITree E R_eff) :
    ReorgITree Ω Ω' k (K k) := by
  simp only [reorgExpandSymRefMutNestedITree?, Option.map_eq_some_iff] at h
  obtain ⟨⟨Ω₁, ownerId, ℓ, σ, σ₀, r, τ₀⟩, hinfo, hEq⟩ := h
  injection hEq with hΩ hK; subst hΩ; subst hK
  simp only [reorgExpandSymRefMutNestedInfo?, withNat_eq] at hinfo
  split at hinfo <;> try contradiction
  rename_i σ' r' τ₀' hlook
  split at hinfo <;> try contradiction
  rename_i hshape
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hshape
  split at hinfo <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  split at hinfo <;> try contradiction
  rename_i Ω_mid hupd
  obtain ⟨A_owner, hA_mem, hA_res⟩ := exists_of_findSome?_eq_some hinfo
  obtain ⟨idx, _, hidx_res⟩ := exists_of_findSome?_eq_some hA_res
  split at hidx_res <;> try contradiction
  rename_i σ'' r'' τ₀'' R_reg' helem
  split at hidx_res <;> try contradiction
  rename_i hmatch
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hσ, hr⟩, hτ⟩, hmemReg⟩, hnoOwnerRef⟩
  subst hσ hr hτ
  split at hidx_res <;> try contradiction
  rename_i hcond2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond2
  rcases hcond2 with ⟨⟨⟨⟨howner, huniqOwner⟩, hprojs⟩, hnoOtherOwner⟩, hnoOtherR⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hidx_res
  rcases hidx_res with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnoOtherOwner' : ∀ p ∈ A_owner.projs.take idx ++ A_owner.projs.drop (idx + 1),
      ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ'') := by
    intro p hp ⟨hpl, hsym⟩
    have hp' := List.all_eq_true.mp hnoOtherOwner p hp
    simp [hpl, hsym] at hp'
  have hnoOtherR' : ∀ B ∈ Ω_mid.abs, B.absId ≠ A_owner.absId → ∀ p ∈ B.projs,
      p.isProjLoans = Bool.true → p.symId = σ'' →
      r'' ∉ p.regions ∧ (∀ r_p τ₀_p, p.ty = .refMut r_p τ₀_p → r_p ∉ p.regions) := by
    intro B hB hne p hp hpl hsym
    have hB' := List.all_eq_true.mp hnoOtherR B hB
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at hB'
    have hp' := List.all_eq_true.mp hB' p hp
    simp only [hpl, hsym, Bool.true_and, beq_self_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff] at hp'
    constructor
    · intro hmem; have h1 := hp'.1; rw [List.contains_iff_mem.mpr hmem] at h1; cases h1
    · intro r_p τ₀_p hpty hmem
      have h2 := hp'.2
      cases p with
      | projLoans _ τ_p R_p =>
        simp only [AbsProj.ty] at hpty; subst hpty
        dsimp only at h2; dsimp only [AbsProj.regions] at hmem
        rw [List.contains_iff_mem.mpr hmem] at h2; cases h2
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [AbsProj.isProjLoans] at hpl
  exact .expandSymRefMutNested (Or.inr rfl) hlook hshape.1.1.1 hshape.1.1.2 hshape.1.2 hshape.2
    hnoOwnerRef
    (State.freshLoan_of_hasLoan_false hcond.1.1.1) (State.freshSym_of_hasSym_false hcond.1.1.2)
    hupd hcond.1.2 howner huniqOwner hprojs (List.contains_iff_mem.mp hmemReg) hnoOtherOwner'
    hnoOtherR' hcond.2

def reorgExpandSymRefITree? {E : Effect} {R : Type} (Ω : State) (h : Hole) :
    Option (State × ContITreeT E R) :=
  (reorgExpandSymRefInfo? Ω h).map fun (Ω', _ownerId, _ℓ, σ, σ₀, r, τ₀) =>
    (Ω', fun k => applyReorgExpandSymRefITree Ω h σ σ₀ r τ₀ k)

theorem reorgITree_of_reorgExpandSymRefITree? {E : Effect} {R : Type} {Ω Ω' : State}
    {h_hole : Hole} {K : ContITreeT E R}
    (h : reorgExpandSymRefITree? Ω h_hole = some (Ω', K)) (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  simp only [reorgExpandSymRefITree?, Option.map_eq_some_iff] at h
  obtain ⟨⟨Ω₁, ownerId, ℓ, σ, σ₀, r, τ₀⟩, hinfo, hEq⟩ := h
  injection hEq with hΩ hK; subst hΩ; subst hK
  simp only [reorgExpandSymRefInfo?, withNat_eq] at hinfo
  split at hinfo <;> try contradiction
  rename_i σ' r' τ₀' hlook
  split at hinfo <;> try contradiction
  rename_i hflat_noMut
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hflat_noMut
  split at hinfo <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  split at hinfo <;> try contradiction
  rename_i Ω_mid hupd
  obtain ⟨A_owner, hA_mem, hA_res⟩ := exists_of_findSome?_eq_some hinfo
  split at hA_res <;> try contradiction
  rename_i hcond2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond2
  rcases hcond2 with ⟨⟨howner, huniqOwner⟩, hhasOwn⟩
  injection hA_res with hres
  have h1 : Ω₁ = Ω_mid.expandSymRefProjs A_owner.absId Ω.nextLoan σ' Ω.nextSym r' τ₀' := by
    have := congrArg Prod.fst hres; simpa using this.symm
  have h4 : σ = σ' := by
    have := congrArg (fun x => x.2.2.2.1) hres; simpa using this.symm
  have h5 : σ₀ = Ω.nextSym := by
    have := congrArg (fun x => x.2.2.2.2.1) hres; simpa using this.symm
  have h6 : r = r' := by
    have := congrArg (fun x => x.2.2.2.2.2.1) hres; simpa using this.symm
  have h7 : τ₀ = τ₀' := by
    have := congrArg (fun x => x.2.2.2.2.2.2) hres; simpa using this.symm
  subst h1 h4 h5 h6 h7
  exact .expandSymRef (Or.inr rfl) hlook hflat_noMut.1 hflat_noMut.2
    (State.freshLoan_of_hasLoan_false hcond.1.1.1) (State.freshSym_of_hasSym_false hcond.1.1.2)
    hupd hcond.1.2 howner huniqOwner hhasOwn
    (fun ha => by simpa [ha] using hcond.2)

theorem releaseAbsValsNestedI_of_releaseAbsValsNested? {projs : List AbsProj} {Ω Ω' : State}
    {nextU : Unnamed} {nextS : SymId} {vals : List Val}
    {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (h : releaseAbsValsNested? projs Ω nextU nextS vals =
      some (Ω', pairs, nestedPairs, shrPairs)) :
    ReleaseAbsValsNestedI projs Ω vals Ω' pairs nestedPairs shrPairs := by
  induction vals generalizing Ω Ω' nextU nextS pairs nestedPairs shrPairs with
  | nil =>
    simp only [releaseAbsValsNested?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .nil Ω
  | cons v vs ih =>
    simp only [releaseAbsValsNested?] at h
    split at h
    · rename_i hplain; exact .plain hplain (ih h)
    · cases v with
      | borrowShr ℓ τ =>
        simp only at h
        split at h <;> try contradiction
        rename_i hnone
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨Ω₁, ps, nps, sps⟩, hrest, rfl, rfl, rfl, rfl⟩ := h
        exact .sharedBorrow (Option.isNone_iff_eq_none.mp hnone) (ih hrest)
      | borrowMut ℓ v' =>
        simp only at h
        cases v' with
        | ignored τ_in =>
          simp only at h
          split at h
          · rename_i hbt
            simp only [Bool.and_eq_true] at hbt
            split at h <;> try contradiction
            rename_i hcond
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            rcases hcond with ⟨⟨⟨hnone, hsym⟩, hprojs⟩, hnoRef⟩
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
            obtain ⟨⟨Ω₁, ps, nps, sps⟩, hrest, rfl, rfl, rfl, rfl⟩ := h
            exact .mutBorrowPending hbt.1 hbt.2 (Option.isNone_iff_eq_none.mp hnone)
              (State.freshSym_of_hasSym_false hsym) (ih hrest) hprojs hnoRef
          · split at h <;> try contradiction
            rename_i hcond
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
            obtain ⟨⟨Ω₁, ps, nps, sps⟩, hrest, rfl, rfl, rfl, rfl⟩ := h
            exact .mutBorrow (Option.isNone_iff_eq_none.mp hcond.1.2)
              (State.freshSym_of_hasSym_false hcond.2) (ih hrest)
              (Val.ignored τ_in).sizeof_ty.symm rfl hcond.1.1.1 hcond.1.1.2
        | _ =>
          simp only at h
          first
          | contradiction
          | (split at h
             · rename_i hcond
               simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
               simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
               obtain ⟨⟨Ω₁, ps, nps, sps⟩, hrest, rfl, rfl, rfl, rfl⟩ := h
               exact .mutBorrow (Option.isNone_iff_eq_none.mp hcond.1.2)
                 (State.freshSym_of_hasSym_false hcond.2) (ih hrest)
                 (Val.sizeof_ty _).symm rfl hcond.1.1.1 hcond.1.1.2
             · contradiction)
      | _ => contradiction

def reorgEndAbsNestedITree? {E : Effect} {R : Type} (Ω : State) (absId : AbsId) :
    Option (State × ContITreeT E R) :=
  match Ω.findAbs? absId with
  | some A =>
    if A.absId == absId && A.hasNoActiveLoans && A.waitsOn.isEmpty &&
       decide (Ω.UniqueAbsAt absId) && !A.isStatic then
      let Ω_rem := Ω.removeAbs absId
      withNat Ω_rem.nextUnnamed fun nextU =>
      withNat Ω.nextSym fun nextS =>
      match releaseAbsValsNested? A.projs Ω_rem nextU nextS A.vals with
      | some (Ω_mid, pairs, nestedPairs, shrPairs) =>
        match releaseAbsProjs? Ω_mid A.projs with
        | some (Ω_p, links) =>
          (bindShrReleasesITree? Ω_rem shrPairs).map fun K_shr =>
            (Ω_p.removeWaitsOnAll absId,
              fun k => applyReorgEndAbsNestedITree A (Ω.removeAbs A.absId).abs Ω_p links pairs nestedPairs (K_shr k))
        | none => none
      | none => none
    else none
  | none => none

theorem reorgITree_of_reorgEndAbsNestedITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {absId : AbsId} {K : ContITreeT E R}
    (h : reorgEndAbsNestedITree? Ω absId = some (Ω', K)) (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  simp only [reorgEndAbsNestedITree?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i A hA
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hcond
  rcases hcond with ⟨⟨⟨⟨rfl, hnoLoans⟩, hwaits⟩, huniq⟩, hnotSt⟩
  split at h <;> try contradiction
  rename_i Ω_mid pairs nestedPairs shrPairs hrel
  split at h <;> try contradiction
  rename_i Ω_p links hrelP
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨K_shr, hshr, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
  exact .endAbstractionNested (Or.inr rfl) hA hnoLoans hwaits
    (releaseAbsValsNestedI_of_releaseAbsValsNested? hrel)
    (releaseAbsProjsI_of_releaseAbsProjs? hrelP)
    (bindShrReleasesITree_of_bindShrReleasesITree? hshr k) huniq hnotSt

def reorgSplitPendingMutHoleITree? {E : Effect} {R : Type} (Ω : State)
    (h_loan h_bor : Hole) (pipeId : AbsId) :
    Option (State × ContITreeT E R) :=
  match Ω.lookup h_loan, Ω.lookup h_bor with
  | some (.loanMut ℓ τ_in), some (.borrowMut ℓ' v_gb) =>
    if ℓ == ℓ' && h_loan.insideAbs && !h_bor.insideBorrowedValue && !h_bor.insideAbs &&
       τ_in.hasBorrows && τ_in.flatMut && v_gb.canSplitPendingMut &&
       decide (h_loan.UniqueAbsIn Ω) then
      match Ω.update h_bor (.bot (.refMut 0 v_gb.ty)) with
      | some Ω₁ =>
        match Ω₁.findAbs? pipeId with
        | some A_pipe =>
          match A_pipe.projs.findSome? (fun p => match p with
              | .pendingProjBorrows ℓp τp R_reg => if ℓp == ℓ && τp == τ_in then some R_reg else none
              | _ => none) with
          | some R_reg =>
            if SplitPendingArgOK R_reg v_gb τ_in then
              let split := splitPendingByTy R_reg v_gb τ_in
              let (pre_p, suf_p) := splitAtAbsProj (.pendingProjBorrows ℓ τ_in R_reg) A_pipe.projs
              match Ω₁.update h_loan split.1 with
              | some Ω₂ =>
                match Ω₂.findAbs? pipeId with
                | some A_pipe₂ =>
                  if A_pipe₂.projs == pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p &&
                     decide (Ω₂.UniqueAbsAt pipeId) &&
                     splitPendingNoOtherPendBool Ω₂ pipeId pre_p suf_p ℓ split.2.2 then
                    if (match h_loan.root with
                         | .abs absId _ => A_pipe₂.waitsOn.contains absId
                         | _ => Bool.true) then
                      some ((Ω₂.updateAbs pipeId (A_pipe₂.vals ++ split.2.1) (pre_p ++ suf_p ++ split.2.2)).updateAbsNoPureShr
                          pipeId (A_pipe₂.noPureShr || !noShrPipeSymB R_reg v_gb),
                        fun k => applyReorgSplitPendingMutITree Ω h_loan h_bor pipeId ℓ τ_in R_reg pre_p suf_p k)
                    else none
                  else none
                | none => none
              | none => none
            else none
          | none => none
        | none => none
      | none => none
    else none
  | _, _ => none

theorem reorgITree_of_reorgSplitPendingMutHoleITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {h_loan h_bor : Hole} {pipeId : AbsId} {K : ContITreeT E R}
    (h : reorgSplitPendingMutHoleITree? Ω h_loan h_bor pipeId = some (Ω', K))
    (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  simp only [reorgSplitPendingMutHoleITree?] at h
  split at h <;> try contradiction
  rename_i ℓ τ_in ℓ' v_gb hloan hbor
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨rfl, hla⟩, hnb⟩, hna⟩, hbt⟩, hfm⟩, hv⟩, hul⟩
  split at h <;> try contradiction
  rename_i Ω₁ hupd₁
  split at h <;> try contradiction
  rename_i A_pipe _
  split at h <;> try contradiction
  rename_i R_reg _
  split at h <;> try contradiction
  rename_i hsplitOK
  split at h <;> try contradiction
  rename_i Ω₂ hupd₂
  split at h <;> try contradiction
  rename_i A_pipe₂ hpipe₂
  split at h <;> try contradiction
  rename_i hcond₂
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond₂
  rcases hcond₂ with ⟨⟨hprojs, huniq₂⟩, hnoOther⟩
  cases hroot : h_loan.root <;> simp only [hroot] at h <;>
    split at h <;> try contradiction
  · rename_i hwaits
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .splitPendingMutBorrow hloan hla hbor hnb hna ⟨hbt, hfm⟩ hv hupd₁ hupd₂
      hpipe₂ hprojs hul huniq₂ hsplitOK (splitPendingNoOtherPend_of_bool hnoOther)
      (by simp [hroot])
  · rename_i absId_r idx_r hwaits
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .splitPendingMutBorrow hloan hla hbor hnb hna ⟨hbt, hfm⟩ hv hupd₁ hupd₂
      hpipe₂ hprojs hul huniq₂ hsplitOK (splitPendingNoOtherPend_of_bool hnoOther)
      (by simpa [hroot, List.contains_eq_mem] using hwaits)

def reorgSplitPendingMutMultiITree? {E : Effect} {R : Type} (Ω : State) (ℓ : Loan) :
    Option (State × ContITreeT E R) :=
  (reorgSplitPendingMutMultiInfo? Ω ℓ).map fun (Ω', h_loan, h_bor, τ_in, targets) =>
    (Ω', fun k => applyReorgSplitPendingMultiITree Ω h_loan h_bor ℓ τ_in targets k)

theorem reorgITree_of_reorgSplitPendingMutMultiITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {ℓ : Loan} {K : ContITreeT E R}
    (h : reorgSplitPendingMutMultiITree? Ω ℓ = some (Ω', K))
    (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  simp only [reorgSplitPendingMutMultiITree?, Option.map_eq_some_iff] at h
  obtain ⟨⟨Ω₁_res, h_loan, h_bor, τ_in, targets⟩, hinfo, hEq⟩ := h
  injection hEq with hΩ hK; subst hΩ; subst hK
  simp only [reorgSplitPendingMutMultiInfo?] at hinfo
  split at hinfo <;> try contradiction
  rename_i h_loan' h_bor' _ _
  split at hinfo <;> try contradiction
  rename_i ℓ₁ τ_in' ℓ' v_gb hloan hbor
  split at hinfo <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hla⟩, hnb⟩, hna⟩, hbt⟩, hnm⟩, hv⟩, hul⟩
  split at hinfo <;> try contradiction
  rename_i Ω₁ hupd₁
  split at hinfo <;> try contradiction
  rename_i hsplitCond
  rcases (Bool.and_eq_true _ _).mp hsplitCond with ⟨hsplit2, hsplitOK⟩
  rcases (Bool.and_eq_true _ _).mp hsplit2 with ⟨hsplit1, hdisj⟩
  rcases (Bool.and_eq_true _ _).mp hsplit1 with ⟨hne, hnd⟩
  split at hinfo <;> try contradiction
  rename_i Ω₂ hupd₂
  split at hinfo <;> try contradiction
  rename_i hcond₂
  rcases (Bool.and_eq_true _ _).mp hcond₂ with ⟨hcond₂', hnpb⟩
  rcases (Bool.and_eq_true _ _).mp hcond₂' with ⟨hcond₂'', htno⟩
  rcases (Bool.and_eq_true _ _).mp hcond₂'' with ⟨hpipes, hnoOther⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
  rcases hinfo with ⟨rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  exact .splitPendingMutBorrowMulti (fun hnil => by rw [hnil] at hne; cases hne)
    (of_decide_eq_true hnd) (targetsDisjoint_of_bool hdisj)
    hloan hla hbor hnb hna ⟨hbt, hnm⟩ hv hupd₁ hupd₂
    (splitPendingPipes_of_bool hpipes) hul hsplitOK
    (splitPendingNoOtherPendMulti_of_bool hnoOther)
    (fun t ht => List.all_eq_true.mp htno t ht)
    (noPendNestedBor_of_bool hnpb)

def runReorgStepITree? {E : Effect} {R : Type} (Ω : State) (step : ReorgStep) :
    Option (State × ContITreeT E R) :=
  match step with
  | .endMut ℓ =>
    match Ω.findMutLoanHole? ℓ, Ω.findMutBorrowHole? ℓ with
    | some h_loan, some h_bor =>
      (reorgEndMutHole? Ω h_loan h_bor).map fun Ω' =>
        (Ω', fun k => applyReorgEndMutITree Ω h_loan h_bor k)
    | _, _ => none
  | .endMutHole h_loan h_bor =>
    (reorgEndMutHole? Ω h_loan h_bor).map fun Ω' =>
      (Ω', fun k => applyReorgEndMutITree Ω h_loan h_bor k)
  | .endShrBor ℓ =>
    match Ω.findShrResBorrowHole? ℓ, Ω.findSharedLoanHole? ℓ with
    | some h_bor, some h_loan =>
      (reorgEndShrBorHole? Ω h_bor h_loan).map fun Ω' => (Ω', fun k => k)
    | _, _ => none
  | .endShrBorHole h_bor h_loan =>
    (reorgEndShrBorHole? Ω h_bor h_loan).map fun Ω' => (Ω', fun k => k)
  | .endShrLoan ℓ =>
    match Ω.findSharedLoanHole? ℓ with
    | some h_loan =>
      (reorgEndShrLoanHole? Ω h_loan).map fun Ω' =>
        (Ω', fun k => applyReorgEndShrLoanITree Ω h_loan k)
    | none => none
  | .activateReserved ℓ =>
    match Ω.findSharedLoanHole? ℓ, Ω.findResBorrowHole? ℓ with
    | some h_loan, some h_bor =>
      (reorgActivateReservedHole? Ω h_loan h_bor).map fun Ω' => (Ω', fun k => k)
    | _, _ => none
  | .endAbs absId => reorgEndAbsITree? Ω absId
  | .endAbsNested absId => reorgEndAbsNestedITree? Ω absId
  | .splitPendingMut ℓ =>
    if shouldUseSplitPendingMulti Ω ℓ then
      reorgSplitPendingMutMultiITree? Ω ℓ
    else
      match Ω.findMutLoanHole? ℓ, Ω.findMutBorrowHole? ℓ,
            Ω.abs.findSome? (fun B =>
              if B.projs.any (fun p => p.isPendingProjBorrows && p.containsLoan ℓ) then some B.absId else none) with
      | some h_loan, some h_bor, some pipeId => reorgSplitPendingMutHoleITree? Ω h_loan h_bor pipeId
      | _, _, _ => none
  | .splitPendingMutMulti ℓ => reorgSplitPendingMutMultiITree? Ω ℓ
  | .splitPendingMutHole h_loan h_bor pipeId =>
    reorgSplitPendingMutHoleITree? Ω h_loan h_bor pipeId
  | .expandPair h => reorgExpandPairITree? Ω h
  | .expandSymPair h => reorgExpandSymPairITree? Ω h
  | .expandSymRefMut h => reorgExpandSymRefMutITree? Ω h
  | .expandSymRefMutNested h => reorgExpandSymRefMutNestedITree? Ω h
  | .expandSymRef h => reorgExpandSymRefITree? Ω h
  | .dropStaticMut h_bor => (reorgDropStaticMut? Ω h_bor).map fun Ω' => (Ω', fun k => k)
  | .dropStaticLoanMut absId idx => (dropStaticLoanMut? Ω absId idx).map fun Ω' => (Ω', fun k => k)
  | .freezeStatic h_bor absId idx => (reorgFreezeStatic? Ω h_bor absId idx).map fun Ω' => (Ω', fun k => k)
  | .clearStaticAbs absId => (reorgClearStaticAbs? Ω absId).map fun Ω' => (Ω', fun k => k)

theorem reorgITree_of_runReorgStepITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {step : ReorgStep} {K : ContITreeT E R}
    (h : runReorgStepITree? Ω step = some (Ω', K)) (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  cases step with
  | endMut ℓ =>
    simp only [runReorgStepITree?] at h
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨Ω₁, h₁, rfl, rfl⟩ := h; exact reorgITree_of_endMutHole? h₁ k
  | endMutHole h_loan h_bor =>
    simp only [runReorgStepITree?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨Ω₁, h₁, rfl, rfl⟩ := h; exact reorgITree_of_endMutHole? h₁ k
  | endShrBor ℓ =>
    simp only [runReorgStepITree?] at h
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨Ω₁, h₁, rfl, rfl⟩ := h; exact reorgITree_of_endShrBorHole? h₁ k
  | endShrBorHole h_bor h_loan =>
    simp only [runReorgStepITree?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨Ω₁, h₁, rfl, rfl⟩ := h; exact reorgITree_of_endShrBorHole? h₁ k
  | endShrLoan ℓ =>
    simp only [runReorgStepITree?] at h
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨Ω₁, h₁, rfl, rfl⟩ := h; exact reorgITree_of_endShrLoanHole? h₁ k
  | activateReserved ℓ =>
    simp only [runReorgStepITree?] at h
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨Ω₁, h₁, rfl, rfl⟩ := h; exact reorgITree_of_activateReservedHole? h₁ k
  | endAbs absId =>
    simp only [runReorgStepITree?] at h; exact reorgITree_of_reorgEndAbsITree? h k
  | endAbsNested absId =>
    simp only [runReorgStepITree?] at h; exact reorgITree_of_reorgEndAbsNestedITree? h k
  | splitPendingMut ℓ =>
    simp only [runReorgStepITree?] at h
    split at h
    · exact reorgITree_of_reorgSplitPendingMutMultiITree? h k
    · split at h <;> try contradiction
      exact reorgITree_of_reorgSplitPendingMutHoleITree? h k
  | splitPendingMutMulti ℓ =>
    simp only [runReorgStepITree?] at h; exact reorgITree_of_reorgSplitPendingMutMultiITree? h k
  | splitPendingMutHole h_loan h_bor pipeId =>
    simp only [runReorgStepITree?] at h; exact reorgITree_of_reorgSplitPendingMutHoleITree? h k
  | expandPair h_hole =>
    simp only [runReorgStepITree?] at h; exact reorgITree_of_reorgExpandPairITree? h k
  | expandSymPair h_hole =>
    simp only [runReorgStepITree?] at h; exact reorgITree_of_reorgExpandSymPairITree? h k
  | expandSymRefMut h_hole =>
    simp only [runReorgStepITree?] at h; exact reorgITree_of_reorgExpandSymRefMutITree? h k
  | expandSymRefMutNested h_hole =>
    simp only [runReorgStepITree?] at h; exact reorgITree_of_reorgExpandSymRefMutNestedITree? h k
  | expandSymRef h_hole =>
    simp only [runReorgStepITree?] at h; exact reorgITree_of_reorgExpandSymRefITree? h k
  | dropStaticMut h_bor =>
    simp only [runReorgStepITree?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨Ω₁, h₁, rfl, rfl⟩ := h
    simp only [reorgDropStaticMut?] at h₁
    split at h₁ <;> try contradiction
    rename_i ℓ v_plain hlook
    split at h₁ <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at hcond
    rcases hcond with ⟨⟨⟨hnb, hna⟩, hpl⟩, ⟨A, τ⟩, hfind⟩
    obtain ⟨hA, hst, hloan, hnoBor, hnr⟩ := findStaticLoanMut?_spec hfind
    exact .dropStaticMut hlook hnb hna hpl hA hst hloan hnoBor hnr h₁
  | dropStaticLoanMut absId idx =>
    simp only [runReorgStepITree?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨Ω₁, h₁, rfl, rfl⟩ := h
    simp only [dropStaticLoanMut?] at h₁
    split at h₁ <;> try contradiction
    rename_i A hA
    split at h₁ <;> try contradiction
    rename_i ℓ τ _
    split at h₁ <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨rfl, hst⟩, hv⟩, hnb⟩, hfl⟩, hu⟩
    injection h₁ with hEq; subst hEq
    exact .dropStaticLoanMut hA hst hv
      (State.not_containsBorrowMut_of_hasBorrowMut_false hnb)
      (State.freshLoan_of_hasLoan_false hfl) hu
  | freezeStatic h_bor absId idx =>
    simp only [runReorgStepITree?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨Ω_out, h₁, rfl, rfl⟩ := h
    simp only [reorgFreezeStatic?] at h₁
    split at h₁ <;> try contradiction
    rename_i ℓ_leak ℓ_s v_plain hlook
    split at h₁ <;> try contradiction
    rename_i hborPos
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hborPos
    split at h₁ <;> try contradiction
    rename_i Ω₁ hupd
    split at h₁ <;> try contradiction
    rename_i A hA
    split at h₁ <;> try contradiction
    rename_i ℓ' τ _
    split at h₁ <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hst⟩, hpt⟩, hnoBor⟩, hnr⟩, hv⟩, hnbm⟩, hfl⟩, hnbr⟩, hu⟩
    injection h₁ with hEq; subst hEq
    exact .freezeStatic hlook hborPos.1 hborPos.2 hpt hupd
      (State.not_containsBorrowMut_of_hasBorrowMut_false hnbm) hA hst hv hnoBor hnr hu
      (State.freshLoan_of_hasLoan_false hfl)
      (State.not_containsBorrowRes_of_hasBorrowRes_false hnbr)
  | clearStaticAbs absId =>
    simp only [runReorgStepITree?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨Ω₁, h₁, rfl, rfl⟩ := h
    simp only [reorgClearStaticAbs?] at h₁
    split at h₁ <;> try contradiction
    rename_i A hA
    split at h₁ <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, hst⟩, hv⟩, hp⟩, hw⟩, hnoW⟩, hu⟩
    injection h₁ with hEq; subst hEq
    refine .clearStaticAbs hA hst ⟨hv, hp⟩ hw ?_ hu
    intro C hC hmem
    have hC' := List.all_eq_true.mp hnoW C hC
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hC'
    exact hC' hmem

def reorgStepsITree? {E : Effect} {R : Type} (Ω : State)
    (steps : List ReorgStep) :
    Option (State × ContITreeT E R) :=
  match steps with
  | [] => some (Ω, fun k => k)
  | s :: ss =>
    match runReorgStepITree? Ω s with
    | some (Ω₁, K₁) =>
      match reorgStepsITree? Ω₁ ss with
      | some (Ω₂, K₂) => some (Ω₂, fun k => K₁ (K₂ k))
      | none => none
    | none => none

theorem reorgITree_of_reorgStepsITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {steps : List ReorgStep} {K : ContITreeT E R}
    (h : reorgStepsITree? Ω steps = some (Ω', K)) (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  induction steps generalizing Ω Ω' K with
  | nil =>
    simp only [reorgStepsITree?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .none
  | cons s ss ih =>
    simp only [reorgStepsITree?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K₁ h₁
    split at h <;> try contradiction
    rename_i Ω₂ K₂ h₂
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .seq (reorgITree_of_runReorgStepITree? h₁ (K₂ k)) (ih h₂)

def runPostReorgLoopITree {E : Effect} {R : Type} (pick : State → Option ReorgStep)
    (n : Nat) (Ω : State) :
    State × ContITreeT E R :=
  match n with
  | 0 => (Ω, fun k => k)
  | n + 1 =>
    match pick Ω with
    | some step =>
      match runReorgStepITree? Ω step with
      | some (Ω₁, K₁) =>
        let (Ω₂, K₂) := runPostReorgLoopITree pick n Ω₁
        (Ω₂, fun k => K₁ (K₂ k))
      | none => (Ω, fun k => k)
    | none => (Ω, fun k => k)

theorem reorgITree_of_runPostReorgLoopITree {E : Effect} {R : Type}
    (pick : State → Option ReorgStep) (n : Nat) (Ω : State) (k : ContITree E R) :
    ReorgITree Ω (runPostReorgLoopITree (E := E) (R := R) pick n Ω).1 k
      ((runPostReorgLoopITree (E := E) (R := R) pick n Ω).2 k) := by
  induction n generalizing Ω with
  | zero => exact .none
  | succ n ih =>
    simp only [runPostReorgLoopITree]
    cases pick Ω with
    | none => exact .none
    | some step =>
      cases hstep : runReorgStepITree? (E := E) (R := R) Ω step with
      | none => simp only [hstep]; exact .none
      | some res => simp only [hstep]; exact .seq (reorgITree_of_runReorgStepITree? hstep _) (ih res.1)

def reorgAutoITree? {E : Effect} {R : Type} (fixedAbs : List AbsId) (Ω : State)
    (s : Stmt) (retVar : Var := "ret") (prog : Prog := []) :
    Option (State × ContITreeT E R) :=
  (pickReorgForStmt? fixedAbs Ω s retVar prog).bind (fun step => runReorgStepITree? Ω step)

theorem reorgITree_of_reorgAutoITree? {E : Effect} {R : Type} {fixedAbs : List AbsId}
    {Ω Ω' : State} {s : Stmt} {retVar : Var} {prog : Prog} {K : ContITreeT E R}
    (h : reorgAutoITree? fixedAbs Ω s retVar prog = some (Ω', K)) (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  simp only [reorgAutoITree?, Option.bind_eq_some_iff] at h
  obtain ⟨step, _, hstep⟩ := h
  exact reorgITree_of_runReorgStepITree? hstep k

end LeanDev.LLBCSharp
