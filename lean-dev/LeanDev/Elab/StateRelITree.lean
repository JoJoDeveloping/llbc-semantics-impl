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
  | .sym σ _ =>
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
  | _, _, .borrowRes _ _ => none
  | nextId, _, .borrowShr ℓ τ =>
    some ([{ absId := nextId, regions := regions, vals := [.borrowShr ℓ τ] }], nextId + 1,
      fun k ρ => k (ρ.setBack nextId fun _ => .ret []))
  | nextId, m_u, .loanShr ℓ w =>
    some ([{ absId := nextId, regions := regions, vals := [.loanShr ℓ w] }], nextId + 1,
      fun k => synthesizeToAbsSharedLoanITree m_u w nextId k)
  | nextId, _, .loanMut ℓ τ =>
    some ([{ absId := nextId, regions := regions, vals := [.loanMut ℓ τ] }], nextId + 1,
      fun k ρ => k (ρ.setBack nextId fun _ => .ret []))
  | nextId, m_u, .borrowMut ℓ w =>
    if w.hasNoBorrowsOrBot then
      match toAbsAuto? (nextId + 1) regions w with
      | some (As, nextId') =>
        some ([{ absId := nextId, regions := regions
                 vals := .borrowMut ℓ (.ignored w.ty) :: As.flatMap RegionAbs.vals }],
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
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ | borrowRes _ _
  | borrowShr _ _ | loanShr _ _ _ | loanMut _ _ => rfl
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
  | borrowRes _ _ => simp [toAbsITree?] at h
  | borrowShr ℓ τ =>
    simp only [toAbsITree?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact .sharedBorrow nextId₀ regions ℓ τ
  | loanShr ℓ w _ =>
    simp only [toAbsITree?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact .sharedLoan nextId₀ regions ℓ w
  | loanMut ℓ τ =>
    simp only [toAbsITree?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact .mutLoan nextId₀ regions ℓ τ
  | borrowMut ℓ w _ =>
    simp only [toAbsITree?] at h
    split at h <;> try contradiction
    rename_i hnb
    split at h <;> try contradiction
    rename_i As_i nextId' hto
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨hinner, _, hcon⟩ := toAbsAuto?_spec hto
    have hnotMem : nextId₀ ∉ As_i.map RegionAbs.absId :=
      fun hmem => Nat.not_succ_le_self _ (hcon _ hmem).1
    exact .mutBorrow nextId₀ regions hnb hinner hnotMem w.sizeof_ty.symm rfl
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
  have hstep := StateRelITree.toAbs (k_r := k) hlook (.empty hplain) List.nodup_nil (by nofun)
  rw [State.pushAbsList_nil] at hstep; exact hstep

theorem StateRelITree.absPerm_append_comm {E : Effect} {R : Type} {Ω_l : State} {A : RegionAbs}
    {vs₁ vs₂ : List Val} {k : ContITree E R} (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = vs₁ ++ vs₂) (huniq : Ω_l.UniqueAbsAt A.absId) :
    StateRelITree Ω_l (Ω_l.updateAbsVals A.absId (vs₂ ++ vs₁)) k
      (synthesizeAbsPermITree A (vs₂ ++ vs₁) k) := by
  refine StateRelITree.absPerm hA ?_ huniq; rw [hvals]; exact List.perm_append_comm

private theorem findAbs?_pushAbs_self {Ω : State} {A : RegionAbs}
    (hf : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).findAbs? A.absId = some A ∧ (Ω.pushAbs A).UniqueAbsAt A.absId := by
  have hnone : Ω.abs.find? (fun B => B.absId == A.absId) = none :=
    List.find?_eq_none.mpr fun B hB => by
      simp only [beq_iff_eq]; exact fun hEq => hf ⟨B, hB, hEq⟩
  have hzero : Ω.abs.countP (fun B => B.absId == A.absId) = 0 :=
    List.countP_eq_zero.mpr fun B hB => by
      simp only [beq_iff_eq]; exact fun hEq => hf ⟨B, hB, hEq⟩
  simp [State.findAbs?, State.UniqueAbsAt, State.pushAbs, List.find?_append, hnone,
    List.countP_append, hzero]

private theorem updateAbsVals_pushAbs_self {Ω : State} {A : RegionAbs}
    (hf : Ω.FreshAbsId A.absId) (vals' : List Val) :
    (Ω.pushAbs A).updateAbsVals A.absId vals' = Ω.pushAbs { A with vals := vals' } := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.updateAbsVals, State.mk.injEq, true_and, List.map_append]
    congr 1
    · induction abs with
      | nil => rfl
      | cons B Bs ih =>
        have hB : B.absId ≠ A.absId := fun hEq => hf ⟨B, List.mem_cons_self, hEq⟩
        have hf' : State.FreshAbsId { env := env, abs := Bs } A.absId :=
          fun ⟨C, hC, hEq⟩ => hf ⟨C, List.mem_cons_of_mem _ hC, hEq⟩
        simp only [List.map_cons, List.cons.injEq, beq_false_of_ne hB, Bool.false_eq_true, ↓reduceIte,
          true_and]
        exact ih hf'
    · simp

theorem StateRelITree.le_intro_empty_abs {E : Effect} {R : Type} {Ω : State}
    {absId : AbsId} {regions : List RegionVar} {k : ContITree E R}
    (hfreshAbs : Ω.FreshAbsId absId)
    (hfreshAnon : Ω (.unnamed Ω.nextUnnamed) = none) :
    StateRelITree Ω (Ω.pushAbs { absId := absId, regions := regions, vals := [] }) k
      (fun ρ => k ((ρ.setVar (.anon Ω.nextUnnamed) (.lit .unit)).setBack absId (fun _ => .ret []))) := by
  let u := Ω.nextUnnamed
  let A₁ : RegionAbs := { absId := absId, regions := regions, vals := [.lit .unit] }
  let k_mid : ContITree E R := fun ρ => k (ρ.setBack absId (fun _ => .ret []))
  have h1 : StateRelITree Ω (Ω.set (.unnamed u) (.lit .unit)) k_mid
      (fun ρ => ITree.bind (.ret (.lit .unit)) fun dv => k ((ρ.setVar (.anon u) dv).setBack absId (fun _ => .ret []))) :=
    StateRelITree.anonValue hfreshAnon rfl (.lit .unit)
  have h2 : StateRelITree (Ω.set (.unnamed u) (.lit .unit)) (Ω.pushAbs A₁) k k_mid := by
    have ht := StateRelITree.toAbs (State.set_self Ω (.unnamed u) (.lit .unit))
      (ToAbsITree.plain absId regions rfl (k := k)) (by simp)
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hfreshAbs)
    rwa [State.erase_set_of_none hfreshAnon] at ht
  obtain ⟨hfind, huniq⟩ := findAbs?_pushAbs_self (Ω := Ω) (A := A₁) hfreshAbs
  have h3 : StateRelITree (Ω.pushAbs A₁) (Ω.pushAbs { A₁ with vals := [] }) k k := by
    have hcl := StateRelITree.absClearValue (k_r := k) hfind (v := .lit .unit) rfl (pre := []) (suf := []) rfl huniq
    rwa [List.nil_append, updateAbsVals_pushAbs_self (Ω := Ω) (A := A₁) hfreshAbs []] at hcl
  refine StateRelITree.congr (.trans h1 (.trans h2 h3)) ?_
  intro ρ; simp only [ITree.bind_ret, u]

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
    (k : ContITree E R) :
    StateRelITree (Ω₁.set (.unnamed u) (.borrowMut ℓ_outer (.loanMut ℓ_inner τ)))
      (Ω₁.pushAbs { absId := absId, regions := regions,
                     vals := [.borrowMut ℓ_outer (.ignored τ), .loanMut ℓ_inner τ] })
      k (synthesizeToAbsMutBorrowITree
          (fun ρ => match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.panic)
          (.loanMut ℓ_inner τ) [{ absId := absId + 1, regions := [], vals := [.loanMut ℓ_inner τ] }] absId k) := by
  have ht := StateRelITree.toAbs (State.set_self Ω₁ (.unnamed u) (.borrowMut ℓ_outer (.loanMut ℓ_inner τ)))
    (ToAbsITree.mutBorrow absId regions rfl (.mutLoan (absId + 1) [] ℓ_inner τ) (by simp) rfl rfl (k := k))
    (by simp) (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hfreshAbs.set _ _)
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
    (hnotInAbs : h.insideAbs = Bool.false := by decide) :
    StateRelITree Ω_l
      (Ω₁.pushAbs { absId := absId, regions := regions,
                     vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_new τ] })
      k (reborrowAbsContITree u ℓ_new τ absId f_v k) :=
  .congr (.trans
    (StateRelITree.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr hnotInAbs)
    (toAbs_mutBorrow_mutLoan hfreshAnon hfreshAbs k))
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
    (hhasAddr : h.hasLLBCAddr = Bool.true := by decide) :
    StateRelITree Ω_l
      (Ω₁.pushAbs { absId := absId, regions := regions,
                     vals := [.borrowMut ℓ_new (.ignored τ), .loanMut ℓ₀ τ] })
      k (reborrowAbsContITree u ℓ₀ τ absId f_v k) :=
  .congr (.trans
    (StateRelITree.freshMutLoan' hlook hfreshLoan hupd hfreshAnon he rfl rfl hnotInShr hnotInAbs
      (eqUpToRegions_stateValTy_of_ty_eq Ω_l rfl) hhasAddr)
    (toAbs_mutBorrow_mutLoan hfreshAnon hfreshAbs k))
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
    (hhasAddr : h.hasLLBCAddr = Bool.true := by decide) :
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
      (ToAbsITree.mutBorrow absId regions hnoBorBot (.empty hnoLoanBor) (by simp) hsize hvty (k := k))
      (by simp) (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hfreshAbs.set _ _)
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
      exact .botCongr (h := .id (.var x)) hlook rfl hty trivial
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
    | bot _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
        if As.all (fun A => !Ω.hasAbsId A.absId) then
          some ((Ω.erase (.unnamed u)).pushAbsList As, K)
        else none
      | none => none
    | none => none
  | .anonMutBorToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ v) =>
      if v.hasNoBorrowsOrBot && v.hasNoLoansOrBorrows && !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored v.ty)] }],
          fun k => synthesizeToAbsMutBorrowITree (anonReaderITree u) v [] absId k)
      else none
    | _ => none
  | .anonMutBorMutLoanToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) =>
      if !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }],
          fun k => synthesizeToAbsMutBorrowITree (anonReaderITree u) (.loanMut ℓ₁ τ)
            [{ absId := absId + 1, regions := [], vals := [.loanMut ℓ₁ τ] }] absId k)
      else none
    | _ => none
  | .anonMutBorShrLoanToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ₀ (.loanShr ℓ₁ v)) =>
      if v.hasNoBorrowsOrBot && !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored v.ty), .loanShr ℓ₁ v] }],
          fun k => synthesizeToAbsMutBorrowITree (anonReaderITree u) (.loanShr ℓ₁ v)
            [{ absId := absId + 1, regions := [], vals := [.loanShr ℓ₁ v] }] absId k)
      else none
    | _ => none
  | .anonShrBorToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowShr ℓ τ) =>
      if !Ω.hasAbsId absId then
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
           decide (h.UniqueAbsIn Ω) && !h.insideSharedValue && !h.insideAbs then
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
           !h.insideSharedValue && !h.insideAbs && h.hasLLBCAddr then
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
           !h.insideSharedValue && !h.insideAbs && h.hasLLBCAddr then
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
         splitPairs.all (fun p => p.2 != ℓ₁) && (splitPairs.map Prod.snd).Nodup then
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
         splitPairs.all (fun p => p.2 != ℓ₁) && (splitPairs.map Prod.snd).Nodup then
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
  | ⟨id, regs, vs⟩ :: rest =>
    if id == absId then { absId := id, regions := regs, vals := vals' } :: updateAbsValsList absId vals' rest
    else { absId := id, regions := regs, vals := vs } :: updateAbsValsList absId vals' rest

private theorem updateAbsValsList_eq (absId : AbsId) (vals' : List Val) (xs : List RegionAbs) :
    updateAbsValsList absId vals' xs =
      xs.map (fun A => if A.absId == absId then { A with vals := vals' } else A) := by
  induction xs with
  | nil => rfl
  | cons A rest ih =>
    cases A with | mk id regs vs =>
    simp only [updateAbsValsList, List.map_cons, ih]
    split <;> rfl

private def updateAbsValsStrict (Ω : State) (absId : AbsId) (vals' : List Val) : State :=
  { Ω with abs := updateAbsValsList absId vals' Ω.abs }

private theorem updateAbsValsStrict_eq (Ω : State) (absId : AbsId) (vals' : List Val) :
    updateAbsValsStrict Ω absId vals' = Ω.updateAbsVals absId vals' := by
  simp [updateAbsValsStrict, State.updateAbsVals, updateAbsValsList_eq]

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

def runStateRelStepITree? {E : Effect} {R : Type} (Ω : State) (s : StateRelStep) :
    Option (State × ContITreeT E R) :=
  match s with
  | .eraseAnon _ | .eraseAllAnons | .freshSharedLoan _ _ | .absEndSharedLoan _
  | .absEndDupSharedBorrow _ _ _ | .absClearValue _ _ | .absDeconstructPair _ _
  | .absDeconstructSum _ _ | .clearAbs _ | .substLoan _ _ =>
    (runAbsUpdateStepStrict? Ω s).map (fun Ω' => (Ω', fun k => k))
  | .mergeUnion absId₀ absId₁ newAbsId =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let A_new : RegionAbs :=
        { absId := newAbsId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ A₁.vals }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         !Ω_rem.hasAbsId newAbsId &&
         !(A₀.loansMut.any fun ℓ => A₁.containsBorrowMut ℓ && A_new.containsLoanMut ℓ) then
        some (Ω_rem.pushAbs A_new, fun k => synthesizeMergeAbsITree A₀ A₁ A_new k)
      else none
    | _, _ => none
  | .mergeMutCancel absId₀ absId₁ newAbsId ℓ τ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let (pre₀, suf₀) := splitAtVal (.loanMut ℓ τ) A₀.vals
      let (pre₁, suf₁) := splitAtVal (.borrowMut ℓ (.ignored τ)) A₁.vals
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let A_new : RegionAbs :=
        { absId := newAbsId, regions := A₀.regions ++ A₁.regions, vals := (pre₀ ++ suf₀) ++ (pre₁ ++ suf₁) }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         A₀.vals == pre₀ ++ [.loanMut ℓ τ] ++ suf₀ &&
         A₁.vals == pre₁ ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁ &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoan ℓ && !A_new.containsLoan ℓ &&
         !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') then
        some (Ω_rem.pushAbs A_new, fun k => synthesizeMergeAbsITree A₀ A₁ A_new k)
      else none
    | _, _ => none
  | .mergeShrCancel absId₀ absId₁ newAbsId ℓ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      match findLoanShrVal? ℓ A₀.vals, splitAtBorrowShr ℓ A₁.vals with
      | some _, some (pre₁, τ, suf₁) =>
        let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
        let A_new : RegionAbs :=
          { absId := newAbsId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ (pre₁ ++ suf₁) }
        if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
           A₁.vals == pre₁ ++ [.borrowShr ℓ τ] ++ suf₁ &&
           decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
           !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoanShr ℓ &&
           !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') then
          some (Ω_rem.pushAbs A_new, fun k => synthesizeMergeAbsITree A₀ A₁ A_new k)
        else none
      | _, _ => none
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
  | .pushEmptyAbs absId regions =>
    if !Ω.hasAbsId absId then
      withNat Ω.nextUnnamed fun u =>
      some (Ω.pushAbs { absId := absId, regions := regions, vals := [] },
        fun k ρ => k ((ρ.setVar (.anon u) (.lit .unit)).setBack absId (fun _ => .ret [])))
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
    refine .toAbs hlook (toAbsITree_of_toAbsITree? hto k) (toAbsITree_of_toAbsITree? hto k).nodup_absId ?_
    intro A hA
    have hfa := List.all_eq_true.mp hall A hA
    simp only [Bool.not_eq_true'] at hfa
    exact State.freshAbsId_of_hasAbsId_false hfa
  | anonMutBorToAbs u absId regions =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .toAbs hlook
      (.mutBorrow absId regions hcond.1.1 (.empty hcond.1.2) (by simp) v.sizeof_ty.symm rfl)
      (by simp) (fun A hA => by simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hcond.2)
  | anonMutBorMutLoanToAbs u absId regions =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ ℓ₁ τ hlook
    split at h <;> try contradiction
    rename_i hf; simp only [Bool.not_eq_true'] at hf
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .toAbs hlook
      (.mutBorrow absId regions rfl (.mutLoan (absId + 1) [] ℓ₁ τ) (by simp) rfl rfl)
      (by simp) (fun A hA => by simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hf)
  | anonMutBorShrLoanToAbs u absId regions =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ ℓ₁ v hlook
    split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .toAbs hlook
      (.mutBorrow (v := .loanShr ℓ₁ v) absId regions hcond.1 (.sharedLoan (absId + 1) [] ℓ₁ v)
        (by simp) v.sizeof_ty.symm rfl)
      (by simp) (fun A hA => by simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hcond.2)
  | anonShrBorToAbs u absId regions =>
    simp only [runStateRelStepPart1ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ τ hlook
    split at h <;> try contradiction
    rename_i hf; simp only [Bool.not_eq_true'] at hf
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .toAbs hlook (.sharedBorrow absId regions ℓ τ) (by simp)
      (fun A hA => by simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hf)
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
    rcases hcond with ⟨⟨⟨⟨⟨hfL, hfA⟩, hfAbs⟩, huniq⟩, hns⟩, hna⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .le_reborrow_mutBorrow_abs hlook (State.freshLoan_of_hasLoan_false hfL) hupd
      (Option.isNone_iff_eq_none.mp hfA) (State.freshAbsId_of_hasAbsId_false hfAbs)
      (holeOrValITree_of_holeOrValITree? hf_v) v.sizeof_ty.symm huniq
      (eqUpToRegions_stateValTy_of_ty_eq Ω rfl) hns hna
  | reborrowMutLoanAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStepPart2ITree?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i ℓ₀ τ hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hfL, hfA⟩, hfAbs⟩, hns⟩, hna⟩, haddr⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .le_reborrow_mutLoan_abs hlook (State.freshLoan_of_hasLoan_false hfL) hupd
      (Option.isNone_iff_eq_none.mp hfA) (State.freshAbsId_of_hasAbsId_false hfAbs)
      (holeOrValITree_of_holeOrValITree? hf_v) hns hna haddr
  | freshMutLoanAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStepPart2ITree?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hnlb, hnbb⟩, hfL⟩, hfA⟩, hfAbs⟩, hns⟩, hna⟩, haddr⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f_v, hf_v, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .le_fresh_mutLoan_abs hlook hnlb hnbb (State.freshLoan_of_hasLoan_false hfL) hupd
      (Option.isNone_iff_eq_none.mp hfA) (State.freshAbsId_of_hasAbsId_false hfAbs)
      (holeOrValITree_of_holeOrValITree? hf_v) v.sizeof_ty.symm
      (eqUpToRegions_stateValTy_of_ty_eq Ω rfl) rfl hns hna haddr
  | reborrowSharedLoan h_loan ℓ₁ v_keep v_fresh rewHoles splits absId regions =>
    simp only [runStateRelStepPart2ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨hp, hfL⟩, hfAbs⟩, hnd⟩, hui⟩, hu⟩, hfs⟩, hnes⟩, hnds⟩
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
      hnds (rewriteBorrowShrList_of_runRewriteBorrowShrList? hrewSp)
  | reborrowSharedBorrow h_loan ℓ₁ v_keep v_fresh rewHoles splits absId regions =>
    simp only [runStateRelStepPart2ITree?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨hp, hfL⟩, hfAbs⟩, hnd⟩, hui⟩, hu⟩, hfs⟩, hnes⟩, hnds⟩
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
      hnds (rewriteBorrowShrList_of_runRewriteBorrowShrList? hrewSp)
  | _ => simp [runStateRelStepPart2ITree?] at h

private theorem stateRelITree_of_noopStep {E : Effect} {R : Type}
    {Ω Ω' : State} {step : StateRelStep}
    (h : runStateRelStep? Ω step = some Ω') (k : ContITree E R)
    (hnoop : (match step with
      | .eraseAnon _ | .eraseAllAnons | .freshSharedLoan _ _ | .absEndSharedLoan _
      | .absEndDupSharedBorrow _ _ _ | .absClearValue _ _ | .absDeconstructPair _ _
      | .absDeconstructSum _ _ | .clearAbs _ | .substLoan _ _ => True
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
    exact .absEndSharedLoan hcond.1.1 hlook
      (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hcond.1.2)
      hupd (State.freshLoan_of_hasLoan_false hf) hcond.2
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
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hcond
    rcases hcond with ⟨⟨rfl, he⟩, hu⟩
    injection h with hEq; subst hEq
    exact .clearAbs hA he hu
  | substLoan ℓ_new ℓ_old =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h with hEq; subst hEq
    rw [State.substLoanFast_eq_substLoan]
    exact .substLoan (State.freshLoan_of_hasLoan_false hcond.1)
      (State.validSubstLoan_of_validSubstLoanBool hcond.2)
  | _ => cases hnoop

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
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnoUnc⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    refine .mergeAbs hA₀ hA₁ hne (.mk (.union A₀ A₁ newAbsId)) hu₀ hu₁
      (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_ (noUncancMut_of_loansMut_any_false hnoUnc)
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁
      exact absurd hc (by simp [List.any_eq_false.mp h₂ w (List.mem_append_right _ hw)])
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁
      exact absurd hc (by simp [List.any_eq_false.mp h₂ w (List.mem_append_left _ hw)])
  | mergeMutCancel absId₀ absId₁ newAbsId ℓ τ =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hv₀⟩, hv₁⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnlR⟩, hnlA⟩, hnoUnc⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    refine .mergeAbs hA₀ hA₁ hne (.mk (.mutCancel hv₀ hv₁ (.union _ _ newAbsId))) hu₀ hu₁
      (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_ (noUncancMut_of_loansMut_any_false hnoUnc)
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁; rw [hv₁] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp | rfl | hs
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_left _ hp)) hc)
      · simp [Val.containsBorrowShrRes] at hc
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_right _ hs)) hc)
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁; rw [hv₀] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp | rfl | hs
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ (List.mem_append_left _ hp)) hc)
      · simp only [Val.containsLoanMut, beq_iff_eq] at hc; subst hc
        exact ⟨State.freshLoan_of_hasLoan_false hnlR, hnlA⟩
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ (List.mem_append_right _ hs)) hc)
  | mergeShrCancel absId₀ absId₁ newAbsId ℓ =>
    simp only [runStateRelStepITree?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i v_l pre₁ τ suf₁ hfL _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hv₁⟩, hu₀⟩, hu₁⟩, hfAbs⟩, hnlS⟩, hnoUnc⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    refine .mergeAbs hA₀ hA₁ hne
      (.mk (.sharedCancel (mem_loanShr_of_findLoanShrVal? hfL) hv₁ (.union _ _ newAbsId)))
      hu₀ hu₁ (State.freshAbsId_of_hasAbsId_false hfAbs) ?_ ?_ (noUncancMut_of_loansMut_any_false hnoUnc)
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁; rw [hv₁] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp | rfl | hs
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_left _ hp)) hc)
      · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc; subst hc
        exact State.not_containsLoanShr_of_hasLoanShr_false hnlS
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_right _ hs)) hc)
    · intro ℓ' h₁ h₂; obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h₁
      exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ hw) hc)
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
  | pushEmptyAbs absId regions =>
    simp only [runStateRelStepITree?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i hf
    simp only [Bool.not_eq_true'] at hf
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .le_intro_empty_abs (State.freshAbsId_of_hasAbsId_false hf) (State.get_nextUnnamed_eq_none Ω)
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

def runStateRelStepsITree? {E : Effect} {R : Type} (Ω : State) :
    List StateRelStep → Option (State × ContITreeT E R)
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
    {Ω Ω_target : State} {steps : List StateRelStep} {K : ContITreeT E R}
    (h : stateRelToTargetITree? Ω steps Ω_target = some K) (k : ContITree E R) :
    StateRelITree Ω Ω_target k (K k) := by
  simp only [stateRelToTargetITree?] at h
  split at h <;> try contradiction
  rename_i Ω' K' hsteps
  split at h <;> try contradiction
  rename_i hbeq
  injection h with hEq; subst hEq
  rw [← State.eq_of_stateBeq hbeq]
  exact stateRelITree_of_runStateRelStepsITree? hsteps k

/-! ## Computable `ReorgITree` Steps (`runReorgStepITree?`, `reorgAutoITree?`) -/

def releaseAbsValsITree? (Ω : State) (nextU : Unnamed) (nextS : SymId) :
    List Val → Option (State × List (Unnamed × SymId × Ty) × List (Unnamed × Loan × Ty))
  | [] => some (Ω, [], [])
  | v :: vs =>
    if v.hasNoLoansOrBorrows then
      releaseAbsValsITree? Ω nextU nextS vs
    else match v with
    | .borrowShr ℓ τ =>
      if (Ω (.unnamed nextU)).isNone then
        (releaseAbsValsITree? (Ω.set (.unnamed nextU) (.borrowShr ℓ τ)) (nextU + 1) nextS vs).map
          fun (Ω', pairs, shrPairs) => (Ω', pairs, (nextU, ℓ, τ) :: shrPairs)
      else none
    | .borrowMut ℓ v' =>
      if v'.isPlainOrIgnored && (Ω (.unnamed nextU)).isNone && !Ω.hasSym nextS then
        (releaseAbsValsITree? (Ω.set (.unnamed nextU) (.borrowMut ℓ (.sym nextS v'.ty)))
          (nextU + 1) (nextS + 1) vs).map
          fun (Ω', pairs, shrPairs) => (Ω', (nextU, nextS, v'.ty) :: pairs, shrPairs)
      else none
    | _ => none

theorem releaseAbsValsI_of_releaseAbsValsITree? {Ω Ω' : State} {nextU : Unnamed} {nextS : SymId}
    {vals : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : releaseAbsValsITree? Ω nextU nextS vals = some (Ω', pairs, shrPairs)) :
    ReleaseAbsValsI Ω vals Ω' pairs shrPairs := by
  induction vals generalizing Ω Ω' nextU nextS pairs shrPairs with
  | nil =>
    simp only [releaseAbsValsITree?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact .nil Ω
  | cons v vs ih =>
    simp only [releaseAbsValsITree?] at h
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
          (State.freshSym_of_hasSym_false hcond.2) (ih hrest) v'.sizeof_ty.symm rfl hcond.1.1
      | _ => contradiction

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
    if A.absId == absId && decide (Ω.UniqueAbsAt absId) then
      let Ω_rem := Ω.removeAbs absId
      withNat Ω_rem.nextUnnamed fun nextU =>
      withNat Ω_rem.nextSym fun nextS =>
      match releaseAbsValsITree? Ω_rem nextU nextS A.vals with
      | some (Ω', pairs, shrPairs) =>
        (bindShrReleasesITree? Ω_rem shrPairs).map fun K_shr =>
          (Ω', fun k => applyReorgEndAbsITree A pairs (K_shr k))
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
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  rcases hcond with ⟨rfl, huniq⟩
  split at h <;> try contradiction
  rename_i Ω₁ pairs shrPairs hrel
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨K_shr, hshr, hEq⟩ := h; injection hEq with hΩ hK; subst hΩ; subst hK
  exact .endAbstraction (Or.inr rfl) hA (releaseAbsValsI_of_releaseAbsValsITree? hrel)
    (bindShrReleasesITree_of_bindShrReleasesITree? hshr k) huniq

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
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨rfl, hnb⟩, hna⟩, hv⟩, hsz⟩, hpa⟩, hu⟩, hty⟩
  split at h <;> try contradiction
  rename_i Ω₁ hu₁
  exact .endMutBorrow hloan hbor hnb hna hv hu₁ h hsz (fun hin => by simpa [hin] using hpa) hu hty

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
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  split at h <;> try contradiction
  rename_i Ω₁ hupd
  split at h <;> try contradiction
  rename_i hf
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hf
  injection h with hEq; subst hEq
  exact .endSharedLoan hlook (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hcond.1)
    hupd (fun hin => State.freshLoan_of_hasLoan_false (by simpa [hin] using hf)) hcond.2

def runReorgStepITree? {E : Effect} {R : Type} (Ω : State) :
    ReorgStep → Option (State × ContITreeT E R)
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
  | .expandPair h => reorgExpandPairITree? Ω h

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
  | expandPair h_hole =>
    simp only [runReorgStepITree?] at h; exact reorgITree_of_reorgExpandPairITree? h k

def reorgStepsITree? {E : Effect} {R : Type} (Ω : State) :
    List ReorgStep → Option (State × ContITreeT E R)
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

def runPostReorgLoopITree {E : Effect} {R : Type} (pick : State → Option ReorgStep) :
    Nat → State → State × ContITreeT E R
  | 0, Ω => (Ω, fun k => k)
  | n + 1, Ω =>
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
    (s : Stmt) (retVar : Var := "ret") : Option (State × ContITreeT E R) :=
  (pickReorgForStmt? fixedAbs Ω s retVar).bind (runReorgStepITree? Ω)

theorem reorgITree_of_reorgAutoITree? {E : Effect} {R : Type} {fixedAbs : List AbsId}
    {Ω Ω' : State} {s : Stmt} {retVar : Var} {K : ContITreeT E R}
    (h : reorgAutoITree? fixedAbs Ω s retVar = some (Ω', K)) (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  simp only [reorgAutoITree?, Option.bind_eq_some_iff] at h
  obtain ⟨step, _, hstep⟩ := h
  exact reorgITree_of_runReorgStepITree? hstep k

end LeanDev.LLBCSharp
