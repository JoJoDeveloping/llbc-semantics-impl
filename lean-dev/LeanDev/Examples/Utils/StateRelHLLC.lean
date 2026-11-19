import LeanDev.Examples.Utils.ReorgAndStateRel
import LeanDev.LLBCSharp.Basic.Semantics

/-!
# Computable HLLC Continuation Builders for `StateRelStep` and `ReorgStep`

This file mirrors the executable `StateRel` / `Reorg` step interpreters of
`LeanDev.Examples.Utils.ReorgAndStateRel` (`runStateRelStep?`, `runReorgStep?`) with
HLLC continuation transformers, and proves them sound against the relational
judgments `StateRelHLLC` and `ReorgHLLC` of `LeanDev.LLBCSharp.HLLC.Basic.*`:

* `translateValHLLC?` / `holeOrValToExprHLLC?`: computable `TranslateValHLLC` / `HoleOrValToExprHLLC`;
* `toAbsHLLC?`: computable `ToAbsHLLC` (agreeing with `toAbsAuto?` on the produced abstractions);
* `applyStateRelStepHLLC` / `applyStateRelStepsHLLC`: continuation transformers for `StateRelStep`s;
* `applyReorgStepHLLC` / `releaseAbsValsHLLC?`: continuation transformers for `ReorgStep`s.
-/

namespace LeanDev.LLBCSharp

/-! ## Computable Value Translation (`TranslateValHLLC`) -/

/-- Structural value translation, delegating shared/reserved borrows `borrow^{s,r} ℓ` to `chase ℓ`. -/
def translateValCore (chase : Loan → Option HLLC.Expr) : Val → Option HLLC.Expr
  | .lit l => some (.val (.lit (evalLit l)))
  | .rawPtr bi off _ => some (.val (.rawPtr bi off))
  | .sym σ _ => some (.var (symVar σ))
  | .pair v₀ v₁ =>
    match translateValCore chase v₀, translateValCore chase v₁ with
    | some e₀, some e₁ => some (.pair e₀ e₁)
    | _, _ => none
  | .left v _ => (translateValCore chase v).map .inl
  | .right v _ => (translateValCore chase v).map .inr
  | .borrowMut _ v => translateValCore chase v
  | .loanShr _ v => translateValCore chase v
  | .borrowShr ℓ _ => chase ℓ
  | .borrowRes ℓ _ => chase ℓ
  | .bot τ => some (.val (defaultHLLCVal τ))
  | .loanMut _ τ => some (.val (defaultHLLCVal τ))
  | .ignored τ => some (.val (defaultHLLCVal τ))

/-- Fuel-bounded value translation chasing shared loans through `Ω.findSharedLoanVal?`. -/
def translateValAuxHLLC (Ω : State) : Nat → Val → Option HLLC.Expr
  | 0, v => translateValCore (fun _ => none) v
  | n + 1, v =>
    translateValCore (fun ℓ => (Ω.findSharedLoanVal? ℓ).bind (translateValAuxHLLC Ω n)) v

/-- Computable `TranslateValHLLC Ω v e` (fuel: one chase per shared loan in `Ω`). -/
def translateValHLLC? (Ω : State) (v : Val) : Option HLLC.Expr :=
  translateValAuxHLLC Ω (Ω.allLoansShr.length + 1) v

theorem translateValHLLC_of_translateValCore {Ω : State} {chase : Loan → Option HLLC.Expr}
    (hchase : ∀ ℓ e τ, chase ℓ = some e → TranslateValHLLC Ω (.borrowShr ℓ τ) e)
    (hchaseRes : ∀ ℓ e τ, chase ℓ = some e → TranslateValHLLC Ω (.borrowRes ℓ τ) e)
    {v : Val} {e : HLLC.Expr} (h : translateValCore chase v = some e) :
    TranslateValHLLC Ω v e := by
  induction v generalizing e with
  | lit l => simp only [translateValCore, Option.some.injEq] at h; subst h; exact .lit l
  | rawPtr bi off τ => simp only [translateValCore, Option.some.injEq] at h; subst h; exact .rawPtr bi off τ
  | sym σ τ => simp only [translateValCore, Option.some.injEq] at h; subst h; exact .sym σ τ
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [translateValCore] at h
    split at h <;> try contradiction
    rename_i e₀ e₁ h₀ h₁
    injection h with hEq; subst hEq
    exact .pair (ih₀ h₀) (ih₁ h₁)
  | left v τ ih =>
    simp only [translateValCore, Option.map_eq_some_iff] at h
    obtain ⟨e', he', rfl⟩ := h
    exact .left τ (ih he')
  | right v τ ih =>
    simp only [translateValCore, Option.map_eq_some_iff] at h
    obtain ⟨e', he', rfl⟩ := h
    exact .right τ (ih he')
  | borrowMut ℓ v ih => exact .borrowMut ℓ (ih h)
  | loanShr ℓ v ih => exact .loanShr ℓ (ih h)
  | borrowShr ℓ τ => exact hchase ℓ e τ h
  | borrowRes ℓ τ => exact hchaseRes ℓ e τ h
  | bot τ => simp only [translateValCore, Option.some.injEq] at h; subst h; exact .bot τ
  | loanMut ℓ τ => simp only [translateValCore, Option.some.injEq] at h; subst h; exact .loanMut ℓ τ
  | ignored τ => simp only [translateValCore, Option.some.injEq] at h; subst h; exact .ignored τ

theorem translateValHLLC_of_translateValAuxHLLC {Ω : State} {n : Nat} {v : Val} {e : HLLC.Expr}
    (h : translateValAuxHLLC Ω n v = some e) : TranslateValHLLC Ω v e := by
  induction n generalizing v e with
  | zero =>
    exact translateValHLLC_of_translateValCore (by intro _ _ _ h'; cases h')
      (by intro _ _ _ h'; cases h') h
  | succ n ih =>
    refine translateValHLLC_of_translateValCore ?_ ?_ h
    · intro ℓ e τ hc
      simp only [Option.bind_eq_some_iff] at hc
      obtain ⟨w, hw, hwe⟩ := hc
      exact .borrowShr τ hw (ih hwe)
    · intro ℓ e τ hc
      simp only [Option.bind_eq_some_iff] at hc
      obtain ⟨w, hw, hwe⟩ := hc
      exact .borrowRes τ hw (ih hwe)

theorem translateValHLLC_of_translateValHLLC? {Ω : State} {v : Val} {e : HLLC.Expr}
    (h : translateValHLLC? Ω v = some e) : TranslateValHLLC Ω v e :=
  translateValHLLC_of_translateValAuxHLLC h

/-- Computable `HoleOrValToExprHLLC Ω h v e`. -/
def holeOrValToExprHLLC? (Ω : State) (h : Hole) (v : Val) : Option HLLC.Expr :=
  match holeToExprStateHLLC Ω h with
  | some e => some e
  | none => translateValHLLC? Ω v

theorem holeOrValToExprHLLC_of_holeOrValToExprHLLC? {Ω : State} {h : Hole} {v : Val} {e : HLLC.Expr}
    (hh : holeOrValToExprHLLC? Ω h v = some e) : HoleOrValToExprHLLC Ω h v e := by
  simp only [holeOrValToExprHLLC?] at hh
  split at hh
  · rename_i e' hsome
    injection hh with hEq; subst hEq
    exact .someHole hsome
  · rename_i hnone
    exact .noneHole hnone (translateValHLLC_of_translateValHLLC? hh)

/-! ## Computable `ToAbsHLLC` (`toAbsHLLC?`) -/

/-- Computable `ToAbsHLLC` mirroring `toAbsAuto?`: returns the produced abstractions `As`, the next
fresh `AbsId`, and a continuation transformer `K` with `ToAbsHLLC e_u v As k idx (K k)` for all `k`. -/
def toAbsHLLC? (regions : List RegionVar) :
    AbsId → HLLC.Expr → Nat → Val → Option (List RegionAbs × AbsId × (HLLC.Expr → HLLC.Expr))
  | nextId, _, _, .lit _ | nextId, _, _, .rawPtr _ _ _ | nextId, _, _, .bot _ | nextId, _, _, .sym _ _ | nextId, _, _, .ignored _ =>
    some ([], nextId, fun k => k)
  | _, _, _, .borrowRes _ _ => none
  | nextId, _, idx, .borrowShr ℓ τ =>
    some ([{ absId := nextId, regions := regions, vals := [.borrowShr ℓ τ] }], nextId + 1,
      fun k => .letIn (backVar nextId) (.val (.lam (tmpVar idx) (.val (.lit .unit)))) k)
  | nextId, e_u, idx, .loanShr ℓ w =>
    some ([{ absId := nextId, regions := regions, vals := [.loanShr ℓ w] }], nextId + 1,
      fun k => synthesizeToAbsSharedLoan e_u w nextId k idx)
  | nextId, _, idx, .loanMut ℓ τ =>
    some ([{ absId := nextId, regions := regions, vals := [.loanMut ℓ τ] }], nextId + 1,
      fun k => .letIn (backVar nextId) (.val (.lam (tmpVar idx) (.val (.lit .unit)))) k)
  | nextId, e_u, idx, .borrowMut ℓ w =>
    if w.hasNoBorrowsOrBot then
      match toAbsAuto? (nextId + 1) regions w with
      | some (As, nextId') =>
        some ([{ absId := nextId
                 regions := regions
                 vals := .borrowMut ℓ (.ignored w.ty) :: As.flatMap RegionAbs.vals }],
              nextId', fun k => synthesizeToAbsMutBorrow e_u w As nextId k idx)
      | none => none
    else none
  | nextId, e_u, idx, .left w _ =>
    match toAbsHLLC? regions nextId (.var (tmpVar idx)) (idx + 2) w with
    | some (As, nextId', K) =>
      some (As, nextId', fun k =>
        .letIn (tmpVar idx)
          (.matchSum e_u (tmpVar (idx + 1)) (.var (tmpVar (idx + 1))) (tmpVar (idx + 1)) .panic) (K k))
    | none => none
  | nextId, e_u, idx, .right w _ =>
    match toAbsHLLC? regions nextId (.var (tmpVar idx)) (idx + 2) w with
    | some (As, nextId', K) =>
      some (As, nextId', fun k =>
        .letIn (tmpVar idx)
          (.matchSum e_u (tmpVar (idx + 1)) .panic (tmpVar (idx + 1)) (.var (tmpVar (idx + 1)))) (K k))
    | none => none
  | nextId, e_u, idx, .pair v_l v_r =>
    match toAbsHLLC? regions nextId (.var (tmpVar idx)) (idx + 2) v_l with
    | some (As_l, nextId₁, K_l) =>
      match toAbsHLLC? regions nextId₁ (.var (tmpVar (idx + 1))) (idx + 2) v_r with
      | some (As_r, nextId₂, K_r) =>
        some (As_l ++ As_r, nextId₂, fun k =>
          .letIn (tmpVar idx) (.fst e_u) (.letIn (tmpVar (idx + 1)) (.snd e_u) (K_l (K_r k))))
      | none => none
    | none => none

/-- `toAbsHLLC?` agrees with `toAbsAuto?` on the produced abstractions and fresh counter. -/
theorem toAbsHLLC?_toAbsAuto? {regions : List RegionVar} {nextId : AbsId} {e_u : HLLC.Expr}
    {idx : Nat} {v : Val} :
    (toAbsHLLC? regions nextId e_u idx v).map (fun r => (r.1, r.2.1)) = toAbsAuto? nextId regions v := by
  induction v generalizing nextId e_u idx with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ | borrowRes _ _ | borrowShr _ _ | loanShr _ _ _ | loanMut _ _ =>
    rfl
  | borrowMut ℓ w _ =>
    simp only [toAbsHLLC?, toAbsAuto?]
    split
    · cases hto : toAbsAuto? (nextId + 1) regions w with
      | none => rfl
      | some p => rcases p with ⟨As, nextId'⟩; rfl
    · rfl
  | left w _ ih =>
    simp only [toAbsHLLC?, toAbsAuto?]
    rw [← ih (nextId := nextId) (e_u := .var (tmpVar idx)) (idx := idx + 2)]
    cases toAbsHLLC? regions nextId (.var (tmpVar idx)) (idx + 2) w with
    | none => rfl
    | some r => rcases r with ⟨As, nextId', K⟩; rfl
  | right w _ ih =>
    simp only [toAbsHLLC?, toAbsAuto?]
    rw [← ih (nextId := nextId) (e_u := .var (tmpVar idx)) (idx := idx + 2)]
    cases toAbsHLLC? regions nextId (.var (tmpVar idx)) (idx + 2) w with
    | none => rfl
    | some r => rcases r with ⟨As, nextId', K⟩; rfl
  | pair v_l v_r ih_l ih_r =>
    simp only [toAbsHLLC?, toAbsAuto?]
    rw [← ih_l (nextId := nextId) (e_u := .var (tmpVar idx)) (idx := idx + 2)]
    cases toAbsHLLC? regions nextId (.var (tmpVar idx)) (idx + 2) v_l with
    | none => rfl
    | some r =>
      rcases r with ⟨As_l, nextId₁, K_l⟩
      simp only [Option.map_some]
      rw [← ih_r (nextId := nextId₁) (e_u := .var (tmpVar (idx + 1))) (idx := idx + 2)]
      cases toAbsHLLC? regions nextId₁ (.var (tmpVar (idx + 1))) (idx + 2) v_r with
      | none => rfl
      | some r' => rcases r' with ⟨As_r, nextId₂, K_r⟩; rfl

theorem toAbsAuto?_of_toAbsHLLC? {regions : List RegionVar} {nextId₀ nextId₁ : AbsId}
    {e_u : HLLC.Expr} {idx : Nat} {v : Val} {As : List RegionAbs} {K : HLLC.Expr → HLLC.Expr}
    (h : toAbsHLLC? regions nextId₀ e_u idx v = some (As, nextId₁, K)) :
    toAbsAuto? nextId₀ regions v = some (As, nextId₁) := by
  have hc := toAbsHLLC?_toAbsAuto? (regions := regions) (nextId := nextId₀) (e_u := e_u) (idx := idx) (v := v)
  rw [h] at hc
  exact hc.symm

theorem toAbsHLLC_of_toAbsHLLC? {regions : List RegionVar} {nextId₀ nextId₁ : AbsId}
    {e_u : HLLC.Expr} {idx : Nat} {v : Val} {As : List RegionAbs} {K : HLLC.Expr → HLLC.Expr}
    (h : toAbsHLLC? regions nextId₀ e_u idx v = some (As, nextId₁, K)) (k : HLLC.Expr) :
    ToAbsHLLC e_u v As k idx (K k) := by
  induction v generalizing nextId₀ nextId₁ e_u idx As K k with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ =>
    simp only [toAbsHLLC?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .empty rfl
  | borrowRes _ _ => simp [toAbsHLLC?] at h
  | borrowShr ℓ τ =>
    simp only [toAbsHLLC?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .sharedBorrow nextId₀ regions ℓ τ
  | loanShr ℓ w _ =>
    simp only [toAbsHLLC?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .sharedLoan nextId₀ regions ℓ w
  | loanMut ℓ τ =>
    simp only [toAbsHLLC?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .mutLoan nextId₀ regions ℓ τ
  | borrowMut ℓ w _ =>
    simp only [toAbsHLLC?] at h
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
  | left w τ ih =>
    simp only [toAbsHLLC?] at h
    split at h <;> try contradiction
    rename_i As' nextId' K' hrec
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .sumLeft (ih hrec k)
  | right w τ ih =>
    simp only [toAbsHLLC?] at h
    split at h <;> try contradiction
    rename_i As' nextId' K' hrec
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .sumRight (ih hrec k)
  | pair v_l v_r ih_l ih_r =>
    simp only [toAbsHLLC?] at h
    split at h <;> try contradiction
    rename_i As_l nextId_m K_l hl
    split at h <;> try contradiction
    rename_i As_r nextId₂ K_r hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hdisj : ∀ id ∈ As_l.map RegionAbs.absId, id ∉ As_r.map RegionAbs.absId := by
      intro id hid_l hid_r
      have h₁ := ((toAbsAuto?_spec (toAbsAuto?_of_toAbsHLLC? hl)).2.2 id hid_l).2
      have h₂ := ((toAbsAuto?_spec (toAbsAuto?_of_toAbsHLLC? hr)).2.2 id hid_r).1
      exact Nat.lt_irrefl id (Nat.lt_of_lt_of_le h₁ h₂)
    exact .pair (ih_l hl (K_r k)) (ih_r hr k) hdisj

/-! ## Derived `StateRelHLLC` Rules -/

/-- `State.nextUnnamed` is always a fresh anonymous variable index. -/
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
        intro u w h
        rcases hd with ⟨id, w'⟩
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp h with hEq | htl
        · cases hEq
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self u) (Nat.le_max_left _ _)
        · have := ih u w htl
          cases id with
          | unnamed u' => exact Nat.lt_of_lt_of_le this (Nat.le_max_right _ _)
          | var _ => exact this
    exact Nat.lt_irrefl _ (hbound _ _ _ hmem)

/-- HLLC analogue of `StateRel.eraseAnon` (no-op on continuations). -/
theorem StateRelHLLC.eraseAnon {Ω : State} {u : Unnamed} {v : Val} {k : HLLC.Expr}
    (hlook : Ω (.unnamed u) = some v)
    (hplain : v.hasNoLoansOrBorrows = Bool.true) :
    StateRelHLLC Ω (Ω.erase (.unnamed u)) k k := by
  have hstep := StateRelHLLC.toAbs (k_r := k) hlook (.empty hplain) List.nodup_nil (by nofun)
  rw [State.pushAbsList_nil] at hstep
  exact hstep

/-- HLLC analogue of `StateRel.absPerm_append_comm`. -/
theorem StateRelHLLC.absPerm_append_comm {Ω_l : State} {A : RegionAbs} {vs₁ vs₂ : List Val} {k : HLLC.Expr}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = vs₁ ++ vs₂)
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId (vs₂ ++ vs₁)) k (synthesizeAbsPermCont A (vs₂ ++ vs₁) k) := by
  refine StateRelHLLC.absPerm hA ?_ huniq
  rw [hvals]
  exact List.perm_append_comm

/-- HLLC analogue of `StateRel.le_intro_empty_abs` with an explicit fresh anonymous index `u`. -/
theorem StateRelHLLC.le_intro_empty_abs {Ω : State} {absId : AbsId} {regions : List RegionVar}
    {u : Unnamed} {k : HLLC.Expr}
    (hfresh : Ω.FreshAbsId absId) (hfreshAnon : Ω (.unnamed u) = none) :
    StateRelHLLC Ω (Ω.pushAbs { absId := absId, regions := regions, vals := [] }) k
      (.letIn (anonVar u) (.val (.lit .unit))
        (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k)) := by
  have hstep₁ : StateRelHLLC Ω (Ω.set (.unnamed u) .unit)
      (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k)
      (.letIn (anonVar u) (.val (.lit .unit))
        (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k)) :=
    StateRelHLLC.anonValue hfreshAnon (v := .unit) rfl (.lit .unit)
  let A₁ : RegionAbs := { absId := absId, regions := regions, vals := [.unit] }
  have hstep₂ :=
    StateRelHLLC.toAbs (Ω_l := Ω.set (.unnamed u) .unit) (u := u) (k_r := k)
      (State.set_self Ω (.unnamed u) .unit) (ToAbsHLLC.plain absId regions (v := .unit) rfl) (by simp)
      (by intro A hA; simp at hA; subst hA; exact hfresh)
  rw [State.erase_set_of_none hfreshAnon, State.pushAbsList_singleton] at hstep₂
  have hstep₃ :=
    StateRelHLLC.absClearValue (Ω_l := Ω.pushAbs A₁) (A := A₁) (v := .unit) (pre := []) (suf := []) (k_r := k)
      (State.findAbs?_pushAbs_self_join A₁ hfresh) rfl rfl
      (State.UniqueAbsAt.pushAbs_of_freshAbsId hfresh)
  rw [List.append_nil, State.updateAbsVals_pushAbs_self A₁ [] hfresh] at hstep₃
  exact StateRelHLLC.trans hstep₁ (StateRelHLLC.trans hstep₂ hstep₃)

/-- The continuation tail emitted by `StateRelHLLC.freshMutLoan` after binding `anonVar u`
(re-initializing a root variable moved out as `⊥`). -/
def freshMutLoanTail (h : Hole) (v : Val) (τ : Ty) (k_r : HLLC.Expr) : HLLC.Expr :=
  match h with
  | .id id_root =>
    if v.isBot then .letIn (identToHLLC id_root) (.val (defaultHLLCVal τ)) k_r else k_r
  | _ => k_r

/-- `StateRelHLLC.freshMutLoan` restated with the continuation tail `freshMutLoanTail`. -/
theorem StateRelHLLC.freshMutLoan' {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty}
    {u : Unnamed} {k_r e_v : HLLC.Expr}
    (hlook : Ω_l.lookup h = some v)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValToExprHLLC Ω_l h v e_v)
    (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hhasAddr : h.hasLLBCAddr = Bool.true) :
    StateRelHLLC Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) k_r
      (.letIn (anonVar u) e_v (freshMutLoanTail h v τ k_r)) := by
  cases h with
  | id id_root =>
    exact StateRelHLLC.freshMutLoan hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr
  | abs a i =>
    exact StateRelHLLC.freshMutLoan hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr
  | step h' s =>
    exact StateRelHLLC.freshMutLoan hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr

/-- Continuation emitted for the abstraction `A { borrow^m ℓ_b _, loan^m ℓ_l τ }` created by the
derived reborrow rules (`ToAbsHLLC.mutBorrow` + `ToAbs.mutLoan`). -/
def reborrowAbsCont (u : Unnamed) (ℓ_l : Loan) (τ : Ty) (absId : AbsId) (regions : List RegionVar)
    (k : HLLC.Expr) : HLLC.Expr :=
  synthesizeToAbsMutBorrow (.var (anonVar u)) (.loanMut ℓ_l τ)
    [{ absId := absId + 1, regions := regions, vals := [.loanMut ℓ_l τ] }] absId k 0

/-- HLLC analogue of `StateRel.le_reborrow_mutBorrow_abs`. -/
theorem StateRelHLLC.le_reborrow_mutBorrow_abs {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar} {k e_v : HLLC.Expr}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hfreshAbs : Ω₁.FreshAbsId absId)
    (he : HoleOrValToExprHLLC Ω_l h v e_v)
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false) :
    StateRelHLLC Ω_l
      (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] })
      k (.letIn (anonVar u) e_v (reborrowAbsCont u ℓ₁ τ absId regions k)) := by
  have hstep₁ : StateRelHLLC Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
      (reborrowAbsCont u ℓ₁ τ absId regions k)
      (.letIn (anonVar u) e_v (reborrowAbsCont u ℓ₁ τ absId regions k)) :=
    StateRelHLLC.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr hnotInAbs
  have htoAbs : ToAbsHLLC (.var (anonVar u)) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }]
      k 0 (reborrowAbsCont u ℓ₁ τ absId regions k) :=
    ToAbsHLLC.mutBorrow absId regions rfl (ToAbs.mutLoan (absId + 1) regions ℓ₁ τ) (by simp) rfl rfl
  have hstep₂ :=
    StateRelHLLC.toAbs (Ω_l := Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
      (u := u) (State.set_self Ω₁ (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact StateRelHLLC.trans hstep₁ hstep₂

/-- HLLC analogue of `StateRel.le_reborrow_mutLoan_abs`. -/
theorem StateRelHLLC.le_reborrow_mutLoan_abs {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar} {k e_v : HLLC.Expr}
    (hlook : Ω_l.lookup h = some (.loanMut ℓ₀ τ))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.loanMut ℓ₁ τ) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hfreshAbs : Ω₁.FreshAbsId absId)
    (he : HoleOrValToExprHLLC Ω_l h (.loanMut ℓ₀ τ) e_v)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hhasAddr : h.hasLLBCAddr = Bool.true) :
    StateRelHLLC Ω_l
      (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] })
      k (.letIn (anonVar u) e_v
          (freshMutLoanTail h (.loanMut ℓ₀ τ) τ (reborrowAbsCont u ℓ₀ τ absId regions k))) := by
  have hstep₁ : StateRelHLLC Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₁ (.loanMut ℓ₀ τ)))
      (reborrowAbsCont u ℓ₀ τ absId regions k)
      (.letIn (anonVar u) e_v
        (freshMutLoanTail h (.loanMut ℓ₀ τ) τ (reborrowAbsCont u ℓ₀ τ absId regions k))) :=
    StateRelHLLC.freshMutLoan' hlook hfreshLoan hupd hfreshAnon he rfl hnotInShr hnotInAbs
      (eqUpToRegions_stateValTy_of_hasNoBorrowsOrBot Ω_l rfl rfl) hhasAddr
  have htoAbs : ToAbsHLLC (.var (anonVar u)) (.borrowMut ℓ₁ (.loanMut ℓ₀ τ))
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] }]
      k 0 (reborrowAbsCont u ℓ₀ τ absId regions k) :=
    ToAbsHLLC.mutBorrow absId regions rfl (ToAbs.mutLoan (absId + 1) regions ℓ₀ τ) (by simp) rfl rfl
  have hstep₂ :=
    StateRelHLLC.toAbs (Ω_l := Ω₁.set (.unnamed u) (.borrowMut ℓ₁ (.loanMut ℓ₀ τ)))
      (u := u) (State.set_self Ω₁ (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact StateRelHLLC.trans hstep₁ hstep₂

/-- HLLC analogue of `StateRel.le_fresh_mutLoan_abs`. -/
theorem StateRelHLLC.le_fresh_mutLoan_abs {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan}
    {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar} {k e_v : HLLC.Expr}
    (hlook : Ω_l.lookup h = some v)
    (hnoLoansBorrows : v.hasNoLoansOrBorrows = Bool.true)
    (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hfreshAbs : Ω₁.FreshAbsId absId)
    (he : HoleOrValToExprHLLC Ω_l h v e_v)
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hhasAddr : h.hasLLBCAddr = Bool.true) :
    StateRelHLLC Ω_l
      (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] })
      k (.letIn (anonVar u) e_v
          (freshMutLoanTail h v τ (synthesizeToAbsMutBorrow (.var (anonVar u)) v [] absId k 0))) := by
  have hstep₁ : StateRelHLLC Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v))
      (synthesizeToAbsMutBorrow (.var (anonVar u)) v [] absId k 0)
      (.letIn (anonVar u) e_v
        (freshMutLoanTail h v τ (synthesizeToAbsMutBorrow (.var (anonVar u)) v [] absId k 0))) :=
    StateRelHLLC.freshMutLoan' hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs
      (eqUpToRegions_stateValTy_of_hasNoBorrowsOrBot Ω_l hnoBorBot hty) hhasAddr
  have htoAbs : ToAbsHLLC (.var (anonVar u)) (.borrowMut ℓ v)
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }]
      k 0 (synthesizeToAbsMutBorrow (.var (anonVar u)) v [] absId k 0) :=
    ToAbsHLLC.mutBorrow absId regions hnoBorBot (ToAbs.empty hnoLoansBorrows) (by simp) hsize hty
  have hstep₂ :=
    StateRelHLLC.toAbs (Ω_l := Ω₁.set (.unnamed u) (.borrowMut ℓ v))
      (u := u) (State.set_self Ω₁ (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact StateRelHLLC.trans hstep₁ hstep₂

/-! ## HLLC-Tracking `StateRelStep` Interpreter (`runStateRelStepHLLC?`) -/

/-- Continuation transformer `k_r ↦ k_l` (states move forward, continuations wrap backward). -/
abbrev ContT := HLLC.Expr → HLLC.Expr

/-- HLLC-tracking variable clearing (mirrors `clearVarStep?`). -/
def clearVarStepHLLC? (Ω : State) (x : Var) (τ : Ty) : Option (State × ContT) :=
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
        (holeOrValToExprHLLC? Ω (.id (.var x)) v).map (fun e_v => (Ω₁, fun k => .letIn (anonVar u) e_v k))
      else none
  | none => none

/-- HLLC-tracking multi-variable clearing (mirrors `clearVars?`). -/
def clearVarsHLLC? (Ω : State) : List (Var × Ty) → Option (State × ContT)
  | [] => some (Ω, fun k => k)
  | (x, τ) :: xs =>
    match clearVarStepHLLC? Ω x τ with
    | some (Ω₁, K₁) =>
      match clearVarsHLLC? Ω₁ xs with
      | some (Ω₂, K₂) => some (Ω₂, fun k => K₁ (K₂ k))
      | none => none
    | none => none

/-- Trivial backward closure binding `let backVar absId = (λ _ => ()) in k`. -/
def unitBackCont (absId : AbsId) (idx : Nat := 0) : ContT :=
  fun k => .letIn (backVar absId) (.val (.lam (tmpVar idx) (.val (.lit .unit)))) k

/-- HLLC-tracking `StateRelStep` interpreter mirroring `runStateRelStep?` check-for-check,
returning the updated state together with the continuation transformer `k_r ↦ k_l`. -/
def runStateRelStepHLLC? (Ω : State) : StateRelStep → Option (State × ContT)
  | .eraseAnon u => (eraseAnonStep? Ω u).map (fun Ω' => (Ω', fun k => k))
  | .eraseAllAnons => (runStateRelStep? Ω .eraseAllAnons).map (fun Ω' => (Ω', fun k => k))
  | .clearVar x τ => clearVarStepHLLC? Ω x τ
  | .clearVars vars => clearVarsHLLC? Ω vars
  | .toSym h σ τ =>
    match Ω.lookup h, Ω.update h (.sym σ τ) with
    | some v, some Ω' =>
      if v.isPlainVal && !Ω.hasSym σ && decide (v.sizeof = τ.sizeof) && decide (v.ty = τ) &&
         decide (h.UniqueAbsIn Ω) then
        (holeOrValToExprHLLC? Ω h v).map (fun e_v => (Ω', fun k => .letIn (symVar σ) e_v k))
      else none
    | _, _ => none
  | .moveVarToAnon x τ u =>
    match Ω (.var x) with
    | some v =>
      let Ω₁ := Ω.set (.var x) (.bot τ)
      if !v.hasOuterLoan && decide (v.sizeof = τ.sizeof) && (Ω₁ (.unnamed u)).isNone &&
         !v.isBot && decide (EqUpToRegions (stateValTy Ω v) τ) then
        (holeOrValToExprHLLC? Ω (.id (.var x)) v).map (fun e_v =>
          (Ω₁.set (.unnamed u) v, fun k => .letIn (anonVar u) e_v k))
      else none
    | none => none
  | .moveHoleToAnon h τ u =>
    match Ω.lookup h, Ω.update h (.bot τ) with
    | some v, some Ω₁ =>
      if !v.hasOuterLoan && !h.insideBorrowedValue && !h.insideAbs &&
         decide (v.sizeof = τ.sizeof) && (Ω₁ (.unnamed u)).isNone &&
         !v.isBot && decide (EqUpToRegions (stateValTy Ω v) τ) then
        (holeOrValToExprHLLC? Ω h v).map (fun e_v =>
          (Ω₁.set (.unnamed u) v, fun k => .letIn (anonVar u) e_v k))
      else none
    | _, _ => none
  | .anonToAbs u regions =>
    match Ω (.unnamed u) with
    | some v =>
      withNat Ω.nextAbsId fun nextId =>
      match toAbsHLLC? regions nextId (.var (anonVar u)) 0 v with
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
          fun k => synthesizeToAbsMutBorrow (.var (anonVar u)) v [] absId k 0)
      else none
    | _ => none
  | .anonMutBorMutLoanToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) =>
      if !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }],
          fun k => reborrowAbsCont u ℓ₁ τ absId [] k)
      else none
    | _ => none
  | .anonMutBorShrLoanToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ₀ (.loanShr ℓ₁ v)) =>
      if v.hasNoBorrowsOrBot && !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored v.ty), .loanShr ℓ₁ v] }],
          fun k => synthesizeToAbsMutBorrow (.var (anonVar u)) (.loanShr ℓ₁ v)
            [{ absId := absId + 1, regions := [], vals := [.loanShr ℓ₁ v] }] absId k 0)
      else none
    | _ => none
  | .anonShrBorToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowShr ℓ τ) =>
      if !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }], unitBackCont absId)
      else none
    | _ => none
  | .reborrowMutBorAbs h ℓ_new absId regions =>
    match Ω.lookup h with
    | some (.borrowMut ℓ₀ v) =>
      match Ω.update h (.borrowMut ℓ_new v) with
      | some Ω₁ =>
        withNat Ω₁.nextUnnamed fun u =>
        if !Ω.hasLoan ℓ_new && (Ω₁ (.unnamed u)).isNone && !Ω₁.hasAbsId absId &&
           decide (h.UniqueAbsIn Ω) && !h.insideSharedValue && !h.insideAbs then
          (holeOrValToExprHLLC? Ω h v).map (fun e_v =>
            (Ω₁.pushAbs
              { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored v.ty), .loanMut ℓ_new v.ty] },
             fun k => .letIn (anonVar u) e_v (reborrowAbsCont u ℓ_new v.ty absId regions k)))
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
          (holeOrValToExprHLLC? Ω h (.loanMut ℓ₀ τ)).map (fun e_v =>
            (Ω₁.pushAbs
              { absId := absId, regions := regions, vals := [.borrowMut ℓ_new (.ignored τ), .loanMut ℓ₀ τ] },
             fun k => .letIn (anonVar u) e_v
               (freshMutLoanTail h (.loanMut ℓ₀ τ) τ (reborrowAbsCont u ℓ₀ τ absId regions k))))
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
          (holeOrValToExprHLLC? Ω h v).map (fun e_v =>
            (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ_new (.ignored v.ty)] },
             fun k => .letIn (anonVar u) e_v
               (freshMutLoanTail h v v.ty (synthesizeToAbsMutBorrow (.var (anonVar u)) v [] absId k 0))))
        else none
      | none => none
    | none => none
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
        some (Ω_rem.pushAbs A_new, fun k => synthesizeMergeAbsCont A₀ A₁ A_new k)
      else none
    | _, _ => none
  | .mergeMutCancel absId₀ absId₁ newAbsId ℓ τ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let (pre₀, suf₀) := splitAtVal (.loanMut ℓ τ) A₀.vals
      let (pre₁, suf₁) := splitAtVal (.borrowMut ℓ (.ignored τ)) A₁.vals
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let A_new : RegionAbs :=
        { absId := newAbsId
          regions := A₀.regions ++ A₁.regions
          vals := (pre₀ ++ suf₀) ++ (pre₁ ++ suf₁) }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         A₀.vals == pre₀ ++ [.loanMut ℓ τ] ++ suf₀ &&
         A₁.vals == pre₁ ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁ &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoan ℓ && !A_new.containsLoan ℓ &&
         !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') then
        some (Ω_rem.pushAbs A_new, fun k => synthesizeMergeAbsCont A₀ A₁ A_new k)
      else none
    | _, _ => none
  | .mergeShrCancel absId₀ absId₁ newAbsId ℓ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      match findLoanShrVal? ℓ A₀.vals, splitAtBorrowShr ℓ A₁.vals with
      | some _, some (pre₁, τ, suf₁) =>
        let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
        let A_new : RegionAbs :=
          { absId := newAbsId
            regions := A₀.regions ++ A₁.regions
            vals := A₀.vals ++ (pre₁ ++ suf₁) }
        if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
           A₁.vals == pre₁ ++ [.borrowShr ℓ τ] ++ suf₁ &&
           decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
           !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoanShr ℓ &&
           !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') then
          some (Ω_rem.pushAbs A_new, fun k => synthesizeMergeAbsCont A₀ A₁ A_new k)
        else none
      | _, _ => none
    | _, _ => none
  | .absCommAppend absId n =>
    match Ω.findAbs? absId with
    | some A =>
      let vs₁ := A.vals.take n
      let vs₂ := A.vals.drop n
      if A.absId == absId && A.vals == vs₁ ++ vs₂ && decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId (vs₂ ++ vs₁), fun k => synthesizeAbsPermCont A (vs₂ ++ vs₁) k)
      else none
    | none => none
  | .absPerm absId vals' =>
    match Ω.findAbs? absId with
    | some A =>
      if A.absId == absId && decide (A.vals.Perm vals') && decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId vals', fun k => synthesizeAbsPermCont A vals' k)
      else none
    | none => none
  | .pushEmptyAbs absId regions =>
    if !Ω.hasAbsId absId then
      withNat Ω.nextUnnamed fun u =>
      some (Ω.pushAbs { absId := absId, regions := regions, vals := [] },
        fun k => .letIn (anonVar u) (.val (.lit .unit)) (unitBackCont absId 0 k))
    else none
  | .reborrowSharedLoan h_loan ℓ₁ v_keep v_fresh rewHoles splits absId regions =>
    let splitPairs := splits.map (fun (a, b, _) => (a, b))
    match Ω.lookup h_loan with
    | some (.loanShr ℓ₀ v) =>
      if checkSharedReborrowVal Ω v v_keep v_fresh splitPairs &&
         !Ω.hasLoan ℓ₁ && !Ω.hasAbsId absId &&
         v.allLoansShr.Nodup && checkUniqInnerShr Ω h_loan v &&
         decide (h_loan.UniqueAbsIn Ω) &&
         splitPairs.all (fun p => !Ω.hasLoan p.2) &&
         splitPairs.all (fun p => p.2 != ℓ₁) &&
         (splitPairs.map Prod.snd).Nodup then
        match Ω.update h_loan (.loanShr ℓ₁ v_fresh) with
        | some Ω₁ =>
          if !Ω₁.hasLoanShr ℓ₀ then
            match runRewriteBorrowShrRes? ℓ₀ ℓ₁ Ω₁ rewHoles with
            | some Ω₂ =>
              if rewHoles.isEmpty || Ω₂.hasBorrowShrRes ℓ₀ || !Ω₂.hasLoan ℓ₀ then
                match runRewriteBorrowShrList? Ω₂ splits with
                | some Ω₃ =>
                  (holeOrValToExprHLLC? Ω h_loan v).map fun e_v =>
                    (Ω₃.pushAbs
                      { absId := absId, regions := regions
                        vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] },
                     fun k => bindValSyms v_fresh e_v (unitBackCont absId 0 k))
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
      if checkSharedReborrowVal Ω v v_keep v_fresh splitPairs &&
         !Ω.hasLoan ℓ₁ && !Ω.hasAbsId absId &&
         v.allLoansShr.Nodup && checkUniqInnerShr Ω h_loan v &&
         decide (h_loan.UniqueAbsIn Ω) &&
         splitPairs.all (fun p => !Ω.hasLoan p.2) &&
         splitPairs.all (fun p => p.2 != ℓ₁) &&
         (splitPairs.map Prod.snd).Nodup then
        match Ω.update h_loan (.loanShr ℓ₀ v_keep) with
        | some Ω₁ =>
          match runRewriteBorrowShr? ℓ₀ ℓ₁ Ω₁ rewHoles with
          | some Ω₂ =>
            match runRewriteBorrowShrList? Ω₂ splits with
            | some Ω_r =>
              (holeOrValToExprHLLC? Ω h_loan v).map fun e_v =>
                (Ω_r.pushAbs
                  { absId := absId, regions := regions
                    vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] },
                 fun k => bindValSyms v_fresh e_v (unitBackCont absId 0 k))
            | none => none
          | none => none
        | none => none
      else none
    | _ => none
  | step => (runStateRelStep? Ω step).map (fun Ω' => (Ω', fun k => k))

theorem stateRelHLLC_of_clearVarStepHLLC? {Ω Ω' : State} {x : Var} {τ : Ty} {K : ContT}
    (h : clearVarStepHLLC? Ω x τ = some (Ω', K)) (k : HLLC.Expr) : StateRelHLLC Ω Ω' k (K k) := by
  simp only [clearVarStepHLLC?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i v hlook
  split at h
  · injection h with hEq; injection hEq with h₁ h₂; subst h₁; subst h₂; exact .refl Ω k
  · split at h
    · rename_i τ' _
      split at h <;> try contradiction
      rename_i hty
      simp only [decide_eq_true_eq] at hty
      injection h with hEq; injection hEq with h₁ h₂; subst h₁; subst h₂
      exact StateRelHLLC.botCongr (h := .id (.var x)) hlook rfl hty
    · rename_i hnotBot
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨hnoLoan, hnoBor⟩, hsz⟩, hfresh⟩, hty⟩
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨e_v, he_v, hEq⟩ := h
      injection hEq with h₁ h₂; subst h₁; subst h₂
      let Ω₁ := Ω.set (.var x) (.bot τ)
      let u := Ω₁.nextUnnamed
      have hfresh' : Ω₁ (.unnamed u) = none := Option.isNone_iff_eq_none.mp hfresh
      have hisBot : v.isBot = Bool.false := by
        cases v <;> first | rfl | exact absurd rfl (hnotBot _)
      have hstep₁ : StateRelHLLC Ω (Ω₁.set (.unnamed u) v) k (.letIn (anonVar u) e_v k) :=
        StateRelHLLC.moveValue (h := .id (.var x)) hlook hnoLoan rfl rfl rfl hfresh'
          (holeOrValToExprHLLC_of_holeOrValToExprHLLC? he_v) hsz hisBot hty
      have hstep₂ : StateRelHLLC (Ω₁.set (.unnamed u) v) ((Ω₁.set (.unnamed u) v).erase (.unnamed u)) k k :=
        StateRelHLLC.eraseAnon (State.set_self Ω₁ (.unnamed u) v) hnoBor
      rw [State.erase_set_of_none hfresh'] at hstep₂
      exact StateRelHLLC.trans hstep₁ hstep₂

theorem stateRelHLLC_of_clearVarsHLLC? {Ω Ω' : State} {xs : List (Var × Ty)} {K : ContT}
    (h : clearVarsHLLC? Ω xs = some (Ω', K)) (k : HLLC.Expr) : StateRelHLLC Ω Ω' k (K k) := by
  induction xs generalizing Ω Ω' K k with
  | nil =>
    simp only [clearVarsHLLC?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl Ω k
  | cons p xs ih =>
    rcases p with ⟨x, τ⟩
    simp only [clearVarsHLLC?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K₁ h₁
    split at h <;> try contradiction
    rename_i Ω₂ K₂ h₂
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .trans (stateRelHLLC_of_clearVarStepHLLC? h₁ (K₂ k)) (ih h₂ k)

theorem stateRelHLLC_of_eraseAnonStep? {Ω Ω' : State} {u : Unnamed}
    (h : eraseAnonStep? Ω u = some Ω') (k : HLLC.Expr) : StateRelHLLC Ω Ω' k k := by
  simp only [eraseAnonStep?] at h
  cases hlook : Ω (.unnamed u) with
  | none =>
    simp only [hlook, Option.some.injEq] at h
    subst h; exact .refl Ω k
  | some v =>
    simp only [hlook] at h
    split at h <;> try contradiction
    rename_i hp
    injection h with hEq; subst hEq
    exact StateRelHLLC.eraseAnon hlook hp

theorem stateRelHLLC_of_eraseAnons? {Ω Ω' : State} {us : List Unnamed}
    (h : eraseAnons? Ω us = some Ω') (k : HLLC.Expr) : StateRelHLLC Ω Ω' k k := by
  induction us generalizing Ω with
  | nil =>
    simp only [eraseAnons?, Option.some.injEq] at h; subst h; exact .refl Ω k
  | cons u us ih =>
    simp only [eraseAnons?] at h
    split at h <;> try contradiction
    rename_i Ω₁ h₁
    exact .trans (stateRelHLLC_of_eraseAnonStep? h₁ k) (ih h)

private theorem val_mem_activeLoansMut_of_containsLoanMut {v : Val} {ℓ : Loan}
    (h : v.containsLoanMut ℓ = Bool.true) : ℓ ∈ v.activeLoansMut := by
  induction v with
  | loanMut ℓ' _ => simp_all [Val.containsLoanMut, Val.activeLoansMut]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanMut, Bool.or_eq_true, Val.activeLoansMut, List.mem_append] at h ⊢
    exact h.elim (fun h₀ => .inl (ih₀ h₀)) (fun h₁ => .inr (ih₁ h₁))
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsLoanMut, Val.activeLoansMut] using ih h
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanMut] at h

private theorem noUncancMut_of_loansMut_any_false {A₀ A₁ A : RegionAbs}
    (h : (A₀.loansMut.any fun ℓ => A₁.containsBorrowMut ℓ && A.containsLoanMut ℓ) = Bool.false) :
    ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false := by
  intro ℓ h₀ h₁
  obtain ⟨v, hv, hvc⟩ := List.any_eq_true.mp h₀
  have hmem : ℓ ∈ A₀.loansMut := List.mem_flatMap.mpr ⟨v, hv, val_mem_activeLoansMut_of_containsLoanMut hvc⟩
  have hf := List.any_eq_false.mp h ℓ hmem
  cases hA : A.containsLoanMut ℓ
  · rfl
  · simp [h₁, hA] at hf

theorem State.containsBorrowShrRes_of_hasBorrowShrRes_true {Ω : State} {ℓ : Loan}
    (h : Ω.hasBorrowShrRes ℓ = Bool.true) : Ω.containsBorrowShrRes ℓ := by
  simp only [State.hasBorrowShrRes, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨⟨id, v⟩, hmem, hb⟩ | ⟨A, hA, hb⟩
  · have hget : Ω id = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
    exact Or.inl ⟨id, v, hget, hb⟩
  · exact Or.inr ⟨A, hA, hb⟩

private theorem sharedReborrowVal_of_asSym {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : (match v_f, splits with
          | .sym σ τ, [] =>
            v == v_k && v.isPlainVal && !Ω.hasSym σ &&
            decide (v.sizeof = τ.sizeof) && decide (v.ty = τ)
          | _, _ => Bool.false) = Bool.true) :
    SharedReborrowVal Ω v v_k v_f splits := by
  cases v_f <;> cases splits <;> try contradiction
  rename_i σ τ
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨rfl, hp⟩, hf⟩, hsz⟩, hty⟩
  exact .sym hp (State.freshSym_of_hasSym_false hf) hsz hty

/-- Soundness of `checkSharedReborrowVal` against `SharedReborrowVal`. -/
theorem sharedReborrowVal_of_checkSharedReborrowVal {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : checkSharedReborrowVal Ω v v_k v_f splits = Bool.true) :
    SharedReborrowVal Ω v v_k v_f splits := by
  induction v generalizing v_k v_f splits with
  | lit l =>
    unfold checkSharedReborrowVal at h
    simp only [Bool.or_eq_true] at h
    rcases h with hsym | hrest
    · exact sharedReborrowVal_of_asSym hsym
    · cases v_k <;> cases v_f <;> cases splits <;> try contradiction
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      rcases hrest with ⟨rfl, rfl⟩
      exact .lit l
  | rawPtr bi off τ =>
    unfold checkSharedReborrowVal at h
    simp only [Bool.or_eq_true] at h
    rcases h with hsym | hrest
    · exact sharedReborrowVal_of_asSym hsym
    · cases v_k <;> cases v_f <;> cases splits <;> try contradiction
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      rcases hrest with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact .rawPtr bi off τ
  | borrowShr ℓ τ =>
    unfold checkSharedReborrowVal at h
    simp only [Bool.or_eq_true] at h
    rcases h with hsym | hrest
    · exact sharedReborrowVal_of_asSym hsym
    · cases v_k <;> cases v_f <;> cases splits <;> try contradiction
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      rcases hrest with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      exact .borrowShr ℓ τ
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    unfold checkSharedReborrowVal at h
    simp only [Bool.or_eq_true] at h
    rcases h with hsym | hrest
    · exact sharedReborrowVal_of_asSym hsym
    · simp at hrest
  | left u τ ih =>
    unfold checkSharedReborrowVal at h
    simp only [Bool.or_eq_true] at h
    rcases h with hsym | hrest
    · exact sharedReborrowVal_of_asSym hsym
    · cases v_k <;> cases v_f <;> try contradiction
      rename_i u_k τ_k u_f τ_f
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      rcases hrest with ⟨⟨rfl, rfl⟩, hinner⟩
      exact .left τ (ih hinner)
  | right u τ ih =>
    unfold checkSharedReborrowVal at h
    simp only [Bool.or_eq_true] at h
    rcases h with hsym | hrest
    · exact sharedReborrowVal_of_asSym hsym
    · cases v_k <;> cases v_f <;> try contradiction
      rename_i u_k τ_k u_f τ_f
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      rcases hrest with ⟨⟨rfl, rfl⟩, hinner⟩
      exact .right τ (ih hinner)
  | pair a b iha ihb =>
    unfold checkSharedReborrowVal at h
    simp only [Bool.or_eq_true] at h
    rcases h with hsym | hrest
    · exact sharedReborrowVal_of_asSym hsym
    · cases v_k <;> cases v_f <;> try contradiction
      rename_i a_k b_k a_f b_f
      simp only [Bool.and_eq_true, List.any_eq_true] at hrest
      rcases hrest with ⟨hdisj, k, _, hk⟩
      rw [← List.take_append_drop k splits]
      refine .pair (iha hk.1) (ihb hk.2) fun σ => ?_
      cases ha : a_f.containsSym σ with
      | false => exact Or.inl rfl
      | true => exact Or.inr (Val.containsSym_false_of_disjointSym hdisj ha)
  | loanShr ℓ u ih =>
    unfold checkSharedReborrowVal at h
    simp only [Bool.or_eq_true] at h
    rcases h with hsym | ((hkeep | hfresh) | hsplit)
    · exact sharedReborrowVal_of_asSym hsym
    · cases v_k <;> try contradiction
      rename_i ℓ_k u_k
      simp only [Bool.and_eq_true, beq_iff_eq] at hkeep
      rcases hkeep with ⟨rfl, hinner⟩
      exact .loanShr_keep (ih hinner)
    · cases v_f <;> try contradiction
      rename_i ℓ_f u_f
      simp only [Bool.and_eq_true, beq_iff_eq] at hfresh
      rcases hfresh with ⟨rfl, hinner⟩
      exact .loanShr_fresh (ih hinner)
    · cases v_k <;> cases v_f <;> cases splits <;> try contradiction
      rename_i ℓ_k u_k ℓ_f u_f hd rest
      rcases hd with ⟨ℓ_a, ℓ_r⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsplit
      rcases hsplit with ⟨(⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩), hinner⟩
      · exact .loanShr_split_keep (ih hinner)
      · exact .loanShr_split_fresh (ih hinner)

private theorem rewriteBorrowShrRes_of_runRewriteBorrowShrRes?_aux {ℓ₀ ℓ₁ : Loan}
    {hs : List Hole} {Ω₀ Ω Ω' : State}
    (hprev : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω)
    (hrun : runRewriteBorrowShrRes? ℓ₀ ℓ₁ Ω hs = some Ω') :
    RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω' := by
  induction hs generalizing Ω with
  | nil =>
    simp only [runRewriteBorrowShrRes?, Option.some.injEq] at hrun
    subst hrun; exact hprev
  | cons hd tl ih =>
    simp only [runRewriteBorrowShrRes?] at hrun
    split at hrun <;> try contradiction
    · rename_i ℓ' τ hlook
      split at hrun <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨rfl, huniq⟩
      split at hrun <;> try contradiction
      rename_i Ω₁ hupd
      exact ih (.stepShr hprev hlook hupd huniq) hrun
    · rename_i ℓ' τ hlook
      split at hrun <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨rfl, huniq⟩
      split at hrun <;> try contradiction
      rename_i Ω₁ hupd
      exact ih (.stepRes hprev hlook hupd huniq) hrun

/-- Soundness of `runRewriteBorrowShrRes?` against `RewriteBorrowShrRes`. -/
theorem rewriteBorrowShrRes_of_runRewriteBorrowShrRes? {ℓ₀ ℓ₁ : Loan} {hs : List Hole}
    {Ω Ω' : State} (hrun : runRewriteBorrowShrRes? ℓ₀ ℓ₁ Ω hs = some Ω') :
    RewriteBorrowShrRes ℓ₀ ℓ₁ Ω Ω' :=
  rewriteBorrowShrRes_of_runRewriteBorrowShrRes?_aux (.refl Ω) hrun

private theorem rewriteBorrowShr_of_runRewriteBorrowShr?_aux {ℓ₀ ℓ₁ : Loan}
    {hs : List Hole} {Ω₀ Ω Ω' : State}
    (hprev : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω)
    (hrun : runRewriteBorrowShr? ℓ₀ ℓ₁ Ω hs = some Ω') :
    RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω' := by
  induction hs generalizing Ω with
  | nil =>
    simp only [runRewriteBorrowShr?, Option.some.injEq] at hrun
    subst hrun; exact hprev
  | cons hd tl ih =>
    simp only [runRewriteBorrowShr?] at hrun
    split at hrun <;> try contradiction
    rename_i ℓ' τ hlook
    split at hrun <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨rfl, huniq⟩
    split at hrun <;> try contradiction
    rename_i Ω₁ hupd
    exact ih (.step hprev hlook hupd huniq) hrun

/-- Soundness of `runRewriteBorrowShr?` against `RewriteBorrowShr`. -/
theorem rewriteBorrowShr_of_runRewriteBorrowShr? {ℓ₀ ℓ₁ : Loan} {hs : List Hole}
    {Ω Ω' : State} (hrun : runRewriteBorrowShr? ℓ₀ ℓ₁ Ω hs = some Ω') :
    RewriteBorrowShr ℓ₀ ℓ₁ Ω Ω' :=
  rewriteBorrowShr_of_runRewriteBorrowShr?_aux (.refl Ω) hrun

/-- Soundness of `runRewriteBorrowShrList?` against `RewriteBorrowShrList`. -/
theorem rewriteBorrowShrList_of_runRewriteBorrowShrList?
    {splits : List (Loan × Loan × List Hole)} {Ω Ω' : State}
    (hrun : runRewriteBorrowShrList? Ω splits = some Ω') :
    RewriteBorrowShrList (splits.map (fun (a, b, _) => (a, b))) Ω Ω' := by
  induction splits generalizing Ω with
  | nil =>
    simp only [runRewriteBorrowShrList?, Option.some.injEq] at hrun
    subst hrun; exact .nil Ω
  | cons hd tl ih =>
    rcases hd with ⟨ℓ₀, ℓ₁, hs⟩
    simp only [runRewriteBorrowShrList?] at hrun
    split at hrun <;> try contradiction
    rename_i Ω₁ h₁
    exact .cons (rewriteBorrowShr_of_runRewriteBorrowShr? h₁) (ih hrun)

/-- Soundness of `checkUniqInnerShr`. -/
theorem uniqInner_of_checkUniqInnerShr {Ω : State} {h_loan : Hole} {v : Val}
    (h : checkUniqInnerShr Ω h_loan v = Bool.true) :
    ∀ Ω_c, Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' := by
  intro Ω_c hupd ℓ' hmem
  unfold checkUniqInnerShr at h
  simp only [Bool.or_eq_true] at h
  rcases h with hemp | hrest
  · rw [List.isEmpty_iff.mp hemp] at hmem; cases hmem
  · rw [hupd] at hrest
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hrest ℓ' hmem
    exact ⟨State.not_containsLoanShr_of_hasLoanShr_false h₁,
      State.not_containsLoanMut_of_hasLoanMut_false h₂,
      State.not_containsBorrowMut_of_hasBorrowMut_false h₃⟩

/-- Soundness of `runStateRelStepHLLC?` against `StateRelHLLC`. -/
theorem stateRelHLLC_of_runStateRelStepHLLC? {Ω Ω' : State} {step : StateRelStep} {K : ContT}
    (h : runStateRelStepHLLC? Ω step = some (Ω', K)) (k : HLLC.Expr) : StateRelHLLC Ω Ω' k (K k) := by
  cases step with
  | eraseAnon u =>
    simp only [runStateRelStepHLLC?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact stateRelHLLC_of_eraseAnonStep? h₁ k
  | eraseAllAnons =>
    simp only [runStateRelStepHLLC?, runStateRelStep?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact stateRelHLLC_of_eraseAnons? h₁ k
  | clearVar x τ => exact stateRelHLLC_of_clearVarStepHLLC? h k
  | clearVars vars => exact stateRelHLLC_of_clearVarsHLLC? h k
  | toSym h_hole σ τ =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i v Ω₁ hlook hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hplain, hfresh⟩, hsz⟩, hty⟩, huniq⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e_v, he_v, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact .toSymbolic hlook hplain (State.freshSym_of_hasSym_false hfresh) hupd
      (holeOrValToExprHLLC_of_holeOrValToExprHLLC? he_v) hsz hty huniq
  | moveVarToAnon x τ u =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hnoLoan, hsz⟩, hfresh⟩, hnotBot⟩, hty⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e_v, he_v, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact .moveValue (h := .id (.var x)) hlook hnoLoan rfl rfl rfl
      (Option.isNone_iff_eq_none.mp hfresh) (holeOrValToExprHLLC_of_holeOrValToExprHLLC? he_v)
      hsz hnotBot hty
  | moveHoleToAnon h_hole τ u =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i v Ω₁ hlook hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨hnoLoan, hnotBor⟩, hnotAbs⟩, hsz⟩, hfresh⟩, hnotBot⟩, hty⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e_v, he_v, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact .moveValue hlook hnoLoan hnotBor hnotAbs hupd
      (Option.isNone_iff_eq_none.mp hfresh) (holeOrValToExprHLLC_of_holeOrValToExprHLLC? he_v)
      hsz hnotBot hty
  | anonToAbs u regions =>
    simp only [runStateRelStepHLLC?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i As nextId' K' hto
    split at h <;> try contradiction
    rename_i hall
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    refine .toAbs hlook (toAbsHLLC_of_toAbsHLLC? hto k) (toAbsHLLC_of_toAbsHLLC? hto k).nodup_absId ?_
    intro A hA
    have hfreshA : (!Ω.hasAbsId A.absId) = Bool.true := List.all_eq_true.mp hall A hA
    simp only [Bool.not_eq_true'] at hfreshA
    exact State.freshAbsId_of_hasAbsId_false hfreshA
  | anonMutBorToAbs u absId regions =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i ℓ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨hnoBorBot, hnoLoanBor⟩, hfreshAbs⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have htoAbs : ToAbsHLLC (.var (anonVar u)) (.borrowMut ℓ v)
        [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored v.ty)] }]
        k 0 (synthesizeToAbsMutBorrow (.var (anonVar u)) v [] absId k 0) :=
      .mutBorrow absId regions hnoBorBot (.empty hnoLoanBor) (by simp) v.sizeof_ty.symm rfl
    exact .toAbs hlook htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hfreshAbs)
  | anonMutBorMutLoanToAbs u absId regions =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ ℓ₁ τ hlook
    split at h <;> try contradiction
    rename_i hfreshAbs
    simp only [Bool.not_eq_true'] at hfreshAbs
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have htoAbs : ToAbsHLLC (.var (anonVar u)) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))
        [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }]
        k 0 (reborrowAbsCont u ℓ₁ τ absId [] k) :=
      .mutBorrow absId regions rfl (.mutLoan (absId + 1) [] ℓ₁ τ) (by simp) rfl rfl
    exact .toAbs hlook htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hfreshAbs)
  | anonMutBorShrLoanToAbs u absId regions =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ ℓ₁ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨hnoBorBot, hfreshAbs⟩
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have htoAbs : ToAbsHLLC (.var (anonVar u)) (.borrowMut ℓ₀ (.loanShr ℓ₁ v))
        [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored v.ty), .loanShr ℓ₁ v] }]
        k 0 (synthesizeToAbsMutBorrow (.var (anonVar u)) (.loanShr ℓ₁ v)
          [{ absId := absId + 1, regions := [], vals := [.loanShr ℓ₁ v] }] absId k 0) :=
      .mutBorrow (v := .loanShr ℓ₁ v) absId regions hnoBorBot (.sharedLoan (absId + 1) [] ℓ₁ v)
        (by simp) v.sizeof_ty.symm rfl
    exact .toAbs hlook htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hfreshAbs)
  | anonShrBorToAbs u absId regions =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i ℓ τ hlook
    split at h <;> try contradiction
    rename_i hfreshAbs
    simp only [Bool.not_eq_true'] at hfreshAbs
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    have htoAbs : ToAbsHLLC (.var (anonVar u)) (.borrowShr ℓ τ)
        [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }] k 0 (unitBackCont absId 0 k) :=
      .sharedBorrow absId regions ℓ τ
    exact .toAbs hlook htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hfreshAbs)
  | reborrowMutBorAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStepHLLC?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i ℓ₀ v hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hfreshLoan, hfreshAnon⟩, hfreshAbs⟩, huniq⟩, hnotInShr⟩, hnotInAbs⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e_v, he_v, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact StateRelHLLC.le_reborrow_mutBorrow_abs hlook
      (State.freshLoan_of_hasLoan_false hfreshLoan) hupd
      (Option.isNone_iff_eq_none.mp hfreshAnon)
      (State.freshAbsId_of_hasAbsId_false hfreshAbs)
      (holeOrValToExprHLLC_of_holeOrValToExprHLLC? he_v) v.sizeof_ty.symm huniq
      (eqUpToRegions_stateValTy_of_ty_eq Ω rfl) hnotInShr hnotInAbs
  | reborrowMutLoanAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStepHLLC?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i ℓ₀ τ hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hfreshLoan, hfreshAnon⟩, hfreshAbs⟩, hnotInShr⟩, hnotInAbs⟩, hhasAddr⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e_v, he_v, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact StateRelHLLC.le_reborrow_mutLoan_abs hlook
      (State.freshLoan_of_hasLoan_false hfreshLoan) hupd
      (Option.isNone_iff_eq_none.mp hfreshAnon)
      (State.freshAbsId_of_hasAbsId_false hfreshAbs)
      (holeOrValToExprHLLC_of_holeOrValToExprHLLC? he_v) hnotInShr hnotInAbs hhasAddr
  | freshMutLoanAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStepHLLC?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hnoLoanBor, hnoBorBot⟩, hfreshLoan⟩, hfreshAnon⟩, hfreshAbs⟩, hnotInShr⟩, hnotInAbs⟩, hhasAddr⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e_v, he_v, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact StateRelHLLC.le_fresh_mutLoan_abs hlook hnoLoanBor hnoBorBot
      (State.freshLoan_of_hasLoan_false hfreshLoan) hupd
      (Option.isNone_iff_eq_none.mp hfreshAnon)
      (State.freshAbsId_of_hasAbsId_false hfreshAbs)
      (holeOrValToExprHLLC_of_holeOrValToExprHLLC? he_v) v.sizeof_ty.symm rfl hnotInShr hnotInAbs hhasAddr
  | mergeUnion absId₀ absId₁ newAbsId =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, huniq₀⟩, huniq₁⟩, hfreshAbs⟩, hnoUncanc⟩
    subst hId₀ hId₁
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    refine .mergeAbs hA₀ hA₁ hne (.mk (.union A₀ A₁ newAbsId)) huniq₀ huniq₁
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) ?_ ?_ (noUncancMut_of_loansMut_any_false hnoUncanc)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ hw) hw_con)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ hw) hw_con)
  | mergeMutCancel absId₀ absId₁ newAbsId ℓ τ =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, hvals₀⟩, hvals₁⟩, huniq₀⟩, huniq₁⟩, hfreshAbs⟩, hnoLoanRem⟩, hnoLoanA⟩, hnoUncanc⟩
    subst hId₀ hId₁
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    refine .mergeAbs hA₀ hA₁ hne (.mk (.mutCancel hvals₀ hvals₁ (.union _ _ newAbsId))) huniq₀ huniq₁
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) ?_ ?_ (noUncancMut_of_loansMut_any_false hnoUncanc)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      rw [hvals₁] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp₁ | rfl | hs₁
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_left _ hp₁)) hw_con)
      · simp [Val.containsBorrowShrRes] at hw_con
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_right _ hs₁)) hw_con)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      rw [hvals₀] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp₀ | rfl | hs₀
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ (List.mem_append_left _ hp₀)) hw_con)
      · simp only [Val.containsLoanMut, beq_iff_eq] at hw_con
        subst hw_con
        exact ⟨State.freshLoan_of_hasLoan_false hnoLoanRem, hnoLoanA⟩
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ (List.mem_append_right _ hs₀)) hw_con)
  | mergeShrCancel absId₀ absId₁ newAbsId ℓ =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i v_loan pre₁ τ suf₁ hfindLoan _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, hvals₁⟩, huniq₀⟩, huniq₁⟩, hfreshAbs⟩, hnoLoanShr⟩, hnoUncanc⟩
    subst hId₀ hId₁
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    refine .mergeAbs hA₀ hA₁ hne
      (.mk (.sharedCancel (mem_loanShr_of_findLoanShrVal? hfindLoan) hvals₁ (.union _ _ newAbsId)))
      huniq₀ huniq₁
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) ?_ ?_ (noUncancMut_of_loansMut_any_false hnoUncanc)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      rw [hvals₁] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp₁ | rfl | hs₁
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_left _ hp₁)) hw_con)
      · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hw_con
        subst hw_con
        exact State.not_containsLoanShr_of_hasLoanShr_false hnoLoanShr
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_right _ hs₁)) hw_con)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ hw) hw_con)
  | absEndSharedLoan h_hole =>
    simp only [runStateRelStepHLLC?, runStateRelStep?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    split at h₁ <;> try contradiction
    rename_i ℓ v hlook
    split at h₁ <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hinAbs, hnoBor⟩, huniq⟩
    split at h₁ <;> try contradiction
    rename_i Ω₂ hupd
    split at h₁ <;> try contradiction
    rename_i hfresh
    simp only [Bool.not_eq_true'] at hfresh
    injection h₁ with hEq; subst hEq
    exact .absEndSharedLoan hinAbs hlook
      (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hnoBor)
      hupd (State.freshLoan_of_hasLoan_false hfresh) huniq
  | absEndDupSharedBorrow absId idx h_loan =>
    simp only [runStateRelStepHLLC?, runStateRelStep?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    split at h₁ <;> try contradiction
    rename_i A ℓ v_loan hA hlook
    split at h₁ <;> try contradiction
    rename_i ℓ₁ τ₁ ℓ₂ τ₂ _ _
    split at h₁ <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hId, _⟩, _⟩, hvals⟩, huniq⟩
    subst hId
    injection h₁ with hEq; subst hEq
    exact .absEndDupSharedBorrow hA hvals ⟨h_loan, v_loan, hlook⟩ huniq
  | absClearValue absId idx =>
    simp only [runStateRelStepHLLC?, runStateRelStep?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    split at h₁ <;> try contradiction
    rename_i A hA
    split at h₁ <;> try contradiction
    rename_i v _
    split at h₁ <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hId, hplain⟩, hvals⟩, huniq⟩
    subst hId
    injection h₁ with hEq; subst hEq
    exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair absId idx =>
    simp only [runStateRelStepHLLC?, runStateRelStep?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    split at h₁ <;> try contradiction
    rename_i A hA
    split at h₁ <;> try contradiction
    rename_i v₀ v₁ _
    split at h₁ <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hId, hplain₀⟩, hplain₁⟩, hvals⟩, huniq⟩
    subst hId
    injection h₁ with hEq; subst hEq
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum absId idx =>
    simp only [runStateRelStepHLLC?, runStateRelStep?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    split at h₁ <;> try contradiction
    rename_i A hA
    split at h₁ <;> try contradiction
    · rename_i v τ _
      split at h₁ <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hId, hplain⟩, hvals⟩, huniq⟩
      subst hId
      injection h₁ with hEq; subst hEq
      exact .absDeconstructSum hA (Or.inl rfl) hvals hplain huniq
    · rename_i v τ _
      split at h₁ <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hId, hplain⟩, hvals⟩, huniq⟩
      subst hId
      injection h₁ with hEq; subst hEq
      exact .absDeconstructSum hA (Or.inr rfl) hvals hplain huniq
  | absCommAppend absId n =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hId, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact StateRelHLLC.absPerm_append_comm hA hvals huniq
  | absPerm absId vals' =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hId, hperm⟩, huniq⟩
    subst hId
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .absPerm hA hperm huniq
  | clearAbs absId =>
    simp only [runStateRelStepHLLC?, runStateRelStep?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    split at h₁ <;> try contradiction
    rename_i A hA
    split at h₁ <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hcond
    rcases hcond with ⟨⟨hId, hempty⟩, huniq⟩
    subst hId
    injection h₁ with hEq; subst hEq
    exact .clearAbs hA hempty huniq
  | pushEmptyAbs absId regions =>
    simp only [runStateRelStepHLLC?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i hf; simp only [Bool.not_eq_true'] at hf
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact StateRelHLLC.le_intro_empty_abs (State.freshAbsId_of_hasAbsId_false hf)
      (State.get_nextUnnamed_eq_none Ω)
  | substLoan ℓ_new ℓ_old =>
    simp only [runStateRelStepHLLC?, runStateRelStep?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    split at h₁ <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h₁ with hEq; subst hEq
    rw [State.substLoanFast_eq_substLoan]
    exact .substLoan (State.freshLoan_of_hasLoan_false hcond.1)
      (State.validSubstLoan_of_validSubstLoanBool hcond.2)
  | freshSharedLoan h_hole ℓ =>
    simp only [runStateRelStepHLLC?, runStateRelStep?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    split at h₁ <;> try contradiction
    rename_i v hlook
    split at h₁ <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hnotLoan, hfresh⟩, huniq⟩, hnotStep⟩, hcan⟩, hnotShr⟩, hnotAbs⟩, haddr⟩
    refine .freshSharedLoan hlook (State.freshLoan_of_hasLoan_false hfresh) h₁ ?_ huniq ?_ hcan hnotShr hnotAbs haddr
    · intro ℓ₀ w hEq; subst hEq; simp [Val.isLoanShr] at hnotLoan
    · intro h' hEq; subst hEq; simp [Hole.isStepLoanShr] at hnotStep
  | reborrowSharedLoan h_loan ℓ₁ v_keep v_fresh rewHoles splits absId regions =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ v hlook
    split at h <;> try contradiction
    rename_i hcond₁
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond₁
    rcases hcond₁ with ⟨⟨⟨⟨⟨⟨⟨⟨hpart, hfreshLoan⟩, hfreshAbs⟩, hnodupInner⟩, huniqInner⟩, huniq⟩, hfreshSplits⟩, hneSplits⟩, hnodupSplits⟩
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hnoLoanShr
    simp only [Bool.not_eq_true'] at hnoLoanShr
    split at h <;> try contradiction
    rename_i Ω₂ hrew
    split at h <;> try contradiction
    rename_i hnoMut
    split at h <;> try contradiction
    rename_i Ω₃ hrewSplits
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e_v, he_v, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    have hnoMut' : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by
      simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hnoMut
      rcases hnoMut with (rfl | hhasBor) | hnoLoan
      · simp [runRewriteBorrowShrRes?] at hrew; exact Or.inl hrew
      · exact Or.inr fun hcon => False.elim (hcon (State.containsBorrowShrRes_of_hasBorrowShrRes_true hhasBor))
      · exact Or.inr fun _ => State.freshLoan_of_hasLoan_false hnoLoan
    have hfreshSplits' : ∀ p ∈ splits.map (fun (a, b, _) => (a, b)), Ω.FreshLoan p.2 := by
      intro p hp
      have hf := List.all_eq_true.mp hfreshSplits p hp
      simp only [Bool.not_eq_true'] at hf
      exact State.freshLoan_of_hasLoan_false hf
    have hneSplits' : ∀ p ∈ splits.map (fun (a, b, _) => (a, b)), p.2 ≠ ℓ₁ := by
      intro p hp
      exact bne_iff_ne.mp (List.all_eq_true.mp hneSplits p hp)
    exact .reborrowSharedLoan hlook (sharedReborrowVal_of_checkSharedReborrowVal hpart)
      (State.freshLoan_of_hasLoan_false hfreshLoan)
      (State.freshAbsId_of_hasAbsId_false hfreshAbs)
      hupd (State.not_containsLoanShr_of_hasLoanShr_false hnoLoanShr)
      (rewriteBorrowShrRes_of_runRewriteBorrowShrRes? hrew)
      (holeOrValToExprHLLC_of_holeOrValToExprHLLC? he_v)
      hnoMut' hnodupInner (uniqInner_of_checkUniqInnerShr huniqInner) huniq
      hfreshSplits' hneSplits' hnodupSplits (rewriteBorrowShrList_of_runRewriteBorrowShrList? hrewSplits)
  | reborrowSharedBorrow h_loan ℓ₁ v_keep v_fresh rewHoles splits absId regions =>
    simp only [runStateRelStepHLLC?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ v hlook
    split at h <;> try contradiction
    rename_i hcond₁
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond₁
    rcases hcond₁ with ⟨⟨⟨⟨⟨⟨⟨⟨hpart, hfreshLoan⟩, hfreshAbs⟩, hnodupInner⟩, huniqInner⟩, huniq⟩, hfreshSplits⟩, hneSplits⟩, hnodupSplits⟩
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i Ω₂ hrew
    split at h <;> try contradiction
    rename_i Ω_r hrewSplits
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e_v, he_v, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    have hfreshSplits' : ∀ p ∈ splits.map (fun (a, b, _) => (a, b)), Ω.FreshLoan p.2 := by
      intro p hp
      have hf := List.all_eq_true.mp hfreshSplits p hp
      simp only [Bool.not_eq_true'] at hf
      exact State.freshLoan_of_hasLoan_false hf
    have hneSplits' : ∀ p ∈ splits.map (fun (a, b, _) => (a, b)), p.2 ≠ ℓ₁ := by
      intro p hp
      exact bne_iff_ne.mp (List.all_eq_true.mp hneSplits p hp)
    exact .reborrowSharedBorrow hlook (sharedReborrowVal_of_checkSharedReborrowVal hpart)
      (State.freshLoan_of_hasLoan_false hfreshLoan)
      (State.freshAbsId_of_hasAbsId_false hfreshAbs)
      hupd (rewriteBorrowShr_of_runRewriteBorrowShr? hrew)
      (holeOrValToExprHLLC_of_holeOrValToExprHLLC? he_v)
      hnodupInner (uniqInner_of_checkUniqInnerShr huniqInner) huniq
      hfreshSplits' hneSplits' hnodupSplits (rewriteBorrowShrList_of_runRewriteBorrowShrList? hrewSplits)

/-- HLLC-tracking interpretation of a list of `StateRelStep`s. -/
def runStateRelStepsHLLC? (Ω : State) : List StateRelStep → Option (State × ContT)
  | [] => some (Ω, fun k => k)
  | s :: ss =>
    match runStateRelStepHLLC? Ω s with
    | some (Ω₁, K₁) =>
      match runStateRelStepsHLLC? Ω₁ ss with
      | some (Ω₂, K₂) => some (Ω₂, fun k => K₁ (K₂ k))
      | none => none
    | none => none

theorem stateRelHLLC_of_runStateRelStepsHLLC? {Ω Ω' : State} {steps : List StateRelStep} {K : ContT}
    (h : runStateRelStepsHLLC? Ω steps = some (Ω', K)) (k : HLLC.Expr) : StateRelHLLC Ω Ω' k (K k) := by
  induction steps generalizing Ω Ω' K k with
  | nil =>
    simp only [runStateRelStepsHLLC?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl Ω k
  | cons s ss ih =>
    simp only [runStateRelStepsHLLC?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K₁ h₁
    split at h <;> try contradiction
    rename_i Ω₂ K₂ h₂
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .trans (stateRelHLLC_of_runStateRelStepHLLC? h₁ (K₂ k)) (ih h₂ k)

/-- Run `steps` from `Ω` with HLLC tracking and check that the result is extensionally equal to
`Ω_target`, returning the continuation transformer `k_target ↦ k_Ω`. -/
def stateRelToTargetHLLC? (Ω : State) (steps : List StateRelStep) (Ω_target : State) : Option ContT :=
  match runStateRelStepsHLLC? Ω steps with
  | some (Ω', K) => if Ω'.stateBeq Ω_target then some K else none
  | none => none

theorem stateRelHLLC_of_stateRelToTargetHLLC? {Ω Ω_target : State} {steps : List StateRelStep} {K : ContT}
    (h : stateRelToTargetHLLC? Ω steps Ω_target = some K) (k : HLLC.Expr) :
    StateRelHLLC Ω Ω_target k (K k) := by
  simp only [stateRelToTargetHLLC?] at h
  split at h <;> try contradiction
  rename_i Ω' K' hrun
  split at h <;> try contradiction
  rename_i hbeq
  injection h with hEq; subst hEq
  rw [← State.eq_of_stateBeq hbeq]
  exact stateRelHLLC_of_runStateRelStepsHLLC? hrun k

/-! ## HLLC-Tracking `ReorgStep` Interpreter (`runReorgStepHLLC?`) -/

/-- Computable `ReleaseAbsValsHLLC` (mirrors `releaseAbsVals?`), also returning the released
mutable-borrow triples `pairs` and shared-borrow triples `shrPairs`. -/
def releaseAbsValsHLLC? (Ω : State) :
    List Val → Option (State × List (Unnamed × SymId × Ty) × List (Unnamed × Loan × Ty))
  | [] => some (Ω, [], [])
  | v :: vs =>
    if v.hasNoLoansOrBorrows then
      releaseAbsValsHLLC? Ω vs
    else match v with
    | .borrowShr ℓ τ =>
      withNat Ω.nextUnnamed fun u =>
      if (Ω (.unnamed u)).isNone then
        (releaseAbsValsHLLC? (Ω.set (.unnamed u) (.borrowShr ℓ τ)) vs).map
          (fun (Ω', pairs, shrPairs) => (Ω', pairs, (u, ℓ, τ) :: shrPairs))
      else none
    | .borrowMut ℓ v' =>
      withNat Ω.nextUnnamed fun u =>
      withNat Ω.nextSym fun σ =>
      if v'.isPlainOrIgnored && (Ω (.unnamed u)).isNone && !Ω.hasSym σ then
        (releaseAbsValsHLLC? (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ v'.ty))) vs).map
          (fun (Ω', pairs, shrPairs) => (Ω', (u, σ, v'.ty) :: pairs, shrPairs))
      else none
    | _ => none

theorem releaseAbsValsHLLC_of_releaseAbsValsHLLC? {Ω Ω' : State} {vals : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : releaseAbsValsHLLC? Ω vals = some (Ω', pairs, shrPairs)) :
    ReleaseAbsValsHLLC Ω vals Ω' pairs shrPairs := by
  induction vals generalizing Ω pairs shrPairs with
  | nil =>
    simp only [releaseAbsValsHLLC?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .nil Ω
  | cons v vs ih =>
    simp only [releaseAbsValsHLLC?, withNat_eq] at h
    split at h
    · rename_i hplain
      exact .plain hplain (ih h)
    · split at h <;> try contradiction
      · rename_i ℓ τ
        split at h <;> try contradiction
        rename_i hfresh
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨Ω₁, pairs₁, shrPairs₁⟩, hrest, hEq⟩ := h
        simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl, rfl⟩ := hEq
        exact .sharedBorrow (Option.isNone_iff_eq_none.mp hfresh) (ih hrest)
      · rename_i ℓ v' _
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨hv', hfreshAnon⟩, hfreshSym⟩
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨Ω₁, pairs₁, shrPairs₁⟩, hrest, hEq⟩ := h
        simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl, rfl⟩ := hEq
        exact .mutBorrow (Option.isNone_iff_eq_none.mp hfreshAnon)
          (State.freshSym_of_hasSym_false hfreshSym) (ih hrest) v'.sizeof_ty.symm rfl hv'

/-- Computable `BindShrReleasesHLLC` (as a continuation transformer). -/
def bindShrReleasesHLLC? (Ω_rem : State) : List (Unnamed × Loan × Ty) → Option ContT
  | [] => some (fun k => k)
  | (u, ℓ, τ) :: rest =>
    match translateValHLLC? Ω_rem (.borrowShr ℓ τ), bindShrReleasesHLLC? Ω_rem rest with
    | some e_shr, some K_rest => some (fun k => .letIn (anonVar u) e_shr (K_rest k))
    | _, _ => none

theorem bindShrReleasesHLLC_of_bindShrReleasesHLLC? {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {K : ContT}
    (h : bindShrReleasesHLLC? Ω_rem shrPairs = some K) (k : HLLC.Expr) :
    BindShrReleasesHLLC Ω_rem shrPairs k (K k) := by
  induction shrPairs generalizing K with
  | nil =>
    simp only [bindShrReleasesHLLC?, Option.some.injEq] at h
    subst h
    exact .nil k
  | cons p rest ih =>
    rcases p with ⟨u, ℓ, τ⟩
    simp only [bindShrReleasesHLLC?] at h
    split at h <;> try contradiction
    rename_i e_shr K_rest he hrest
    injection h with hEq; subst hEq
    exact .cons (translateValHLLC_of_translateValHLLC? he) (ih hrest)

/-- HLLC-tracking `Reorg.endAbstraction` (mirrors `reorgEndAbs?`). -/
def reorgEndAbsHLLC? (Ω : State) (absId : AbsId) : Option (State × ContT) :=
  match Ω.findAbs? absId with
  | some A =>
    if A.absId == absId && decide (Ω.UniqueAbsAt absId) then
      match releaseAbsValsHLLC? (Ω.removeAbs absId) A.vals with
      | some (Ω', pairs, shrPairs) =>
        match bindShrReleasesHLLC? (Ω.removeAbs absId) shrPairs with
        | some K_shr => some (Ω', fun k => applyReorgEndAbs A pairs (K_shr k))
        | none => none
      | none => none
    else none
  | none => none

theorem reorgHLLC_of_reorgEndAbsHLLC? {Ω Ω' : State} {absId : AbsId} {K : ContT}
    (h : reorgEndAbsHLLC? Ω absId = some (Ω', K)) (k : HLLC.Expr) : ReorgHLLC Ω Ω' k (K k) := by
  simp only [reorgEndAbsHLLC?] at h
  split at h <;> try contradiction
  rename_i A hfind
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  rcases hcond with ⟨hId, huniq⟩
  subst hId
  split at h <;> try contradiction
  rename_i Ω₁ pairs shrPairs hrel
  split at h <;> try contradiction
  rename_i K_shr hshr
  injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
  exact .endAbstraction (Or.inr rfl) hfind (releaseAbsValsHLLC_of_releaseAbsValsHLLC? hrel)
    (bindShrReleasesHLLC_of_bindShrReleasesHLLC? hshr k) huniq

theorem reorgHLLC_of_reorgEndMutHole? {Ω Ω' : State} {h_loan h_borrow : Hole}
    (h : reorgEndMutHole? Ω h_loan h_borrow = some Ω') (k : HLLC.Expr) :
    ReorgHLLC Ω Ω' k (applyReorgEndMut Ω h_loan h_borrow k) := by
  simp only [reorgEndMutHole?] at h
  split at h <;> try contradiction
  rename_i ℓ τ ℓ' v hloan hbor
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨rfl, hnotBor⟩, hnotAbs⟩, hvalid⟩, hsz⟩, hplain⟩, huniq⟩, hty⟩
  split at h <;> try contradiction
  rename_i Ω₁ hupd₁
  refine .endMutBorrow hloan hbor hnotBor hnotAbs hvalid hupd₁ h hsz ?_ huniq hty
  intro hins
  rcases hplain with hnot | hp
  · rw [hnot] at hins; contradiction
  · exact hp

theorem reorgHLLC_of_reorgEndShrBorHole? {Ω Ω' : State} {h h_loan : Hole}
    (hr : reorgEndShrBorHole? Ω h h_loan = some Ω') (k : HLLC.Expr) : ReorgHLLC Ω Ω' k k := by
  simp only [reorgEndShrBorHole?] at hr
  split at hr <;> try contradiction
  · rename_i ℓ τ_b ℓ' v' hbor hloan
    split at hr <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    rcases hcond with ⟨⟨rfl, hnotBor⟩, hnotAbs⟩
    exact .endSharedReservedBorrow hbor ⟨τ_b, Or.inl rfl⟩ hnotBor hnotAbs hloan hr
  · rename_i ℓ τ_b ℓ' v' hbor hloan
    split at hr <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    rcases hcond with ⟨⟨rfl, hnotBor⟩, hnotAbs⟩
    exact .endSharedReservedBorrow hbor ⟨τ_b, Or.inr rfl⟩ hnotBor hnotAbs hloan hr

theorem reorgHLLC_of_reorgActivateReservedHole? {Ω Ω' : State} {h_loan h_borrow : Hole}
    (hr : reorgActivateReservedHole? Ω h_loan h_borrow = some Ω') (k : HLLC.Expr) :
    ReorgHLLC Ω Ω' k k := by
  simp only [reorgActivateReservedHole?] at hr
  split at hr <;> try contradiction
  rename_i ℓ v ℓ' τ_b hloan hbor
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨rfl, hloanNotAbs⟩, hborNotAbs⟩, hvalid⟩, hnotInShr⟩
  split at hr <;> try contradiction
  rename_i Ω₁ hclear₁
  split at hr <;> try contradiction
  rename_i Ω₂ hclear₂
  split at hr <;> try contradiction
  rename_i hfresh
  simp only [Bool.not_eq_true'] at hfresh
  split at hr <;> try contradiction
  rename_i Ω₃ hupd₁
  exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
    hclear₁ hclear₂ (State.freshLoan_of_hasLoan_false hfresh) hupd₁ hr v.sizeof_ty.symm
    (eqUpToRegions_stateValTy_of_ty_eq Ω rfl)

theorem reorgHLLC_of_reorgEndShrLoanHole? {Ω Ω' : State} {h_loan : Hole}
    (hr : reorgEndShrLoanHole? Ω h_loan = some Ω') (k : HLLC.Expr) :
    ReorgHLLC Ω Ω' k (applyReorgEndShrLoan Ω h_loan k) := by
  simp only [reorgEndShrLoanHole?] at hr
  split at hr <;> try contradiction
  rename_i ℓ v hloan
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨hnoBor, huniq⟩
  split at hr <;> try contradiction
  rename_i Ω₁ hupd
  split at hr <;> try contradiction
  rename_i hfres
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hfres
  injection hr with hEq; subst hEq
  refine .endSharedLoan hloan (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hnoBor) hupd ?_ huniq
  intro hins
  rcases hfres with hnot | hf
  · rw [hnot] at hins; contradiction
  · exact State.freshLoan_of_hasLoan_false hf

theorem reorgHLLC_of_reorgExpandPair? {Ω Ω' : State} {h : Hole}
    (hr : reorgExpandPair? Ω h = some Ω') (k : HLLC.Expr) :
    ReorgHLLC Ω Ω' k (applyReorgExpandPair Ω h Ω.nextSym (Ω.nextSym + 1) k) := by
  simp only [reorgExpandPair?, withNat_eq] at hr
  split at hr <;> try contradiction
  rename_i σ τ₀ τ₁ hlook
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hfresh₀, hfresh₁⟩, huniq⟩
  exact .expandPair (Or.inr rfl) hlook
    (State.freshSym_of_hasSym_false hfresh₀)
    (State.freshSym_of_hasSym_false hfresh₁)
    (Nat.ne_of_lt (Nat.lt_succ_self Ω.nextSym))
    hr huniq

/-- HLLC-tracking `ReorgStep` interpreter mirroring `runReorgStep?`. -/
def runReorgStepHLLC? (Ω : State) : ReorgStep → Option (State × ContT)
  | .endMut ℓ =>
    match Ω.findMutLoanHole? ℓ, Ω.findMutBorrowHole? ℓ with
    | some h_loan, some h_bor =>
      (reorgEndMutHole? Ω h_loan h_bor).map (fun Ω' => (Ω', fun k => applyReorgEndMut Ω h_loan h_bor k))
    | _, _ => none
  | .endMutHole h_loan h_bor =>
    (reorgEndMutHole? Ω h_loan h_bor).map (fun Ω' => (Ω', fun k => applyReorgEndMut Ω h_loan h_bor k))
  | .endShrBor ℓ =>
    match Ω.findShrResBorrowHole? ℓ, Ω.findSharedLoanHole? ℓ with
    | some h_bor, some h_loan => (reorgEndShrBorHole? Ω h_bor h_loan).map (fun Ω' => (Ω', fun k => k))
    | _, _ => none
  | .endShrBorHole h_bor h_loan => (reorgEndShrBorHole? Ω h_bor h_loan).map (fun Ω' => (Ω', fun k => k))
  | .endShrLoan ℓ =>
    match Ω.findSharedLoanHole? ℓ with
    | some h_loan => (reorgEndShrLoanHole? Ω h_loan).map (fun Ω' => (Ω', fun k => applyReorgEndShrLoan Ω h_loan k))
    | none => none
  | .activateReserved ℓ =>
    match Ω.findSharedLoanHole? ℓ, Ω.findResBorrowHole? ℓ with
    | some h_loan, some h_bor => (reorgActivateReservedHole? Ω h_loan h_bor).map (fun Ω' => (Ω', fun k => k))
    | _, _ => none
  | .endAbs absId => reorgEndAbsHLLC? Ω absId
  | .expandPair h =>
    withNat Ω.nextSym fun σ₀ =>
    withNat (σ₀ + 1) fun σ₁ =>
    (reorgExpandPair? Ω h).map (fun Ω' => (Ω', fun k => applyReorgExpandPair Ω h σ₀ σ₁ k))

theorem reorgHLLC_of_runReorgStepHLLC? {Ω Ω' : State} {step : ReorgStep} {K : ContT}
    (h : runReorgStepHLLC? Ω step = some (Ω', K)) (k : HLLC.Expr) : ReorgHLLC Ω Ω' k (K k) := by
  cases step with
  | endMut ℓ =>
    simp only [runReorgStepHLLC?] at h
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact reorgHLLC_of_reorgEndMutHole? h₁ k
  | endMutHole h_loan h_bor =>
    simp only [runReorgStepHLLC?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact reorgHLLC_of_reorgEndMutHole? h₁ k
  | endShrBor ℓ =>
    simp only [runReorgStepHLLC?] at h
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact reorgHLLC_of_reorgEndShrBorHole? h₁ k
  | endShrBorHole h_bor h_loan =>
    simp only [runReorgStepHLLC?, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact reorgHLLC_of_reorgEndShrBorHole? h₁ k
  | endShrLoan ℓ =>
    simp only [runReorgStepHLLC?] at h
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact reorgHLLC_of_reorgEndShrLoanHole? h₁ k
  | activateReserved ℓ =>
    simp only [runReorgStepHLLC?] at h
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact reorgHLLC_of_reorgActivateReservedHole? h₁ k
  | endAbs absId => exact reorgHLLC_of_reorgEndAbsHLLC? h k
  | expandPair h_hole =>
    simp only [runReorgStepHLLC?, withNat_eq, Option.map_eq_some_iff] at h
    obtain ⟨Ω₁, h₁, hEq⟩ := h
    injection hEq with hΩ hK; subst hΩ; subst hK
    exact reorgHLLC_of_reorgExpandPair? h₁ k

/-- HLLC-tracking `runPostReorgLoop`: iteratively apply `pickStep?` with HLLC continuation wrapping.
Stops (keeping the current state) when no step applies or its HLLC translation fails. -/
def runPostReorgLoopHLLC (pickStep? : State → Option ReorgStep) : Nat → State → State × ContT
  | 0, Ω => (Ω, fun k => k)
  | fuel + 1, Ω =>
    match pickStep? Ω with
    | some step =>
      match runReorgStepHLLC? Ω step with
      | some (Ω₁, K₁) =>
        let (Ω₂, K₂) := runPostReorgLoopHLLC pickStep? fuel Ω₁
        (Ω₂, fun k => K₁ (K₂ k))
      | none => (Ω, fun k => k)
    | none => (Ω, fun k => k)

theorem reorgHLLC_runPostReorgLoopHLLC (pickStep? : State → Option ReorgStep) (fuel : Nat) (Ω : State)
    (k : HLLC.Expr) :
    ReorgHLLC Ω (runPostReorgLoopHLLC pickStep? fuel Ω).1 k ((runPostReorgLoopHLLC pickStep? fuel Ω).2 k) := by
  induction fuel generalizing Ω k with
  | zero => exact .none
  | succ fuel ih =>
    simp only [runPostReorgLoopHLLC]
    split
    · split
      · rename_i step _ Ω₁ K₁ hstep
        exact .seq (reorgHLLC_of_runReorgStepHLLC? hstep _) (ih Ω₁ k)
      · exact .none
    · exact .none

end LeanDev.LLBCSharp
