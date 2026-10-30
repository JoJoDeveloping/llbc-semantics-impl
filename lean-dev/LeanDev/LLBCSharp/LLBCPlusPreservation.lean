/-
  Preservation of `StateRel` (`≤`) by `LLBC+` Operations and Statement Evaluation
  (Appendix C of arXiv:2404.02680: Lemmas C.1, C.2, and Theorem C.4).

  Contents:
  1. Exact hole preservation for `ResolvePlace` with `k ≠ .imm` across `StateRel`.
  2. Preservation of `StateRel` by `AssignSwapVar`, `AssignWrite` (Lemma C.2),
     `DropVars`, and `PopReturn`.
  3. Preservation of `StateRel` / `ValStateRel` by `ReadPlace`, `CopyVal`,
     `EvalOp` (Lemma C.1a), and `PassArgs`.
  4. Preservation of `ValStateRel` by `EvalRval` (Lemma C.1b).
  5. Preservation of `StepResultRel` by `StepEvalStmt .llbcPlus` parameterized by
     `Reorg.preserves_rel` (Theorem C.4).
-/
import LeanDev.LLBCSharp.HoleLemmas
import LeanDev.LLBCSharp.Simulation

namespace LeanDev.LLBCSharp

/-! ## 0. Value Lookup/Update Helpers & `Val.canBeRval` Preservation -/

private theorem Val.isPlainVal_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.isPlainVal = Bool.true) (hlook : v.lookup vh = some u) :
    u.isPlainVal = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.isPlainVal] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.isPlainVal] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [Val.isPlainVal] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simp [Val.isPlainVal] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := ih hbor; simp [Val.isPlainVal] at hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := ih hloan; simp [Val.isPlainVal] at hp

private theorem Val.update_prepend (v : Val) (δ₀ : ValStep) (vh : ValHole) (w : Val) :
    v.update (Hole.ValHole.prepend δ₀ vh) w =
      match δ₀, v with
      | .fst, .pair v₀ v₁ => (v₀.update vh w).map (fun v₀' => .pair v₀' v₁)
      | .snd, .pair v₀ v₁ => (v₁.update vh w).map (fun v₁' => .pair v₀ v₁')
      | .left, .left v₀ τ₁ => (v₀.update vh w).map (fun v₀' => .left v₀' τ₁)
      | .right, .right v₀ τ₀ => (v₀.update vh w).map (fun v₀' => .right v₀' τ₀)
      | .borrowMut, .borrowMut ℓ v₀ => (v₀.update vh w).map (fun v₀' => .borrowMut ℓ v₀')
      | .loanShr, .loanShr ℓ v₀ => (v₀.update vh w).map (fun v₀' => .loanShr ℓ v₀')
      | _, _ => none := by
  induction vh generalizing w with
  | here =>
    cases δ₀ <;> cases v <;> rfl
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, Val.update, Val.lookup_prepend] <;>
      cases δ₀ <;> cases v <;> simp only [Val.lookup, Option.bind] <;>
      (try rfl) <;>
      (split <;> simp [ih])

private theorem Val.containsLoan_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsLoan ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook
    subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hleft hcon
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hright hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook
      exact ih hbor (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook
      exact ih hloan (by simp [Val.containsLoan, hcon])

private theorem Val.containsBorrowShrRes_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook
    subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hleft hcon
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hright hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook
      exact ih hbor hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook
      exact ih hloan hcon

theorem Val.canBeRval_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.canBeRval = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.canBeRval, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at h

theorem Val.canBeRval_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.canBeRval = Bool.true := by
  induction v with
  | lit _ | borrowShr _ | sym _ _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canTakeMutBor, Bool.and_eq_true] at h
    simp [Val.canBeRval, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ | ignored _ =>
    simp [Val.canTakeMutBor] at h

theorem Val.canBeRval_of_lookup {v u : Val} {vh : ValHole}
    (hrval : v.canBeRval = Bool.true) (hlook : v.lookup vh = some u) :
    u.canBeRval = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook
    subst hlook; exact hrval
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.canBeRval] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.canBeRval] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simpa [Val.canBeRval] using hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simpa [Val.canBeRval] using hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      have hp := ih hbor; simpa [Val.canBeRval] using hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := ih hloan; simp [Val.canBeRval] at hp

theorem CopyVal.canBeRval_true {m : SymMode} {Ω : State} {v v' : Val}
    (h : CopyVal m Ω v v') : v'.canBeRval = Bool.true := by
  induction h with
  | scalar _ | sharedBorrow _ | sym _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.canBeRval, ih₀, ih₁]

theorem EvalOp.canBeRval_true {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (h : EvalOp m Ω op v Ω') : v.canBeRval = Bool.true := by
  induction h with
  | move _ _ hvalid _ _ => exact Val.canBeRval_of_canTakeMutBor hvalid
  | copy _ hcopy => exact hcopy.canBeRval_true
  | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.canBeRval, ih₀, ih₁]

theorem EvalRval.canBeRval_true {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (h : EvalRval m Ω rv v Ω') : v.canBeRval = Bool.true := by
  cases h with
  | op hop => exact hop.canBeRval_true
  | mutBorrow _ _ hvalid _ _ _ => exact Val.canBeRval_of_canTakeMutBor hvalid
  | sharedBorrow _ _ _ _ _ _ | reservedBorrow _ _ _ _ _ => rfl
  | unOpNeg _ | unOpNot _ | binOpAdd _ _ | binOpSub _ _ | binOpMul _ _ | binOpLe _ _ | binOpEq _ _ => rfl
  | unOpNegSym _ _ _ | unOpNotSym _ _ _ | binOpArithSym _ _ _ _ _ _ _ _ | binOpCmpSym _ _ _ _ _ _ _ _ => rfl

@[simp]
theorem Val.canBeRval_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).canBeRval = v.canBeRval := by
  induction v <;> simp_all [Val.substLoan, Val.canBeRval]

theorem Val.canTakeImmBor_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.canTakeImmBor = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.canTakeImmBor, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at h

theorem SharedReborrowVal.sizeof_and_canTakeImmBor {Ω : State} {v v_k v_f : Val}
    (h : SharedReborrowVal Ω v v_k v_f) :
    v.sizeof = v_k.sizeof ∧
    v.sizeof = v_f.sizeof ∧
    (v_k.canTakeImmBor = Bool.true → v.canTakeImmBor = Bool.true) ∧
    (v_f.canTakeImmBor = Bool.true → v.canTakeImmBor = Bool.true) := by
  induction h with
  | lit _ | borrowShr _ =>
    exact ⟨rfl, rfl, id, id⟩
  | @sym _ _ _ hplain _ hsize _ =>
    exact ⟨rfl, hsize, id, fun _ => Val.canTakeImmBor_of_isPlainVal hplain⟩
  | left _ _ ih | right _ _ ih =>
    rcases ih with ⟨hsz_k, hsz_f, himm_k, himm_f⟩
    exact ⟨by simp [Val.sizeof, hsz_k], by simp [Val.sizeof, hsz_f], himm_k, himm_f⟩
  | pair _ _ _ ih_a ih_b =>
    rcases ih_a with ⟨hsz_ak, hsz_af, himm_ak, himm_af⟩
    rcases ih_b with ⟨hsz_bk, hsz_bf, himm_bk, himm_bf⟩
    refine ⟨by simp [Val.sizeof, hsz_ak, hsz_bk], by simp [Val.sizeof, hsz_af, hsz_bf], ?_, ?_⟩
    · simp only [Val.canTakeImmBor, Bool.and_eq_true]
      exact fun ⟨ha, hb⟩ => ⟨himm_ak ha, himm_bk hb⟩
    · simp only [Val.canTakeImmBor, Bool.and_eq_true]
      exact fun ⟨ha, hb⟩ => ⟨himm_af ha, himm_bf hb⟩
  | loanShr_keep _ ih | loanShr_fresh _ ih =>
    exact ih

/-! ## 1. Exact Hole Preservation for `ResolvePlace` with `k ≠ .imm` -/

/-- Root program variable of a place `p`. -/
def Place.rootVar : Place → Var
  | .var x _ => x
  | .deref p => p.rootVar
  | .proj p _ => p.rootVar

/-- When `k ≠ .imm`, `ResolvePlaceIn Ω k p h` can only be `.sub` (`P-SharedLoan` requires `k = .imm`). -/
theorem ResolvePlaceIn.to_resolvePlace_of_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlaceIn Ω k p h) (hk : k ≠ .imm) :
    ResolvePlace Ω k p h := by
  cases hres with
  | sub hp => exact hp
  | sharedLoan _ _ => exact False.elim (hk rfl)

/-- Any hole `h` resolved with capability `k ≠ .imm` is rooted at `.id (.var p.rootVar)`,
    lies outside region abstractions (`h.insideAbs = false`) and shared values
    (`h.insideSharedValue = false`), lies outside borrowed values when `k = .mov`,
    and is a valid hole in `Ω`. -/
theorem ResolvePlace.root_and_flags_of_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) (hk : k ≠ .imm) :
    h.root = .id (.var p.rootVar) ∧
    h.insideAbs = Bool.false ∧
    h.insideSharedValue = Bool.false ∧
    (k = .mov → h.insideBorrowedValue = Bool.false) ∧
    (∃ v, Ω.lookup h = some v) := by
  induction p generalizing h with
  | var x τ =>
    cases hres with
    | base hdom =>
      simp only [State.inDom, Option.isSome_iff_exists] at hdom
      exact ⟨rfl, rfl, rfl, fun _ => rfl, hdom⟩
  | proj p f ih =>
    cases hres with
    | projPairFst hp hlook =>
      obtain ⟨hroot, hnotAbs, hnotShr, hnotBor, _⟩ := ih (hp.to_resolvePlace_of_ne_imm hk)
      exact ⟨hroot, hnotAbs, hnotShr, hnotBor, _, by simp [State.lookup, hlook]; rfl⟩
    | projPairSnd hp hlook _ =>
      obtain ⟨hroot, hnotAbs, hnotShr, hnotBor, _⟩ := ih (hp.to_resolvePlace_of_ne_imm hk)
      exact ⟨hroot, hnotAbs, hnotShr, hnotBor, _, by simp [State.lookup, hlook]; rfl⟩
    | projSumLeft hp hlook =>
      obtain ⟨hroot, hnotAbs, hnotShr, hnotBor, _⟩ := ih (hp.to_resolvePlace_of_ne_imm hk)
      exact ⟨hroot, hnotAbs, hnotShr, hnotBor, _, by simp [State.lookup, hlook]; rfl⟩
    | projSumRight hp hlook =>
      obtain ⟨hroot, hnotAbs, hnotShr, hnotBor, _⟩ := ih (hp.to_resolvePlace_of_ne_imm hk)
      exact ⟨hroot, hnotAbs, hnotShr, hnotBor, _, by simp [State.lookup, hlook]; rfl⟩
  | deref p ih =>
    cases hres with
    | derefMutBorrow hk_mut hp hlook =>
      obtain ⟨hroot, hnotAbs, hnotShr, _, _⟩ := ih (hp.to_resolvePlace_of_ne_imm hk)
      refine ⟨hroot, hnotAbs, hnotShr, ?_, _, by simp [State.lookup, hlook]; rfl⟩
      intro hmov
      rcases hk_mut with rfl | rfl <;> contradiction
    | derefSharedBorrow _ _ _ =>
      exact False.elim (hk rfl)

/-- If two states agree on identifier `id`, they agree on `lookup h` for every hole rooted at `.id id`. -/
theorem State.lookup_congr_of_root_id {Ω₁ Ω₂ : State} {h : Hole} {id : Ident}
    (hroot : h.root = .id id) (heq : Ω₁ id = Ω₂ id) :
    Ω₁.lookup h = Ω₂.lookup h := by
  induction h with
  | id i =>
    injection hroot with hi
    subst hi
    exact heq
  | abs _ _ => cases hroot
  | step h δ ih =>
    cases δ <;> simp [State.lookup, ih hroot]

/-- Structural transfer principle for `ResolvePlace` when `k ≠ .imm`:
    if `Ω₁` and `Ω₂` agree on `inDom p.rootVar` and `Ω₁` preserves `.pair` (with first-component size),
    `.left`, `.right`, and `.borrowMut` at all holes rooted at `.id (.var p.rootVar)` with
    `insideSharedValue = false`, then `ResolvePlace Ω₂ k p h → ResolvePlace Ω₁ k p h`. -/
theorem ResolvePlace.of_structural_ne_imm {Ω₁ Ω₂ : State} {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm)
    (hdom : Ω₂.inDom p.rootVar → Ω₁.inDom p.rootVar)
    (hpair : ∀ h₀ v₀ v₁, h₀.root = .id (.var p.rootVar) → h₀.insideSharedValue = Bool.false →
      Ω₂.lookup h₀ = some (.pair v₀ v₁) →
      ∃ v₀' v₁', Ω₁.lookup h₀ = some (.pair v₀' v₁') ∧ v₀'.sizeof = v₀.sizeof)
    (hleft : ∀ h₀ v₀ τ₁, h₀.root = .id (.var p.rootVar) → h₀.insideSharedValue = Bool.false →
      Ω₂.lookup h₀ = some (.left v₀ τ₁) →
      ∃ v₀', Ω₁.lookup h₀ = some (.left v₀' τ₁))
    (hright : ∀ h₀ v₀ τ₀, h₀.root = .id (.var p.rootVar) → h₀.insideSharedValue = Bool.false →
      Ω₂.lookup h₀ = some (.right v₀ τ₀) →
      ∃ v₀', Ω₁.lookup h₀ = some (.right v₀' τ₀))
    (hbor : ∀ h₀ ℓ v₀, h₀.root = .id (.var p.rootVar) → h₀.insideSharedValue = Bool.false →
      Ω₂.lookup h₀ = some (.borrowMut ℓ v₀) →
      ∃ ℓ' v₀', Ω₁.lookup h₀ = some (.borrowMut ℓ' v₀'))
    (hres : ResolvePlace Ω₂ k p h) :
    ResolvePlace Ω₁ k p h := by
  induction p generalizing h with
  | var x τ =>
    cases hres with
    | base hd => exact .base (hdom hd)
  | proj p f ih =>
    cases hres with
    | projPairFst hp hlook =>
      have hp₂ := hp.to_resolvePlace_of_ne_imm hk
      obtain ⟨hroot, _, hnotShr, _, _⟩ := hp₂.root_and_flags_of_ne_imm hk
      have hp₁ := ih hdom hpair hleft hright hbor hp₂
      obtain ⟨v₀', v₁', hlook', _⟩ := hpair _ _ _ hroot hnotShr hlook
      exact .projPairFst (.sub hp₁) hlook'
    | projPairSnd hp hlook hfst =>
      have hp₂ := hp.to_resolvePlace_of_ne_imm hk
      obtain ⟨hroot, _, hnotShr, _, _⟩ := hp₂.root_and_flags_of_ne_imm hk
      have hp₁ := ih hdom hpair hleft hright hbor hp₂
      obtain ⟨v₀', v₁', hlook', hsize⟩ := hpair _ _ _ hroot hnotShr hlook
      exact .projPairSnd (.sub hp₁) hlook' (hsize.trans hfst)
    | projSumLeft hp hlook =>
      have hp₂ := hp.to_resolvePlace_of_ne_imm hk
      obtain ⟨hroot, _, hnotShr, _, _⟩ := hp₂.root_and_flags_of_ne_imm hk
      have hp₁ := ih hdom hpair hleft hright hbor hp₂
      obtain ⟨v₀', hlook'⟩ := hleft _ _ _ hroot hnotShr hlook
      exact .projSumLeft (.sub hp₁) hlook'
    | projSumRight hp hlook =>
      have hp₂ := hp.to_resolvePlace_of_ne_imm hk
      obtain ⟨hroot, _, hnotShr, _, _⟩ := hp₂.root_and_flags_of_ne_imm hk
      have hp₁ := ih hdom hpair hleft hright hbor hp₂
      obtain ⟨v₀', hlook'⟩ := hright _ _ _ hroot hnotShr hlook
      exact .projSumRight (.sub hp₁) hlook'
  | deref p ih =>
    cases hres with
    | derefMutBorrow hk_mut hp hlook =>
      have hp₂ := hp.to_resolvePlace_of_ne_imm hk
      obtain ⟨hroot, _, hnotShr, _, _⟩ := hp₂.root_and_flags_of_ne_imm hk
      have hp₁ := ih hdom hpair hleft hright hbor hp₂
      obtain ⟨ℓ', v₀', hlook'⟩ := hbor _ _ _ hroot hnotShr hlook
      exact .derefMutBorrow hk_mut (.sub hp₁) hlook'
    | derefSharedBorrow _ _ _ =>
      exact False.elim (hk rfl)

/-- If `Ω₁ (.var p.rootVar) = Ω₂ (.var p.rootVar)`, then `ResolvePlace Ω₂ k p h → ResolvePlace Ω₁ k p h`
    for `k ≠ .imm`. -/
theorem ResolvePlace.of_var_eq {Ω₁ Ω₂ : State} {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm) (hres : ResolvePlace Ω₂ k p h)
    (heq : Ω₁ (.var p.rootVar) = Ω₂ (.var p.rootVar)) :
    ResolvePlace Ω₁ k p h := by
  refine ResolvePlace.of_structural_ne_imm hk ?_ ?_ ?_ ?_ ?_ hres
  · simp [State.inDom, heq]
  · intro h₀ v₀ v₁ hroot _ hlook
    rw [← State.lookup_congr_of_root_id hroot heq] at hlook
    exact ⟨v₀, v₁, hlook, rfl⟩
  · intro h₀ v₀ τ₁ hroot _ hlook
    rw [← State.lookup_congr_of_root_id hroot heq] at hlook
    exact ⟨v₀, hlook⟩
  · intro h₀ v₀ τ₀ hroot _ hlook
    rw [← State.lookup_congr_of_root_id hroot heq] at hlook
    exact ⟨v₀, hlook⟩
  · intro h₀ ℓ v₀ hroot _ hlook
    rw [← State.lookup_congr_of_root_id hroot heq] at hlook
    exact ⟨ℓ, v₀, hlook⟩

/-- If `Ω₁ (.var p.rootVar) = Ω₂ (.var p.rootVar)`, then `ResolvePlace` with `k ≠ .imm` is identical
    in `Ω₁` and `Ω₂`. -/
theorem ResolvePlace.congr_of_var_eq {Ω₁ Ω₂ : State} {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm) (heq : Ω₁ (.var p.rootVar) = Ω₂ (.var p.rootVar)) :
    ResolvePlace Ω₁ k p h ↔ ResolvePlace Ω₂ k p h :=
  ⟨fun h => ResolvePlace.of_var_eq hk h heq.symm, fun h => ResolvePlace.of_var_eq hk h heq⟩

theorem ResolvePlace.of_set_ne_rootVar {Ω : State} {k : Cap} {p : Place} {h : Hole}
    {id : Ident} (hne : id ≠ .var p.rootVar) (w : Val) (hk : k ≠ .imm) :
    ResolvePlace (Ω.set id w) k p h ↔ ResolvePlace Ω k p h :=
  ResolvePlace.congr_of_var_eq hk (State.set_ne Ω w hne.symm)

theorem ResolvePlace.of_erase_ne_rootVar {Ω : State} {k : Cap} {p : Place} {h : Hole}
    {id : Ident} (hne : id ≠ .var p.rootVar) (hk : k ≠ .imm) :
    ResolvePlace (Ω.erase id) k p h ↔ ResolvePlace Ω k p h :=
  ResolvePlace.congr_of_var_eq hk (State.erase_ne Ω hne.symm)

theorem State.lookup_substLoan_of_root_id {Ω : State} {h : Hole} {id : Ident}
    (hroot : h.root = .id id) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).lookup h = (Ω.lookup h).map (Val.substLoan ℓ_new ℓ_old) := by
  induction h with
  | id i => simp [State.lookup]
  | abs _ _ => cases hroot
  | step h δ ih =>
    have ih' := ih hroot
    cases δ <;> simp only [State.lookup, ih'] <;>
      cases Ω.lookup h <;> simp
      <;> rename_i v <;> cases v <;> rfl

theorem ResolvePlace.of_substLoan_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (ℓ_new ℓ_old : Loan) (hk : k ≠ .imm) :
    ResolvePlace (Ω.substLoan ℓ_new ℓ_old) k p h ↔ ResolvePlace Ω k p h := by
  constructor
  · intro hres
    refine ResolvePlace.of_structural_ne_imm hk ?_ ?_ ?_ ?_ ?_ hres
    · simp [State.inDom]
    · intro h₀ v₀ v₁ hroot _ hlook
      rw [State.lookup_substLoan_of_root_id hroot] at hlook
      rcases h : Ω.lookup h₀ with _ | w
      · simp [h] at hlook
      · cases w <;> simp [h, Val.substLoan] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        exact ⟨_, _, rfl, (Val.sizeof_substLoan ℓ_new ℓ_old _).symm⟩
    · intro h₀ v₀ τ₁ hroot _ hlook
      rw [State.lookup_substLoan_of_root_id hroot] at hlook
      rcases h : Ω.lookup h₀ with _ | w
      · simp [h] at hlook
      · cases w <;> simp [h, Val.substLoan] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        exact ⟨_, rfl⟩
    · intro h₀ v₀ τ₀ hroot _ hlook
      rw [State.lookup_substLoan_of_root_id hroot] at hlook
      rcases h : Ω.lookup h₀ with _ | w
      · simp [h] at hlook
      · cases w <;> simp [h, Val.substLoan] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        exact ⟨_, rfl⟩
    · intro h₀ ℓ v₀ hroot _ hlook
      rw [State.lookup_substLoan_of_root_id hroot] at hlook
      rcases h : Ω.lookup h₀ with _ | w
      · simp [h] at hlook
      · cases w <;> simp [h, Val.substLoan] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        exact ⟨_, _, rfl⟩
  · intro hres
    refine ResolvePlace.of_structural_ne_imm hk ?_ ?_ ?_ ?_ ?_ hres
    · simp [State.inDom]
    · intro h₀ v₀ v₁ hroot _ hlook
      exact ⟨v₀.substLoan ℓ_new ℓ_old, v₁.substLoan ℓ_new ℓ_old,
        by rw [State.lookup_substLoan_of_root_id hroot, hlook]; rfl,
        Val.sizeof_substLoan ℓ_new ℓ_old v₀⟩
    · intro h₀ v₀ τ₁ hroot _ hlook
      exact ⟨v₀.substLoan ℓ_new ℓ_old,
        by rw [State.lookup_substLoan_of_root_id hroot, hlook]; rfl⟩
    · intro h₀ v₀ τ₀ hroot _ hlook
      exact ⟨v₀.substLoan ℓ_new ℓ_old,
        by rw [State.lookup_substLoan_of_root_id hroot, hlook]; rfl⟩
    · intro h₀ ℓ v₀ hroot _ hlook
      exact ⟨if ℓ == ℓ_old then ℓ_new else ℓ, v₀.substLoan ℓ_new ℓ_old,
        by rw [State.lookup_substLoan_of_root_id hroot, hlook]; rfl⟩

/-- When `¬ h_mod.IsPrefixOf h₀`, updating `h_mod` with a same-size value `v_new` preserves
    `.pair` (with first-component size), `.left`, `.right`, and `.borrowMut` at `h₀`. -/
theorem State.lookup_update_of_not_isPrefixOf {Ω Ω' : State} {h_mod h₀ : Hole} {v_old v_new : Val}
    (hlook_mod : Ω.lookup h_mod = some v_old)
    (hupd_mod : Ω.update h_mod v_new = some Ω')
    (hsize : v_new.sizeof = v_old.sizeof)
    (hnot : ¬ h_mod.IsPrefixOf h₀) :
    (∀ v₀ v₁, Ω'.lookup h₀ = some (.pair v₀ v₁) →
      ∃ v₀' v₁', Ω.lookup h₀ = some (.pair v₀' v₁') ∧ v₀'.sizeof = v₀.sizeof) ∧
    (∀ v₀ τ₁, Ω'.lookup h₀ = some (.left v₀ τ₁) →
      ∃ v₀', Ω.lookup h₀ = some (.left v₀' τ₁)) ∧
    (∀ v₀ τ₀, Ω'.lookup h₀ = some (.right v₀ τ₀) →
      ∃ v₀', Ω.lookup h₀ = some (.right v₀' τ₀)) ∧
    (∀ ℓ v₀, Ω'.lookup h₀ = some (.borrowMut ℓ v₀) →
      ∃ ℓ' v₀', Ω.lookup h₀ = some (.borrowMut ℓ' v₀')) := by
  by_cases hp : h₀.IsPrefixOf h_mod
  · obtain ⟨vh₀, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ, vh, rfl⟩
    · exact False.elim (hnot (Hole.isPrefixOf_refl h₀))
    · rw [Hole.append_prepend] at hlook_mod hupd_mod
      obtain ⟨u_step, hlook_step⟩ := State.lookup_step_isSome_of_update_append hupd_mod
      obtain ⟨u_step', hval_upd, hupd_step⟩ := State.update_append_inv hlook_step vh hupd_mod
      have hval_look : u_step.lookup vh = some v_old := by
        rw [← State.lookup_append hlook_step vh]
        exact hlook_mod
      have hsize_step : u_step'.sizeof = u_step.sizeof :=
        Val.update_sizeof_eq hval_look hval_upd hsize
      cases δ <;> simp only [State.lookup] at hlook_step <;> simp only [State.update] at hupd_step
      · split at hlook_step <;> try contradiction
        rename_i a₀ a₁ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; injection h with h; cases h
          exact ⟨u_step, a₁, hmatch, hsize_step.symm⟩
        · intro v₀ τ₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₀ h; rw [hlook'] at h; cases h
        · intro ℓ v₀ h; rw [hlook'] at h; cases h
      · split at hlook_step <;> try contradiction
        rename_i a₀ a₁ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; injection h with h; cases h
          exact ⟨a₀, u_step, hmatch, rfl⟩
        · intro v₀ τ₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₀ h; rw [hlook'] at h; cases h
        · intro ℓ v₀ h; rw [hlook'] at h; cases h
      · split at hlook_step <;> try contradiction
        rename_i a₀ τ₁ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₁' h; rw [hlook'] at h; injection h with h; cases h
          exact ⟨u_step, hmatch⟩
        · intro v₀ τ₀ h; rw [hlook'] at h; cases h
        · intro ℓ v₀ h; rw [hlook'] at h; cases h
      · split at hlook_step <;> try contradiction
        rename_i a₀ τ₀ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₀' h; rw [hlook'] at h; injection h with h; cases h
          exact ⟨u_step, hmatch⟩
        · intro ℓ v₀ h; rw [hlook'] at h; cases h
      · split at hlook_step <;> try contradiction
        rename_i ℓ a₀ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₀ h; rw [hlook'] at h; cases h
        · intro ℓ' v₀ h; rw [hlook'] at h; injection h with h; cases h
          exact ⟨ℓ, u_step, hmatch⟩
      · split at hlook_step <;> try contradiction
        rename_i ℓ a₀ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₀ h; rw [hlook'] at h; cases h
        · intro ℓ' v₀ h; rw [hlook'] at h; cases h
  · have hdisj : h_mod.Disjoint h₀ := ⟨hnot, hp⟩
    have heq := State.lookup_of_update_disjoint hdisj hupd_mod
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v₀ v₁ h; rw [heq] at h; exact ⟨v₀, v₁, h, rfl⟩
    · intro v₀ τ₁ h; rw [heq] at h; exact ⟨v₀, h⟩
    · intro v₀ τ₀ h; rw [heq] at h; exact ⟨v₀, h⟩
    · intro ℓ v₀ h; rw [heq] at h; exact ⟨ℓ, v₀, h⟩

/-- Updating a hole `h_mod` with an atomic value `v_new` (or `.loanShr ℓ w`) of the same `sizeof`
    preserves `ResolvePlace` for `k ≠ .imm` in the backward direction (`Ω' → Ω`). -/
theorem ResolvePlace.of_update_atomic_or_loanShr_ne_imm {Ω Ω' : State} {k : Cap} {p : Place} {h h_mod : Hole}
    {v_old v_new : Val}
    (hk : k ≠ .imm)
    (hlook_mod : Ω.lookup h_mod = some v_old)
    (hupd_mod : Ω.update h_mod v_new = some Ω')
    (hsize : v_new.sizeof = v_old.sizeof)
    (hv_new : v_new.IsAtomic ∨ ∃ ℓ w, v_new = .loanShr ℓ w)
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h := by
  have hnot_pref : ∀ h₀ w₀, h₀.insideSharedValue = Bool.false →
      Ω'.lookup h₀ = some w₀ →
      (∀ ℓ u, w₀ ≠ .loanShr ℓ u) →
      ¬ w₀.IsAtomic →
      ¬ h_mod.IsPrefixOf h₀ := by
    intro h₀ w₀ hnotShr hlook₀ hnotLoan hnotAtom hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook_new := State.lookup_of_update hupd_mod
    rcases hv_new with hatom | ⟨ℓ, w, rfl⟩
    · rw [State.lookup_append hlook_new vh] at hlook₀
      obtain ⟨_, rfl⟩ := Val.lookup_eq_of_isAtomic hatom hlook₀
      exact hnotAtom hatom
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · rw [Hole.append_here, hlook_new] at hlook₀
        injection hlook₀ with hEq
        exact hnotLoan ℓ w hEq.symm
      · rw [Hole.append_prepend] at hlook₀ hnotShr
        cases δ with
        | loanShr =>
          rw [Hole.insideSharedValue_step_loanShr_append] at hnotShr
          contradiction
        | fst | snd | left | right | borrowMut =>
          rw [State.lookup_append_none (by simp [State.lookup, hlook_new]) vh'] at hlook₀
          contradiction
  refine ResolvePlace.of_structural_ne_imm hk ?_ ?_ ?_ ?_ ?_ hres
  · intro hdom
    simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hdom ⊢
    rwa [← State.update_eq_none_iff hlook_mod hupd_mod (.var p.rootVar)]
  · intro h₀ v₀ v₁ _ hnotShr hlook₀
    have hnp : ¬ h_mod.IsPrefixOf h₀ := hnot_pref h₀ (.pair v₀ v₁) hnotShr hlook₀
      (fun _ _ h => by cases h) (fun h => by have := h .fst; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).1 v₀ v₁ hlook₀
  · intro h₀ v₀ τ₁ _ hnotShr hlook₀
    have hnp : ¬ h_mod.IsPrefixOf h₀ := hnot_pref h₀ (.left v₀ τ₁) hnotShr hlook₀
      (fun _ _ h => by cases h) (fun h => by have := h .left; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.1 v₀ τ₁ hlook₀
  · intro h₀ v₀ τ₀ _ hnotShr hlook₀
    have hnp : ¬ h_mod.IsPrefixOf h₀ := hnot_pref h₀ (.right v₀ τ₀) hnotShr hlook₀
      (fun _ _ h => by cases h) (fun h => by have := h .right; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.2.1 v₀ τ₀ hlook₀
  · intro h₀ ℓ v₀ _ hnotShr hlook₀
    have hnp : ¬ h_mod.IsPrefixOf h₀ := hnot_pref h₀ (.borrowMut ℓ v₀) hnotShr hlook₀
      (fun _ _ h => by cases h) (fun h => by have := h .borrowMut; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.2.2 ℓ v₀ hlook₀

/-- Two distinct holes that both contain atomic values in `Ω` are disjoint. -/
theorem Hole.disjoint_of_lookup_isAtomic_ne {Ω : State} {h₁ h₂ : Hole} {v₁ v₂ : Val}
    (hlook₁ : Ω.lookup h₁ = some v₁) (hatom₁ : v₁.IsAtomic)
    (hlook₂ : Ω.lookup h₂ = some v₂) (hatom₂ : v₂.IsAtomic)
    (hne : h₁ ≠ h₂) :
    h₁.Disjoint h₂ := by
  refine ⟨fun hp₁ => ?_, fun hp₂ => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₁
    rw [State.lookup_append hlook₁ vh] at hlook₂
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom₁ hlook₂
    exact hne rfl
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
    rw [State.lookup_append hlook₂ vh] at hlook₁
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom₂ hlook₁
    exact hne rfl

theorem ResolvePlace.of_updateAll_borrowShr_ne_imm_aux {Ω Ω' : State} {k : Cap} {p : Place} {h : Hole}
    {hs_bor : List Hole} {ℓ₁ : Loan}
    (hk : k ≠ .imm)
    (hbors : ∀ h' ∈ hs_bor, ∃ ℓ', Ω.lookup h' = some (.borrowShr ℓ'))
    (hupds : Ω.updateAll hs_bor (.borrowShr ℓ₁) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h := by
  induction hs_bor generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact hres
  | cons h_b hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω.update h_b (.borrowShr ℓ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ_b, hlook_b⟩ := hbors h_b (.head hs)
      have hbors₁ : ∀ h' ∈ hs, ∃ ℓ', Ω₁.lookup h' = some (.borrowShr ℓ') := by
        intro h' hh'
        by_cases heq : h_b = h'
        · subst heq
          exact ⟨ℓ₁, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', hlook'⟩ := hbors h' (.tail h_b hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook_b (Val.isAtomic_borrowShr ℓ_b) hlook' (Val.isAtomic_borrowShr ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', hlook'⟩
      have hres₁ := ih hbors₁ hupds
      exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook_b hupd₁ rfl
        (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hres₁

theorem ResolvePlace.of_updateAll_borrowShr_ne_imm {Ω Ω' : State} {k : Cap} {p : Place} {h : Hole}
    {hs_bor : List Hole} {ℓ₀ ℓ₁ : Loan}
    (hk : k ≠ .imm)
    (hbors : Ω.lookupAll hs_bor (.borrowShr ℓ₀))
    (hupds : Ω.updateAll hs_bor (.borrowShr ℓ₁) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h :=
  ResolvePlace.of_updateAll_borrowShr_ne_imm_aux hk (fun h' hh' => ⟨ℓ₀, hbors h' hh'⟩) hupds hres

theorem ResolvePlace.of_updateAll_borrowRes_ne_imm_aux {Ω Ω' : State} {k : Cap} {p : Place} {h : Hole}
    {hs_res : List Hole} {ℓ₁ : Loan}
    (hk : k ≠ .imm)
    (hbors : ∀ h' ∈ hs_res, ∃ ℓ', Ω.lookup h' = some (.borrowRes ℓ'))
    (hupds : Ω.updateAll hs_res (.borrowRes ℓ₁) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h := by
  induction hs_res generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact hres
  | cons h_b hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω.update h_b (.borrowRes ℓ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ_b, hlook_b⟩ := hbors h_b (.head hs)
      have hbors₁ : ∀ h' ∈ hs, ∃ ℓ', Ω₁.lookup h' = some (.borrowRes ℓ') := by
        intro h' hh'
        by_cases heq : h_b = h'
        · subst heq
          exact ⟨ℓ₁, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', hlook'⟩ := hbors h' (.tail h_b hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook_b (Val.isAtomic_borrowRes ℓ_b) hlook' (Val.isAtomic_borrowRes ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', hlook'⟩
      have hres₁ := ih hbors₁ hupds
      exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook_b hupd₁ rfl
        (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hres₁

theorem ResolvePlace.of_updateAll_borrowRes_ne_imm {Ω Ω' : State} {k : Cap} {p : Place} {h : Hole}
    {hs_res : List Hole} {ℓ₀ ℓ₁ : Loan}
    (hk : k ≠ .imm)
    (hbors : Ω.lookupAll hs_res (.borrowRes ℓ₀))
    (hupds : Ω.updateAll hs_res (.borrowRes ℓ₁) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h :=
  ResolvePlace.of_updateAll_borrowRes_ne_imm_aux hk (fun h' hh' => ⟨ℓ₀, hbors h' hh'⟩) hupds hres

/-- Updating `.borrowMut ℓ₀ v_inner` to `.borrowMut ℓ₁ v_inner` at `h_mod` preserves `ResolvePlace`
    for `k ≠ .imm` in the backward direction (`Ω' → Ω`). -/
theorem ResolvePlace.of_update_reborrowMutBorrow_ne_imm {Ω Ω' : State} {k : Cap} {p : Place}
    {h h_mod : Hole} {ℓ₀ ℓ₁ : Loan} {v_inner : Val}
    (hk : k ≠ .imm)
    (hlook_mod : Ω.lookup h_mod = some (.borrowMut ℓ₀ v_inner))
    (hupd_mod : Ω.update h_mod (.borrowMut ℓ₁ v_inner) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h := by
  have hlook_new := State.lookup_of_update hupd_mod
  have hpref_eq : ∀ {vh : ValHole} {w₀ : Val},
      Ω'.lookup (h_mod.append vh) = some w₀ →
      (vh = .here ∧ w₀ = .borrowMut ℓ₁ v_inner) ∨
      (Ω.lookup (h_mod.append vh) = some w₀) := by
    intro vh w₀ hlook₀
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · rw [Hole.append_here, hlook_new] at hlook₀
      injection hlook₀ with hEq
      exact Or.inl ⟨rfl, hEq.symm⟩
    · rw [Hole.append_prepend] at hlook₀ ⊢
      cases δ with
      | borrowMut =>
        have hstep_new : Ω'.lookup (h_mod.step .borrowMut) = some v_inner := by
          simp [State.lookup, hlook_new]
        have hstep_old : Ω.lookup (h_mod.step .borrowMut) = some v_inner := by
          simp [State.lookup, hlook_mod]
        rw [State.lookup_append hstep_new vh'] at hlook₀
        rw [State.lookup_append hstep_old vh']
        exact Or.inr hlook₀
      | fst | snd | left | right | loanShr =>
        rw [State.lookup_append_none (by simp [State.lookup, hlook_new]) vh'] at hlook₀
        contradiction
  refine ResolvePlace.of_structural_ne_imm hk ?_ ?_ ?_ ?_ ?_ hres
  · intro hdom
    simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hdom ⊢
    rwa [← State.update_eq_none_iff hlook_mod hupd_mod (.var p.rootVar)]
  · intro h₀ v₀ v₁ _ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨_, hEq⟩ | hlook_old
      · cases hEq
      · exact ⟨v₀, v₁, hlook_old, rfl⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).1 v₀ v₁ hlook₀
  · intro h₀ v₀ τ₁ _ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨_, hEq⟩ | hlook_old
      · cases hEq
      · exact ⟨v₀, hlook_old⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).2.1 v₀ τ₁ hlook₀
  · intro h₀ v₀ τ₀ _ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨_, hEq⟩ | hlook_old
      · cases hEq
      · exact ⟨v₀, hlook_old⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).2.2.1 v₀ τ₀ hlook₀
  · intro h₀ ℓ v₀ _ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨rfl, hEq⟩ | hlook_old
      · injection hEq with _ hv_eq
        subst hv_eq
        exact ⟨ℓ₀, v₀, hlook_mod⟩
      · exact ⟨ℓ, v₀, hlook_old⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).2.2.2 ℓ v₀ hlook₀

/-- Any hole containing `.loanShr ℓ₀ v` with `v.isPlainVal = true` is disjoint from any hole
    containing `.borrowShr ℓ'`. -/
theorem Hole.disjoint_of_loanShr_isPlainVal_borrowShr {Ω : State} {h_loan h_bor : Hole}
    {ℓ₀ ℓ' : Loan} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hplain : v.isPlainVal = Bool.true)
    (hbor : Ω.lookup h_bor = some (.borrowShr ℓ')) :
    h_loan.Disjoint h_bor := by
  refine ⟨fun hp₁ => ?_, fun hp₂ => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₁
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · rw [Hole.append_here, hloan] at hbor
      cases hbor
    · rw [Hole.append_prepend] at hbor
      cases δ with
      | loanShr =>
        have hstep : Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
        rw [State.lookup_append hstep vh'] at hbor
        have hp := Val.isPlainVal_of_lookup hplain hbor
        simp [Val.isPlainVal] at hp
      | fst | snd | left | right | borrowMut =>
        rw [State.lookup_append_none (by simp [State.lookup, hloan]) vh'] at hbor
        contradiction
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
    rw [State.lookup_append hbor vh] at hloan
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hloan
    cases hEq

theorem Hole.disjoint_of_loanShr_isPlainVal_borrowRes {Ω : State} {h_loan h_bor : Hole}
    {ℓ₀ ℓ' : Loan} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hplain : v.isPlainVal = Bool.true)
    (hbor : Ω.lookup h_bor = some (.borrowRes ℓ')) :
    h_loan.Disjoint h_bor := by
  refine ⟨fun hp₁ => ?_, fun hp₂ => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₁
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · rw [Hole.append_here, hloan] at hbor
      cases hbor
    · rw [Hole.append_prepend] at hbor
      cases δ with
      | loanShr =>
        have hstep : Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
        rw [State.lookup_append hstep vh'] at hbor
        have hp := Val.isPlainVal_of_lookup hplain hbor
        simp [Val.isPlainVal] at hp
      | fst | snd | left | right | borrowMut =>
        rw [State.lookup_append_none (by simp [State.lookup, hloan]) vh'] at hbor
        contradiction
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
    rw [State.lookup_append hbor vh] at hloan
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ') hloan
    cases hEq

theorem State.lookup_updateAll_borrowShr_of_borrowRes {Ω Ω' : State} {hs_bor : List Hole}
    {h_res : Hole} {_ℓ₀ ℓ₁ ℓ_r : Loan}
    (hbors : ∀ h' ∈ hs_bor, ∃ ℓ', Ω.lookup h' = some (.borrowShr ℓ'))
    (hres : Ω.lookup h_res = some (.borrowRes ℓ_r))
    (hupds : Ω.updateAll hs_bor (.borrowShr ℓ₁) = some Ω') :
    Ω'.lookup h_res = some (.borrowRes ℓ_r) := by
  induction hs_bor generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact hres
  | cons h_b hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω.update h_b (.borrowShr ℓ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ_b, hlook_b⟩ := hbors h_b (.head hs)
      have hne_br : h_b ≠ h_res := by
        intro heq; subst heq; rw [hlook_b] at hres; cases hres
      have hdisj_br := Hole.disjoint_of_lookup_isAtomic_ne
        hlook_b (Val.isAtomic_borrowShr ℓ_b) hres (Val.isAtomic_borrowRes ℓ_r) hne_br
      have hres₁ : Ω₁.lookup h_res = some (.borrowRes ℓ_r) := by
        rw [State.lookup_of_update_disjoint hdisj_br hupd₁, hres]
      have hbors₁ : ∀ h' ∈ hs, ∃ ℓ', Ω₁.lookup h' = some (.borrowShr ℓ') := by
        intro h' hh'
        by_cases heq : h_b = h'
        · subst heq; exact ⟨ℓ₁, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', hlook'⟩ := hbors h' (.tail h_b hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook_b (Val.isAtomic_borrowShr ℓ_b) hlook' (Val.isAtomic_borrowShr ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', hlook'⟩
      exact ih hbors₁ hres₁ hupds

private theorem ResolvePlace.of_rewriteBorrowShr_ne_imm {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (hres : ResolvePlace Ω₁ k p h) :
    ResolvePlace Ω₀ k p h := by
  induction hrew with
  | refl => exact hres
  | step _ hlook hupd _ ih =>
    exact ih (ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd rfl
      (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hres)

private theorem ResolvePlace.of_rewriteBorrowShrRes_ne_imm {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (hres : ResolvePlace Ω₁ k p h) :
    ResolvePlace Ω₀ k p h := by
  induction hrew with
  | refl => exact hres
  | stepShr _ hlook hupd _ ih =>
    exact ih (ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd rfl
      (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hres)
  | stepRes _ hlook hupd _ ih =>
    exact ih (ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd rfl
      (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hres)

/-- **Exact Hole Preservation for `ResolvePlace` (`k ≠ .imm`) Across `StateRel`**:
    If `Ω_l ≤ Ω_r` and `Ω_r ⊢ p ⇒^k h` with `k ≠ .imm` (i.e. `.mut` or `.mov`),
    then `Ω_l ⊢ p ⇒^k h` at the **exact same hole** `h`. -/
theorem ResolvePlace.of_stateRel_ne_imm {Ω_l Ω_r : State} {k : Cap} {p : Place} {h : Hole}
    (hrel : StateRel Ω_l Ω_r) (hk : k ≠ .imm) (hres : ResolvePlace Ω_r k p h) :
    ResolvePlace Ω_l k p h := by
  induction hrel with
  | refl _ => exact hres
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hres)
  | toSymbolic hlook _ _ hupd hsize _ _ =>
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd hsize.symm
      (Or.inl (Val.isAtomic_sym _ _)) hres
  | moveValue hlook _ _ _ hupd _ hsize =>
    have hres₁ := (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd hsize.symm
      (Or.inl Val.isAtomic_bot) hres₁
  | toAbs _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres (by simp)
  | mergeAbs _ _ _ _ _ _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | clearAbs _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | freshMutLoan hlook _ hupd _ hsize _ _ =>
    have hres₁ := (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd hsize.symm
      (Or.inl (Val.isAtomic_loanMut _)) hres₁
  | freshSharedLoan hlook _ hupd _ _ =>
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd rfl
      (Or.inr ⟨_, _, rfl⟩) hres
  | reborrowMutBorrow hlook _ hupd _ _ _ =>
    have hres₁ := (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
    exact ResolvePlace.of_update_reborrowMutBorrow_ne_imm hk hlook hupd hres₁
  | freshSharedBorrow _ _ =>
    exact (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
  | @reborrowSharedLoan _ _ Ω₂ _ _ _ _ _ _ _ _ hlook hpart _ _ hupd _ hrew _ _ _ _ =>
    have hres₂ : ResolvePlace Ω₂ k p h := ResolvePlace.of_var_eq hk hres rfl
    have hres₁ := ResolvePlace.of_rewriteBorrowShrRes_ne_imm hk hrew hres₂
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd
      hpart.sizeof_and_canTakeImmBor.2.1.symm (Or.inr ⟨_, _, rfl⟩) hres₁
  | @absEndSharedLoan Ω_l Ω_r h₀ ℓ v hinAbs _ _ hupd _ _ =>
    have hvar : Ω_l (.var p.rootVar) = Ω_r (.var p.rootVar) := by
      have hne : h₀.root ≠ .id (.var p.rootVar) := by
        intro hr
        rw [Hole.insideAbs_eq_false_of_root_id hr] at hinAbs
        contradiction
      exact (State.update_apply_ne_root hupd hne).symm
    exact ResolvePlace.of_var_eq hk hres hvar
  | absEndDupSharedBorrow _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | @reborrowSharedBorrow _ Ω₁ Ω_r _ _ _ _ _ _ _ _ hloan hpart _ _ hupd hrew _ _ _ =>
    have hres_r : ResolvePlace Ω_r k p h := ResolvePlace.of_var_eq hk hres rfl
    have hres₁ := ResolvePlace.of_rewriteBorrowShr_ne_imm hk hrew hres_r
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hloan hupd
      hpart.sizeof_and_canTakeImmBor.1.symm (Or.inr ⟨_, _, rfl⟩) hres₁
  | splitSharedLoan _ hlook _ hupd _ _ hrew _ =>
    have hres₁ := ResolvePlace.of_rewriteBorrowShr_ne_imm hk hrew hres
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd rfl
      (Or.inr ⟨_, _, rfl⟩) hres₁
  | absClearValue _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | absDeconstructPair _ _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | absDeconstructSum _ _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | anonValue _ _ =>
    exact (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
  | absPerm _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | substLoan _ _ =>
    exact (ResolvePlace.of_substLoan_ne_imm _ _ hk).mp hres

/-! ## Section 2: Hole Value Refinement, `DropVars.preserves_rel`, `AssignSwapVar.preserves_rel`, `AssignWrite.preserves_rel`, and `PopReturn.preserves_rel` -/

/-- Value refinement at a non-shared, non-abstraction hole across `StateRel`:
    preserves `sizeof` and reflects `hasOuterLoan = false`, `canTakeMutBor = true`,
    `canTakeImmBor = true`, and literal equality (`v_r = .lit l → v_l = .lit l`) from `v_r` to `v_l`. -/
def Val.RefinesAtHole (v_l v_r : Val) : Prop :=
  v_l.sizeof = v_r.sizeof ∧
  (v_r.hasOuterLoan = Bool.false → v_l.hasOuterLoan = Bool.false) ∧
  (v_r.canTakeMutBor = Bool.true → v_l.canTakeMutBor = Bool.true) ∧
  (v_r.canTakeImmBor = Bool.true → v_l.canTakeImmBor = Bool.true) ∧
  (∀ l : Lit, v_r = .lit l → v_l = .lit l) ∧
  (v_r.isPlainVal = Bool.true → v_l.isPlainVal = Bool.true ∧ v_l.ty = v_r.ty) ∧
  (v_r.canBeRval = Bool.true → v_l.canBeRval = Bool.true)

theorem Val.RefinesAtHole.refl (v : Val) : Val.RefinesAtHole v v :=
  ⟨rfl, id, id, id, fun _ => id, fun h => ⟨h, rfl⟩, id⟩

theorem Val.RefinesAtHole.trans {v₁ v₂ v₃ : Val}
    (h₁ : Val.RefinesAtHole v₁ v₂) (h₂ : Val.RefinesAtHole v₂ v₃) :
    Val.RefinesAtHole v₁ v₃ :=
  ⟨h₁.1.trans h₂.1, fun h => h₁.2.1 (h₂.2.1 h), fun h => h₁.2.2.1 (h₂.2.2.1 h),
    fun h => h₁.2.2.2.1 (h₂.2.2.2.1 h), fun l h => h₁.2.2.2.2.1 l (h₂.2.2.2.2.1 l h),
    fun h => let ⟨h_mid, e_mid⟩ := h₂.2.2.2.2.2.1 h
             let ⟨h_l, e_l⟩ := h₁.2.2.2.2.2.1 h_mid
             ⟨h_l, e_l.trans e_mid⟩,
    fun h => h₁.2.2.2.2.2.2 (h₂.2.2.2.2.2.2 h)⟩

theorem Val.hasOuterLoan_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasOuterLoan = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.hasOuterLoan, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at h

theorem Val.canTakeMutBor_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.canTakeMutBor = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.canTakeMutBor, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at h

@[simp]
theorem Val.hasOuterLoan_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).hasOuterLoan = v.hasOuterLoan := by
  induction v <;> simp_all [Val.substLoan, Val.hasOuterLoan]

@[simp]
theorem Val.canTakeMutBor_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).canTakeMutBor = v.canTakeMutBor := by
  induction v <;> simp_all [Val.substLoan, Val.canTakeMutBor]

@[simp]
theorem Val.canTakeImmBor_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).canTakeImmBor = v.canTakeImmBor := by
  induction v <;> simp_all [Val.substLoan, Val.canTakeImmBor]

theorem Val.isPlainVal_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).isPlainVal = v.isPlainVal := by
  induction v <;> simp_all [Val.substLoan, Val.isPlainVal]

theorem Val.RefinesAtHole.substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    Val.RefinesAtHole v (v.substLoan ℓ_new ℓ_old) := by
  refine ⟨(Val.sizeof_substLoan ℓ_new ℓ_old v).symm, by simp, by simp, by simp, ?_, ?_, by simp⟩
  · intro l hl
    cases v <;> simp [Val.substLoan] at hl ⊢
    exact hl
  · intro h
    rw [Val.isPlainVal_substLoan] at h
    exact ⟨h, (Val.ty_substLoan ℓ_new ℓ_old v).symm⟩

theorem Val.RefinesAtHole.pair_left {v₀_l v₀_r : Val} (h : Val.RefinesAtHole v₀_l v₀_r) (v₁ : Val) :
    Val.RefinesAtHole (.pair v₀_l v₁) (.pair v₀_r v₁) := by
  rcases h with ⟨hsz, hout, hmut, himm, hlit, hplain, hrval⟩
  refine ⟨by simp [Val.sizeof, hsz], ?_, ?_, ?_, by nofun, ?_, ?_⟩
  · simp only [Val.hasOuterLoan, Bool.or_eq_false_iff]
    exact fun ⟨h₀, h₁⟩ => ⟨hout h₀, h₁⟩
  · simp only [Val.canTakeMutBor, Bool.and_eq_true]
    exact fun ⟨h₀, h₁⟩ => ⟨hmut h₀, h₁⟩
  · simp only [Val.canTakeImmBor, Bool.and_eq_true]
    exact fun ⟨h₀, h₁⟩ => ⟨himm h₀, h₁⟩
  · simp only [Val.isPlainVal, Bool.and_eq_true]
    intro ⟨h₀, h₁⟩
    obtain ⟨hp₀, e₀⟩ := hplain h₀
    exact ⟨⟨hp₀, h₁⟩, by simp [Val.ty, e₀]⟩
  · simp only [Val.canBeRval, Bool.and_eq_true]
    exact fun ⟨h₀, h₁⟩ => ⟨hrval h₀, h₁⟩

theorem Val.RefinesAtHole.pair_right (v₀ : Val) {v₁_l v₁_r : Val} (h : Val.RefinesAtHole v₁_l v₁_r) :
    Val.RefinesAtHole (.pair v₀ v₁_l) (.pair v₀ v₁_r) := by
  rcases h with ⟨hsz, hout, hmut, himm, hlit, hplain, hrval⟩
  refine ⟨by simp [Val.sizeof, hsz], ?_, ?_, ?_, by nofun, ?_, ?_⟩
  · simp only [Val.hasOuterLoan, Bool.or_eq_false_iff]
    exact fun ⟨h₀, h₁⟩ => ⟨h₀, hout h₁⟩
  · simp only [Val.canTakeMutBor, Bool.and_eq_true]
    exact fun ⟨h₀, h₁⟩ => ⟨h₀, hmut h₁⟩
  · simp only [Val.canTakeImmBor, Bool.and_eq_true]
    exact fun ⟨h₀, h₁⟩ => ⟨h₀, himm h₁⟩
  · simp only [Val.isPlainVal, Bool.and_eq_true]
    intro ⟨h₀, h₁⟩
    obtain ⟨hp₁, e₁⟩ := hplain h₁
    exact ⟨⟨h₀, hp₁⟩, by simp [Val.ty, e₁]⟩
  · simp only [Val.canBeRval, Bool.and_eq_true]
    exact fun ⟨h₀, h₁⟩ => ⟨h₀, hrval h₁⟩

theorem Val.RefinesAtHole.left_congr {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) (τ₁ : Ty) :
    Val.RefinesAtHole (.left v_l τ₁) (.left v_r τ₁) := by
  rcases h with ⟨hsz, hout, hmut, himm, hlit, hplain, hrval⟩
  refine ⟨by simp [Val.sizeof, hsz], hout, hmut, himm, by nofun, ?_, hrval⟩
  simp only [Val.isPlainVal]
  intro h
  obtain ⟨hp, e⟩ := hplain h
  exact ⟨hp, by simp [Val.ty, e]⟩

theorem Val.RefinesAtHole.right_congr {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) (τ₀ : Ty) :
    Val.RefinesAtHole (.right v_l τ₀) (.right v_r τ₀) := by
  rcases h with ⟨hsz, hout, hmut, himm, hlit, hplain, hrval⟩
  refine ⟨by simp [Val.sizeof, hsz], hout, hmut, himm, by nofun, ?_, hrval⟩
  simp only [Val.isPlainVal]
  intro h
  obtain ⟨hp, e⟩ := hplain h
  exact ⟨hp, by simp [Val.ty, e]⟩

theorem Val.RefinesAtHole.borrowMut_congr (ℓ : Loan) {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) :
    Val.RefinesAtHole (.borrowMut ℓ v_l) (.borrowMut ℓ v_r) := by
  rcases h with ⟨_, _, hmut, himm, _, _, hrval⟩
  exact ⟨rfl, fun _ => rfl, hmut, himm, by nofun, by nofun, hrval⟩

theorem Val.RefinesAtHole.loanShr_congr (ℓ : Loan) {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) :
    Val.RefinesAtHole (.loanShr ℓ v_l) (.loanShr ℓ v_r) := by
  rcases h with ⟨hsz, _, _, himm, _, _, _⟩
  exact ⟨hsz, (fun h => by cases h), (fun h => by cases h), himm, by nofun, by nofun, fun h => by cases h⟩

theorem Val.RefinesAtHole.of_update {v_l v_r u_l u_r : Val} {vh : ValHole}
    (hlook : v_l.lookup vh = some u_l)
    (hupd : v_l.update vh u_r = some v_r)
    (href : Val.RefinesAtHole u_l u_r) :
    Val.RefinesAtHole v_l v_r := by
  induction vh generalizing u_l u_r v_r with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact href
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.pair_left v₁)
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.pair_right v₀)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.left_congr τ₁)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.right_congr τ₀)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.borrowMut_congr ℓ)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.loanShr_congr ℓ)

theorem State.lookup_refinesAtHole_of_update {Ω_l Ω₁ : State} {h₀ h : Hole} {u_l u_r v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook₀ : Ω_l.lookup h₀ = some u_l)
    (hupd₀ : Ω_l.update h₀ u_r = some Ω₁)
    (href₀ : Val.RefinesAtHole u_l u_r)
    (hkind : u_r.IsAtomic ∨ ∃ ℓ w, u_r = .loanShr ℓ w)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  by_cases hp : h₀.IsPrefixOf h
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook₀_r : Ω₁.lookup h₀ = some u_r := State.lookup_of_update hupd₀
    rw [State.lookup_append hlook₀_r vh] at hlook_r
    rcases hkind with hatom | ⟨ℓ, w, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic hatom hlook_r
      exact ⟨u_l, hlook₀, href₀⟩
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlook_r
        subst hlook_r
        exact ⟨u_l, hlook₀, href₀⟩
      · rw [Val.lookup_prepend] at hlook_r
        cases δ₀ <;> simp [Val.lookup] at hlook_r
        rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotShr
        contradiction
  · by_cases hp' : h.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      cases hlook_l : Ω_l.lookup h with
      | none =>
        rw [State.lookup_append_none hlook_l vh] at hlook₀
        contradiction
      | some v_l =>
        have hsub : v_l.lookup vh = some u_l := by
          rw [← State.lookup_append hlook_l vh, hlook₀]
        obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd₀
        have hlook_r' : Ω₁.lookup h = some v_r' := State.lookup_of_update hΩ_upd
        rw [hlook_r] at hlook_r'
        injection hlook_r' with hEq
        subst hEq
        exact ⟨v_l, rfl, Val.RefinesAtHole.of_update hsub hv_upd href₀⟩
    · have hdisj : h₀.Disjoint h := ⟨hp, hp'⟩
      rw [State.lookup_of_update_disjoint hdisj hupd₀] at hlook_r
      exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩

theorem State.lookup_refinesAtHole_of_updateAll_borrowShr_aux {Ω_l Ω₁ : State} {hs : List Hole}
    {ℓ₁ : Loan} {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hbors : ∀ h' ∈ hs, ∃ ℓ', Ω_l.lookup h' = some (.borrowShr ℓ'))
    (hupds : Ω_l.updateAll hs (.borrowShr ℓ₁) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  induction hs generalizing Ω_l v_r with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | cons h₀ hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω_l.update h₀ (.borrowShr ℓ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω_mid =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ₀, hlook₀⟩ := hbors h₀ (.head hs)
      have hbors_mid : ∀ h' ∈ hs, ∃ ℓ', Ω_mid.lookup h' = some (.borrowShr ℓ') := by
        intro h' hh'
        by_cases heq : h₀ = h'
        · subst heq
          exact ⟨ℓ₁, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', hlook'⟩ := hbors h' (.tail h₀ hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook₀ (Val.isAtomic_borrowShr ℓ₀) hlook' (Val.isAtomic_borrowShr ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', hlook'⟩
      obtain ⟨v_mid, hlook_mid, href_mid⟩ := ih hbors_mid hupds hlook_r
      obtain ⟨v_l, hlook_l, href_l⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₁
        ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hlook_mid
      exact ⟨v_l, hlook_l, href_l.trans href_mid⟩

theorem State.lookup_refinesAtHole_of_updateAll_borrowShr {Ω_l Ω₁ : State} {hs : List Hole}
    {ℓ₀ ℓ₁ : Loan} {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hbors : Ω_l.lookupAll hs (.borrowShr ℓ₀))
    (hupds : Ω_l.updateAll hs (.borrowShr ℓ₁) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r :=
  State.lookup_refinesAtHole_of_updateAll_borrowShr_aux hnotShr
    (fun h' hh' => ⟨ℓ₀, hbors h' hh'⟩) hupds hlook_r

theorem State.lookup_refinesAtHole_of_updateAll_borrowRes_aux {Ω_l Ω₁ : State} {hs : List Hole}
    {ℓ₁ : Loan} {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hbors : ∀ h' ∈ hs, ∃ ℓ', Ω_l.lookup h' = some (.borrowRes ℓ'))
    (hupds : Ω_l.updateAll hs (.borrowRes ℓ₁) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  induction hs generalizing Ω_l v_r with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | cons h₀ hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω_l.update h₀ (.borrowRes ℓ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω_mid =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ₀, hlook₀⟩ := hbors h₀ (.head hs)
      have hbors_mid : ∀ h' ∈ hs, ∃ ℓ', Ω_mid.lookup h' = some (.borrowRes ℓ') := by
        intro h' hh'
        by_cases heq : h₀ = h'
        · subst heq
          exact ⟨ℓ₁, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', hlook'⟩ := hbors h' (.tail h₀ hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook₀ (Val.isAtomic_borrowRes ℓ₀) hlook' (Val.isAtomic_borrowRes ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', hlook'⟩
      obtain ⟨v_mid, hlook_mid, href_mid⟩ := ih hbors_mid hupds hlook_r
      obtain ⟨v_l, hlook_l, href_l⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₁
        ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hlook_mid
      exact ⟨v_l, hlook_l, href_l.trans href_mid⟩

theorem State.lookup_refinesAtHole_of_updateAll_borrowRes {Ω_l Ω₁ : State} {hs : List Hole}
    {ℓ₀ ℓ₁ : Loan} {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hbors : Ω_l.lookupAll hs (.borrowRes ℓ₀))
    (hupds : Ω_l.updateAll hs (.borrowRes ℓ₁) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r :=
  State.lookup_refinesAtHole_of_updateAll_borrowRes_aux hnotShr
    (fun h' hh' => ⟨ℓ₀, hbors h' hh'⟩) hupds hlook_r

theorem State.lookup_refinesAtHole_of_update_reborrowMutBorrow {Ω_l Ω₁ : State} {h₀ h : Hole}
    {ℓ₀ ℓ₁ : Loan} {v v_r : Val}
    (hlook₀ : Ω_l.lookup h₀ = some (.borrowMut ℓ₀ v))
    (hupd₀ : Ω_l.update h₀ (.borrowMut ℓ₁ v) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  have href₀ : Val.RefinesAtHole (.borrowMut ℓ₀ v) (.borrowMut ℓ₁ v) := ⟨rfl, id, id, id, by nofun, by nofun, id⟩
  by_cases hp : h₀.IsPrefixOf h
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook₀_r : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ v) := State.lookup_of_update hupd₀
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rw [Hole.append_here, hlook₀_r] at hlook_r
      injection hlook_r with hEq
      subst hEq
      exact ⟨.borrowMut ℓ₀ v, hlook₀, href₀⟩
    · rw [State.lookup_append hlook₀_r, Val.lookup_prepend] at hlook_r
      cases δ₀ <;> simp [Val.lookup] at hlook_r
      refine ⟨v_r, ?_, Val.RefinesAtHole.refl v_r⟩
      rw [State.lookup_append hlook₀, Val.lookup_prepend]
      simpa [Val.lookup] using hlook_r
  · by_cases hp' : h.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      cases hlook_l : Ω_l.lookup h with
      | none =>
        rw [State.lookup_append_none hlook_l vh] at hlook₀
        contradiction
      | some v_l =>
        have hsub : v_l.lookup vh = some (.borrowMut ℓ₀ v) := by
          rw [← State.lookup_append hlook_l vh, hlook₀]
        obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd₀
        have hlook_r' : Ω₁.lookup h = some v_r' := State.lookup_of_update hΩ_upd
        rw [hlook_r] at hlook_r'
        injection hlook_r' with hEq
        subst hEq
        exact ⟨v_l, rfl, Val.RefinesAtHole.of_update hsub hv_upd href₀⟩
    · have hdisj : h₀.Disjoint h := ⟨hp, hp'⟩
      rw [State.lookup_of_update_disjoint hdisj hupd₀] at hlook_r
      exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩

private theorem State.lookup_refinesAtHole_of_rewriteBorrowShr {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω₀.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  induction hrew generalizing v_r with
  | refl =>
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | step _ hlook₀ hupd₀ _ ih =>
    obtain ⟨v_mid, hlook_mid, href_mid⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hlook_r
    obtain ⟨v_l, hlook_l, href_l⟩ := ih hlook_mid
    exact ⟨v_l, hlook_l, href_l.trans href_mid⟩

private theorem State.lookup_refinesAtHole_of_rewriteBorrowShrRes {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω₀.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  induction hrew generalizing v_r with
  | refl =>
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | stepShr _ hlook₀ hupd₀ _ ih =>
    obtain ⟨v_mid, hlook_mid, href_mid⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hlook_r
    obtain ⟨v_l, hlook_l, href_l⟩ := ih hlook_mid
    exact ⟨v_l, hlook_l, href_l.trans href_mid⟩
  | stepRes _ hlook₀ hupd₀ _ ih =>
    obtain ⟨v_mid, hlook_mid, href_mid⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hlook_r
    obtain ⟨v_l, hlook_l, href_l⟩ := ih hlook_mid
    exact ⟨v_l, hlook_l, href_l.trans href_mid⟩

/-- For any hole `h` rooted at a named variable (`h.root = .id (.var x)`) and not inside a shared
    value (`h.insideSharedValue = Bool.false`), any lookup `Ω_r.lookup h = some v_r` across
    `StateRel Ω_l Ω_r` lifts to a lookup `Ω_l.lookup h = some v_l` with `Val.RefinesAtHole v_l v_r`. -/
theorem StateRel.lookup_refinesAtHole {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {h : Hole} {x : Var} (hroot : h.root = .id (.var x))
    (hnotShr : h.insideSharedValue = Bool.false)
    {v_r : Val} (hlook_r : Ω_r.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  have hne_unnamed : ∀ u : Unnamed, h.root ≠ .id (.unnamed u) := by
    intro u hr; rw [hroot] at hr; exact Ident.noConfusion (HoleRoot.id.inj hr)
  induction hrel generalizing v_r with
  | refl _ =>
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨v_mid, hlook_mid, href₂⟩ := ih₂ hlook_r
    obtain ⟨v_l, hlook_l, href₁⟩ := ih₁ hlook_mid
    exact ⟨v_l, hlook_l, href₁.trans href₂⟩
  | toSymbolic hlook₀ hplain _ hupd₀ hsize hty _ =>
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨hsize, fun _ => Val.hasOuterLoan_false_of_isPlainVal hplain,
        fun _ => Val.canTakeMutBor_of_isPlainVal hplain,
        fun _ => Val.canTakeImmBor_of_isPlainVal hplain, by nofun,
        fun _ => ⟨hplain, hty⟩,
        fun _ => Val.canBeRval_of_isPlainVal hplain⟩
      (Or.inl (Val.isAtomic_sym _ _)) hlook_r
  | moveValue hlook₀ hnoOuter _ _ hupd₀ _ hsize =>
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨hsize, (fun _ => hnoOuter), (fun h => by cases h), (fun h => by cases h),
        by nofun, by nofun, (fun h => by cases h)⟩
      (Or.inl Val.isAtomic_bot) hlook_r
  | @toAbs Ω_l u _ As _ _ _ _ =>
    have hcongr : ((Ω_l.erase (.unnamed u)).pushAbsList As).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot (by simp)
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @mergeAbs Ω_l A₀ A₁ A _ _ _ _ _ _ _ _ _ =>
    have hcongr : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @clearAbs Ω_l A _ _ _ =>
    have hcongr : (Ω_l.removeAbs A.absId).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | freshMutLoan hlook₀ _ hupd₀ _ hsize _ _ =>
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨hsize, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        by nofun, by nofun, (fun h => by cases h)⟩
      (Or.inl (Val.isAtomic_loanMut _)) hlook_r
  | freshSharedLoan hlook₀ _ hupd₀ _ _ =>
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨rfl, (fun h => by cases h), (fun h => by cases h), id, by nofun, by nofun, (fun h => by cases h)⟩
      (Or.inr ⟨_, _, rfl⟩) hlook_r
  | reborrowMutBorrow hlook₀ _ hupd₀ _ _ _ =>
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact State.lookup_refinesAtHole_of_update_reborrowMutBorrow hlook₀ hupd₀ hlook_r
  | freshSharedBorrow _ _ =>
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions hlook₀ hpart _ _ hupd₀ _ hrew _ _ _ _ =>
    have hcongr : (Ω₂.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h =
        Ω₂.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    obtain ⟨v₁, hlook₁, href₂⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrRes hnotShr hrew hlook_r
    obtain ⟨_, hsz_f, _, himm_f⟩ := hpart.sizeof_and_canTakeImmBor
    obtain ⟨v_l, hlook_l, href₁⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨hsz_f, (fun h => by cases h), (fun h => by cases h), himm_f,
        by nofun, by nofun, (fun h => by cases h)⟩
      (Or.inr ⟨_, _, rfl⟩) hlook₁
    exact ⟨v_l, hlook_l, href₁.trans href₂⟩
  | @absEndSharedLoan Ω_l Ω_r h₀ ℓ v hinAbs _ _ hupd _ _ =>
    have hne : h₀.root ≠ .id (.var x) := by
      intro hr
      rw [Hole.insideAbs_eq_false_of_root_id hr] at hinAbs
      contradiction
    have hcongr : Ω_r.lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot (State.update_apply_ne_root hupd hne)
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf _ _ _ _ =>
    have hcongr : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @reborrowSharedBorrow Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions hloan hpart _ _ hupd₀ hrew _ _ _ =>
    have hcongr : (Ω_r.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).lookup h =
        Ω_r.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    obtain ⟨v₁, hlook₁, href₂⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShr hnotShr hrew hlook_r
    obtain ⟨hsz_k, _, himm_k, _⟩ := hpart.sizeof_and_canTakeImmBor
    obtain ⟨v_l, hlook_l, href₁⟩ := State.lookup_refinesAtHole_of_update hnotShr hloan hupd₀
      ⟨hsz_k, (fun h => by cases h), (fun h => by cases h), himm_k,
        by nofun, by nofun, (fun h => by cases h)⟩
      (Or.inr ⟨_, _, rfl⟩) hlook₁
    exact ⟨v_l, hlook_l, href₁.trans href₂⟩
  | @splitSharedLoan Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ v _ hlook₀ _ hupd₀ _ _ hrew _ =>
    obtain ⟨v₁, hlook₁, href₂⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShr hnotShr hrew hlook_r
    obtain ⟨v_l, hlook_l, href₁⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨rfl, (fun h => by cases h), (fun h => by cases h), id,
        by nofun, by nofun, (fun h => by cases h)⟩
      (Or.inr ⟨_, _, rfl⟩) hlook₁
    exact ⟨v_l, hlook_l, href₁.trans href₂⟩
  | @absClearValue Ω_l A _ pre suf _ _ _ _ =>
    have hcongr : (Ω_l.updateAbsVals A.absId (pre ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf _ _ _ _ _ =>
    have hcongr : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absDeconstructSum Ω_l A _ v τ pre suf _ _ _ _ _ =>
    have hcongr : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | anonValue _ _ =>
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absPerm Ω_l A vals' _ _ _ =>
    have hcongr : (Ω_l.updateAbsVals A.absId vals').lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @substLoan Ω_l ℓ_new ℓ_old _ _ =>
    rw [State.lookup_substLoan_of_root_id hroot ℓ_new ℓ_old] at hlook_r
    cases hlook_l : Ω_l.lookup h with
    | none => simp [hlook_l] at hlook_r
    | some v_l =>
      simp only [hlook_l, Option.map_some, Option.some.injEq] at hlook_r
      subst hlook_r
      exact ⟨v_l, rfl, Val.RefinesAtHole.substLoan ℓ_new ℓ_old v_l⟩

theorem State.renameVarToUnnamed_eq_erase_set {Ω : State} {x : Var} {u : Unnamed} {v : Val}
    (hx : Ω (.var x) = some v) :
    Ω.renameVarToUnnamed x u = (Ω.erase (.var x)).set (.unnamed u) v := by
  apply State.ext
  · intro id'
    simp [State.renameVarToUnnamed_apply, hx]
  · rfl

/-- `DropVars` preserves `StateRel` in `.llbcPlus`. -/
theorem DropVars.preserves_rel {Ω_l Ω_r Ω'_r : State} {xs : List (Var × Ty)}
    (hrel : StateRel Ω_l Ω_r)
    (hdrop : DropVars .llbcPlus Ω_r xs Ω'_r) :
    ∃ Ω'_l, DropVars .llbcPlus Ω_l xs Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hdrop generalizing Ω_l with
  | nil _ =>
    exact ⟨Ω_l, .nil Ω_l, hrel⟩
  | @cons Ω₀_r Ω₁_r Ω₂_r x τ xs h v_p_r u_r hres_r hlook_r hoverwrite_r hupd_r hfresh_r hrest_r hsize_p_r ih =>
    cases hres_r with
    | base hdom_r =>
      have hres_l : ResolvePlace Ω_l .mut (.var x τ) (.id (.var x)) :=
        .base ((hrel.inDom_iff x).mpr hdom_r)
      obtain ⟨v_p_l, hlook_l, href⟩ :=
        hrel.lookup_refinesAtHole (x := x) rfl rfl hlook_r
      have hx_l : Ω_l (.var x) = some v_p_l := hlook_l
      have hx_r : Ω₀_r (.var x) = some v_p_r := hlook_r
      have hnoOuter_r : v_p_r.hasOuterLoan = Bool.false := by
        simpa [Val.canOverwriteInAssign] using hoverwrite_r
      have hnoOuter_l : v_p_l.hasOuterLoan = Bool.false := href.2.1 hnoOuter_r
      have hoverwrite_l : v_p_l.canOverwriteInAssign = Bool.true := by
        simpa [Val.canOverwriteInAssign] using hnoOuter_l
      have hsize_p_l : v_p_l.sizeof = τ.sizeof := href.1.trans hsize_p_r
      simp only [State.update, Option.some.injEq] at hupd_r
      subst hupd_r
      obtain ⟨bound, hbound⟩ := hrel.exists_bound_renameVarToUnnamed x
      let u_l : Unnamed := max bound (max Ω_l.maxUnnamed Ω₀_r.maxUnnamed) + 1
      have hu_l_fresh : (Ω_l.set (.var x) (.bot τ)) (.unnamed u_l) = none := by
        rw [State.set_ne _ _ (fun h => Ident.noConfusion h)]
        exact Ω_l.unnamed_eq_none_of_maxUnnamed_lt (by omega)
      have hu_l_erase_r : (Ω₀_r.erase (.var x)) (.unnamed u_l) = none := by
        rw [State.erase_ne _ (fun h => Ident.noConfusion h)]
        exact Ω₀_r.unnamed_eq_none_of_maxUnnamed_lt (by omega)
      have hu_r_erase_r : (Ω₀_r.erase (.var x)) (.unnamed u_r) = none := by
        rw [State.erase_ne _ (fun h => Ident.noConfusion h)]
        have hne_ux : Ident.unnamed u_r ≠ .var x := fun h => Ident.noConfusion h
        rw [← State.set_ne Ω₀_r (.bot τ) hne_ux]
        exact hfresh_r
      have hrel_u_l := hbound u_l (by omega)
      rw [State.renameVarToUnnamed_eq_erase_set hx_l,
          State.renameVarToUnnamed_eq_erase_set hx_r] at hrel_u_l
      have hrel_step : StateRel
          (((Ω_l.set (.var x) (.bot τ)).set (.unnamed u_l) v_p_l).erase (.var x))
          (((Ω₀_r.set (.var x) (.bot τ)).set (.unnamed u_r) v_p_r).erase (.var x)) := by
        rw [State.erase_set_comm _ _ (fun h => Ident.noConfusion h), State.erase_set_self,
            State.erase_set_comm _ _ (fun h => Ident.noConfusion h), State.erase_set_self]
        exact StateRel.trans hrel_u_l (StateRel.rename_unnamed hu_l_erase_r hu_r_erase_r hnoOuter_r)
      obtain ⟨Ω₂_l, hdrop_l, hrel₂⟩ := ih hrel_step
      exact ⟨Ω₂_l, .cons hres_l hlook_l hoverwrite_l rfl hu_l_fresh hdrop_l hsize_p_l, hrel₂⟩

/-! ### `Hole.swapVar` and `State.swapVarHole` Algebra for `AssignSwapVar.preserves_rel` -/

/-- Relocate a hole `h₀` when swapping the variable root `.id (.var x)` and hole `h_p`. -/
def Hole.swapVar (x : Var) (h_p : Hole) : Hole → Hole
  | .id i =>
    if .id i = h_p then .id (.var x)
    else if i = .var x then h_p
    else .id i
  | .abs absId idx => .abs absId idx
  | .step h₀ δ =>
    if .step h₀ δ = h_p then .id (.var x)
    else .step (Hole.swapVar x h_p h₀) δ

theorem Hole.swapVar_self (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) :
    Hole.swapVar x h_p h_p = .id (.var x) := by
  cases h_p with
  | id i => simp [Hole.swapVar]
  | abs _ _ => cases hroot_p
  | step h₀ δ => simp [Hole.swapVar]

theorem Hole.swapVar_append_self (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (vh : ValHole) :
    Hole.swapVar x h_p (h_p.append vh) = (Hole.id (.var x)).append vh := by
  induction vh with
  | here => exact Hole.swapVar_self x hroot_p
  | step vh δ ih =>
    have hne : Hole.step (h_p.append vh) δ ≠ h_p := by
      intro heq
      have hdep := congrArg Hole.depth heq
      simp [Hole.depth] at hdep
      omega
    simp [Hole.append, Hole.swapVar, hne, ih]

theorem Hole.swapVar_id_var_append {x y : Var} {h_p : Hole}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) (vh : ValHole) :
    Hole.swapVar x h_p ((Hole.id (.var x)).append vh) = h_p.append vh := by
  have hne_root : ∀ vh' : ValHole, ((Hole.id (.var x)).append vh') ≠ h_p := by
    intro vh' heq
    have hr := congrArg Hole.root heq
    rw [Hole.root_append, hroot_p] at hr
    exact hne_xy (Ident.var.inj (HoleRoot.id.inj hr))
  induction vh with
  | here =>
    have hne₀ : Hole.id (.var x) ≠ h_p := hne_root .here
    simp [Hole.append, Hole.swapVar, hne₀]
  | step vh δ ih =>
    have hne₁ : Hole.step ((Hole.id (.var x)).append vh) δ ≠ h_p := hne_root (.step vh δ)
    simp [Hole.append, Hole.swapVar, hne₁, ih]

theorem Hole.swapVar_of_not_isPrefixOf {x : Var} {h_p h₀ : Hole}
    (hnot_x : ¬ (Hole.id (.var x)).IsPrefixOf h₀)
    (hnot_p : ¬ h_p.IsPrefixOf h₀) :
    Hole.swapVar x h_p h₀ = h₀ := by
  induction h₀ with
  | id i =>
    have hne_p : Hole.id i ≠ h_p := fun heq => hnot_p (heq ▸ Hole.isPrefixOf_refl _)
    have hne_x : i ≠ .var x := fun heq => hnot_x (heq ▸ Hole.isPrefixOf_refl _)
    simp [Hole.swapVar, hne_p, hne_x]
  | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.IsPrefixOf, not_or] at hnot_x hnot_p
    have hne_p : Hole.step h₀ δ ≠ h_p := fun heq => hnot_p.1 heq.symm
    simp [Hole.swapVar, hne_p, ih hnot_x.2 hnot_p.2]

theorem Hole.insideAbs_swapVar (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (h₀ : Hole) :
    (Hole.swapVar x h_p h₀).insideAbs = h₀.insideAbs := by
  have hnotAbs_p : h_p.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot_p
  induction h₀ with
  | id i =>
    simp only [Hole.swapVar]
    split
    · rfl
    · split <;> simp [hnotAbs_p, Hole.insideAbs]
  | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.swapVar]
    split
    · rename_i heq
      rw [← heq] at hnotAbs_p
      exact hnotAbs_p.symm
    · simp [Hole.insideAbs, ih]

theorem Hole.insideSharedValue_swapVar (x : Var) {h_p : Hole}
    (hnotShr_p : h_p.insideSharedValue = Bool.false) (h₀ : Hole) :
    (Hole.swapVar x h_p h₀).insideSharedValue = h₀.insideSharedValue := by
  induction h₀ with
  | id i =>
    simp only [Hole.swapVar]
    split
    · rfl
    · split <;> simp [hnotShr_p, Hole.insideSharedValue]
  | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.swapVar]
    split
    · rename_i heq
      rw [← heq] at hnotShr_p
      exact hnotShr_p.symm
    · simp [Hole.insideSharedValue, ih]

theorem Hole.absId?_swapVar (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (h₀ : Hole) :
    (Hole.swapVar x h_p h₀).absId? = h₀.absId? := by
  have habs_p : h_p.absId? = none :=
    Hole.absId?_eq_none_of_insideAbs_false (Hole.insideAbs_eq_false_of_root_id hroot_p)
  induction h₀ with
  | id i =>
    simp only [Hole.swapVar]
    split
    · rfl
    · split <;> simp [habs_p, Hole.absId?]
  | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.swapVar]
    split
    · rename_i heq
      rw [← heq] at habs_p
      exact habs_p.symm
    · simp [Hole.absId?, ih]

theorem Hole.insideBorrowedValue_swapVar_eq_false {x : Var} {h_p h₀ : Hole}
    (hnotInBor₀ : h₀.insideBorrowedValue = Bool.false)
    (hcond : h_p.insideBorrowedValue = Bool.false ∨ ¬ (Hole.id (.var x)).IsPrefixOf h₀) :
    (Hole.swapVar x h_p h₀).insideBorrowedValue = Bool.false := by
  induction h₀ with
  | id i =>
    simp only [Hole.swapVar]
    split
    · rfl
    · split
      · rename_i _ hi
        subst hi
        rcases hcond with hp | hnot
        · exact hp
        · exact False.elim (hnot rfl)
      · rfl
  | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnotInBor₀
    have hcond₀ : h_p.insideBorrowedValue = Bool.false ∨ ¬ (Hole.id (.var x)).IsPrefixOf h₀ :=
      hcond.imp (fun h => h) (fun hnot hp => hnot (Or.inr hp))
    simp only [Hole.swapVar]
    split
    · rfl
    · simp [Hole.insideBorrowedValue, hnotInBor₀.1, ih hnotInBor₀.2 hcond₀]

theorem Hole.eq_of_isPrefixOf_of_atomic_or_loanShr {Ω : State} {h₀ h_p : Hole} {u v_p : Val}
    (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hlook₀ : Ω.lookup h₀ = some u)
    (hlook_p : Ω.lookup h_p = some v_p)
    (hkind : u.IsAtomic ∨ ∃ ℓ w, u = .loanShr ℓ w)
    (hp : h₀.IsPrefixOf h_p) :
    h₀ = h_p := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rw [State.lookup_append hlook₀ vh] at hlook_p
  rcases hkind with hatom | ⟨ℓ, w, rfl⟩
  · obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom hlook_p
    rfl
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rfl
    · rw [Val.lookup_prepend] at hlook_p
      cases δ₀ <;> simp [Val.lookup] at hlook_p
      rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotShr_p
      contradiction

/-- Swap the value bound at `.var x` with the subvalue at hole `h_p` in `Ω`. -/
def State.swapVarHole (x : Var) (h_p : Hole) (Ω : State) : State :=
  let Ω₀ : State := { env := Ω.env, abs := [] }
  let env' :=
    ((Ω₀ (.var x)).bind fun v =>
     (Ω₀.lookup h_p).bind fun v_p =>
     (Ω₀.update h_p v).map fun Ω_mid =>
     (Ω_mid.set (.var x) v_p).env).getD Ω.env
  { env := env', abs := Ω.abs }

@[simp]
theorem State.swapVarHole_abs (x : Var) (h_p : Hole) (Ω : State) :
    (Ω.swapVarHole x h_p).abs = Ω.abs := rfl

theorem Hole.uniqueAbsIn_swapVarHole (x : Var) {y : Var} {h_p h₀ : Hole} {Ω : State}
    (hroot_p : h_p.root = .id (.var y)) (huniq : h₀.UniqueAbsIn Ω) :
    (Hole.swapVar x h_p h₀).UniqueAbsIn (Ω.swapVarHole x h_p) := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  rw [Hole.absId?_swapVar x hroot_p h₀]
  rcases h : h₀.absId? with _ | a <;> rw [h] at huniq <;> exact huniq

@[simp]
theorem State.findAbs?_swapVarHole (x : Var) (h_p : Hole) (Ω : State) (absId : AbsId) :
    (Ω.swapVarHole x h_p).findAbs? absId = Ω.findAbs? absId := rfl

theorem State.FreshAbsId.swapVarHole {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (x : Var) (h_p : Hole) :
    (Ω.swapVarHole x h_p).FreshAbsId absId :=
  hfresh

theorem State.swapVarHole_pushAbs (x : Var) (h_p : Hole) (Ω : State) (A : RegionAbs) :
    (Ω.pushAbs A).swapVarHole x h_p = (Ω.swapVarHole x h_p).pushAbs A := rfl

theorem State.swapVarHole_pushAbsList (x : Var) (h_p : Hole) (Ω : State) (As : List RegionAbs) :
    (Ω.pushAbsList As).swapVarHole x h_p = (Ω.swapVarHole x h_p).pushAbsList As := rfl

theorem State.swapVarHole_removeAbs (x : Var) (h_p : Hole) (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).swapVarHole x h_p = (Ω.swapVarHole x h_p).removeAbs absId := rfl

theorem State.swapVarHole_updateAbsVals (x : Var) (h_p : Hole) (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').swapVarHole x h_p = (Ω.swapVarHole x h_p).updateAbsVals absId vals' := rfl

theorem State.update_withAbsEmpty_of_root_id {Ω : State} {h : Hole} {id : Ident}
    (hroot : h.root = .id id) (v : Val) :
    ({ env := Ω.env, abs := [] } : State).update h v =
      (Ω.update h v).map (fun Ω' => { env := Ω'.env, abs := [] }) := by
  induction h generalizing v with
  | id i => rfl
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    have hroot₀ : h₀.root = .id id := hroot
    have hlook : ({ env := Ω.env, abs := [] } : State).lookup h₀ = Ω.lookup h₀ :=
      State.lookup_congr_of_root_id hroot₀ rfl
    have ih₀ := ih hroot₀
    cases δ <;> simp only [State.update, hlook] <;> split <;> simp [ih₀]

theorem State.swapVarHole_eq_of_root_id (x : Var) {h_p : Hole} {id_p : Ident}
    (hroot_p : h_p.root = .id id_p) (Ω : State) :
    Ω.swapVarHole x h_p =
      ((Ω (.var x)).bind fun v =>
       (Ω.lookup h_p).bind fun v_p =>
       (Ω.update h_p v).map fun Ω_mid =>
       Ω_mid.set (.var x) v_p).getD Ω := by
  have hlook : ({ env := Ω.env, abs := [] } : State).lookup h_p = Ω.lookup h_p :=
    State.lookup_congr_of_root_id hroot_p rfl
  have hx_eq : ({ env := Ω.env, abs := [] } : State) (.var x) = Ω (.var x) := rfl
  have hupd := State.update_withAbsEmpty_of_root_id (Ω := Ω) hroot_p
  unfold State.swapVarHole
  dsimp only
  rw [hx_eq, hlook]
  cases Ω (.var x) with
  | none => cases Ω; rfl
  | some v =>
    cases Ω.lookup h_p with
    | none => cases Ω; rfl
    | some v_p =>
      simp only [Option.bind_some, hupd v]
      cases h : Ω.update h_p v with
      | none => cases Ω; rfl
      | some Ω_mid =>
        have habs : Ω_mid.abs = Ω.abs :=
          State.update_abs_eq_of_not_insideAbs (Hole.insideAbs_eq_false_of_root_id hroot_p) h
        apply State.ext
        · intro id; rfl
        · exact habs.symm

theorem State.swapVarHole_eq_of_update {Ω Ω_mid : State} {x : Var} {h_p : Hole} {id_p : Ident} {v v_p : Val}
    (hroot_p : h_p.root = .id id_p)
    (hx : Ω (.var x) = some v)
    (hp : Ω.lookup h_p = some v_p)
    (hupd : Ω.update h_p v = some Ω_mid) :
    Ω.swapVarHole x h_p = Ω_mid.set (.var x) v_p := by
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω, hx, hp]
  simp [hupd]

theorem State.swapVarHole_apply_ne {Ω : State} {x : Var} {h_p : Hole} {id_p id : Ident}
    (hroot_p : h_p.root = .id id_p)
    (hne_x : id ≠ .var x) (hne_p : h_p.root ≠ .id id) :
    (Ω.swapVarHole x h_p) id = Ω id := by
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω]
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    cases Ω.lookup h_p with
    | none => rfl
    | some v_p =>
      simp only [Option.bind_some]
      cases hupd : Ω.update h_p v with
      | none => rfl
      | some Ω_mid =>
        simp only [Option.map_some, Option.getD_some]
        rw [State.set_ne _ _ hne_x, State.update_apply_ne_root hupd hne_p]

theorem State.swapVarHole_apply_unnamed (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (Ω : State) (u : Unnamed) :
    (Ω.swapVarHole x h_p) (.unnamed u) = Ω (.unnamed u) :=
  State.swapVarHole_apply_ne hroot_p (fun h => Ident.noConfusion h)
    (by rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h))

theorem State.swapVarHole_set_unnamed (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (Ω : State) (u : Unnamed) (w : Val) :
    (Ω.set (.unnamed u) w).swapVarHole x h_p = (Ω.swapVarHole x h_p).set (.unnamed u) w := by
  have hne_xu : Ident.var x ≠ .unnamed u := fun h => Ident.noConfusion h
  have hne_pu : h_p.root ≠ .id (.unnamed u) := by
    rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h)
  rw [State.swapVarHole_eq_of_root_id x hroot_p (Ω.set (.unnamed u) w),
      State.swapVarHole_eq_of_root_id x hroot_p Ω,
      State.set_ne Ω w hne_xu, State.lookup_set_ne_root Ω w hne_pu]
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    cases Ω.lookup h_p with
    | none => rfl
    | some v_p =>
      simp only [Option.bind_some, State.update_set_ne_root Ω w v hne_pu]
      cases Ω.update h_p v with
      | none => rfl
      | some Ω_mid =>
        simp [State.set_set_comm Ω_mid w v_p hne_xu.symm]

theorem State.swapVarHole_erase_unnamed (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (Ω : State) (u : Unnamed) :
    (Ω.erase (.unnamed u)).swapVarHole x h_p = (Ω.swapVarHole x h_p).erase (.unnamed u) := by
  have hne_xu : Ident.var x ≠ .unnamed u := fun h => Ident.noConfusion h
  have hne_pu : h_p.root ≠ .id (.unnamed u) := by
    rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h)
  rw [State.swapVarHole_eq_of_root_id x hroot_p (Ω.erase (.unnamed u)),
      State.swapVarHole_eq_of_root_id x hroot_p Ω,
      State.erase_ne Ω hne_xu, State.lookup_erase_ne_root Ω hne_pu]
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    cases Ω.lookup h_p with
    | none => rfl
    | some v_p =>
      simp only [Option.bind_some, State.update_erase_ne_root Ω v hne_pu]
      cases Ω.update h_p v with
      | none => rfl
      | some Ω_mid =>
        simp [State.erase_set_ne Ω_mid v_p hne_xu]

theorem State.update_substLoan_of_root_id {Ω : State} {h : Hole} {id : Ident}
    (hroot : h.root = .id id) (ℓ_new ℓ_old : Loan) (w : Val) :
    (Ω.substLoan ℓ_new ℓ_old).update h (w.substLoan ℓ_new ℓ_old) =
      (Ω.update h w).map (fun Ω' => Ω'.substLoan ℓ_new ℓ_old) := by
  induction h generalizing w with
  | id i =>
    simp only [State.update, Option.map_some]
    apply congrArg some
    apply State.ext
    · intro id'
      simp only [State.set_apply, State.substLoan_apply]
      split <;> simp
    · rfl
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    have hroot₀ : h₀.root = .id id := hroot
    have hlook := State.lookup_substLoan_of_root_id (Ω := Ω) hroot₀ ℓ_new ℓ_old
    have ih₀ := ih hroot₀
    cases δ <;> simp only [State.update] <;> rw [hlook] <;>
      cases Ω.lookup h₀ <;> simp
      <;> rename_i v <;> cases v <;> simp [Val.substLoan, ← ih₀]

theorem State.swapVarHole_substLoan (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (Ω : State) (ℓ₁ ℓ₀ : Loan) :
    (Ω.substLoan ℓ₁ ℓ₀).swapVarHole x h_p = (Ω.swapVarHole x h_p).substLoan ℓ₁ ℓ₀ := by
  rw [State.swapVarHole_eq_of_root_id x hroot_p (Ω.substLoan ℓ₁ ℓ₀),
      State.swapVarHole_eq_of_root_id x hroot_p Ω,
      State.substLoan_apply, State.lookup_substLoan_of_root_id hroot_p]
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    cases Ω.lookup h_p with
    | none => rfl
    | some v_p =>
      simp only [Option.map_some, Option.bind_some, State.update_substLoan_of_root_id hroot_p ℓ₁ ℓ₀ v]
      cases Ω.update h_p v with
      | none => rfl
      | some Ω_mid =>
        simp only [Option.map_some, Option.getD_some]
        apply State.ext
        · intro id
          simp only [State.set_apply, State.substLoan_apply]
          split <;> rfl
        · rfl

theorem State.lookup_swapVarHole_append_self {Ω : State} {x y : Var} {h_p : Hole} {v_x v_p : Val}
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (vh : ValHole) :
    (Ω.swapVarHole x h_p).lookup ((Hole.id (.var x)).append vh) = Ω.lookup (h_p.append vh) := by
  obtain ⟨Ω_mid, hupd_p, _⟩ := State.update_lookup_self hp v_x
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p]
  have hlook_x : (Ω_mid.set (.var x) v_p).lookup (.id (.var x)) = some v_p :=
    State.set_self Ω_mid (.var x) v_p
  rw [State.lookup_append hlook_x vh, State.lookup_append hp vh]

theorem State.lookup_swapVarHole_id_var_append {Ω : State} {x y : Var} {h_p : Hole} {v_x v_p : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (vh : ValHole) :
    (Ω.swapVarHole x h_p).lookup (h_p.append vh) = Ω.lookup ((Hole.id (.var x)).append vh) := by
  obtain ⟨Ω_mid, hupd_p, hlook_mid⟩ := State.update_lookup_self hp v_x
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p]
  have hne_root : (h_p.append vh).root ≠ .id (.var x) := by
    rw [Hole.root_append, hroot_p]
    intro h
    exact hne_xy (Ident.var.inj (HoleRoot.id.inj h)).symm
  rw [State.lookup_set_ne_root Ω_mid v_p hne_root, State.lookup_append hlook_mid vh]
  have hlook_x : Ω.lookup (.id (.var x)) = some v_x := hx
  rw [State.lookup_append hlook_x vh]

theorem State.lookup_swapVarHole_disjoint {Ω : State} {x y : Var} {h_p h₀ : Hole} {v_x v_p : Val}
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hdisj_p : h_p.Disjoint h₀)
    (hne_x : h₀.root ≠ .id (.var x)) :
    (Ω.swapVarHole x h_p).lookup h₀ = Ω.lookup h₀ := by
  obtain ⟨Ω_mid, hupd_p, _⟩ := State.update_lookup_self hp v_x
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p,
      State.lookup_set_ne_root Ω_mid v_p hne_x,
      State.lookup_of_update_disjoint hdisj_p hupd_p]

/-- Unified lookup theorem for `State.swapVarHole`: for any hole `h₀` that is not a strict prefix
    of `h_p` (`h₀.IsPrefixOf h_p → h₀ = h_p`), looking up `Hole.swapVar x h_p h₀` in
    `Ω.swapVarHole x h_p` returns `Ω.lookup h₀`. -/
theorem State.lookup_swapVarHole {Ω : State} {x y : Var} {h_p h₀ : Hole} {v_x v_p : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p) :
    (Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = Ω.lookup h₀ := by
  by_cases hp₀ : h_p.IsPrefixOf h₀
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
    rw [Hole.swapVar_append_self x hroot_p vh]
    exact State.lookup_swapVarHole_append_self hroot_p hx hp vh
  · by_cases hx₀ : (Hole.id (.var x)).IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hx₀
      rw [Hole.swapVar_id_var_append hne_xy hroot_p vh]
      exact State.lookup_swapVarHole_id_var_append hne_xy hroot_p hx hp vh
    · rw [Hole.swapVar_of_not_isPrefixOf hx₀ hp₀]
      have hdisj_p : h_p.Disjoint h₀ :=
        ⟨hp₀, fun h => hp₀ (hnotStrict h ▸ Hole.isPrefixOf_refl _)⟩
      have hne_x : h₀.root ≠ .id (.var x) := by
        intro hr
        obtain ⟨vh, h₀_eq⟩ := Hole.exists_root_append h₀
        rw [hr, Hole.ofRoot] at h₀_eq
        exact hx₀ (Hole.isPrefixOf_iff_append.mpr ⟨vh, h₀_eq⟩)
      exact State.lookup_swapVarHole_disjoint hroot_p hx hp hdisj_p hne_x

theorem State.update_swapVarHole_append_self {Ω Ω' : State} {x y : Var} {h_p : Hole}
    {v_x v_p w : Val} {vh : ValHole}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hupd : Ω.update (h_p.append vh) w = some Ω') :
    (Ω.swapVarHole x h_p).update ((Hole.id (.var x)).append vh) w =
      some (Ω'.swapVarHole x h_p) := by
  obtain ⟨v_p', hval_upd, hupd_p'⟩ := State.update_append_inv hp vh hupd
  obtain ⟨Ω_mid, hupd_p, _⟩ := State.update_lookup_self hp v_x
  have hne_root : h_p.root ≠ .id (.var x) := by
    rw [hroot_p]; intro h; exact hne_xy (Ident.var.inj (HoleRoot.id.inj h)).symm
  have hx' : Ω' (.var x) = some v_x := by
    rw [State.update_apply_ne_root hupd_p' hne_root, hx]
  have hp' : Ω'.lookup h_p = some v_p' := State.lookup_of_update hupd_p'
  have hupd_p_in_Ω' : Ω'.update h_p v_x = some Ω_mid := by
    rw [State.update_idem hupd_p' v_x, hupd_p]
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p,
      State.swapVarHole_eq_of_update hroot_p hx' hp' hupd_p_in_Ω']
  have hlook_x : (Ω_mid.set (.var x) v_p).lookup (.id (.var x)) = some v_p :=
    State.set_self Ω_mid (.var x) v_p
  rw [State.update_append hlook_x vh hval_upd]
  simp [State.update, State.set_set_self]

theorem State.update_swapVarHole_id_var_append {Ω Ω' : State} {x y : Var} {h_p : Hole}
    {v_x v_p w : Val} {vh : ValHole}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hupd : Ω.update ((Hole.id (.var x)).append vh) w = some Ω') :
    (Ω.swapVarHole x h_p).update (h_p.append vh) w =
      some (Ω'.swapVarHole x h_p) := by
  have hlook_x : Ω.lookup (.id (.var x)) = some v_x := hx
  obtain ⟨v_x', hval_upd, hupd_x'⟩ := State.update_append_inv hlook_x vh hupd
  simp only [State.update, Option.some.injEq] at hupd_x'
  subst hupd_x'
  obtain ⟨Ω_mid, hupd_p, hlook_mid⟩ := State.update_lookup_self hp v_x
  obtain ⟨Ω_mid', hupd_p', _⟩ := State.update_lookup_self hp v_x'
  have hne_root : h_p.root ≠ .id (.var x) := by
    rw [hroot_p]; intro h; exact hne_xy (Ident.var.inj (HoleRoot.id.inj h)).symm
  have hx' : (Ω.set (.var x) v_x') (.var x) = some v_x' := State.set_self Ω (.var x) v_x'
  have hp' : (Ω.set (.var x) v_x').lookup h_p = some v_p := by
    rw [State.lookup_set_ne_root Ω v_x' hne_root, hp]
  have hupd_p_in_Ω' : (Ω.set (.var x) v_x').update h_p v_x' = some (Ω_mid'.set (.var x) v_x') := by
    rw [State.update_set_ne_root Ω v_x' v_x' hne_root, hupd_p']
    rfl
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p,
      State.swapVarHole_eq_of_update hroot_p hx' hp' hupd_p_in_Ω',
      State.set_set_self]
  have hne_root_vh : (h_p.append vh).root ≠ .id (.var x) := by
    rw [Hole.root_append]; exact hne_root
  rw [State.update_set_ne_root Ω_mid v_p w hne_root_vh,
      State.update_append hlook_mid vh hval_upd,
      State.update_idem hupd_p v_x', hupd_p']
  rfl

theorem State.update_swapVarHole_disjoint {Ω Ω' : State} {x y : Var} {h_p h₀ : Hole}
    {v_x v_p w : Val}
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hdisj_p : h_p.Disjoint h₀)
    (hne_x : h₀.root ≠ .id (.var x))
    (hupd : Ω.update h₀ w = some Ω') :
    (Ω.swapVarHole x h_p).update h₀ w = some (Ω'.swapVarHole x h_p) := by
  obtain ⟨Ω_mid, hupd_p, _⟩ := State.update_lookup_self hp v_x
  obtain ⟨Ω_mid', hupd_mid, hupd_p'⟩ := State.update_comm_of_disjoint hdisj_p hupd_p hupd
  have hx' : Ω' (.var x) = some v_x := by
    rw [State.update_apply_ne_root hupd hne_x, hx]
  have hp' : Ω'.lookup h_p = some v_p := by
    rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj_p) hupd, hp]
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p,
      State.swapVarHole_eq_of_update hroot_p hx' hp' hupd_p',
      State.update_set_ne_root Ω_mid v_p w hne_x, hupd_mid]
  rfl

/-- Unified update theorem for `State.swapVarHole`: for any hole `h₀` that is not a strict prefix
    of `h_p` (`h₀.IsPrefixOf h_p → h₀ = h_p`), updating `Hole.swapVar x h_p h₀` with `w` in
    `Ω.swapVarHole x h_p` produces `Ω'.swapVarHole x h_p`. -/
theorem State.update_swapVarHole {Ω Ω' : State} {x y : Var} {h_p h₀ : Hole}
    {v_x v_p w : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p)
    (hupd : Ω.update h₀ w = some Ω') :
    (Ω.swapVarHole x h_p).update (Hole.swapVar x h_p h₀) w =
      some (Ω'.swapVarHole x h_p) := by
  by_cases hp₀ : h_p.IsPrefixOf h₀
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
    rw [Hole.swapVar_append_self x hroot_p vh]
    exact State.update_swapVarHole_append_self hne_xy hroot_p hx hp hupd
  · by_cases hx₀ : (Hole.id (.var x)).IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hx₀
      rw [Hole.swapVar_id_var_append hne_xy hroot_p vh]
      exact State.update_swapVarHole_id_var_append hne_xy hroot_p hx hp hupd
    · rw [Hole.swapVar_of_not_isPrefixOf hx₀ hp₀]
      have hdisj_p : h_p.Disjoint h₀ :=
        ⟨hp₀, fun h => hp₀ (hnotStrict h ▸ Hole.isPrefixOf_refl _)⟩
      have hne_x : h₀.root ≠ .id (.var x) := by
        intro hr
        obtain ⟨vh, h₀_eq⟩ := Hole.exists_root_append h₀
        rw [hr, Hole.ofRoot] at h₀_eq
        exact hx₀ (Hole.isPrefixOf_iff_append.mpr ⟨vh, h₀_eq⟩)
      exact State.update_swapVarHole_disjoint hroot_p hx hp hdisj_p hne_x hupd

theorem State.var_and_lookup_isSome_of_update_notStrict {Ω Ω' : State} {x : Var} {h_p h₀ : Hole}
    {v_x v_p w : Val}
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p)
    (hupd : Ω.update h₀ w = some Ω') :
    (∃ v_x', Ω' (.var x) = some v_x') ∧ (∃ v_p', Ω'.lookup h_p = some v_p') := by
  constructor
  · by_cases hr : h₀.root = .id (.var x)
    · exact State.update_root_id_isSome hupd hr
    · exact ⟨v_x, by rw [State.update_apply_ne_root hupd hr, hx]⟩
  · by_cases hp₀ : h_p.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
      obtain ⟨v_p', _, hupd_p'⟩ := State.update_append_inv hp vh hupd
      exact ⟨v_p', State.lookup_of_update hupd_p'⟩
    · have hdisj_p : h₀.Disjoint h_p :=
        ⟨fun h => hp₀ (hnotStrict h ▸ Hole.isPrefixOf_refl _), hp₀⟩
      exact ⟨v_p, by rw [State.lookup_of_update_disjoint hdisj_p hupd, hp]⟩

theorem State.lookupAll_swapVarHole {Ω : State} {x y : Var} {h_p : Hole} {hs : List Hole}
    {v_x v_p v : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hnotStrict : ∀ h ∈ hs, h.IsPrefixOf h_p → h = h_p)
    (hlooks : Ω.lookupAll hs v) :
    (Ω.swapVarHole x h_p).lookupAll (hs.map (Hole.swapVar x h_p)) v := by
  intro h' hh'
  rw [List.mem_map] at hh'
  obtain ⟨h, hh, rfl⟩ := hh'
  rw [State.lookup_swapVarHole hne_xy hroot_p hx hp (hnotStrict h hh), hlooks h hh]

theorem State.updateAll_swapVarHole {Ω Ω' : State} {x y : Var} {h_p : Hole} {hs : List Hole}
    {v_x v_p w : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hnotStrict : ∀ h ∈ hs, h.IsPrefixOf h_p → h = h_p)
    (hupds : Ω.updateAll hs w = some Ω') :
    (Ω.swapVarHole x h_p).updateAll (hs.map (Hole.swapVar x h_p)) w =
      some (Ω'.swapVarHole x h_p) := by
  induction hs generalizing Ω v_x v_p with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [List.map_cons, State.updateAll] at hupds ⊢
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      have hns_h := hnotStrict h (.head hs)
      rw [State.update_swapVarHole hne_xy hroot_p hx hp hns_h hupd₁]
      obtain ⟨⟨v_x₁, hx₁⟩, ⟨v_p₁, hp₁⟩⟩ :=
        State.var_and_lookup_isSome_of_update_notStrict hx hp hns_h hupd₁
      exact ih hx₁ hp₁ (fun h' hh' => hnotStrict h' (.tail h hh')) hupds

theorem State.var_and_lookup_isSome_of_updateAll_notStrict {Ω Ω' : State} {x : Var} {h_p : Hole}
    {hs : List Hole} {v_x v_p w : Val}
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hnotStrict : ∀ h ∈ hs, h.IsPrefixOf h_p → h = h_p)
    (hupds : Ω.updateAll hs w = some Ω') :
    (∃ v_x', Ω' (.var x) = some v_x') ∧ (∃ v_p', Ω'.lookup h_p = some v_p') := by
  induction hs generalizing Ω v_x v_p with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact ⟨⟨v_x, hx⟩, ⟨v_p, hp⟩⟩
  | cons h hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      obtain ⟨⟨v_x₁, hx₁⟩, ⟨v_p₁, hp₁⟩⟩ :=
        State.var_and_lookup_isSome_of_update_notStrict hx hp (hnotStrict h (.head hs)) hupd₁
      exact ih hx₁ hp₁ (fun h' hh' => hnotStrict h' (.tail h hh')) hupds

theorem State.reborrowMutBorrow_swapVarHole_of_strictPrefix {Ω Ω₁ : State} {x y : Var}
    {h_p h₀ : Hole} {ℓ₀ ℓ₁ : Loan} {v₀ v_x v_p : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hsize_xp : v_x.sizeof = v_p.sizeof)
    (hlook₀ : Ω.lookup h₀ = some (.borrowMut ℓ₀ v₀))
    (hupd₀ : Ω.update h₀ (.borrowMut ℓ₁ v₀) = some Ω₁)
    (hp₀ : h₀.IsPrefixOf h_p)
    (hne₀ : h₀ ≠ h_p) :
    ∃ v₀',
      v₀'.sizeof = v₀.sizeof ∧
      (Ω.swapVarHole x h_p).lookup h₀ = some (.borrowMut ℓ₀ v₀') ∧
      (Ω.swapVarHole x h_p).update h₀ (.borrowMut ℓ₁ v₀') = some (Ω₁.swapVarHole x h_p) := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · exact False.elim (hne₀ rfl)
  · rw [Hole.append_prepend] at hp hroot_p ⊢
    have hstep_eq : δ = .borrowMut := by
      by_cases hδ : δ = .borrowMut
      · exact hδ
      · have hnone : Ω.lookup (h₀.step δ) = none := by
          cases δ <;> simp_all [State.lookup]
        rw [State.lookup_append_none hnone vh'] at hp
        contradiction
    subst hstep_eq
    have hlook_step : Ω.lookup (h₀.step .borrowMut) = some v₀ := by
      simp [State.lookup, hlook₀]
    have hval_look : v₀.lookup vh' = some v_p := by
      rw [← State.lookup_append hlook_step vh']
      exact hp
    obtain ⟨v₀', hval_upd, _⟩ := Val.update_lookup_self v₀ vh' hval_look v_x
    have hsize_v₀' : v₀'.sizeof = v₀.sizeof :=
      Val.update_sizeof_eq hval_look hval_upd hsize_xp
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self hlook₀ (.borrowMut ℓ₀ v₀')
    have hupd_p : Ω.update ((h₀.step .borrowMut).append vh') v_x = some Ω_mid := by
      rw [State.update_append hlook_step vh' hval_upd]
      simp [State.update, hlook₀, hupd_mid]
    have hlook₁ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ v₀) := State.lookup_of_update hupd₀
    have hlook₁_step : Ω₁.lookup (h₀.step .borrowMut) = some v₀ := by
      simp [State.lookup, hlook₁]
    have hp₁ : Ω₁.lookup ((h₀.step .borrowMut).append vh') = some v_p := by
      rw [State.lookup_append hlook₁_step vh', hval_look]
    have hroot₀ : h₀.root = .id (.var y) := by
      simpa [Hole.root] using hroot_p
    have hne_root₀ : h₀.root ≠ .id (.var x) := by
      rw [hroot₀]; intro h; exact hne_xy (Ident.var.inj (HoleRoot.id.inj h)).symm
    have hx₁ : Ω₁ (.var x) = some v_x := by
      rw [State.update_apply_ne_root hupd₀ hne_root₀, hx]
    obtain ⟨Ω₁_mid, hupd₁_mid, _⟩ := State.update_lookup_self hlook₀ (.borrowMut ℓ₁ v₀')
    have hupd₁_p : Ω₁.update ((h₀.step .borrowMut).append vh') v_x = some Ω₁_mid := by
      rw [State.update_append hlook₁_step vh' hval_upd]
      simp [State.update, hlook₁, State.update_idem hupd₀, hupd₁_mid]
    rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p,
        State.swapVarHole_eq_of_update hroot_p hx₁ hp₁ hupd₁_p]
    refine ⟨v₀', hsize_v₀', ?_, ?_⟩
    · rw [State.lookup_set_ne_root Ω_mid v_p hne_root₀, hlook_mid]
    · rw [State.update_set_ne_root Ω_mid v_p (.borrowMut ℓ₁ v₀') hne_root₀,
          State.update_idem hupd_mid (.borrowMut ℓ₁ v₀'), hupd₁_mid]
      rfl

theorem State.containsLoan_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsLoan ℓ = Bool.true) :
    Ω.containsLoan ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoan, hcon])

theorem State.containsLoan_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hcon : Ω'.containsLoan ℓ) :
    Ω.containsLoan ℓ ∨ w.containsLoan ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', u, hlook, hcon_u⟩ | ⟨A, hA, hcon_A⟩
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; exact Or.inr hcon_u
      · exact Or.inl (Or.inl ⟨id', u, hlook, hcon_u⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon_A⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoan, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inr h₁
        · exact Or.inl (State.containsLoan_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoan, h₂]))
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoan, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsLoan_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoan, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rename_i ℓ' v₀ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoan, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsLoan_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoan, h₁]))
        · exact Or.inr h₂
    · rename_i ℓ' v₀ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoan, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsLoan_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoan, h₁]))
        · exact Or.inr h₂

theorem State.FreshLoan.swapVarHole {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (x : Var) {h_p : Hole} {id_p : Ident}
    (hroot_p : h_p.root = .id id_p) :
    (Ω.swapVarHole x h_p).FreshLoan ℓ := by
  have hnotAbs : h_p.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot_p
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω]
  cases hx : Ω (.var x) with
  | none => exact hfresh
  | some v =>
    cases hp : Ω.lookup h_p with
    | none => exact hfresh
    | some v_p =>
      simp only [Option.bind_some]
      cases hupd : Ω.update h_p v with
      | none => exact hfresh
      | some Ω_mid =>
        simp only [Option.map_some, Option.getD_some]
        intro hcon
        rcases State.containsLoan_of_update_not_insideAbs (h := .id (.var x)) rfl rfl hcon with hcon_mid | hcon_vp
        · rcases State.containsLoan_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_v
          · exact hfresh hcon_Ω
          · exact hfresh (Or.inl ⟨.var x, v, hx, hcon_v⟩)
        · exact hfresh (State.containsLoan_of_lookup_not_insideAbs hnotAbs hp hcon_vp)

theorem State.containsSym_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsSym, hcon])

theorem State.containsSym_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hcon : Ω'.containsSym σ) :
    Ω.containsSym σ ∨ w.containsSym σ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', u, hlook, hcon_u⟩ | ⟨A, hA, hcon_A⟩
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; exact Or.inr hcon_u
      · exact Or.inl (Or.inl ⟨id', u, hlook, hcon_u⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon_A⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsSym, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inr h₁
        · exact Or.inl (State.containsSym_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsSym, h₂]))
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsSym, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsSym_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsSym, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w

theorem State.FreshSym.swapVarHole {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (x : Var) {h_p : Hole} {id_p : Ident}
    (hroot_p : h_p.root = .id id_p) :
    (Ω.swapVarHole x h_p).FreshSym σ := by
  have hnotAbs : h_p.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot_p
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω]
  cases hx : Ω (.var x) with
  | none => exact hfresh
  | some v =>
    cases hp : Ω.lookup h_p with
    | none => exact hfresh
    | some v_p =>
      simp only [Option.bind_some]
      cases hupd : Ω.update h_p v with
      | none => exact hfresh
      | some Ω_mid =>
        simp only [Option.map_some, Option.getD_some]
        intro hcon
        rcases State.containsSym_of_update_not_insideAbs (h := .id (.var x)) rfl rfl hcon with hcon_mid | hcon_vp
        · rcases State.containsSym_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_v
          · exact hfresh hcon_Ω
          · exact hfresh (Or.inl ⟨.var x, v, hx, hcon_v⟩)
        · exact hfresh (State.containsSym_of_lookup_not_insideAbs hnotAbs hp hcon_vp)

theorem State.containsBorrowShrRes_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsBorrowShrRes ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsBorrowShrRes, hcon])

theorem State.containsBorrowShrRes_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hcon : Ω'.containsBorrowShrRes ℓ) :
    Ω.containsBorrowShrRes ℓ ∨ w.containsBorrowShrRes ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', u, hlook, hcon_u⟩ | ⟨A, hA, hcon_A⟩
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; exact Or.inr hcon_u
      · exact Or.inl (Or.inl ⟨id', u, hlook, hcon_u⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon_A⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inr h₁
        · exact Or.inl (State.containsBorrowShrRes_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsBorrowShrRes, h₂]))
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsBorrowShrRes_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsBorrowShrRes, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w

theorem State.not_containsBorrowShrRes_swapVarHole {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (x : Var) {h_p : Hole} {id_p : Ident}
    (hroot_p : h_p.root = .id id_p) :
    ¬ (Ω.swapVarHole x h_p).containsBorrowShrRes ℓ := by
  have hnotAbs : h_p.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot_p
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω]
  cases hx : Ω (.var x) with
  | none => exact hno
  | some v =>
    cases hp : Ω.lookup h_p with
    | none => exact hno
    | some v_p =>
      simp only [Option.bind_some]
      cases hupd : Ω.update h_p v with
      | none => exact hno
      | some Ω_mid =>
        simp only [Option.map_some, Option.getD_some]
        intro hcon
        rcases State.containsBorrowShrRes_of_update_not_insideAbs (h := .id (.var x)) rfl rfl hcon with hcon_mid | hcon_vp
        · rcases State.containsBorrowShrRes_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_v
          · exact hno hcon_Ω
          · exact hno (Or.inl ⟨.var x, v, hx, hcon_v⟩)
        · exact hno (State.containsBorrowShrRes_of_lookup_not_insideAbs hnotAbs hp hcon_vp)

private theorem State.containsLoanShr_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsLoanShr ℓ = Bool.true) :
    Ω.containsLoanShr ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoanShr, hcon])

private theorem State.containsLoanShr_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hcon : Ω'.containsLoanShr ℓ) :
    Ω.containsLoanShr ℓ ∨ w.containsLoanShr ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', u, hlook, hcon_u⟩ | ⟨A, hA, hcon_A⟩
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; exact Or.inr hcon_u
      · exact Or.inl (Or.inl ⟨id', u, hlook, hcon_u⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon_A⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoanShr, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inr h₁
        · exact Or.inl (State.containsLoanShr_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoanShr, h₂]))
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoanShr, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsLoanShr_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoanShr, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rename_i ℓ' v₀ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoanShr, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsLoanShr_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoanShr, h₁]))
        · exact Or.inr h₂

private theorem State.not_containsLoanShr_swapVarHole {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (x : Var) {h_p : Hole} {id_p : Ident}
    (hroot_p : h_p.root = .id id_p) :
    ¬ (Ω.swapVarHole x h_p).containsLoanShr ℓ := by
  have hnotAbs : h_p.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot_p
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω]
  cases hx : Ω (.var x) with
  | none => exact hno
  | some v =>
    cases hp : Ω.lookup h_p with
    | none => exact hno
    | some v_p =>
      simp only [Option.bind_some]
      cases hupd : Ω.update h_p v with
      | none => exact hno
      | some Ω_mid =>
        simp only [Option.map_some, Option.getD_some]
        intro hcon
        rcases State.containsLoanShr_of_update_not_insideAbs (h := .id (.var x)) rfl rfl hcon with hcon_mid | hcon_vp
        · rcases State.containsLoanShr_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_v
          · exact hno hcon_Ω
          · exact hno (Or.inl ⟨.var x, v, hx, hcon_v⟩)
        · exact hno (State.containsLoanShr_of_lookup_not_insideAbs hnotAbs hp hcon_vp)

private theorem State.swapVarHole_cases_of_root_var {Ω : State} {x y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) :
    Ω.swapVarHole x h_p = Ω ∨
    ∃ vh_p v_x v_y v_p v_y',
      h_p = (Hole.id (.var y)).append vh_p ∧
      Ω (.var x) = some v_x ∧
      Ω (.var y) = some v_y ∧
      v_y.lookup vh_p = some v_p ∧
      v_y.update vh_p v_x = some v_y' ∧
      Ω.swapVarHole x h_p = (Ω.set (.var y) v_y').set (.var x) v_p := by
  obtain ⟨vh_p, hp_eq⟩ := Hole.exists_root_append h_p
  rw [hroot_p, Hole.ofRoot] at hp_eq
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω]
  cases hx : Ω (.var x) with
  | none => exact Or.inl rfl
  | some v_x =>
    cases hy : Ω (.var y) with
    | none =>
      have hp_none : Ω.lookup h_p = none := by
        rw [hp_eq]
        exact State.lookup_append_none (h := .id (.var y)) hy vh_p
      simp [hp_none]
    | some v_y =>
      cases hlook_p : v_y.lookup vh_p with
      | none =>
        have hp_none : Ω.lookup h_p = none := by
          rw [hp_eq, State.lookup_append (h := .id (.var y)) hy vh_p, hlook_p]
        simp [hp_none]
      | some v_p =>
        have hp_some : Ω.lookup h_p = some v_p := by
          rw [hp_eq, State.lookup_append (h := .id (.var y)) hy vh_p, hlook_p]
        obtain ⟨v_y', hval_upd, _⟩ := Val.update_lookup_self v_y vh_p hlook_p v_x
        have hupd_some : Ω.update h_p v_x = some (Ω.set (.var y) v_y') := by
          rw [hp_eq, State.update_append (h := .id (.var y)) hy vh_p hval_upd]
          rfl
        right
        refine ⟨vh_p, v_x, v_y, v_p, v_y', hp_eq, rfl, rfl, hlook_p, hval_upd, ?_⟩
        simp [hp_some, hupd_some]

private def Val.treeSum (f : Val → Nat) : Val → Nat
  | .lit l => f (.lit l)
  | .bot τ => f (.bot τ)
  | .loanMut ℓ τ => f (.loanMut ℓ τ)
  | .borrowShr ℓ => f (.borrowShr ℓ)
  | .borrowRes ℓ => f (.borrowRes ℓ)
  | .sym σ τ => f (.sym σ τ)
  | .ignored τ => f (.ignored τ)
  | .left u _ | .right u _ => u.treeSum f
  | .borrowMut ℓ u => f (.borrowMut ℓ .unit) + u.treeSum f
  | .loanShr ℓ u => f (.loanShr ℓ .unit) + u.treeSum f
  | .pair u₀ u₁ => u₀.treeSum f + u₁.treeSum f

private theorem Val.treeSum_update_add (f : Val → Nat) {v v' v_p v_x : Val} {vh : ValHole}
    (hlook : v.lookup vh = some v_p)
    (hupd : v.update vh v_x = some v') :
    v'.treeSum f + v_p.treeSum f = v.treeSum f + v_x.treeSum f := by
  induction vh generalizing v_p v_x v' with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    omega
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      simpa [Val.treeSum] using ih hmatch hupd
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      simpa [Val.treeSum] using ih hmatch hupd
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega

private theorem Val.treeSum_borMut_eq (ℓ : Loan) (u : Val) :
    u.treeSum (fun | .borrowMut ℓ' _ => if ℓ == ℓ' then 1 else 0 | _ => 0) = u.countBorrowMut ℓ := by
  induction u <;> simp_all [Val.treeSum, Val.countBorrowMut]

private theorem Val.containsLoanMut_iff_treeSum_pos (ℓ : Loan) (u : Val) :
    u.containsLoanMut ℓ = Bool.true ↔
      1 ≤ u.treeSum (fun | .loanMut ℓ' _ => if ℓ == ℓ' then 1 else 0 | _ => 0) := by
  induction u with
  | loanMut ℓ' _ =>
    by_cases h : (ℓ == ℓ') = Bool.true <;> simp_all [Val.containsLoanMut, Val.treeSum]
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanMut, Val.treeSum]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsLoanMut, Val.treeSum] using ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoanMut, Val.treeSum, Bool.or_eq_true, ih₀, ih₁]
    omega

private theorem Val.containsLoanShr_iff_treeSum_pos (ℓ : Loan) (u : Val) :
    u.containsLoanShr ℓ = Bool.true ↔
      1 ≤ u.treeSum (fun | .loanShr ℓ' _ => if ℓ == ℓ' then 1 else 0 | _ => 0) := by
  induction u with
  | loanShr ℓ' _ ih =>
    simp only [Val.containsLoanShr, Val.treeSum, Bool.or_eq_true, ih]
    by_cases h : (ℓ == ℓ') = Bool.true <;> simp_all <;> omega
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanShr, Val.treeSum]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.containsLoanShr, Val.treeSum] using ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoanShr, Val.treeSum, Bool.or_eq_true, ih₀, ih₁]
    omega

private theorem Val.containsBorrowShrRes_iff_treeSum_pos (ℓ : Loan) (u : Val) :
    u.containsBorrowShrRes ℓ = Bool.true ↔
      1 ≤ u.treeSum (fun | .borrowShr ℓ' | .borrowRes ℓ' => if ℓ == ℓ' then 1 else 0 | _ => 0) := by
  induction u with
  | borrowShr ℓ' | borrowRes ℓ' =>
    by_cases h : (ℓ == ℓ') = Bool.true <;> simp_all [Val.containsBorrowShrRes, Val.treeSum]
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes, Val.treeSum]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsBorrowShrRes, Val.treeSum] using ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Val.treeSum, Bool.or_eq_true, ih₀, ih₁]
    omega

private theorem State.exists_env_swapVarHole_iff {Ω : State} {x y : Var} {h_p : Hole}
    (P : Val → Bool) (f : Val → Nat)
    (hPf : ∀ u, P u = Bool.true ↔ 1 ≤ u.treeSum f)
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y)) :
    (∃ id u, (Ω.swapVarHole x h_p) id = some u ∧ P u = Bool.true) ↔
    (∃ id u, Ω id = some u ∧ P u = Bool.true) := by
  rcases State.swapVarHole_cases_of_root_var (x := x) hroot_p with heq |
    ⟨vh_p, v_x, v_y, v_p, v_y', _, hx, hy, hlook_p, hupd_p, hswap_eq⟩
  · rw [heq]
  · rw [hswap_eq]
    have hsum := Val.treeSum_update_add f hlook_p hupd_p
    have hne_id : Ident.var x ≠ .var y := fun h => hne_xy (Ident.var.inj h)
    constructor
    · rintro ⟨id, u, hid, hPu⟩
      by_cases hix : id = .var x
      · subst hix
        rw [State.set_self] at hid; injection hid with hu; subst hu
        have hpos : 1 ≤ v_p.treeSum f := (hPf v_p).mp hPu
        have hor : 1 ≤ v_y.treeSum f ∨ 1 ≤ v_x.treeSum f := by omega
        rcases hor with hy_pos | hx_pos
        · exact ⟨.var y, v_y, hy, (hPf v_y).mpr hy_pos⟩
        · exact ⟨.var x, v_x, hx, (hPf v_x).mpr hx_pos⟩
      · rw [State.set_ne _ _ hix] at hid
        by_cases hiy : id = .var y
        · subst hiy
          rw [State.set_self] at hid; injection hid with hu; subst hu
          have hpos : 1 ≤ v_y'.treeSum f := (hPf v_y').mp hPu
          have hor : 1 ≤ v_y.treeSum f ∨ 1 ≤ v_x.treeSum f := by omega
          rcases hor with hy_pos | hx_pos
          · exact ⟨.var y, v_y, hy, (hPf v_y).mpr hy_pos⟩
          · exact ⟨.var x, v_x, hx, (hPf v_x).mpr hx_pos⟩
        · rw [State.set_ne _ _ hiy] at hid
          exact ⟨id, u, hid, hPu⟩
    · rintro ⟨id, u, hid, hPu⟩
      by_cases hix : id = .var x
      · subst hix
        rw [hx] at hid; injection hid with hu; subst hu
        have hpos : 1 ≤ v_x.treeSum f := (hPf v_x).mp hPu
        have hor : 1 ≤ v_p.treeSum f ∨ 1 ≤ v_y'.treeSum f := by omega
        rcases hor with hp_pos | hy'_pos
        · exact ⟨.var x, v_p, State.set_self _ _ _, (hPf v_p).mpr hp_pos⟩
        · exact ⟨.var y, v_y', by rw [State.set_ne _ _ hne_id.symm, State.set_self], (hPf v_y').mpr hy'_pos⟩
      · by_cases hiy : id = .var y
        · subst hiy
          rw [hy] at hid; injection hid with hu; subst hu
          have hpos : 1 ≤ v_y.treeSum f := (hPf v_y).mp hPu
          have hor : 1 ≤ v_p.treeSum f ∨ 1 ≤ v_y'.treeSum f := by omega
          rcases hor with hp_pos | hy'_pos
          · exact ⟨.var x, v_p, State.set_self _ _ _, (hPf v_p).mpr hp_pos⟩
          · exact ⟨.var y, v_y', by rw [State.set_ne _ _ hne_id.symm, State.set_self], (hPf v_y').mpr hy'_pos⟩
        · exact ⟨id, u, by rw [State.set_ne _ _ hix, State.set_ne _ _ hiy, hid], hPu⟩

private theorem State.containsBorrowShrRes_swapVarHole_iff {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) :
    (Ω.swapVarHole x h_p).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ :=
  or_congr_left (State.exists_env_swapVarHole_iff _ _ (Val.containsBorrowShrRes_iff_treeSum_pos ℓ) hne_xy hroot_p)

private theorem State.containsLoanShr_swapVarHole_iff {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) :
    (Ω.swapVarHole x h_p).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ :=
  or_congr_left (State.exists_env_swapVarHole_iff _ _ (Val.containsLoanShr_iff_treeSum_pos ℓ) hne_xy hroot_p)

private theorem State.containsLoanMut_swapVarHole_iff {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) :
    (Ω.swapVarHole x h_p).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ :=
  or_congr_left (State.exists_env_swapVarHole_iff _ _ (Val.containsLoanMut_iff_treeSum_pos ℓ) hne_xy hroot_p)

private theorem State.containsBorrowMut_swapVarHole_iff {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) :
    (Ω.swapVarHole x h_p).containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ :=
  or_congr_left (State.exists_env_swapVarHole_iff
    (fun u => u.containsBorrowMut ℓ)
    (fun | .borrowMut ℓ' _ => if ℓ == ℓ' then 1 else 0 | _ => 0)
    (fun u => by rw [Val.containsBorrowMut_iff_countBorrowMut_pos, Val.treeSum_borMut_eq])
    hne_xy hroot_p)

private theorem State.AtMostOneBorrowMut.swapVarHole {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y))
    (h : Ω.AtMostOneBorrowMut ℓ) :
    (Ω.swapVarHole x h_p).AtMostOneBorrowMut ℓ := by
  have henv_iff := State.exists_env_swapVarHole_iff (Ω := Ω)
    (fun u => u.containsBorrowMut ℓ)
    (fun | .borrowMut ℓ' _ => if ℓ == ℓ' then 1 else 0 | _ => 0)
    (fun u => by rw [Val.containsBorrowMut_iff_countBorrowMut_pos, Val.treeSum_borMut_eq])
    hne_xy hroot_p
  rcases State.swapVarHole_cases_of_root_var (x := x) hroot_p with heq |
    ⟨vh_p, v_x, v_y, v_p, v_y', _, hx, hy, hlook_p, hupd_p, hswap_eq⟩
  · rwa [heq]
  · rcases h with ⟨hcnt, hpair, habs, hcross⟩
    have hne_id : Ident.var x ≠ .var y := fun e => hne_xy (Ident.var.inj e)
    have hsum : v_y'.countBorrowMut ℓ + v_p.countBorrowMut ℓ =
        v_y.countBorrowMut ℓ + v_x.countBorrowMut ℓ := by
      have hs := Val.treeSum_update_add
        (fun | .borrowMut ℓ' _ => if ℓ == ℓ' then 1 else 0 | _ => 0) hlook_p hupd_p
      simpa only [Val.treeSum_borMut_eq] using hs
    have hxy_le : v_y.countBorrowMut ℓ + v_x.countBorrowMut ℓ ≤ 1 := by
      have hcy := hcnt (.var y) v_y hy
      have hcx := hcnt (.var x) v_x hx
      cases hb : v_y.containsBorrowMut ℓ
      · have hz := Val.countBorrowMut_eq_zero_of_containsBorrowMut_false hb
        omega
      · have hfx := hpair (.var y) (.var x) v_y v_x hne_id.symm hy hx hb
        have hz := Val.countBorrowMut_eq_zero_of_containsBorrowMut_false hfx
        omega
    have hy'p_le : v_y'.countBorrowMut ℓ + v_p.countBorrowMut ℓ ≤ 1 := by omega
    have hcases_lookup : ∀ id' u, ((Ω.set (.var y) v_y').set (.var x) v_p) id' = some u →
        (id' = .var x ∧ u = v_p) ∨ (id' = .var y ∧ u = v_y') ∨
        (id' ≠ .var x ∧ id' ≠ .var y ∧ Ω id' = some u) := by
      intro id' u hlook
      by_cases hix : id' = .var x
      · subst hix; rw [State.set_self] at hlook; exact Or.inl ⟨rfl, Option.some.inj hlook.symm⟩
      · rw [State.set_ne _ _ hix] at hlook
        by_cases hiy : id' = .var y
        · subst hiy; rw [State.set_self] at hlook; exact Or.inr (Or.inl ⟨rfl, Option.some.inj hlook.symm⟩)
        · rw [State.set_ne _ _ hiy] at hlook; exact Or.inr (Or.inr ⟨hix, hiy, hlook⟩)
    have hother_false : 1 ≤ v_y'.countBorrowMut ℓ + v_p.countBorrowMut ℓ →
        ∀ id' u, id' ≠ .var x → id' ≠ .var y → Ω id' = some u → u.containsBorrowMut ℓ = Bool.false := by
      intro hpos id' u hix hiy hid'
      have hor : 1 ≤ v_y.countBorrowMut ℓ ∨ 1 ≤ v_x.countBorrowMut ℓ := by omega
      rcases hor with hy_pos | hx_pos
      · exact hpair (.var y) id' v_y u hiy.symm hy hid' (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hy_pos)
      · exact hpair (.var x) id' v_x u hix.symm hx hid' (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hx_pos)
    have hnot_bor_of_zero : ∀ u : Val, u.countBorrowMut ℓ = 0 → u.containsBorrowMut ℓ = Bool.false := by
      intro u hz
      cases hb : u.containsBorrowMut ℓ
      · rfl
      · have hpos := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hb
        omega
    rw [hswap_eq]
    refine ⟨?_, ?_, habs, ?_⟩
    · intro id' u hlook
      rcases hcases_lookup id' u hlook with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hid'⟩
      · omega
      · omega
      · exact hcnt id' u hid'
    · intro id₁ id₂ v₁ v₂ hne₁₂ hlook₁ hlook₂ hb₁
      have hc₁ := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hb₁
      rcases hcases_lookup id₁ v₁ hlook₁ with ⟨rfl, hv₁⟩ | ⟨rfl, hv₁⟩ | ⟨hx₁, hy₁, hid₁⟩
      · rw [hv₁] at hc₁
        rcases hcases_lookup id₂ v₂ hlook₂ with ⟨rfl, _⟩ | ⟨_, hv₂⟩ | ⟨hx₂, hy₂, hid₂⟩
        · exact False.elim (hne₁₂ rfl)
        · rw [hv₂]; exact hnot_bor_of_zero v_y' (by omega)
        · exact hother_false (by omega) id₂ v₂ hx₂ hy₂ hid₂
      · rw [hv₁] at hc₁
        rcases hcases_lookup id₂ v₂ hlook₂ with ⟨_, hv₂⟩ | ⟨rfl, _⟩ | ⟨hx₂, hy₂, hid₂⟩
        · rw [hv₂]; exact hnot_bor_of_zero v_p (by omega)
        · exact False.elim (hne₁₂ rfl)
        · exact hother_false (by omega) id₂ v₂ hx₂ hy₂ hid₂
      · rcases hcases_lookup id₂ v₂ hlook₂ with ⟨_, hv₂⟩ | ⟨_, hv₂⟩ | ⟨_, _, hid₂⟩
        · rw [hv₂]
          apply hnot_bor_of_zero v_p
          by_cases hp : 1 ≤ v_p.countBorrowMut ℓ
          · have hbad := hother_false (by omega) id₁ v₁ hx₁ hy₁ hid₁
            rw [hb₁] at hbad; cases hbad
          · omega
        · rw [hv₂]
          apply hnot_bor_of_zero v_y'
          by_cases hy' : 1 ≤ v_y'.countBorrowMut ℓ
          · have hbad := hother_false (by omega) id₁ v₁ hx₁ hy₁ hid₁
            rw [hb₁] at hbad; cases hbad
          · omega
        · exact hpair id₁ id₂ v₁ v₂ hne₁₂ hid₁ hid₂ hb₁
    · rw [← hswap_eq]
      rintro ⟨henv', habs'⟩
      exact hcross ⟨henv_iff.mp henv', habs'⟩

private theorem State.ValidSubstLoan.swapVarHole {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y))
    (hvalid : Ω.ValidSubstLoan ℓ) :
    (Ω.swapVarHole x h_p).ValidSubstLoan ℓ := by
  rcases hvalid with ⟨hlm, hamo, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · exact Or.inl ⟨(State.containsLoanMut_swapVarHole_iff hne_xy hroot_p).mpr hlm,
      hamo.swapVarHole hne_xy hroot_p,
      mt (State.containsLoanShr_swapVarHole_iff hne_xy hroot_p).mp hnls,
      mt (State.containsBorrowShrRes_swapVarHole_iff hne_xy hroot_p).mp hnbr⟩
  · exact Or.inr ⟨(State.containsLoanShr_swapVarHole_iff hne_xy hroot_p).mpr hls,
      mt (State.containsLoanMut_swapVarHole_iff hne_xy hroot_p).mp hnlm,
      mt (State.containsBorrowMut_swapVarHole_iff hne_xy hroot_p).mp hnbm⟩

private theorem RewriteBorrowShr.swapVarHole {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    {x y : Var} {h_p : Hole} {v_x₂ v_p₂ : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hx₂ : Ω₂ (.var x) = some v_x₂)
    (hp₂ : Ω₂.lookup h_p = some v_p₂)
    (hsize₂ : v_x₂.sizeof = v_p₂.sizeof) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₁.swapVarHole x h_p) (Ω₂.swapVarHole x h_p) := by
  induction hrew generalizing v_x₂ v_p₂ with
  | refl => exact .refl _
  | @step Ω_b Ω_c h_b _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_xb, hx_b, href_x⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var x)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hx₂
    obtain ⟨v_pb, hp_b, href_p⟩ := State.lookup_refinesAtHole_of_update hnotShr_p
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hp₂
    have hsize_b : v_xb.sizeof = v_pb.sizeof := (href_x.1.trans hsize₂).trans href_p.1.symm
    have hnotStrict : h_b.IsPrefixOf h_p → h_b = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook_b hp_b (Or.inl (Val.isAtomic_borrowShr ℓ₀))
    have hlook_b' : (Ω_b.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_b) = some (.borrowShr ℓ₀) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict, hlook_b]
    have hupd_b' := State.update_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict hupd_b
    exact .step (ih hx_b hp_b hsize_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)

private theorem RewriteBorrowShrRes.swapVarHole {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    {x y : Var} {h_p : Hole} {v_x₂ v_p₂ : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hx₂ : Ω₂ (.var x) = some v_x₂)
    (hp₂ : Ω₂.lookup h_p = some v_p₂)
    (hsize₂ : v_x₂.sizeof = v_p₂.sizeof) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₁.swapVarHole x h_p) (Ω₂.swapVarHole x h_p) := by
  induction hrew generalizing v_x₂ v_p₂ with
  | refl => exact .refl _
  | @stepShr Ω_b Ω_c h_b _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_xb, hx_b, href_x⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var x)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hx₂
    obtain ⟨v_pb, hp_b, href_p⟩ := State.lookup_refinesAtHole_of_update hnotShr_p
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hp₂
    have hsize_b : v_xb.sizeof = v_pb.sizeof := (href_x.1.trans hsize₂).trans href_p.1.symm
    have hnotStrict : h_b.IsPrefixOf h_p → h_b = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook_b hp_b (Or.inl (Val.isAtomic_borrowShr ℓ₀))
    have hlook_b' : (Ω_b.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_b) = some (.borrowShr ℓ₀) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict, hlook_b]
    have hupd_b' := State.update_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict hupd_b
    exact .stepShr (ih hx_b hp_b hsize_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
  | @stepRes Ω_b Ω_c h_b _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_xb, hx_b, href_x⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var x)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hx₂
    obtain ⟨v_pb, hp_b, href_p⟩ := State.lookup_refinesAtHole_of_update hnotShr_p
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hp₂
    have hsize_b : v_xb.sizeof = v_pb.sizeof := (href_x.1.trans hsize₂).trans href_p.1.symm
    have hnotStrict : h_b.IsPrefixOf h_p → h_b = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook_b hp_b (Or.inl (Val.isAtomic_borrowRes ℓ₀))
    have hlook_b' : (Ω_b.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_b) = some (.borrowRes ℓ₀) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict, hlook_b]
    have hupd_b' := State.update_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict hupd_b
    exact .stepRes (ih hx_b hp_b hsize_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)

theorem StateRel.var_and_lookup_of_right {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {x y : Var} {h_p : Hole} {v_x_r v_p_r : Val}
    (hroot_p : h_p.root = .id (.var y))
    (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hx_r : Ω_r (.var x) = some v_x_r)
    (hp_r : Ω_r.lookup h_p = some v_p_r)
    (hsize_r : v_x_r.sizeof = v_p_r.sizeof) :
    ∃ v_x_l v_p_l,
      Ω_l (.var x) = some v_x_l ∧
      Ω_l.lookup h_p = some v_p_l ∧
      v_x_l.sizeof = v_p_l.sizeof ∧
      (v_x_r.canBeRval = Bool.true → v_x_l.canBeRval = Bool.true) := by
  obtain ⟨v_x_l, hx_l, href_x⟩ :=
    hrel.lookup_refinesAtHole (h := .id (.var x)) (x := x) rfl rfl hx_r
  obtain ⟨v_p_l, hp_l, href_p⟩ :=
    hrel.lookup_refinesAtHole hroot_p hnotShr_p hp_r
  exact ⟨v_x_l, v_p_l, hx_l, hp_l, (href_x.1.trans hsize_r).trans href_p.1.symm, href_x.2.2.2.2.2.2⟩

/-- `State.swapVarHole` preserves `StateRel` whenever `x ≠ y`, `h_p.root = .id (.var y)`,
    `h_p.insideSharedValue = Bool.false`, either `h_p.insideBorrowedValue = Bool.false` or
    `v_x_r.canBeRval = Bool.true`, and `.var x` and `h_p` hold equal-sized values in `Ω_r`. -/
theorem StateRel.swapVarHole {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {x y : Var} {h_p : Hole} {v_x_r v_p_r : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hbor_or_rval : h_p.insideBorrowedValue = Bool.false ∨ v_x_r.canBeRval = Bool.true)
    (hx_r : Ω_r (.var x) = some v_x_r)
    (hp_r : Ω_r.lookup h_p = some v_p_r)
    (hsize_r : v_x_r.sizeof = v_p_r.sizeof) :
    StateRel (Ω_l.swapVarHole x h_p) (Ω_r.swapVarHole x h_p) := by
  induction hrel generalizing v_x_r v_p_r with
  | refl Ω =>
    exact StateRel.refl (Ω.swapVarHole x h_p)
  | @trans Ω_a Ω_mid Ω_b h₁ h₂ ih₁ ih₂ =>
    obtain ⟨v_x_mid, v_p_mid, hx_mid, hp_mid, hsize_mid, hrval_mid⟩ :=
      h₂.var_and_lookup_of_right hroot_p hnotShr_p hx_r hp_r hsize_r
    exact StateRel.trans (ih₁ (hbor_or_rval.imp id hrval_mid) hx_mid hp_mid hsize_mid)
      (ih₂ hbor_or_rval hx_r hp_r hsize_r)
  | @toSymbolic Ω_l Ω_r h₀ v σ τ hlook hplain hfresh hupd hsize hty huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _⟩ :=
      (StateRel.toSymbolic hlook hplain hfresh hupd hsize hty huniq).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        (State.lookup_of_update hupd) hp_r (Or.inl (Val.isAtomic_sym σ τ))
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    exact StateRel.toSymbolic hlook' hplain (hfresh.swapVarHole x hroot_p) hupd' hsize hty
      (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
  | @moveValue Ω_l Ω₁ h₀ v u₀ τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _⟩ :=
      (StateRel.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hp₁ : Ω₁.lookup h_p = some v_p_r := by
      have hne_pu : h_p.root ≠ .id (.unnamed u₀) := by
        rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h)
      rw [← State.lookup_set_ne_root Ω₁ v hne_pu, hp_r]
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        (State.lookup_of_update hupd) hp₁ (Or.inl Val.isAtomic_bot)
    have hcond₀ : h_p.insideBorrowedValue = Bool.false ∨ ¬ (Hole.id (.var x)).IsPrefixOf h₀ := by
      rcases hbor_or_rval with hp | hrval
      · exact Or.inl hp
      · right
        intro hx₀
        obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hx₀
        have hx₁ : Ω₁.lookup (.id (.var x)) = some v_x_r := by
          have hne_xu : Ident.var x ≠ .unnamed u₀ := fun h => Ident.noConfusion h
          simpa [State.lookup, State.set_ne Ω₁ v hne_xu] using hx_r
        have hbot₁ : Ω₁.lookup ((Hole.id (.var x)).append vh) = some (.bot τ) :=
          State.lookup_of_update hupd
        rw [State.lookup_append hx₁ vh] at hbot₁
        have hbad := Val.canBeRval_of_lookup hrval hbot₁
        simp [Val.canBeRval] at hbad
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    have hfresh' : (Ω₁.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω₁ u₀, hfresh]
    rw [State.swapVarHole_set_unnamed x hroot_p Ω₁ u₀ v]
    exact StateRel.moveValue hlook' hnoOuter
      (Hole.insideBorrowedValue_swapVar_eq_false hnotInBor hcond₀)
      (by rw [Hole.insideAbs_swapVar x hroot_p, hnotInAbs])
      hupd' hfresh' hsize
  | @toAbs Ω_l u₀ v As hlook htoAbs hnodup hfresh =>
    have hlook' : (Ω_l.swapVarHole x h_p) (.unnamed u₀) = some v := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω_l u₀, hlook]
    rw [State.swapVarHole_pushAbsList, State.swapVarHole_erase_unnamed x hroot_p]
    exact StateRel.toAbs hlook' htoAbs hnodup (fun A hA => (hfresh A hA).swapVarHole x h_p)
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    rw [State.swapVarHole_pushAbs, State.swapVarHole_removeAbs, State.swapVarHole_removeAbs]
    refine StateRel.mergeAbs (by simpa using hA₀) (by simpa using hA₁) hne hmerge huniq₀ huniq₁ ?_ ?_ ?_
    · rw [← State.swapVarHole_removeAbs, ← State.swapVarHole_removeAbs]
      exact hfreshAbs.swapVarHole x h_p
    · intro ℓ h₁ h₂
      rw [← State.swapVarHole_removeAbs, ← State.swapVarHole_removeAbs]
      exact State.not_containsLoanShr_swapVarHole (hnoDupShr ℓ h₁ h₂) x hroot_p
    · intro ℓ h₁ h₂
      rw [← State.swapVarHole_removeAbs, ← State.swapVarHole_removeAbs]
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ h₁ h₂
      exact ⟨hf.swapVarHole x hroot_p, hc⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    rw [State.swapVarHole_removeAbs]
    exact StateRel.clearAbs (by simpa using hA) hempty huniq
  | @freshMutLoan Ω_l Ω₁ h₀ v ℓ τ u₀ hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _⟩ :=
      (StateRel.freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hp₁ : Ω₁.lookup h_p = some v_p_r := by
      have hne_pu : h_p.root ≠ .id (.unnamed u₀) := by
        rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h)
      rw [← State.lookup_set_ne_root Ω₁ (.borrowMut ℓ v) hne_pu, hp_r]
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        (State.lookup_of_update hupd) hp₁ (Or.inl (Val.isAtomic_loanMut ℓ))
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    have hfresh' : (Ω₁.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω₁ u₀, hfreshAnon]
    rw [State.swapVarHole_set_unnamed x hroot_p Ω₁ u₀ (.borrowMut ℓ v)]
    exact StateRel.freshMutLoan hlook' (hfreshLoan.swapVarHole x hroot_p) hupd' hfresh' hsize
      (by rw [Hole.insideSharedValue_swapVar x hnotShr_p, hnotInShr])
      (by rw [Hole.insideAbs_swapVar x hroot_p, hnotInAbs])
  | @freshSharedLoan Ω_l Ω_r h₀ v ℓ hlook hfreshLoan hupd hnotLoanShr huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _⟩ :=
      (StateRel.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        (State.lookup_of_update hupd) hp_r (Or.inr ⟨ℓ, v, rfl⟩)
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    exact StateRel.freshSharedLoan hlook' (hfreshLoan.swapVarHole x hroot_p) hupd' hnotLoanShr
      (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
  | @reborrowMutBorrow Ω_l Ω₁ h₀ ℓ₀ ℓ₁ v τ u₀ hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, hsize_l, _⟩ :=
      (StateRel.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hfresh' : (Ω₁.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω₁ u₀, hfreshAnon]
    rw [State.swapVarHole_set_unnamed x hroot_p Ω₁ u₀ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))]
    by_cases hstrict : h₀.IsPrefixOf h_p ∧ h₀ ≠ h_p
    · obtain ⟨v', hsize_v', hlook', hupd'⟩ :=
        State.reborrowMutBorrow_swapVarHole_of_strictPrefix
          hne_xy hroot_p hx_l hp_l hsize_l hlook hupd hstrict.1 hstrict.2
      exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.swapVarHole x hroot_p)
        hupd' hfresh' (hsize_v'.trans hsize) huniq
    · have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p := by
        intro hp₀
        by_cases hne₀ : h₀ = h_p
        · exact hne₀
        · exact False.elim (hstrict ⟨hp₀, hne₀⟩)
      have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some (.borrowMut ℓ₀ v) := by
        rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
      have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
      exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.swapVarHole x hroot_p)
        hupd' hfresh' hsize (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
  | @freshSharedBorrow Ω_l h₀ ℓ v u₀ hlook hfreshAnon =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _⟩ :=
      (StateRel.freshSharedBorrow hlook hfreshAnon).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hlook hp_l (Or.inr ⟨ℓ, v, rfl⟩)
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some (.loanShr ℓ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hfresh' : (Ω_l.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω_l u₀, hfreshAnon]
    rw [State.swapVarHole_set_unnamed x hroot_p Ω_l u₀ (.borrowShr ℓ)]
    exact StateRel.freshSharedBorrow hlook' hfresh'
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _⟩ :=
      (StateRel.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr
        hrew hnoMut hnodupInner huniqInner huniq).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hx₂ : Ω₂ (.var x) = some v_x_r := hx_r
    have hcongr : (Ω₂.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h_p =
        Ω₂.lookup h_p :=
      State.lookup_congr_of_root_id hroot_p rfl
    have hp₂ : Ω₂.lookup h_p = some v_p_r := hcongr.symm.trans hp_r
    have hnotStrict : h_loan.IsPrefixOf h_p → h_loan = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hlook hp_l (Or.inr ⟨ℓ₀, v, rfl⟩)
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_loan) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    rw [State.swapVarHole_pushAbs]
    refine StateRel.reborrowSharedLoan hlook'
      (hpart.mono_freshSym (fun _ hf => hf.swapVarHole x hroot_p))
      (hfreshLoan.swapVarHole x hroot_p)
      (hfreshAbs.swapVarHole x h_p)
      hupd'
      (State.not_containsLoanShr_swapVarHole hnoLoanShr x hroot_p)
      (hrew.swapVarHole hne_xy hroot_p hnotShr_p hx₂ hp₂ hsize_r)
      ?_ hnodupInner ?_
      (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
    · rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor'
        exact (hfn (mt (State.containsBorrowShrRes_swapVarHole_iff hne_xy hroot_p).mpr hnoBor')).swapVarHole x hroot_p
    · intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_sw := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd_c
      rw [hupd_c_sw] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨mt (State.containsLoanShr_swapVarHole_iff hne_xy hroot_p).mp h₁,
        mt (State.containsLoanMut_swapVarHole_iff hne_xy hroot_p).mp h₂,
        mt (State.containsBorrowMut_swapVarHole_iff hne_xy hroot_p).mp h₃⟩
  | @absEndSharedLoan Ω_l Ω_r h₀ ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _⟩ :=
      (StateRel.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hlook hp_l (Or.inr ⟨ℓ, v, rfl⟩)
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some (.loanShr ℓ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    exact StateRel.absEndSharedLoan
      (by rw [Hole.insideAbs_swapVar x hroot_p, hinAbs])
      hlook' (State.not_containsBorrowShrRes_swapVarHole hnoBor x hroot_p) hupd'
      (hfreshLoan.swapVarHole x hroot_p)
      (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals hloan huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _⟩ :=
      (StateRel.absEndDupSharedBorrow hA hvals hloan huniq).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hnotStrict : h_l.IsPrefixOf h_p → h_l = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hlook_l hp_l (Or.inr ⟨ℓ, v_l, rfl⟩)
    have hlook_l' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_l) = some (.loanShr ℓ v_l) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook_l]
    rw [State.swapVarHole_updateAbsVals]
    exact StateRel.absEndDupSharedBorrow (by simpa using hA) hvals ⟨_, v_l, hlook_l'⟩ huniq
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _⟩ :=
      (StateRel.reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew
        hnodupInner huniqInner huniq).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hx₂ : Ω₂ (.var x) = some v_x_r := hx_r
    have hcongr : (Ω₂.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).lookup h_p =
        Ω₂.lookup h_p :=
      State.lookup_congr_of_root_id hroot_p rfl
    have hp₂ : Ω₂.lookup h_p = some v_p_r := hcongr.symm.trans hp_r
    have hnotStrict_loan : h_loan.IsPrefixOf h_p → h_loan = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hloan hp_l (Or.inr ⟨ℓ₀, v, rfl⟩)
    have hloan' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_loan) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_loan, hloan]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_loan hupd
    rw [State.swapVarHole_pushAbs]
    refine StateRel.reborrowSharedBorrow hloan'
      (hpart.mono_freshSym (fun _ hf => hf.swapVarHole x hroot_p))
      (hfreshLoan.swapVarHole x hroot_p)
      (hfreshAbs.swapVarHole x h_p)
      hupd'
      (hrew.swapVarHole hne_xy hroot_p hnotShr_p hx₂ hp₂ hsize_r)
      hnodupInner ?_
      (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    have hupd_c_sw := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_loan hupd_c
    rw [hupd_c_sw] at hupd_c'
    injection hupd_c' with hEq
    subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨mt (State.containsLoanShr_swapVarHole_iff hne_xy hroot_p).mp h₁,
      mt (State.containsLoanMut_swapVarHole_iff hne_xy hroot_p).mp h₂,
      mt (State.containsBorrowMut_swapVarHole_iff hne_xy hroot_p).mp h₃⟩
  | @splitSharedLoan Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ v hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _⟩ :=
      (StateRel.splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h_loan.IsPrefixOf h_p → h_loan = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hlook hp_l (Or.inr ⟨ℓ₀, v, rfl⟩)
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_loan) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    refine StateRel.splitSharedLoan
      (by rw [Hole.insideSharedValue_swapVar x hnotShr_p, hinShr])
      hlook'
      (hfreshLoan.swapVarHole x hroot_p)
      hupd' hnoInner ?_
      (hrew.swapVarHole hne_xy hroot_p hnotShr_p hx_r hp_r hsize_r)
      (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
    intro Ω_c' hupd_c'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
    have hupd_c_sw := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd_c
    rw [hupd_c_sw] at hupd_c'
    injection hupd_c' with hEq
    subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := hnoOuter Ω_c hupd_c
    exact ⟨mt (State.containsLoanShr_swapVarHole_iff hne_xy hroot_p).mp h₁,
      mt (State.containsLoanMut_swapVarHole_iff hne_xy hroot_p).mp h₂,
      mt (State.containsBorrowMut_swapVarHole_iff hne_xy hroot_p).mp h₃⟩
  | @absClearValue Ω_l A v pre suf hA hplain hvals huniq =>
    rw [State.swapVarHole_updateAbsVals]
    exact StateRel.absClearValue (by simpa using hA) hplain hvals huniq
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    rw [State.swapVarHole_updateAbsVals]
    exact StateRel.absDeconstructPair (by simpa using hA) hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals hplain huniq =>
    rw [State.swapVarHole_updateAbsVals]
    exact StateRel.absDeconstructSum (by simpa using hA) hw hvals hplain huniq
  | @anonValue Ω_l u₀ v hfreshAnon hclear =>
    have hfresh' : (Ω_l.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω_l u₀, hfreshAnon]
    rw [State.swapVarHole_set_unnamed x hroot_p Ω_l u₀ v]
    exact StateRel.anonValue hfresh' hclear
  | @absPerm Ω_l A vals' hA hperm huniq =>
    rw [State.swapVarHole_updateAbsVals]
    exact StateRel.absPerm (by simpa using hA) hperm huniq
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    rw [State.swapVarHole_substLoan x hroot_p]
    exact StateRel.substLoan (hfresh.swapVarHole x hroot_p) (hvalid.swapVarHole hne_xy hroot_p)

theorem State.set_erase_self_of_some {Ω : State} {id : Ident} {v : Val}
    (h : Ω id = some v) :
    (Ω.erase id).set id v = Ω := by
  apply State.ext
  · intro id'
    simp only [State.set_apply, State.erase_apply]
    by_cases heq : id' == id
    · have e := eq_of_beq heq; subst e; simp [h]
    · simp [heq]
  · rfl

/-- Core helper for `AssignSwapVar.preserves_rel`, `AssignWrite.preserves_rel`, and `PopReturn.preserves_rel`:
    given `StateRel Ω_in_l Ω_in_r` where `Ω_in_r = Ω₁_r.set (.var x) v_r` with `Ω₁_r (.var x) = none`,
    `ResolvePlace Ω₁_r .mut p h`, `Ω₁_r.lookup h = some v_p_r`, `v_p_r.canOverwriteInAssign = true`,
    and `Ω₁_r.update h v_r = some Ω₂_r`, constructs the corresponding `v_p_l` and `Ω₂_l` for
    `Ω₁_l := Ω_in_l.erase (.var x)` such that `StateRel (Ω₂_l.set (.var x) v_p_l) (Ω₂_r.set (.var x) v_p_r)`. -/
theorem AssignSwapVar.preserves_rel_aux {Ω_in_l Ω₁_r Ω₂_r : State} {x : Var} {p : Place} {h : Hole}
    {v_r v_p_r : Val}
    (hrel : StateRel Ω_in_l (Ω₁_r.set (.var x) v_r))
    (hx_r : Ω₁_r (.var x) = none)
    (hres_r : ResolvePlace Ω₁_r .mut p h)
    (hlook_r : Ω₁_r.lookup h = some v_p_r)
    (hoverwrite_r : v_p_r.canOverwriteInAssign = Bool.true)
    (hupd_r : Ω₁_r.update h v_r = some Ω₂_r)
    (hsize_p_r : v_p_r.sizeof = p.ty.sizeof)
    (hsize_v_r : v_r.sizeof = p.ty.sizeof)
    (hbor_or_rval : h.insideBorrowedValue = Bool.false ∨ v_r.canBeRval = Bool.true) :
    ∃ v_l v_p_l Ω₂_l,
      Ω_in_l (.var x) = some v_l ∧
      Ω_in_l = (Ω_in_l.erase (.var x)).set (.var x) v_l ∧
      (Ω_in_l.erase (.var x)) (.var x) = none ∧
      ResolvePlace (Ω_in_l.erase (.var x)) .mut p h ∧
      (Ω_in_l.erase (.var x)).lookup h = some v_p_l ∧
      v_p_l.canOverwriteInAssign = Bool.true ∧
      (Ω_in_l.erase (.var x)).update h v_l = some Ω₂_l ∧
      Ω₂_l (.var x) = none ∧
      Ω₂_r (.var x) = none ∧
      v_p_l.sizeof = p.ty.sizeof ∧
      v_l.sizeof = p.ty.sizeof ∧
      v_p_r.hasOuterLoan = Bool.false ∧
      StateRel (Ω₂_l.set (.var x) v_p_l) (Ω₂_r.set (.var x) v_p_r) := by
  have hk : (Cap.mut : Cap) ≠ .imm := by decide
  obtain ⟨hroot_p, _, hnotShr_p, _, _⟩ := ResolvePlace.root_and_flags_of_ne_imm hres_r hk
  have hne_xp : x ≠ p.rootVar := by
    intro heq
    subst heq
    obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook_r
    rw [hroot_p] at hv₀
    simp [Hole.ofRoot, State.lookup, hx_r] at hv₀
  have hne_id_xp : Ident.var x ≠ .var p.rootVar := fun h => hne_xp (Ident.var.inj h)
  have hne_root_xp : h.root ≠ .id (.var x) := by
    rw [hroot_p]; intro h; exact hne_xp (Ident.var.inj (HoleRoot.id.inj h)).symm
  have hx_in_r : (Ω₁_r.set (.var x) v_r) (.var x) = some v_r :=
    State.set_self Ω₁_r (.var x) v_r
  have hp_in_r : (Ω₁_r.set (.var x) v_r).lookup h = some v_p_r := by
    rw [State.lookup_set_ne_root Ω₁_r v_r hne_root_xp, hlook_r]
  have hres_in_r : ResolvePlace (Ω₁_r.set (.var x) v_r) .mut p h :=
    (ResolvePlace.of_set_ne_rootVar hne_id_xp v_r hk).mpr hres_r
  have hres_in_l : ResolvePlace Ω_in_l .mut p h :=
    ResolvePlace.of_stateRel_ne_imm hrel hk hres_in_r
  have hres_l : ResolvePlace (Ω_in_l.erase (.var x)) .mut p h :=
    (ResolvePlace.of_erase_ne_rootVar hne_id_xp hk).mpr hres_in_l
  obtain ⟨v_l, hx_in_l, href_v⟩ :=
    hrel.lookup_refinesAtHole (h := .id (.var x)) (x := x) rfl rfl hx_in_r
  obtain ⟨v_p_l, hp_in_l, href_p⟩ :=
    hrel.lookup_refinesAtHole hroot_p hnotShr_p hp_in_r
  have hlook_l : (Ω_in_l.erase (.var x)).lookup h = some v_p_l := by
    rw [State.lookup_erase_ne_root Ω_in_l hne_root_xp, hp_in_l]
  have hnoOuter_r : v_p_r.hasOuterLoan = Bool.false := by
    simpa [Val.canOverwriteInAssign] using hoverwrite_r
  have hnoOuter_l : v_p_l.hasOuterLoan = Bool.false := href_p.2.1 hnoOuter_r
  have hoverwrite_l : v_p_l.canOverwriteInAssign = Bool.true := by
    simpa [Val.canOverwriteInAssign] using hnoOuter_l
  have hsize_p_l : v_p_l.sizeof = p.ty.sizeof := href_p.1.trans hsize_p_r
  have hsize_v_l : v_l.sizeof = p.ty.sizeof := href_v.1.trans hsize_v_r
  obtain ⟨Ω₂_l, hupd_l, _⟩ := State.update_lookup_self hlook_l v_l
  have hx₂_l : Ω₂_l (.var x) = none := by
    rw [State.update_apply_ne_root hupd_l hne_root_xp, State.erase_self]
  have hx₂_r : Ω₂_r (.var x) = none := by
    rw [State.update_apply_ne_root hupd_r hne_root_xp, hx_r]
  have hupd_in_r : (Ω₁_r.set (.var x) v_r).update h v_r = some (Ω₂_r.set (.var x) v_r) := by
    rw [State.update_set_ne_root Ω₁_r v_r v_r hne_root_xp, hupd_r]; rfl
  have hswap_r : (Ω₁_r.set (.var x) v_r).swapVarHole x h = Ω₂_r.set (.var x) v_p_r := by
    rw [State.swapVarHole_eq_of_update hroot_p hx_in_r hp_in_r hupd_in_r, State.set_set_self]
  have hupd_in_l : Ω_in_l.update h v_l = some (Ω₂_l.set (.var x) v_l) := by
    have heq_in_l := (State.set_erase_self_of_some hx_in_l).symm
    conv => lhs; rw [heq_in_l]
    rw [State.update_set_ne_root (Ω_in_l.erase (.var x)) v_l v_l hne_root_xp, hupd_l]
    rfl
  have hswap_l : Ω_in_l.swapVarHole x h = Ω₂_l.set (.var x) v_p_l := by
    rw [State.swapVarHole_eq_of_update hroot_p hx_in_l hp_in_l hupd_in_l, State.set_set_self]
  have hrel_swap :=
    hrel.swapVarHole hne_xp hroot_p hnotShr_p hbor_or_rval hx_in_r hp_in_r (hsize_v_r.trans hsize_p_r.symm)
  rw [hswap_l, hswap_r] at hrel_swap
  exact ⟨v_l, v_p_l, Ω₂_l, hx_in_l, (State.set_erase_self_of_some hx_in_l).symm,
    State.erase_self Ω_in_l (.var x), hres_l, hlook_l, hoverwrite_l, hupd_l,
    hx₂_l, hx₂_r, hsize_p_l, hsize_v_l, hnoOuter_r, hrel_swap⟩

/-- `AssignSwapVar` preserves `StateRel` (key step of Lemma C.2 of arXiv:2404.02680). -/
theorem AssignSwapVar.preserves_rel {x : Var} {p : Place} {Ω_in_l Ω_in_r Ω₃_r : State}
    (hrel : StateRel Ω_in_l Ω_in_r)
    (hswap : AssignSwapVar x p Ω_in_r Ω₃_r)
    (hrval : ∀ v_r, Ω_in_r (.var x) = some v_r → v_r.canBeRval = Bool.true) :
    ∃ Ω₃_l, AssignSwapVar x p Ω_in_l Ω₃_l ∧ StateRel Ω₃_l Ω₃_r := by
  rcases hswap with ⟨v_r, Ω₁_r, h, v_p_r, Ω₂_r, rfl, hx_r, hres_r, hlook_r, hoverwrite_r, hupd_r, rfl, hsize_p_r, hsize_v_r⟩
  have hrval_v : v_r.canBeRval = Bool.true := hrval v_r (State.set_self Ω₁_r (.var x) v_r)
  obtain ⟨v_l, v_p_l, Ω₂_l, _, heq_in_l, hx₁_l, hres_l, hlook_l, hoverwrite_l, hupd_l, _, _, hsize_p_l, hsize_v_l, _, hrel_out⟩ :=
    AssignSwapVar.preserves_rel_aux hrel hx_r hres_r hlook_r hoverwrite_r hupd_r hsize_p_r hsize_v_r (Or.inr hrval_v)
  exact ⟨Ω₂_l.set (.var x) v_p_l,
    ⟨v_l, Ω_in_l.erase (.var x), h, v_p_l, Ω₂_l, heq_in_l, hx₁_l, hres_l, hlook_l, hoverwrite_l, hupd_l, rfl, hsize_p_l, hsize_v_l⟩,
    hrel_out⟩

/-- **Lemma C.2 (`AssignWrite.preserves_rel`, arXiv:2404.02680)**:
    If `(v_l, Ω₁_l) ≤ (v_r, Ω₁_r)` (`ValStateRel v_l Ω₁_l v_r Ω₁_r`) and `AssignWrite Ω₁_r p v_r Ω₃_r`
    with `v_r.canBeRval = Bool.true`,
    then there exists `Ω₃_l` such that `AssignWrite Ω₁_l p v_l Ω₃_l` and `StateRel Ω₃_l Ω₃_r`. -/
theorem AssignWrite.preserves_rel {Ω₁_l Ω₁_r Ω₃_r : State} {p : Place} {v_l v_r : Val}
    (hval : ValStateRel v_l Ω₁_l v_r Ω₁_r)
    (hwrite : AssignWrite Ω₁_r p v_r Ω₃_r)
    (hrval : v_r.canBeRval = Bool.true := by decide) :
    ∃ Ω₃_l, AssignWrite Ω₁_l p v_l Ω₃_l ∧ StateRel Ω₃_l Ω₃_r := by
  rcases hwrite with ⟨h, v_p_r, Ω₂_r, u_r, hres_r, hlook_r, hoverwrite_r, hupd_r, hfresh_r, rfl, hsize_p_r, hsize_v_r⟩
  obtain ⟨x, _, hx_l, hx_r⟩ := State.exists_fresh_var_ne Ω₁_l Ω₁_r p.rootVar
  have hrel_in : StateRel (Ω₁_l.set (.var x) v_l) (Ω₁_r.set (.var x) v_r) := hval x hx_l hx_r
  obtain ⟨v_l', v_p_l, Ω₂_l, hx_in_l, _, _, hres_l, hlook_l, hoverwrite_l, hupd_l, hx₂_l, hx₂_r, hsize_p_l, hsize_v_l, hnoOuter_r, hrel_swap⟩ :=
    AssignSwapVar.preserves_rel_aux hrel_in hx_r hres_r hlook_r hoverwrite_r hupd_r hsize_p_r hsize_v_r (Or.inr hrval)
  have hv_eq : v_l' = v_l := by
    rw [State.set_self] at hx_in_l
    exact Option.some.inj hx_in_l.symm
  subst hv_eq
  rw [State.erase_set_of_none hx_l] at hres_l hlook_l hupd_l
  obtain ⟨u_l, hu_l, hu_r, hrel_u⟩ :=
    StateRel.exists_unnamed_of_set_var hx₂_l hx₂_r hrel_swap
  have hrel_final : StateRel (Ω₂_l.set (.unnamed u_l) v_p_l) (Ω₂_r.set (.unnamed u_r) v_p_r) :=
    StateRel.trans hrel_u (StateRel.rename_unnamed hu_r hfresh_r hnoOuter_r)
  exact ⟨Ω₂_l.set (.unnamed u_l) v_p_l,
    ⟨h, v_p_l, Ω₂_l, u_l, hres_l, hlook_l, hoverwrite_l, hupd_l, hu_l, rfl, hsize_p_l, hsize_v_l⟩,
    hrel_final⟩

/-- `PopReturn` preserves `StateRel` in `.llbcPlus`. -/
theorem PopReturn.preserves_rel {Ω₀_l Ω₀_r Ω'_r : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hrel : StateRel Ω₀_l Ω₀_r)
    (hpop : PopReturn .llbcPlus Ω₀_r retVar retTy dest Ω'_r) :
    ∃ Ω'_l, PopReturn .llbcPlus Ω₀_l retVar retTy dest Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  cases hpop with
  | mk hmove_r hres_r hlook_r hoverwrite_r hupd_r hfresh_r hsize_p_r hsize_v_r =>
    rename_i Ω₁_r Ω₂_r h v_ret_r v_p_r u_r
    cases hmove_r with
    | move hres_ret_r hlook_ret_r hvalid_ret_r hupd_ret_r hsize_ret_r =>
      cases hres_ret_r with
      | base hdom_ret_r =>
        simp only [State.lookup] at hlook_ret_r
        simp only [State.update, Option.some.injEq] at hupd_ret_r
        subst hupd_ret_r
        rw [State.erase_set_self] at hres_r hlook_r hupd_r
        have heq_r : Ω₀_r = (Ω₀_r.erase (.var retVar)).set (.var retVar) v_ret_r :=
          (State.set_erase_self_of_some hlook_ret_r).symm
        have hrel_r : StateRel Ω₀_l ((Ω₀_r.erase (.var retVar)).set (.var retVar) v_ret_r) :=
          heq_r ▸ hrel
        obtain ⟨v_ret_l, v_p_l, Ω₂_l, hx_l, _, _, hres_l, hlook_l, hoverwrite_l, hupd_l, hx₂_l, hx₂_r, hsize_p_l, hsize_v_l, hnoOuter_r, hrel_swap⟩ :=
          AssignSwapVar.preserves_rel_aux hrel_r (State.erase_self Ω₀_r (.var retVar))
            hres_r hlook_r hoverwrite_r hupd_r hsize_p_r hsize_v_r
            (Or.inr (Val.canBeRval_of_canTakeMutBor hvalid_ret_r))
        obtain ⟨v_ret_l', hx_l', href_ret⟩ :=
          hrel.lookup_refinesAtHole (h := .id (.var retVar)) (x := retVar) rfl rfl hlook_ret_r
        simp only [State.lookup] at hx_l'
        rw [hx_l] at hx_l'
        injection hx_l' with hv_eq
        subst hv_eq
        have hvalid_ret_l : v_ret_l.canMove = Bool.true := href_ret.2.2.1 hvalid_ret_r
        have hsize_ret_l : v_ret_l.sizeof = retTy.sizeof := href_ret.1.trans hsize_ret_r
        have hdom_ret_l : Ω₀_l.inDom retVar := by simp [State.inDom, hx_l]
        have hmove_l : EvalOp .llbcPlus Ω₀_l (.move (.var retVar retTy)) v_ret_l
            (Ω₀_l.set (.var retVar) (.bot retTy)) :=
          EvalOp.move (ResolvePlace.base hdom_ret_l) hx_l hvalid_ret_l rfl hsize_ret_l
        rw [← State.erase_set_self Ω₀_l (.var retVar) (.bot retTy)] at hres_l hlook_l hupd_l
        obtain ⟨u_l, hu_l, hu_r, hrel_u⟩ :=
          StateRel.exists_unnamed_of_set_var hx₂_l hx₂_r hrel_swap
        have hrel_final : StateRel (Ω₂_l.set (.unnamed u_l) v_p_l) (Ω₂_r.set (.unnamed u_r) v_p_r) :=
          StateRel.trans hrel_u (StateRel.rename_unnamed hu_r hfresh_r hnoOuter_r)
        exact ⟨Ω₂_l.set (.unnamed u_l) v_p_l,
          PopReturn.mk hmove_l hres_l hlook_l hoverwrite_l hupd_l hu_l hsize_p_l hsize_v_l,
          hrel_final⟩

/-! ## Section 3: `ValStateRel` Combinators, `ReadPlace` / `CopyVal`, and `EvalOp` Preservation (Lemma C.1a) -/

/-- Replace every leaf of `v` with an anonymous-clearable value of the exact same `sizeof`. -/
def Val.toClearable : Val → Val
  | .lit _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ => .lit .unit
  | .bot τ | .loanMut _ τ | .sym _ τ | .ignored τ => .bot τ
  | .pair v₀ v₁ => .pair v₀.toClearable v₁.toClearable
  | .left v τ₁ => .left v.toClearable τ₁
  | .right v τ₀ => .right v.toClearable τ₀
  | .loanShr _ v => v.toClearable

@[simp]
theorem Val.sizeof_toClearable (v : Val) : v.toClearable.sizeof = v.sizeof := by
  induction v <;> simp_all [Val.toClearable, Val.sizeof]

@[simp]
theorem Val.isAnonClearable_toClearable (v : Val) :
    v.toClearable.isAnonClearable = Bool.true := by
  induction v <;> simp_all [Val.toClearable, Val.isAnonClearable]

theorem Val.hasNoLoansOrBorrows_of_isAnonClearable {v : Val}
    (h : v.isAnonClearable = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp only [Val.isAnonClearable] at h
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at h
    simp only [Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2, Bool.and_self]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | sym _ _ =>
    simp [Val.isAnonClearable] at h

/-- Erasing a freshly bound variable `x` holding an `isAnonClearable` value `v` preserves `StateRel`. -/
theorem StateRel.of_set_var_isAnonClearable {Ω_l Ω_r : State} {x : Var} {v : Val}
    (hx_l : Ω_l (.var x) = none) (hx_r : Ω_r (.var x) = none)
    (hclear : v.isAnonClearable = Bool.true)
    (hrel : StateRel (Ω_l.set (.var x) v) (Ω_r.set (.var x) v)) :
    StateRel Ω_l Ω_r := by
  obtain ⟨u, hu_l, hu_r, hrel_u⟩ := StateRel.exists_unnamed_of_set_var hx_l hx_r hrel
  have h₁ : StateRel Ω_l (Ω_l.set (.unnamed u) v) :=
    StateRel.anonValue hu_l hclear
  have h₂ : StateRel (Ω_r.set (.unnamed u) v) Ω_r := by
    have hstep := StateRel.toAbs (State.set_self Ω_r (.unnamed u) v)
      (ToAbs.empty (Val.hasNoLoansOrBorrows_of_isAnonClearable hclear)) (by simp) (by simp)
    simpa [State.erase_set_of_none hu_r, State.pushAbsList] using hstep
  exact StateRel.trans h₁ (StateRel.trans hrel_u h₂)

/-- Erasing a freshly bound variable `x` holding an `isAnonClearable` value `v_l` on the left
    and a `hasNoLoansOrBorrows` value `v_r` on the right preserves `StateRel`. -/
theorem StateRel.of_set_var_clearable_noLoans {Ω_l Ω_r : State} {x : Var} {v_l v_r : Val}
    (hx_l : Ω_l (.var x) = none) (hx_r : Ω_r (.var x) = none)
    (hclear_l : v_l.isAnonClearable = Bool.true)
    (hnoLoans_r : v_r.hasNoLoansOrBorrows = Bool.true)
    (hrel : StateRel (Ω_l.set (.var x) v_l) (Ω_r.set (.var x) v_r)) :
    StateRel Ω_l Ω_r := by
  obtain ⟨u, hu_l, hu_r, hrel_u⟩ := StateRel.exists_unnamed_of_set_var hx_l hx_r hrel
  have h₁ : StateRel Ω_l (Ω_l.set (.unnamed u) v_l) :=
    StateRel.anonValue hu_l hclear_l
  have h₂ : StateRel (Ω_r.set (.unnamed u) v_r) Ω_r := by
    have hstep := StateRel.toAbs (State.set_self Ω_r (.unnamed u) v_r)
      (ToAbs.empty hnoLoans_r) (by simp) (by simp)
    simpa [State.erase_set_of_none hu_r, State.pushAbsList] using hstep
  exact StateRel.trans h₁ (StateRel.trans hrel_u h₂)

theorem Val.eq_int_or_sym_of_isPlainVal_int {v : Val}
    (hplain : v.isPlainVal = Bool.true)
    (hty : v.ty = .int) :
    (∃ n : Int, v = .int n) ∨ (∃ σ : SymId, v = .sym σ .int) := by
  cases v with
  | lit l =>
    cases l with
    | int n => exact Or.inl ⟨n, rfl⟩
    | bool b => simp [Val.ty] at hty
    | unit => simp [Val.ty] at hty
  | sym σ τ =>
    simp only [Val.ty] at hty
    subst hty
    exact Or.inr ⟨σ, rfl⟩
  | left _ _ | right _ _ | pair _ _ =>
    simp [Val.ty] at hty
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

theorem Val.eq_bool_or_sym_of_isPlainVal_bool {v : Val}
    (hplain : v.isPlainVal = Bool.true)
    (hty : v.ty = .bool) :
    (∃ b : Bool, v = .lit (.bool b)) ∨ (∃ σ : SymId, v = .sym σ .bool) := by
  cases v with
  | lit l =>
    cases l with
    | int n => simp [Val.ty] at hty
    | bool b => exact Or.inl ⟨b, rfl⟩
    | unit => simp [Val.ty] at hty
  | sym σ τ =>
    simp only [Val.ty] at hty
    subst hty
    exact Or.inr ⟨σ, rfl⟩
  | left _ _ | right _ _ | pair _ _ =>
    simp [Val.ty] at hty
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

theorem ValStateRel.toSymbolic {Ω_l Ω_r : State} {v : Val} {σ : SymId} {τ : Ty}
    (hrel : StateRel Ω_l Ω_r)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_r.FreshSym σ)
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (hclear : v.isAnonClearable = Bool.true) :
    ValStateRel v Ω_l (.sym σ τ) Ω_r := by
  intro x hx_l hx_r
  have hrel_set : StateRel (Ω_l.set (.var x) v) (Ω_r.set (.var x) v) :=
    hrel.set_var_of_isAnonClearable hx_l hclear
  have hfresh_set : (Ω_r.set (.var x) v).FreshSym σ :=
    State.FreshSym.set_of_isAnonClearable hfresh (.var x) hclear
  have hlook : (Ω_r.set (.var x) v).lookup (.id (.var x)) = some v := by
    simp [State.lookup]
  have hupd : (Ω_r.set (.var x) v).update (.id (.var x)) (.sym σ τ) =
      some (Ω_r.set (.var x) (.sym σ τ)) := by
    simp [State.update, State.set_set_self]
  have hstep : StateRel (Ω_r.set (.var x) v) (Ω_r.set (.var x) (.sym σ τ)) :=
    StateRel.toSymbolic hlook hplain hfresh_set hupd hsize hty
  exact StateRel.trans hrel_set hstep

/-- Extract `Val.RefinesAtHole v_l v_r` from `ValStateRel v_l Ω_l v_r Ω_r`. -/
theorem ValStateRel.refinesAtHole {v_l v_r : Val} {Ω_l Ω_r : State}
    (hval : ValStateRel v_l Ω_l v_r Ω_r) :
    Val.RefinesAtHole v_l v_r := by
  obtain ⟨x, _, hx_l, hx_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r ""
  have hrel := hval x hx_l hx_r
  have hlook_r : (Ω_r.set (.var x) v_r).lookup (.id (.var x)) = some v_r := by
    simp [State.lookup]
  obtain ⟨v_l', hlook_l, href⟩ :=
    hrel.lookup_refinesAtHole (h := .id (.var x)) (x := x) rfl rfl hlook_r
  simp only [State.lookup, State.set_self, Option.some.injEq] at hlook_l
  subst hlook_l
  exact href

theorem ValStateRel.sizeof_eq {v_l v_r : Val} {Ω_l Ω_r : State}
    (hval : ValStateRel v_l Ω_l v_r Ω_r) :
    v_l.sizeof = v_r.sizeof :=
  hval.refinesAtHole.1

/-- Inversion for literal values under `ValStateRel`:
    if `ValStateRel v_l Ω_l (.lit l) Ω_r`, then `v_l = .lit l` and `StateRel Ω_l Ω_r`. -/
theorem ValStateRel.lit_inv {v_l : Val} {l : Lit} {Ω_l Ω_r : State}
    (hval : ValStateRel v_l Ω_l (.lit l) Ω_r) :
    v_l = .lit l ∧ StateRel Ω_l Ω_r := by
  have hv_eq : v_l = .lit l := hval.refinesAtHole.2.2.2.2.1 l rfl
  subst hv_eq
  obtain ⟨x, _, hx_l, hx_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r ""
  exact ⟨rfl, StateRel.of_set_var_isAnonClearable hx_l hx_r rfl (hval x hx_l hx_r)⟩

/-- `ValStateRel` is preserved under `Val.left · τ₁`. -/
theorem ValStateRel.sumLeft {v_l v_r : Val} {Ω_l Ω_r : State} (τ₁ : Ty)
    (hval : ValStateRel v_l Ω_l v_r Ω_r) :
    ValStateRel (.left v_l τ₁) Ω_l (.left v_r τ₁) Ω_r := by
  intro x hx_l hx_r
  obtain ⟨y, hne_yx, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r x
  have hrel_y : StateRel (Ω_l.set (.var y) v_l) (Ω_r.set (.var y) v_r) :=
    hval y hy_l hy_r
  let c := v_r.toClearable
  have hc_clear : (Val.left c τ₁).isAnonClearable = Bool.true := by
    simp [Val.isAnonClearable, c]
  have hx_y_l : (Ω_l.set (.var y) v_l) (.var x) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h).symm), hx_l]
  have hrel_xy : StateRel
      ((Ω_l.set (.var y) v_l).set (.var x) (.left c τ₁))
      ((Ω_r.set (.var y) v_r).set (.var x) (.left c τ₁)) :=
    hrel_y.set_var_of_isAnonClearable hx_y_l hc_clear
  let h_p : Hole := .step (.id (.var x)) .left
  have hy_in_r : ((Ω_r.set (.var y) v_r).set (.var x) (.left c τ₁)) (.var y) = some v_r := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_r : ((Ω_r.set (.var y) v_r).set (.var x) (.left c τ₁)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hy_in_l : ((Ω_l.set (.var y) v_l).set (.var x) (.left c τ₁)) (.var y) = some v_l := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_l : ((Ω_l.set (.var y) v_l).set (.var x) (.left c τ₁)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hupd_l : ((Ω_l.set (.var y) v_l).set (.var x) (.left c τ₁)).update h_p v_l =
      some ((Ω_l.set (.var y) v_l).set (.var x) (.left v_l τ₁)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hupd_r : ((Ω_r.set (.var y) v_r).set (.var x) (.left c τ₁)).update h_p v_r =
      some ((Ω_r.set (.var y) v_r).set (.var x) (.left v_r τ₁)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hswap := hrel_xy.swapVarHole hne_yx (x := y) (y := x) (h_p := h_p)
    rfl rfl (Or.inl rfl) hy_in_r hp_in_r (by simp [c])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_l hp_in_l hupd_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_r hp_in_r hupd_r,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self] at hswap
  have hy_x_l : (Ω_l.set (.var x) (.left v_l τ₁)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_l]
  have hy_x_r : (Ω_r.set (.var x) (.left v_r τ₁)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_r]
  exact StateRel.of_set_var_isAnonClearable hy_x_l hy_x_r (Val.isAnonClearable_toClearable v_r) hswap

/-- `ValStateRel` is preserved under `Val.right · τ₀`. -/
theorem ValStateRel.sumRight {v_l v_r : Val} {Ω_l Ω_r : State} (τ₀ : Ty)
    (hval : ValStateRel v_l Ω_l v_r Ω_r) :
    ValStateRel (.right v_l τ₀) Ω_l (.right v_r τ₀) Ω_r := by
  intro x hx_l hx_r
  obtain ⟨y, hne_yx, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r x
  have hrel_y : StateRel (Ω_l.set (.var y) v_l) (Ω_r.set (.var y) v_r) :=
    hval y hy_l hy_r
  let c := v_r.toClearable
  have hc_clear : (Val.right c τ₀).isAnonClearable = Bool.true := by
    simp [Val.isAnonClearable, c]
  have hx_y_l : (Ω_l.set (.var y) v_l) (.var x) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h).symm), hx_l]
  have hrel_xy : StateRel
      ((Ω_l.set (.var y) v_l).set (.var x) (.right c τ₀))
      ((Ω_r.set (.var y) v_r).set (.var x) (.right c τ₀)) :=
    hrel_y.set_var_of_isAnonClearable hx_y_l hc_clear
  let h_p : Hole := .step (.id (.var x)) .right
  have hy_in_r : ((Ω_r.set (.var y) v_r).set (.var x) (.right c τ₀)) (.var y) = some v_r := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_r : ((Ω_r.set (.var y) v_r).set (.var x) (.right c τ₀)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hy_in_l : ((Ω_l.set (.var y) v_l).set (.var x) (.right c τ₀)) (.var y) = some v_l := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_l : ((Ω_l.set (.var y) v_l).set (.var x) (.right c τ₀)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hupd_l : ((Ω_l.set (.var y) v_l).set (.var x) (.right c τ₀)).update h_p v_l =
      some ((Ω_l.set (.var y) v_l).set (.var x) (.right v_l τ₀)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hupd_r : ((Ω_r.set (.var y) v_r).set (.var x) (.right c τ₀)).update h_p v_r =
      some ((Ω_r.set (.var y) v_r).set (.var x) (.right v_r τ₀)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hswap := hrel_xy.swapVarHole hne_yx (x := y) (y := x) (h_p := h_p)
    rfl rfl (Or.inl rfl) hy_in_r hp_in_r (by simp [c])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_l hp_in_l hupd_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_r hp_in_r hupd_r,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self] at hswap
  have hy_x_l : (Ω_l.set (.var x) (.right v_l τ₀)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_l]
  have hy_x_r : (Ω_r.set (.var x) (.right v_r τ₀)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_r]
  exact StateRel.of_set_var_isAnonClearable hy_x_l hy_x_r (Val.isAnonClearable_toClearable v_r) hswap

/-- `EvalOp.move` preserves `StateRel` and produces `ValStateRel`-related output value and state. -/
theorem EvalOp.move_preserves_rel {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole} {v_r : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hres_r : ResolvePlace Ω_r .mov p h)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hvalid_r : v_r.canMove = Bool.true)
    (hupd_r : Ω_r.update h (.bot p.ty) = some Ω'_r)
    (hsize_r : v_r.sizeof = p.ty.sizeof) :
    ∃ v_l Ω'_l, EvalOp .llbcPlus Ω_l (.move p) v_l Ω'_l ∧ ValStateRel v_l Ω'_l v_r Ω'_r := by
  have hk : (Cap.mov : Cap) ≠ .imm := by decide
  have hres_l : ResolvePlace Ω_l .mov p h := hres_r.of_stateRel_ne_imm hrel hk
  obtain ⟨hroot, _, hnotShr, hnotBor_fn, _⟩ := hres_r.root_and_flags_of_ne_imm hk
  obtain ⟨v_l, hlook_l, href⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
  have hvalid_l : v_l.canMove = Bool.true := href.2.2.1 hvalid_r
  have hsize_l : v_l.sizeof = p.ty.sizeof := href.1.trans hsize_r
  obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot p.ty)
  refine ⟨v_l, Ω'_l, EvalOp.move hres_l hlook_l hvalid_l hupd_l hsize_l, ?_⟩
  intro x hx'_l hx'_r
  have hlook'_r : Ω'_r.lookup h = some (.bot p.ty) := State.lookup_of_update hupd_r
  have hne_root : h.root ≠ .id (.var x) :=
    State.root_ne_id_of_lookup_of_eq_none hlook'_r hx'_r
  have hne_xp : x ≠ p.rootVar := by
    intro heq
    subst heq
    exact hne_root hroot
  have hx_l : Ω_l (.var x) = none := by
    rw [← State.update_apply_ne_root hupd_l hne_root, hx'_l]
  have hrel_set : StateRel (Ω_l.set (.var x) (.bot p.ty)) (Ω_r.set (.var x) (.bot p.ty)) :=
    hrel.set_var_of_isAnonClearable hx_l rfl
  have hx_in_l : (Ω_l.set (.var x) (.bot p.ty)) (.var x) = some (.bot p.ty) :=
    State.set_self _ _ _
  have hx_in_r : (Ω_r.set (.var x) (.bot p.ty)) (.var x) = some (.bot p.ty) :=
    State.set_self _ _ _
  have hp_in_l : (Ω_l.set (.var x) (.bot p.ty)).lookup h = some v_l := by
    rw [State.lookup_set_ne_root _ _ hne_root, hlook_l]
  have hp_in_r : (Ω_r.set (.var x) (.bot p.ty)).lookup h = some v_r := by
    rw [State.lookup_set_ne_root _ _ hne_root, hlook_r]
  have hupd_in_l : (Ω_l.set (.var x) (.bot p.ty)).update h (.bot p.ty) =
      some (Ω'_l.set (.var x) (.bot p.ty)) := by
    rw [State.update_set_ne_root Ω_l (.bot p.ty) (.bot p.ty) hne_root, hupd_l]; rfl
  have hupd_in_r : (Ω_r.set (.var x) (.bot p.ty)).update h (.bot p.ty) =
      some (Ω'_r.set (.var x) (.bot p.ty)) := by
    rw [State.update_set_ne_root Ω_r (.bot p.ty) (.bot p.ty) hne_root, hupd_r]; rfl
  have hswap := hrel_set.swapVarHole hne_xp hroot hnotShr (Or.inl (hnotBor_fn rfl)) hx_in_r hp_in_r hsize_r.symm
  rw [State.swapVarHole_eq_of_update hroot hx_in_l hp_in_l hupd_in_l, State.set_set_self,
      State.swapVarHole_eq_of_update hroot hx_in_r hp_in_r hupd_in_r, State.set_set_self] at hswap
  exact hswap

/-! ### Immutable Place Resolution & `MatchBranch` Structural Refinement -/

/-- Structural value relation for immutable reads (`k = .imm`), parameterized by a loan
    correspondence `R : Loan → Loan → Prop`. -/
inductive Val.ImmValRel (R : Loan → Loan → Prop) : Val → Val → Prop where
  | lit (l : Lit) :
      Val.ImmValRel R (.lit l) (.lit l)
  | bot (τ : Ty) (v_l : Val) (hsz : v_l.sizeof = τ.sizeof) :
      Val.ImmValRel R v_l (.bot τ)
  | loanMut (ℓ : Loan) (τ : Ty) (v_l : Val) (hsz : v_l.sizeof = τ.sizeof) :
      Val.ImmValRel R v_l (.loanMut ℓ τ)
  | sym (σ : SymId) (τ : Ty) (v_l : Val)
      (hplain : v_l.isPlainVal = Bool.true)
      (hsz : v_l.sizeof = τ.sizeof)
      (hty : v_l.ty = τ) :
      Val.ImmValRel R v_l (.sym σ τ)
  | ignored (τ : Ty) (v_l : Val) (hsz : v_l.sizeof = τ.sizeof) :
      Val.ImmValRel R v_l (.ignored τ)
  | borrowRes (ℓ_l ℓ_r : Loan) :
      Val.ImmValRel R (.borrowRes ℓ_l) (.borrowRes ℓ_r)
  | pair {v₀_l v₁_l v₀_r v₁_r : Val}
      (h₀ : Val.ImmValRel R v₀_l v₀_r)
      (h₁ : Val.ImmValRel R v₁_l v₁_r) :
      Val.ImmValRel R (.pair v₀_l v₁_l) (.pair v₀_r v₁_r)
  | left {v_l v_r : Val} (τ₁ : Ty)
      (h : Val.ImmValRel R v_l v_r) :
      Val.ImmValRel R (.left v_l τ₁) (.left v_r τ₁)
  | right {v_l v_r : Val} (τ₀ : Ty)
      (h : Val.ImmValRel R v_l v_r) :
      Val.ImmValRel R (.right v_l τ₀) (.right v_r τ₀)
  | borrowMut {ℓ_l ℓ_r : Loan} {v_l v_r : Val}
      (h : Val.ImmValRel R v_l v_r) :
      Val.ImmValRel R (.borrowMut ℓ_l v_l) (.borrowMut ℓ_r v_r)
  | loanShr_l {ℓ_l : Loan} {v_l v_r : Val}
      (h : Val.ImmValRel R v_l v_r) :
      Val.ImmValRel R (.loanShr ℓ_l v_l) v_r
  | loanShr_r {ℓ_r : Loan} {v_l v_r : Val}
      (h : Val.ImmValRel R v_l v_r) :
      Val.ImmValRel R v_l (.loanShr ℓ_r v_r)
  | borrowShr {ℓ_l ℓ_r : Loan}
      (hloan : R ℓ_l ℓ_r) :
      Val.ImmValRel R (.borrowShr ℓ_l) (.borrowShr ℓ_r)

theorem Val.ImmValRel.sizeof_eq {R : Loan → Loan → Prop} {v_l v_r : Val}
    (h : Val.ImmValRel R v_l v_r) : v_l.sizeof = v_r.sizeof := by
  induction h with
  | lit _ | borrowRes _ _ | borrowMut _ _ | borrowShr _ => rfl
  | bot _ _ hsz | loanMut _ _ _ hsz | sym _ _ _ _ hsz _ | ignored _ _ hsz => exact hsz
  | pair _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | loanShr_l _ ih | loanShr_r _ ih => exact ih

theorem Val.ImmValRel.matchBranch {R : Loan → Loan → Prop} {v_l v_r : Val} {s₀ s₁ s : Stmt}
    (h : Val.ImmValRel R v_l v_r)
    (hbranch : MatchBranch v_r s₀ s₁ s) :
    MatchBranch v_l s₀ s₁ s := by
  induction h with
  | lit _ | bot _ _ _ | loanMut _ _ _ _ | sym _ _ _ _ _ _ | ignored _ _ _
  | borrowRes _ _ | pair _ _ _ _ | borrowMut _ _ | borrowShr _ =>
    rcases hbranch with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> simp [Val.stripLoans] at h
  | left τ₁ _ _ =>
    rcases hbranch with ⟨_, _, h, rfl⟩ | ⟨_, _, h, _⟩
    · simp only [Val.stripLoans, Val.left.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inl ⟨_, τ₁, rfl, rfl⟩
    · simp [Val.stripLoans] at h
  | right τ₀ _ _ =>
    rcases hbranch with ⟨_, _, h, _⟩ | ⟨_, _, h, rfl⟩
    · simp [Val.stripLoans] at h
    · simp only [Val.stripLoans, Val.right.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inr ⟨_, τ₀, rfl, rfl⟩
  | loanShr_l _ ih =>
    rcases ih hbranch with ⟨v', τ₁, h, hs⟩ | ⟨v', τ₀, h, hs⟩
    · exact Or.inl ⟨v', τ₁, by simpa [Val.stripLoans] using h, hs⟩
    · exact Or.inr ⟨v', τ₀, by simpa [Val.stripLoans] using h, hs⟩
  | loanShr_r _ ih =>
    apply ih
    rcases hbranch with ⟨v', τ₁, h, hs⟩ | ⟨v', τ₀, h, hs⟩
    · exact Or.inl ⟨v', τ₁, by simpa [Val.stripLoans] using h, hs⟩
    · exact Or.inr ⟨v', τ₀, by simpa [Val.stripLoans] using h, hs⟩

/-- State-level immutable-read correspondence between `Ω_l` and `Ω_r` under loan relation `R`. -/
def State.ImmStepRel (R : Loan → Loan → Prop) (Ω_l Ω_r : State) : Prop :=
  (∀ (x : Var) (v_r : Val), Ω_r (.var x) = some v_r →
    ∃ v_l : Val, Ω_l (.var x) = some v_l ∧ Val.ImmValRel R v_l v_r) ∧
  (∀ {ℓ_l ℓ_r : Loan} {h_loan_r : Hole} {w_r : Val},
    R ℓ_l ℓ_r → Ω_r.lookup h_loan_r = some (.loanShr ℓ_r w_r) →
    ∃ h_loan_l w_l,
      Ω_l.lookup h_loan_l = some (.loanShr ℓ_l w_l) ∧
      Val.ImmValRel R w_l w_r)

private theorem ResolvePlaceIn.strip_pair_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r v₀_r v₁_r : Val}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .pair v₀_r v₁_r) :
    ∃ h_l' v₀_l v₁_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some (.pair v₀_l v₁_l) ∧
      Val.ImmValRel R v₀_l v₀_r ∧
      Val.ImmValRel R v₁_l v₁_r := by
  induction hrel generalizing h_l with
  | pair h₀ h₁ =>
    cases heq_r
    exact ⟨h_l, _, _, hp_l, hlook_l, h₀, h₁⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

private theorem ResolvePlaceIn.strip_left_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r v₀_r : Val} {τ₁ : Ty}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .left v₀_r τ₁) :
    ∃ h_l' v₀_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some (.left v₀_l τ₁) ∧
      Val.ImmValRel R v₀_l v₀_r := by
  induction hrel generalizing h_l with
  | left _ h₀ =>
    cases heq_r
    exact ⟨h_l, _, hp_l, hlook_l, h₀⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

private theorem ResolvePlaceIn.strip_right_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r v₀_r : Val} {τ₀ : Ty}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .right v₀_r τ₀) :
    ∃ h_l' v₀_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some (.right v₀_l τ₀) ∧
      Val.ImmValRel R v₀_l v₀_r := by
  induction hrel generalizing h_l with
  | right _ h₀ =>
    cases heq_r
    exact ⟨h_l, _, hp_l, hlook_l, h₀⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

private theorem ResolvePlaceIn.strip_borrowMut_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r v₀_r : Val} {ℓ_r : Loan}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .borrowMut ℓ_r v₀_r) :
    ∃ h_l' ℓ_l v₀_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some (.borrowMut ℓ_l v₀_l) ∧
      Val.ImmValRel R v₀_l v₀_r := by
  induction hrel generalizing h_l with
  | borrowMut h₀ =>
    cases heq_r
    exact ⟨h_l, _, _, hp_l, hlook_l, h₀⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

private theorem ResolvePlaceIn.strip_borrowShr_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r : Val} {ℓ_r : Loan}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .borrowShr ℓ_r) :
    ∃ h_l' ℓ_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some (.borrowShr ℓ_l) ∧
      R ℓ_l ℓ_r := by
  induction hrel generalizing h_l with
  | borrowShr hloan =>
    cases heq_r
    exact ⟨h_l, _, hp_l, hlook_l, hloan⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

private theorem ResolvePlaceIn.strip_loanShr_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r v₀_r : Val} {ℓ_r : Loan}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .loanShr ℓ_r v₀_r) :
    ∃ h_l' v₀_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some v₀_l ∧
      Val.ImmValRel R v₀_l v₀_r := by
  induction hrel generalizing h_l with
  | loanShr_r h₀ =>
    cases heq_r
    exact ⟨h_l, _, hp_l, hlook_l, h₀⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

/-- Under `State.ImmStepRel R Ω_l Ω_r`, any immutable place resolution `ResolvePlace Ω_r .imm p h_r`
    with `Ω_r.lookup h_r = some v_r` lifts to `ResolvePlace Ω_l .imm p h_l` with
    `Ω_l.lookup h_l = some v_l` and `Val.ImmValRel R v_l v_r`. -/
theorem ResolvePlace.of_immStepRel {R : Loan → Loan → Prop} {Ω_l Ω_r : State}
    (hstep : State.ImmStepRel R Ω_l Ω_r)
    {p : Place} {h_r : Hole} {v_r : Val}
    (hres_r : ResolvePlace Ω_r .imm p h_r)
    (hlook_r : Ω_r.lookup h_r = some v_r) :
    ∃ h_l v_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      Val.ImmValRel R v_l v_r := by
  have hmain := @ResolvePlace.rec Ω_r
    (fun k p h_r _ => k = .imm → ∀ v_r, Ω_r.lookup h_r = some v_r →
      ∃ h_l v_l, ResolvePlace Ω_l .imm p h_l ∧ Ω_l.lookup h_l = some v_l ∧ Val.ImmValRel R v_l v_r)
    (fun k p h_r _ => k = .imm → ∀ v_r, Ω_r.lookup h_r = some v_r →
      ∃ h_l v_l, ResolvePlaceIn Ω_l .imm p h_l ∧ Ω_l.lookup h_l = some v_l ∧ Val.ImmValRel R v_l v_r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    .imm p h_r hres_r rfl v_r hlook_r
  exact hmain
  · -- base
    intro k x τ _ _ v_r hlook_r
    simp only [State.lookup] at hlook_r
    obtain ⟨v_l, hx_l, hrel_v⟩ := hstep.1 x v_r hlook_r
    have hdom_l : Ω_l.inDom x := by simp [State.inDom, hx_l]
    exact ⟨.id (.var x), v_l, .base hdom_l, hx_l, hrel_v⟩
  · -- projPairFst
    intro k p₀ h₀_r v₀_r v₁_r _ hlook₀_r ih hk v_r hlook_r
    subst hk
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.pair v₀_r v₁_r) hlook₀_r
    obtain ⟨h₀_l', v₀_l, v₁_l, hp₀_l', hlook₀_l', hrel_v₀, _⟩ :=
      ResolvePlaceIn.strip_pair_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    exact ⟨.step h₀_l' .fst, v₀_l, .projPairFst hp₀_l' hlook₀_l',
      by simp [State.lookup, hlook₀_l'], hrel_v₀⟩
  · -- projPairSnd
    intro k p₀ h₀_r v₀_r v₁_r _ hlook₀_r hfst ih hk v_r hlook_r
    subst hk
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.pair v₀_r v₁_r) hlook₀_r
    obtain ⟨h₀_l', v₀_l, v₁_l, hp₀_l', hlook₀_l', hrel_v₀, hrel_v₁⟩ :=
      ResolvePlaceIn.strip_pair_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    have hfst_l : v₀_l.sizeof = p₀.ty.fstSize := hrel_v₀.sizeof_eq.trans hfst
    exact ⟨.step h₀_l' .snd, v₁_l, .projPairSnd hp₀_l' hlook₀_l' hfst_l,
      by simp [State.lookup, hlook₀_l'], hrel_v₁⟩
  · -- projSumLeft
    intro k p₀ h₀_r v₀_r τ₁ _ hlook₀_r ih hk v_r hlook_r
    subst hk
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.left v₀_r τ₁) hlook₀_r
    obtain ⟨h₀_l', v₀_l, hp₀_l', hlook₀_l', hrel_v₀⟩ :=
      ResolvePlaceIn.strip_left_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    exact ⟨.step h₀_l' .left, v₀_l, .projSumLeft hp₀_l' hlook₀_l',
      by simp [State.lookup, hlook₀_l'], hrel_v₀⟩
  · -- projSumRight
    intro k p₀ h₀_r v₀_r τ₀ _ hlook₀_r ih hk v_r hlook_r
    subst hk
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.right v₀_r τ₀) hlook₀_r
    obtain ⟨h₀_l', v₀_l, hp₀_l', hlook₀_l', hrel_v₀⟩ :=
      ResolvePlaceIn.strip_right_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    exact ⟨.step h₀_l' .right, v₀_l, .projSumRight hp₀_l' hlook₀_l',
      by simp [State.lookup, hlook₀_l'], hrel_v₀⟩
  · -- derefMutBorrow
    intro k p₀ h₀_r ℓ_r v₀_r _ _ hlook₀_r ih hk v_r hlook_r
    subst hk
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.borrowMut ℓ_r v₀_r) hlook₀_r
    obtain ⟨h₀_l', ℓ_l, v₀_l, hp₀_l', hlook₀_l', hrel_v₀⟩ :=
      ResolvePlaceIn.strip_borrowMut_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    exact ⟨.step h₀_l' .borrowMut, v₀_l, .derefMutBorrow (Or.inl rfl) hp₀_l' hlook₀_l',
      by simp [State.lookup, hlook₀_l'], hrel_v₀⟩
  · -- derefSharedBorrow
    intro p₀ h₀_r h_loan_r ℓ_r w_r _ hlook₀_r hloan_r ih _ v_r hlook_r
    rw [hloan_r] at hlook_r
    injection hlook_r with hEq
    subst hEq
    obtain ⟨h₀_l, u_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.borrowShr ℓ_r) hlook₀_r
    obtain ⟨h₀_l', ℓ_l, hp₀_l', hlook₀_l', hR⟩ :=
      ResolvePlaceIn.strip_borrowShr_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    obtain ⟨h_loan_l, w_l, hloan_l, hrel_w⟩ := hstep.2 hR hloan_r
    exact ⟨h_loan_l, .loanShr ℓ_l w_l, .derefSharedBorrow hp₀_l' hlook₀_l' hloan_l,
      hloan_l, .loanShr_l (.loanShr_r hrel_w)⟩
  · -- sub
    intro k p₀ h₀_r _ ih hk v_r hlook_r
    obtain ⟨h₀_l, v_l, hres_l, hlook_l, hrel_v⟩ := ih hk v_r hlook_r
    exact ⟨h₀_l, v_l, .sub hres_l, hlook_l, hrel_v⟩
  · -- sharedLoan
    intro p₀ h₀_r ℓ_r v₀_r _ hlook₀_r ih _ v_r hlook_r
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.loanShr ℓ_r v₀_r) hlook₀_r
    exact ResolvePlaceIn.strip_loanShr_of_immValRel hp₀_l hlook₀_l hrel₀ rfl

/-- Under `State.ImmStepRel R Ω_l Ω_r`, any `ReadPlace Ω_r .imm p v_r` with `MatchBranch v_r s₀ s₁ s`
    lifts to `ReadPlace Ω_l .imm p v_l` with `MatchBranch v_l s₀ s₁ s`. -/
theorem ReadPlace.matchBranch_of_immStepRel {R : Loan → Loan → Prop} {Ω_l Ω_r : State}
    (hstep : State.ImmStepRel R Ω_l Ω_r)
    {p : Place} {v_r : Val} {s₀ s₁ s : Stmt}
    (hread_r : ReadPlace Ω_r .imm p v_r)
    (hbranch_r : MatchBranch v_r s₀ s₁ s) :
    ∃ v_l, ReadPlace Ω_l .imm p v_l ∧ MatchBranch v_l s₀ s₁ s := by
  cases hread_r with
  | mk hres_r hlook_r hsize_r =>
    obtain ⟨h_l, v_l, hres_l, hlook_l, hrel_v⟩ := hres_r.of_immStepRel hstep hlook_r
    exact ⟨v_l, .mk hres_l hlook_l (hrel_v.sizeof_eq.trans hsize_r), hrel_v.matchBranch hbranch_r⟩

theorem ValStateRel.pair_left {v₀_l v₀_r : Val} {Ω_l Ω_r : State} (c₁ : Val)
    (hc₁ : c₁.isAnonClearable = Bool.true)
    (hval : ValStateRel v₀_l Ω_l v₀_r Ω_r) :
    ValStateRel (.pair v₀_l c₁) Ω_l (.pair v₀_r c₁) Ω_r := by
  intro x hx_l hx_r
  obtain ⟨y, hne_yx, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r x
  have hrel_y : StateRel (Ω_l.set (.var y) v₀_l) (Ω_r.set (.var y) v₀_r) :=
    hval y hy_l hy_r
  let c := v₀_r.toClearable
  have hc_clear : (Val.pair c c₁).isAnonClearable = Bool.true := by
    simp [Val.isAnonClearable, c, hc₁]
  have hx_y_l : (Ω_l.set (.var y) v₀_l) (.var x) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h).symm), hx_l]
  have hrel_xy : StateRel
      ((Ω_l.set (.var y) v₀_l).set (.var x) (.pair c c₁))
      ((Ω_r.set (.var y) v₀_r).set (.var x) (.pair c c₁)) :=
    hrel_y.set_var_of_isAnonClearable hx_y_l hc_clear
  let h_p : Hole := .step (.id (.var x)) .fst
  have hy_in_r : ((Ω_r.set (.var y) v₀_r).set (.var x) (.pair c c₁)) (.var y) = some v₀_r := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_r : ((Ω_r.set (.var y) v₀_r).set (.var x) (.pair c c₁)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hy_in_l : ((Ω_l.set (.var y) v₀_l).set (.var x) (.pair c c₁)) (.var y) = some v₀_l := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_l : ((Ω_l.set (.var y) v₀_l).set (.var x) (.pair c c₁)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hupd_l : ((Ω_l.set (.var y) v₀_l).set (.var x) (.pair c c₁)).update h_p v₀_l =
      some ((Ω_l.set (.var y) v₀_l).set (.var x) (.pair v₀_l c₁)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hupd_r : ((Ω_r.set (.var y) v₀_r).set (.var x) (.pair c c₁)).update h_p v₀_r =
      some ((Ω_r.set (.var y) v₀_r).set (.var x) (.pair v₀_r c₁)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hswap := hrel_xy.swapVarHole hne_yx (x := y) (y := x) (h_p := h_p)
    rfl rfl (Or.inl rfl) hy_in_r hp_in_r (by simp [c])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_l hp_in_l hupd_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_r hp_in_r hupd_r,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self] at hswap
  have hy_x_l : (Ω_l.set (.var x) (.pair v₀_l c₁)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_l]
  have hy_x_r : (Ω_r.set (.var x) (.pair v₀_r c₁)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_r]
  exact StateRel.of_set_var_isAnonClearable hy_x_l hy_x_r (Val.isAnonClearable_toClearable v₀_r) hswap

theorem ValStateRel.pair_right (c₀ : Val) (hc₀ : c₀.isAnonClearable = Bool.true)
    {v₁_l v₁_r : Val} {Ω_l Ω_r : State}
    (hval : ValStateRel v₁_l Ω_l v₁_r Ω_r) :
    ValStateRel (.pair c₀ v₁_l) Ω_l (.pair c₀ v₁_r) Ω_r := by
  intro x hx_l hx_r
  obtain ⟨y, hne_yx, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r x
  have hrel_y : StateRel (Ω_l.set (.var y) v₁_l) (Ω_r.set (.var y) v₁_r) :=
    hval y hy_l hy_r
  let c := v₁_r.toClearable
  have hc_clear : (Val.pair c₀ c).isAnonClearable = Bool.true := by
    simp [Val.isAnonClearable, c, hc₀]
  have hx_y_l : (Ω_l.set (.var y) v₁_l) (.var x) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h).symm), hx_l]
  have hrel_xy : StateRel
      ((Ω_l.set (.var y) v₁_l).set (.var x) (.pair c₀ c))
      ((Ω_r.set (.var y) v₁_r).set (.var x) (.pair c₀ c)) :=
    hrel_y.set_var_of_isAnonClearable hx_y_l hc_clear
  let h_p : Hole := .step (.id (.var x)) .snd
  have hy_in_r : ((Ω_r.set (.var y) v₁_r).set (.var x) (.pair c₀ c)) (.var y) = some v₁_r := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_r : ((Ω_r.set (.var y) v₁_r).set (.var x) (.pair c₀ c)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hy_in_l : ((Ω_l.set (.var y) v₁_l).set (.var x) (.pair c₀ c)) (.var y) = some v₁_l := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_l : ((Ω_l.set (.var y) v₁_l).set (.var x) (.pair c₀ c)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hupd_l : ((Ω_l.set (.var y) v₁_l).set (.var x) (.pair c₀ c)).update h_p v₁_l =
      some ((Ω_l.set (.var y) v₁_l).set (.var x) (.pair c₀ v₁_l)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hupd_r : ((Ω_r.set (.var y) v₁_r).set (.var x) (.pair c₀ c)).update h_p v₁_r =
      some ((Ω_r.set (.var y) v₁_r).set (.var x) (.pair c₀ v₁_r)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hswap := hrel_xy.swapVarHole hne_yx (x := y) (y := x) (h_p := h_p)
    rfl rfl (Or.inl rfl) hy_in_r hp_in_r (by simp [c])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_l hp_in_l hupd_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_r hp_in_r hupd_r,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self] at hswap
  have hy_x_l : (Ω_l.set (.var x) (.pair c₀ v₁_l)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_l]
  have hy_x_r : (Ω_r.set (.var x) (.pair c₀ v₁_r)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_r]
  exact StateRel.of_set_var_isAnonClearable hy_x_l hy_x_r (Val.isAnonClearable_toClearable v₁_r) hswap

theorem state_simp_test (Ω : State) (x y₀ y₁ : Var) (v₀ v₁ c₀ c₁ p : Val) :
    ((((((Ω.set (.var y₀) v₀).set (.var y₁) v₁).set (.var x) p).set (.var y₀) c₀)).set (.var y₁) c₁) =
    (((Ω.set (.var x) p).set (.var y₀) c₀).set (.var y₁) c₁) := by
  apply State.ext
  · intro id
    simp only [State.set_apply]
    by_cases h₁ : id == .var y₁
    · simp [h₁]
    · by_cases h₀ : id == .var y₀
      · simp [h₁, h₀]
      · by_cases hx : id == .var x
        · simp [h₁, h₀, hx]
        · simp [h₁, h₀, hx]
  · rfl

theorem StateRel.double_swap {v₀_l v₁_l v₀_r v₁_r : Val} {Ω_l Ω_r : State}
    {x y₀ y₁ : Var} (hne_y₀x : y₀ ≠ x) (hne_y₁x : y₁ ≠ x) (hne_y₁y₀ : y₁ ≠ y₀)
    (hx_l : Ω_l (.var x) = none) (_hx_r : Ω_r (.var x) = none)
    (hy₀_l : Ω_l (.var y₀) = none) (_hy₀_r : Ω_r (.var y₀) = none)
    (hy₁_l : Ω_l (.var y₁) = none) (_hy₁_r : Ω_r (.var y₁) = none)
    (hrel : StateRel
      ((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l)
      ((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r)) :
    StateRel
      (Ω_l.set (.var x) (.pair v₀_l v₁_l))
      (Ω_r.set (.var x) (.pair v₀_r v₁_r)) := by
  let c₀ := v₀_r.toClearable
  let c₁ := v₁_r.toClearable
  have hc_clear : (Val.pair c₀ c₁).isAnonClearable = Bool.true := by
    simp [Val.isAnonClearable, c₀, c₁]
  have hx_set_l : ((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l) (.var x) = none := by
    rw [State.set_ne _ _ (fun h => hne_y₁x (Ident.var.inj h).symm),
        State.set_ne _ _ (fun h => hne_y₀x (Ident.var.inj h).symm), hx_l]
  have hrel_x := hrel.set_var_of_isAnonClearable hx_set_l hc_clear
  let h_p₀ : Hole := .step (.id (.var x)) .fst
  have hy₀_in_r : (((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair c₀ c₁)) (.var y₀) = some v₀_r := by
    rw [State.set_ne _ _ (fun h => hne_y₀x (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h).symm), State.set_self]
  have hp₀_in_r : (((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair c₀ c₁)).lookup h_p₀ = some c₀ := by
    simp [h_p₀, State.lookup]
  have hy₀_in_l : (((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair c₀ c₁)) (.var y₀) = some v₀_l := by
    rw [State.set_ne _ _ (fun h => hne_y₀x (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h).symm), State.set_self]
  have hp₀_in_l : (((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair c₀ c₁)).lookup h_p₀ = some c₀ := by
    simp [h_p₀, State.lookup]
  have hupd₀_l : (((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair c₀ c₁)).update h_p₀ v₀_l =
      some (((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair v₀_l c₁)) := by
    simp [h_p₀, State.update, State.lookup, State.set_set_self]
  have hupd₀_r : (((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair c₀ c₁)).update h_p₀ v₀_r =
      some (((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair v₀_r c₁)) := by
    simp [h_p₀, State.update, State.lookup, State.set_set_self]
  have hswap₀ := hrel_x.swapVarHole hne_y₀x (x := y₀) (y := x) (h_p := h_p₀)
    rfl rfl (Or.inl rfl) hy₀_in_r hp₀_in_r (by simp [c₀])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy₀_in_l hp₀_in_l hupd₀_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy₀_in_r hp₀_in_r hupd₀_r] at hswap₀
  let h_p₁ : Hole := .step (.id (.var x)) .snd
  have hne_root : h_p₁.root ≠ .id (.var y₀) := fun h => hne_y₀x (Ident.var.inj (HoleRoot.id.inj h)).symm
  have hy₁_in_r : ((((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair v₀_r c₁)).set (.var y₀) c₀) (.var y₁) = some v₁_r := by
    rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁x (Ident.var.inj h)), State.set_self]
  have hp₁_in_r : ((((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair v₀_r c₁)).set (.var y₀) c₀).lookup h_p₁ = some c₁ := by
    simp [h_p₁, State.lookup, hne_y₀x.symm]
  have hy₁_in_l : ((((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair v₀_l c₁)).set (.var y₀) c₀) (.var y₁) = some v₁_l := by
    rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁x (Ident.var.inj h)), State.set_self]
  have hp₁_in_l : ((((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair v₀_l c₁)).set (.var y₀) c₀).lookup h_p₁ = some c₁ := by
    simp [h_p₁, State.lookup, hne_y₀x.symm]
  have hupd₁_l : ((((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair v₀_l c₁)).set (.var y₀) c₀).update h_p₁ v₁_l =
      some (((((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair v₀_l v₁_l)).set (.var y₀) c₀)) := by
    rw [State.update_set_ne_root _ _ _ hne_root]
    simp [h_p₁, State.update, State.lookup, State.set_set_self]
  have hupd₁_r : ((((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair v₀_r c₁)).set (.var y₀) c₀).update h_p₁ v₁_r =
      some (((((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair v₀_r v₁_r)).set (.var y₀) c₀)) := by
    rw [State.update_set_ne_root _ _ _ hne_root]
    simp [h_p₁, State.update, State.lookup, State.set_set_self]
  have hswap₁ := hswap₀.swapVarHole hne_y₁x (x := y₁) (y := x) (h_p := h_p₁)
    rfl rfl (Or.inl rfl) hy₁_in_r hp₁_in_r (by simp [c₁])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy₁_in_l hp₁_in_l hupd₁_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy₁_in_r hp₁_in_r hupd₁_r] at hswap₁
  rw [state_simp_test Ω_l x y₀ y₁ v₀_l v₁_l c₀ c₁ (.pair v₀_l v₁_l),
      state_simp_test Ω_r x y₀ y₁ v₀_r v₁_r c₀ c₁ (.pair v₀_r v₁_r)] at hswap₁
  have hy₁_set_l : ((Ω_l.set (.var x) (.pair v₀_l v₁_l)).set (.var y₀) c₀) (.var y₁) = none := by
    rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁x (Ident.var.inj h)), hy₁_l]
  have hy₁_set_r : ((Ω_r.set (.var x) (.pair v₀_r v₁_r)).set (.var y₀) c₀) (.var y₁) = none := by
    rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁x (Ident.var.inj h)), _hy₁_r]
  have hrel_y₀ := StateRel.of_set_var_isAnonClearable hy₁_set_l hy₁_set_r
    (Val.isAnonClearable_toClearable v₁_r) hswap₁
  have hy₀_set_l : (Ω_l.set (.var x) (.pair v₀_l v₁_l)) (.var y₀) = none := by
    rw [State.set_ne _ _ (fun h => hne_y₀x (Ident.var.inj h)), hy₀_l]
  have hy₀_set_r : (Ω_r.set (.var x) (.pair v₀_r v₁_r)) (.var y₀) = none := by
    rw [State.set_ne _ _ (fun h => hne_y₀x (Ident.var.inj h)), _hy₀_r]
  exact StateRel.of_set_var_isAnonClearable hy₀_set_l hy₀_set_r
    (Val.isAnonClearable_toClearable v₀_r) hrel_y₀

theorem State.FreshSym.set_sym {Ω : State} {σ σ' : SymId} {τ : Ty} {id : Ident}
    (hfresh : Ω.FreshSym σ') (hne : σ ≠ σ') :
    (Ω.set id (.sym σ τ)).FreshSym σ' := by
  intro hcon
  rcases hcon with ⟨id', v, hset, hsym⟩ | ⟨A, hA, hsym⟩
  · by_cases heq : id' = id
    · subst heq
      rw [State.set_self] at hset
      cases hset
      simp only [Val.containsSym, beq_iff_eq] at hsym
      exact hne hsym.symm
    · rw [State.set_ne _ _ heq] at hset
      exact hfresh (Or.inl ⟨id', v, hset, hsym⟩)
  · exact hfresh (Or.inr ⟨A, hA, hsym⟩)

theorem ValStateRel.toSymbolic_of_sym {Ω_l Ω_r : State} {σ_l σ_r σ' : SymId} {τ : Ty}
    (hval : ValStateRel (.sym σ_l τ) Ω_l (.sym σ_r τ) Ω_r)
    (hfresh : Ω_r.FreshSym σ') :
    ValStateRel (.sym σ_l τ) Ω_l (.sym σ' τ) Ω_r := by
  by_cases heq : σ_r = σ'
  · subst heq; exact hval
  · intro x hx_l hx_r
    have hrel_x := hval x hx_l hx_r
    have hlook : (Ω_r.set (.var x) (.sym σ_r τ)).lookup (.id (.var x)) = some (.sym σ_r τ) := by
      simp [State.lookup]
    have hplain : (Val.sym σ_r τ).isPlainVal = Bool.true := rfl
    have hfresh_set : (Ω_r.set (.var x) (.sym σ_r τ)).FreshSym σ' :=
      State.FreshSym.set_sym hfresh heq
    have hupd : (Ω_r.set (.var x) (.sym σ_r τ)).update (.id (.var x)) (.sym σ' τ) =
        some (Ω_r.set (.var x) (.sym σ' τ)) := by
      simp [State.update, State.set_set_self]
    have hstep : StateRel (Ω_r.set (.var x) (.sym σ_r τ)) (Ω_r.set (.var x) (.sym σ' τ)) :=
      StateRel.toSymbolic hlook hplain hfresh_set hupd rfl rfl
    exact StateRel.trans hrel_x hstep

theorem StateRel.erase_anon_sym {Ω : State} {u : Unnamed} {σ : SymId} {τ : Ty}
    (hu : Ω (.unnamed u) = none) :
    StateRel (Ω.set (.unnamed u) (.sym σ τ)) Ω := by
  have hnoLoans : (Val.sym σ τ).hasNoLoansOrBorrows = Bool.true := by
    cases τ <;> rfl
  have hstep := StateRel.toAbs (State.set_self Ω (.unnamed u) (.sym σ τ))
    (ToAbs.empty hnoLoans) (by simp) (by simp)
  simpa [State.erase_set_of_none hu, State.pushAbsList] using hstep

theorem StateRel.of_valStateRel_int_sym {Ω_l Ω_r : State} {n : Int} {σ : SymId}
    (hval : ValStateRel (.int n) Ω_l (.sym σ .int) Ω_r) :
    StateRel Ω_l Ω_r := by
  obtain ⟨x, _, hx_l, hx_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r ""
  have hrel_x := hval x hx_l hx_r
  obtain ⟨u, hu_l, hu_r, hrel_u⟩ := StateRel.exists_unnamed_of_set_var hx_l hx_r hrel_x
  have h₁ : StateRel Ω_l (Ω_l.set (.unnamed u) (.int n)) := StateRel.anonValue hu_l rfl
  have h₂ : StateRel (Ω_r.set (.unnamed u) (.sym σ .int)) Ω_r := StateRel.erase_anon_sym hu_r
  exact StateRel.trans h₁ (StateRel.trans hrel_u h₂)

theorem StateRel.of_valStateRel_bool_sym {Ω_l Ω_r : State} {b : Bool} {σ : SymId}
    (hval : ValStateRel (.lit (.bool b)) Ω_l (.sym σ .bool) Ω_r) :
    StateRel Ω_l Ω_r := by
  obtain ⟨x, _, hx_l, hx_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r ""
  have hrel_x := hval x hx_l hx_r
  obtain ⟨u, hu_l, hu_r, hrel_u⟩ := StateRel.exists_unnamed_of_set_var hx_l hx_r hrel_x
  have h₁ : StateRel Ω_l (Ω_l.set (.unnamed u) (.lit (.bool b))) := StateRel.anonValue hu_l rfl
  have h₂ : StateRel (Ω_r.set (.unnamed u) (.sym σ .bool)) Ω_r := StateRel.erase_anon_sym hu_r
  exact StateRel.trans h₁ (StateRel.trans hrel_u h₂)

theorem test_binop_arith_concrete
    {Ω₀_l Ω₁_l Ω₂_l Ω₂_r : State} {bop : BinOp} {o₀ o₁ : Operand}
    {n₀ n₁ : Int} {σ' : SymId}
    (hbop : bop = .add ∨ bop = .sub ∨ bop = .mul)
    (heval₀_l : EvalOp .llbcPlus Ω₀_l o₀ (.int n₀) Ω₁_l)
    (heval₁_l : EvalOp .llbcPlus Ω₁_l o₁ (.int n₁) Ω₂_l)
    (hrel₂ : StateRel Ω₂_l Ω₂_r)
    (hfresh : Ω₂_r.FreshSym σ') :
    ∃ w_l Ω₂_l',
      EvalRval .llbcPlus Ω₀_l (.binop bop o₀ o₁) w_l Ω₂_l' ∧
      ValStateRel w_l Ω₂_l' (.sym σ' .int) Ω₂_r := by
  rcases hbop with rfl | rfl | rfl
  · refine ⟨.int (n₀ + n₁), Ω₂_l, .binOpAdd heval₀_l heval₁_l, ?_⟩
    exact ValStateRel.toSymbolic hrel₂ rfl hfresh rfl rfl rfl
  · refine ⟨.int (n₀ - n₁), Ω₂_l, .binOpSub heval₀_l heval₁_l, ?_⟩
    exact ValStateRel.toSymbolic hrel₂ rfl hfresh rfl rfl rfl
  · refine ⟨.int (n₀ * n₁), Ω₂_l, .binOpMul heval₀_l heval₁_l, ?_⟩
    exact ValStateRel.toSymbolic hrel₂ rfl hfresh rfl rfl rfl

theorem test_binop_cmp_concrete
    {Ω₀_l Ω₁_l Ω₂_l Ω₂_r : State} {bop : BinOp} {o₀ o₁ : Operand}
    {n₀ n₁ : Int} {σ' : SymId}
    (hbop : bop = .le ∨ bop = .eq)
    (heval₀_l : EvalOp .llbcPlus Ω₀_l o₀ (.int n₀) Ω₁_l)
    (heval₁_l : EvalOp .llbcPlus Ω₁_l o₁ (.int n₁) Ω₂_l)
    (hrel₂ : StateRel Ω₂_l Ω₂_r)
    (hfresh : Ω₂_r.FreshSym σ') :
    ∃ w_l Ω₂_l',
      EvalRval .llbcPlus Ω₀_l (.binop bop o₀ o₁) w_l Ω₂_l' ∧
      ValStateRel w_l Ω₂_l' (.sym σ' .bool) Ω₂_r := by
  rcases hbop with rfl | rfl
  · refine ⟨.lit (.bool (decide (n₀ ≤ n₁))), Ω₂_l, .binOpLe heval₀_l heval₁_l, ?_⟩
    exact ValStateRel.toSymbolic hrel₂ rfl hfresh rfl rfl rfl
  · refine ⟨.lit (.bool (decide (n₀ = n₁))), Ω₂_l, .binOpEq heval₀_l heval₁_l, ?_⟩
    exact ValStateRel.toSymbolic hrel₂ rfl hfresh rfl rfl rfl

theorem ValStateRel.int_inv_of_sym_int_of_isConcrete
    {v_l : Val} {Ω_l Ω_r : State} {σ : SymId}
    (hval : ValStateRel v_l Ω_l (.sym σ .int) Ω_r)
    (hconc : v_l.isConcrete = Bool.true) :
    ∃ n : Int, v_l = .int n ∧ StateRel Ω_l Ω_r := by
  have href := hval.refinesAtHole
  have hplain_r : (Val.sym σ .int).isPlainVal = Bool.true := rfl
  obtain ⟨hplain_l, hty_l⟩ := href.2.2.2.2.2.1 hplain_r
  simp only [Val.ty] at hty_l
  rcases Val.eq_int_or_sym_of_isPlainVal_int hplain_l hty_l with ⟨n, rfl⟩ | ⟨σ_l, rfl⟩
  · exact ⟨n, rfl, StateRel.of_valStateRel_int_sym hval⟩
  · simp [Val.isConcrete] at hconc

theorem ValStateRel.bool_inv_of_sym_bool_of_isConcrete
    {v_l : Val} {Ω_l Ω_r : State} {σ : SymId}
    (hval : ValStateRel v_l Ω_l (.sym σ .bool) Ω_r)
    (hconc : v_l.isConcrete = Bool.true) :
    ∃ b : Bool, v_l = .lit (.bool b) ∧ StateRel Ω_l Ω_r := by
  have href := hval.refinesAtHole
  have hplain_r : (Val.sym σ .bool).isPlainVal = Bool.true := rfl
  obtain ⟨hplain_l, hty_l⟩ := href.2.2.2.2.2.1 hplain_r
  simp only [Val.ty] at hty_l
  rcases Val.eq_bool_or_sym_of_isPlainVal_bool hplain_l hty_l with ⟨b, rfl⟩ | ⟨σ_l, rfl⟩
  · exact ⟨b, rfl, StateRel.of_valStateRel_bool_sym hval⟩
  · simp [Val.isConcrete] at hconc

theorem ValStateRel.int_inv_of_isIntOrSymInt_of_isConcrete
    {v_l v_r : Val} {Ω_l Ω_r : State}
    (hval : ValStateRel v_l Ω_l v_r Ω_r)
    (hv_r : v_r.isIntOrSymInt = Bool.true)
    (hconc : v_l.isConcrete = Bool.true) :
    ∃ n : Int, v_l = .int n ∧ StateRel Ω_l Ω_r := by
  cases v_r with
  | lit l =>
    cases l with
    | int n =>
      obtain ⟨rfl, hrel⟩ := hval.lit_inv
      exact ⟨n, rfl, hrel⟩
    | bool _ | unit => simp [Val.isIntOrSymInt] at hv_r
  | sym σ τ =>
    have hty : τ = .int := by
      cases τ <;> first | rfl | simp [Val.isIntOrSymInt] at hv_r
    subst hty
    exact ValStateRel.int_inv_of_sym_int_of_isConcrete hval hconc
  | left _ _ | right _ _ | pair _ _ | bot _ | loanMut _ _ | borrowMut _ _
  | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isIntOrSymInt] at hv_r


/-- If `StateRel (Ω_l.set (.var x₀) v_l) (Ω_r.set (.var x₀) v_r)` holds at a single fresh variable `x₀`,
    then `ValStateRel v_l Ω_l v_r Ω_r` holds for all fresh variables `x`. -/
theorem ValStateRel.of_set_fresh_var {v_l v_r : Val} {Ω_l Ω_r : State} {x₀ : Var}
    (hx₀_l : Ω_l (.var x₀) = none) (hx₀_r : Ω_r (.var x₀) = none)
    (hrel : StateRel (Ω_l.set (.var x₀) v_l) (Ω_r.set (.var x₀) v_r)) :
    ValStateRel v_l Ω_l v_r Ω_r := by
  intro x hx_l hx_r
  by_cases heq : x₀ = x
  · subst heq
    exact hrel
  · let c := v_r.toClearable
    have hc_clear : c.isAnonClearable = Bool.true := Val.isAnonClearable_toClearable v_r
    have hx_x₀_l : (Ω_l.set (.var x₀) v_l) (.var x) = none := by
      rw [State.set_ne _ _ (fun h => heq (Ident.var.inj h).symm), hx_l]
    have hrel_xx₀ : StateRel
        ((Ω_l.set (.var x₀) v_l).set (.var x) c)
        ((Ω_r.set (.var x₀) v_r).set (.var x) c) :=
      hrel.set_var_of_isAnonClearable hx_x₀_l hc_clear
    let h_p : Hole := .id (.var x)
    have hx₀_in_r : ((Ω_r.set (.var x₀) v_r).set (.var x) c) (.var x₀) = some v_r := by
      rw [State.set_ne _ _ (fun h => heq (Ident.var.inj h)), State.set_self]
    have hp_in_r : ((Ω_r.set (.var x₀) v_r).set (.var x) c).lookup h_p = some c := by
      simp [h_p, State.lookup]
    have hx₀_in_l : ((Ω_l.set (.var x₀) v_l).set (.var x) c) (.var x₀) = some v_l := by
      rw [State.set_ne _ _ (fun h => heq (Ident.var.inj h)), State.set_self]
    have hp_in_l : ((Ω_l.set (.var x₀) v_l).set (.var x) c).lookup h_p = some c := by
      simp [h_p, State.lookup]
    have hupd_l : ((Ω_l.set (.var x₀) v_l).set (.var x) c).update h_p v_l =
        some ((Ω_l.set (.var x₀) v_l).set (.var x) v_l) := by
      simp [h_p, State.update, State.set_set_self]
    have hupd_r : ((Ω_r.set (.var x₀) v_r).set (.var x) c).update h_p v_r =
        some ((Ω_r.set (.var x₀) v_r).set (.var x) v_r) := by
      simp [h_p, State.update, State.set_set_self]
    have hswap := hrel_xx₀.swapVarHole heq (x := x₀) (y := x) (h_p := h_p)
      rfl rfl (Or.inl rfl) hx₀_in_r hp_in_r (by simp [c])
    rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hx₀_in_l hp_in_l hupd_l,
        State.swapVarHole_eq_of_update (id_p := .var x) rfl hx₀_in_r hp_in_r hupd_r,
        State.set_set_comm _ _ _ (fun h => heq (Ident.var.inj h)), State.set_set_self,
        State.set_set_comm _ _ _ (fun h => heq (Ident.var.inj h)), State.set_set_self] at hswap
    have hx₀_x_l : (Ω_l.set (.var x) v_l) (.var x₀) = none := by
      rw [State.set_ne _ _ (fun h => heq (Ident.var.inj h)), hx₀_l]
    have hx₀_x_r : (Ω_r.set (.var x) v_r) (.var x₀) = none := by
      rw [State.set_ne _ _ (fun h => heq (Ident.var.inj h)), hx₀_r]
    exact StateRel.of_set_var_isAnonClearable hx₀_x_l hx₀_x_r hc_clear hswap

/-! ### Framing and Unframing a Fresh Variable Across `EvalOp` (Option 1 for `E-Pair`) -/

private theorem CopyVal.canTakeMutBor_true {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') : v'.canTakeMutBor = Bool.true := by
  induction hcopy with
  | scalar _ | sharedBorrow _ | sym _ _ => rfl
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.canTakeMutBor, ih₀, ih₁]

private theorem EvalOp.canTakeMutBor_true {m : SymMode} {Ω₀ : State} {op : Operand} {v : Val} {Ω₁ : State}
    (heval : EvalOp m Ω₀ op v Ω₁) : v.canTakeMutBor = Bool.true := by
  induction heval with
  | move _ _ hvalid _ _ => exact hvalid
  | copy _ hcopy => exact hcopy.canTakeMutBor_true
  | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.canTakeMutBor, ih₀, ih₁]

private theorem State.canTakeMutBor_of_lookup_root_id {Ω : State} {h : Hole} {id : Ident} {v₀ u : Val}
    (hroot : h.root = .id id)
    (hid : Ω id = some v₀)
    (hv₀ : v₀.canTakeMutBor = Bool.true)
    (hlook : Ω.lookup h = some u) :
    u.canTakeMutBor = Bool.true := by
  induction h generalizing u with
  | id i =>
    injection hroot with hi
    subst hi
    simp only [State.lookup] at hlook
    rw [hid] at hlook
    injection hlook with hu
    subst hu
    exact hv₀
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i w₀ w₁ hpair
      injection hlook with hu; subst hu
      have hw := ih hroot hpair
      simp only [Val.canTakeMutBor, Bool.and_eq_true] at hw
      exact hw.1
    · split at hlook <;> try contradiction
      rename_i w₀ w₁ hpair
      injection hlook with hu; subst hu
      have hw := ih hroot hpair
      simp only [Val.canTakeMutBor, Bool.and_eq_true] at hw
      exact hw.2
    · split at hlook <;> try contradiction
      rename_i w₀ τ₁ hleft
      injection hlook with hu; subst hu
      have hw := ih hroot hleft
      simpa [Val.canTakeMutBor] using hw
    · split at hlook <;> try contradiction
      rename_i w₀ τ₀ hright
      injection hlook with hu; subst hu
      have hw := ih hroot hright
      simpa [Val.canTakeMutBor] using hw
    · split at hlook <;> try contradiction
      rename_i ℓ w₀ hbor
      injection hlook with hu; subst hu
      have hw := ih hroot hbor
      simpa [Val.canTakeMutBor] using hw
    · split at hlook <;> try contradiction
      rename_i ℓ w₀ hloan
      have hw := ih hroot hloan
      simp [Val.canTakeMutBor] at hw

private theorem State.root_ne_id_of_lookup_loanShr_of_canTakeMutBor
    {Ω : State} {h : Hole} {id : Ident} {v₀ w : Val} {ℓ : Loan}
    (hid : Ω id = some v₀)
    (hv₀ : v₀.canTakeMutBor = Bool.true)
    (hlook : Ω.lookup h = some (.loanShr ℓ w)) :
    h.root ≠ .id id := by
  intro hroot
  have hbad := State.canTakeMutBor_of_lookup_root_id hroot hid hv₀ hlook
  simp [Val.canTakeMutBor] at hbad

/-- Whether program variable `y` occurs anywhere in `op`. -/
private def Operand.containsVar (y : Var) : Operand → Bool
  | .move p | .copy p => p.rootVar == y
  | .lit _ => Bool.false
  | .left op _ | .right op _ => op.containsVar y
  | .pair op₀ op₁ => op₀.containsVar y || op₁.containsVar y

/-- Maximum character length among all program variable names occurring in `op`. -/
private def Operand.maxVarLen : Operand → Nat
  | .move p | .copy p => p.rootVar.toList.length
  | .lit _ => 0
  | .left op _ | .right op _ => op.maxVarLen
  | .pair op₀ op₁ => max op₀.maxVarLen op₁.maxVarLen

private theorem Operand.containsVar_false_of_maxVarLen_lt {op : Operand} {y : Var}
    (hlt : op.maxVarLen < y.toList.length) :
    op.containsVar y = Bool.false := by
  induction op with
  | move p | copy p =>
    simp only [Operand.maxVarLen] at hlt
    simp only [Operand.containsVar, beq_eq_false_iff_ne]
    intro heq
    subst heq
    exact Nat.lt_irrefl _ hlt
  | lit _ => rfl
  | left op _ ih | right op _ ih =>
    exact ih hlt
  | pair op₀ op₁ ih₀ ih₁ =>
    simp only [Operand.maxVarLen] at hlt
    simp only [Operand.containsVar, Bool.or_eq_false_iff]
    exact ⟨ih₀ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlt),
           ih₁ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hlt)⟩

private theorem EvalOp.id_none_iff {m : SymMode} {Ω₀ : State} {op : Operand} {v : Val} {Ω₁ : State}
    (heval : EvalOp m Ω₀ op v Ω₁) (id : Ident) :
    Ω₁ id = none ↔ Ω₀ id = none := by
  induction heval with
  | move _ hlook _ hupd _ =>
    exact State.update_eq_none_iff hlook hupd id
  | copy _ _ | const _ =>
    exact Iff.rfl
  | sumLeft _ ih | sumRight _ ih =>
    exact ih
  | pair _ _ _ ih₀ ih₁ =>
    exact ih₁.trans ih₀

private theorem State.env_containsSym_of_lookup_root_id {Ω : State} {h : Hole} {id : Ident} {v : Val} {σ : SymId}
    (hroot : h.root = .id id)
    (hlook : Ω.lookup h = some v)
    (hcon : v.containsSym σ = Bool.true) :
    ∃ u, Ω id = some u ∧ u.containsSym σ = Bool.true := by
  induction h generalizing v with
  | id i =>
    injection hroot with hi; subst hi
    exact ⟨v, hlook, hcon⟩
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hroot hmatch (by simp [Val.containsSym, hcon])

private theorem State.env_containsSym_of_update_not_insideAbs
    {Ω Ω' : State} {h : Hole} {w u' : Val} {id : Ident} {σ : SymId}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hlook' : Ω' id = some u')
    (hcon' : u'.containsSym σ = Bool.true) :
    (∃ id₀ u₀, Ω id₀ = some u₀ ∧ u₀.containsSym σ = Bool.true) ∨ w.containsSym σ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    simp only [State.set_apply] at hlook'
    split at hlook'
    · cases hlook'; exact Or.inr hcon'
    · exact Or.inl ⟨id, u', hlook', hcon'⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    obtain ⟨id₀, hroot₀⟩ := Hole.root_eq_id_of_not_insideAbs hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hlook' with hΩ | hw
      · exact Or.inl hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hw
        rcases hw with h₁ | h₂
        · exact Or.inr h₁
        · obtain ⟨u₀, hu₀, hcon₀⟩ := State.env_containsSym_of_lookup_root_id (σ := σ) hroot₀ hmatch
            (by simp [Val.containsSym, h₂])
          exact Or.inl ⟨id₀, u₀, hu₀, hcon₀⟩
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hlook' with hΩ | hw
      · exact Or.inl hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hw
        rcases hw with h₁ | h₂
        · obtain ⟨u₀, hu₀, hcon₀⟩ := State.env_containsSym_of_lookup_root_id (σ := σ) hroot₀ hmatch
            (by simp [Val.containsSym, h₁])
          exact Or.inl ⟨id₀, u₀, hu₀, hcon₀⟩
        · exact Or.inr h₂
    · simpa [Val.containsSym] using ih hnotAbs hupd hlook'
    · simpa [Val.containsSym] using ih hnotAbs hupd hlook'
    · simpa [Val.containsSym] using ih hnotAbs hupd hlook'
    · simpa [Val.containsSym] using ih hnotAbs hupd hlook'

private theorem EvalOp.env_containsSym_subset {m : SymMode} {Ω₀ : State} {op : Operand} {v : Val} {Ω₁ : State}
    (heval : EvalOp m Ω₀ op v Ω₁) {id : Ident} {u₁ : Val} {σ : SymId}
    (hlook₁ : Ω₁ id = some u₁) (hcon₁ : u₁.containsSym σ = Bool.true) :
    ∃ id₀ u₀, Ω₀ id₀ = some u₀ ∧ u₀.containsSym σ = Bool.true := by
  induction heval generalizing id u₁ with
  | move hres _ _ hupd _ =>
    have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
    rcases State.env_containsSym_of_update_not_insideAbs hnotAbs hupd hlook₁ hcon₁ with hΩ₀ | hbot
    · exact hΩ₀
    · simp [Val.containsSym] at hbot
  | copy _ _ | const _ =>
    exact ⟨id, u₁, hlook₁, hcon₁⟩
  | sumLeft _ ih | sumRight _ ih =>
    exact ih hlook₁ hcon₁
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨id_m, u_m, hm, hcm⟩ := ih₁ hlook₁ hcon₁
    exact ih₀ hm hcm

private theorem State.env_containsSym_conservation
    {Ω Ω' : State} {h : Hole} {v w u : Val} {id : Ident} {σ : SymId}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω')
    (hid : Ω id = some u)
    (hcon : u.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true ∨ ∃ id' u', Ω' id' = some u' ∧ u'.containsSym σ = Bool.true := by
  induction h generalizing v w Ω' with
  | id i =>
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    by_cases heq : id = i
    · subst heq
      rw [hid] at hlook
      injection hlook with hv; subst hv
      exact Or.inl hcon
    · exact Or.inr ⟨id, u, by rw [State.set_ne Ω w heq, hid], hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    obtain ⟨id₀, hroot₀⟩ := Hole.root_eq_id_of_not_insideAbs hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      injection hlook with hv; subst hv
      simp only [hpair] at hupd
      rcases ih hnotAbs hpair hupd with hpair_con | hΩ'
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hv₀ | hv₁
        · exact Or.inl hv₀
        · have hlook' := State.lookup_of_update hupd
          obtain ⟨u₀', hu₀', hcon₀'⟩ := State.env_containsSym_of_lookup_root_id (σ := σ) hroot₀ hlook'
            (by simp [Val.containsSym, hv₁])
          exact Or.inr ⟨id₀, u₀', hu₀', hcon₀'⟩
      · exact Or.inr hΩ'
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      injection hlook with hv; subst hv
      simp only [hpair] at hupd
      rcases ih hnotAbs hpair hupd with hpair_con | hΩ'
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hv₀ | hv₁
        · have hlook' := State.lookup_of_update hupd
          obtain ⟨u₀', hu₀', hcon₀'⟩ := State.env_containsSym_of_lookup_root_id (σ := σ) hroot₀ hlook'
            (by simp [Val.containsSym, hv₀])
          exact Or.inr ⟨id₀, u₀', hu₀', hcon₀'⟩
        · exact Or.inl hv₁
      · exact Or.inr hΩ'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      injection hlook with hv; subst hv
      simp only [hleft] at hupd
      have hres := ih hnotAbs hleft hupd
      simpa [Val.containsSym] using hres
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      injection hlook with hv; subst hv
      simp only [hright] at hupd
      have hres := ih hnotAbs hright hupd
      simpa [Val.containsSym] using hres
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      injection hlook with hv; subst hv
      simp only [hbor] at hupd
      have hres := ih hnotAbs hbor hupd
      simpa [Val.containsSym] using hres
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      injection hlook with hv; subst hv
      simp only [hloan] at hupd
      have hres := ih hnotAbs hloan hupd
      simpa [Val.containsSym] using hres

private theorem EvalOp.env_containsSym_conservation
    {m : SymMode} {Ω₀ : State} {op : Operand} {v : Val} {Ω₁ : State}
    (heval : EvalOp m Ω₀ op v Ω₁) {id : Ident} {u : Val} {σ : SymId}
    (hid : Ω₀ id = some u) (hcon : u.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true ∨ ∃ id' u', Ω₁ id' = some u' ∧ u'.containsSym σ = Bool.true := by
  induction heval generalizing id u with
  | move hres hlook _ hupd _ =>
    have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
    exact State.env_containsSym_conservation hnotAbs hlook hupd hid hcon
  | copy _ _ | const _ =>
    exact Or.inr ⟨id, u, hid, hcon⟩
  | sumLeft _ ih | sumRight _ ih =>
    exact (ih hid hcon).imp (fun h => by simpa [Val.containsSym] using h) (fun h => h)
  | pair _ _ _ ih₀ ih₁ =>
    rcases ih₀ hid hcon with hv₀ | ⟨id_m, u_m, hm, hcm⟩
    · exact Or.inl (by simp [Val.containsSym, hv₀])
    · rcases ih₁ hm hcm with hv₁ | hΩ₁
      · exact Or.inl (by simp [Val.containsSym, hv₁])
      · exact Or.inr hΩ₁

private theorem ResolvePlace.set_of_eq_none {Ω : State} {id : Ident}
    (hnone : Ω id = none) (w : Val) {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω.set id w) k p h := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => ResolvePlace (Ω.set id w) k p h)
    (fun k p h _ => ResolvePlaceIn (Ω.set id w) k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom
    have hne : Ident.var x ≠ id := by
      intro heq
      simp only [State.inDom, heq, hnone] at hdom
      cases hdom
    exact .base (by simp only [State.inDom, State.set_ne Ω w hne]; exact hdom)
  · intro k p h₀ v₀ v₁ _ hlook ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .projPairFst ih (by rw [State.lookup_set_ne_root Ω w hne, hlook])
  · intro k p h₀ v₀ v₁ _ hlook hfst ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .projPairSnd ih (by rw [State.lookup_set_ne_root Ω w hne, hlook]) hfst
  · intro k p h₀ v₀ τ₁ _ hlook ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .projSumLeft ih (by rw [State.lookup_set_ne_root Ω w hne, hlook])
  · intro k p h₀ v₀ τ₀ _ hlook ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .projSumRight ih (by rw [State.lookup_set_ne_root Ω w hne, hlook])
  · intro k p h₀ ℓ v₀ hk _ hlook ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .derefMutBorrow hk ih (by rw [State.lookup_set_ne_root Ω w hne, hlook])
  · intro p h₀ h_loan ℓ v₀ _ hlook hloan ih
    have hne₀ := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hne_loan := State.root_ne_id_of_lookup_of_eq_none hloan hnone
    exact .derefSharedBorrow ih
      (by rw [State.lookup_set_ne_root Ω w hne₀, hlook])
      (by rw [State.lookup_set_ne_root Ω w hne_loan, hloan])
  · intro k p h₀ _ ih
    exact .sub ih
  · intro p h₀ ℓ v₀ _ hlook ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .sharedLoan ih (by rw [State.lookup_set_ne_root Ω w hne, hlook])

private theorem ReadPlace.set_of_eq_none {Ω : State} {id : Ident}
    (hnone : Ω id = none) (w : Val) {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω.set id w) k p v := by
  cases hread with
  | mk hres hlook hsize =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .mk (hres.set_of_eq_none hnone w) (by rw [State.lookup_set_ne_root Ω w hne, hlook]) hsize

private theorem CopyVal.set_of_not_containsSym {m : SymMode} {Ω : State} {id : Ident} {w v v' : Val}
    (hcopy : CopyVal m Ω v v')
    (havoid : ∀ σ, v'.containsSym σ = Bool.true →
      (∀ id₀ u, Ω id₀ = some u → u.containsSym σ = Bool.false) →
      w.containsSym σ = Bool.false) :
    CopyVal m (Ω.set id w) v v' := by
  induction hcopy with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ => exact .sharedBorrow ℓ
  | sharedLoan _ ih => exact .sharedLoan (ih havoid)
  | sumLeft _ ih =>
    exact .sumLeft (ih (fun σ hv' hno => havoid σ (by simpa [Val.containsSym] using hv') hno))
  | sumRight _ ih =>
    exact .sumRight (ih (fun σ hv' hno => havoid σ (by simpa [Val.containsSym] using hv') hno))
  | pair _ _ hdisj ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun σ hv₀ hno => havoid σ (by simp [Val.containsSym, hv₀]) hno))
      (ih₁ (fun σ hv₁ hno => havoid σ (by simp [Val.containsSym, hv₁]) hno))
      hdisj
  | @sym σ σ' τ hm hfresh =>
    have hno_env : ∀ id₀ u, Ω id₀ = some u → u.containsSym σ' = Bool.false := by
      intro id₀ u hid₀
      cases hc : u.containsSym σ'
      · rfl
      · exact False.elim (hfresh (Or.inl ⟨id₀, u, hid₀, hc⟩))
    have hw : w.containsSym σ' = Bool.false :=
      havoid σ' (by simp [Val.containsSym]) hno_env
    have hfresh_set : (Ω.set id w).FreshSym σ' := by
      rintro (⟨id', u', hlook, hcon⟩ | ⟨A, hA, hcon⟩)
      · simp only [State.set_apply] at hlook
        split at hlook
        · cases hlook
          rw [hw] at hcon
          contradiction
        · exact hfresh (Or.inl ⟨id', u', hlook, hcon⟩)
      · exact hfresh (Or.inr ⟨A, hA, hcon⟩)
    exact .sym hm hfresh_set

private theorem EvalOp.set_of_eq_none {m : SymMode} {Ω₀ : State} {op : Operand} {v w : Val} {Ω₁ : State} {y₀ : Var}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hy₀ : Ω₀ (.var y₀) = none)
    (havoid : ∀ σ, v.containsSym σ = Bool.true →
      (∀ id u, Ω₀ id = some u → u.containsSym σ = Bool.false) →
      w.containsSym σ = Bool.false) :
    EvalOp m (Ω₀.set (.var y₀) w) op v (Ω₁.set (.var y₀) w) := by
  induction heval with
  | @move Ω_a Ω_b p h v_m hres hlook hvalid hupd hsize =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hy₀
    have hlook' : (Ω_a.set (.var y₀) w).lookup h = some v_m := by
      rw [State.lookup_set_ne_root Ω_a w hne, hlook]
    have hupd' : (Ω_a.set (.var y₀) w).update h (.bot p.ty) = some (Ω_b.set (.var y₀) w) := by
      rw [State.update_set_ne_root Ω_a w (.bot p.ty) hne, hupd]; rfl
    exact .move (hres.set_of_eq_none hy₀ w) hlook' hvalid hupd' hsize
  | copy hread hcopy =>
    exact .copy (hread.set_of_eq_none hy₀ w) (hcopy.set_of_not_containsSym havoid)
  | const l =>
    exact .const l
  | sumLeft _ ih =>
    exact .sumLeft (ih hy₀ (fun σ hv hno => havoid σ (by simpa [Val.containsSym] using hv) hno))
  | sumRight _ ih =>
    exact .sumRight (ih hy₀ (fun σ hv hno => havoid σ (by simpa [Val.containsSym] using hv) hno))
  | @pair Ω_a Ω_mid Ω_b op_a op_b v_a v_b heval_a _ hdisj_ab iha ihb =>
    have hy₀_mid : Ω_mid (.var y₀) = none :=
      (heval_a.id_none_iff (.var y₀)).mpr hy₀
    have havoid_a : ∀ σ, v_a.containsSym σ = Bool.true →
        (∀ id u, Ω_a id = some u → u.containsSym σ = Bool.false) →
        w.containsSym σ = Bool.false :=
      fun σ hv_a hno => havoid σ (by simp [Val.containsSym, hv_a]) hno
    have havoid_b : ∀ σ, v_b.containsSym σ = Bool.true →
        (∀ id u, Ω_mid id = some u → u.containsSym σ = Bool.false) →
        w.containsSym σ = Bool.false := by
      intro σ hv_b hno_mid
      apply havoid σ (by simp [Val.containsSym, hv_b])
      intro id u hid
      cases hcu : u.containsSym σ
      · rfl
      · rcases heval_a.env_containsSym_conservation hid hcu with hv_a | ⟨id', u', hmid', hcu'⟩
        · have hbad := hdisj_ab σ hv_a hno_mid
          rw [hv_b] at hbad
          cases hbad
        · have hbad := hno_mid id' u' hmid'
          rw [hcu'] at hbad
          cases hbad
    have hdisj_set : ∀ σ, v_a.containsSym σ = Bool.true →
        (∀ id u, (Ω_mid.set (.var y₀) w) id = some u → u.containsSym σ = Bool.false) →
        v_b.containsSym σ = Bool.false := by
      intro σ hv_a hno_set
      apply hdisj_ab σ hv_a
      intro id u hmid_id
      have hne_id : id ≠ .var y₀ := by
        intro heq; subst heq; rw [hy₀_mid] at hmid_id; cases hmid_id
      exact hno_set id u (by rw [State.set_ne Ω_mid w hne_id, hmid_id])
    exact .pair (iha hy₀ havoid_a) (ihb hy₀_mid havoid_b) hdisj_set

private theorem ResolvePlace.of_set_fresh_var {Ω : State} {y₀ : Var} {v₀ : Val}
    (_hy₀ : Ω (.var y₀) = none) (hv₀ : v₀.canTakeMutBor = Bool.true)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace (Ω.set (.var y₀) v₀) k p h)
    (hne_p : p.rootVar ≠ y₀) :
    ResolvePlace Ω k p h ∧ h.root ≠ .id (.var y₀) := by
  refine @ResolvePlace.rec (Ω.set (.var y₀) v₀)
    (fun k p h _ => p.rootVar ≠ y₀ → ResolvePlace Ω k p h ∧ h.root ≠ .id (.var y₀))
    (fun k p h _ => p.rootVar ≠ y₀ → ResolvePlaceIn Ω k p h ∧ h.root ≠ .id (.var y₀))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres hne_p
  · intro k x τ hdom hne
    have hne_id : Ident.var x ≠ .var y₀ := fun h => hne (Ident.var.inj h)
    have hdom' : Ω.inDom x := by
      simp only [State.inDom, State.set_ne Ω v₀ hne_id] at hdom
      exact hdom
    exact ⟨.base hdom', fun h => hne (Ident.var.inj (HoleRoot.id.inj h))⟩
  · intro k p h₀ w₀ w₁ _ hlook ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.projPairFst hp' hlook, hroot_ne⟩
  · intro k p h₀ w₀ w₁ _ hlook hfst ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.projPairSnd hp' hlook hfst, hroot_ne⟩
  · intro k p h₀ w₀ τ₁ _ hlook ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.projSumLeft hp' hlook, hroot_ne⟩
  · intro k p h₀ w₀ τ₀ _ hlook ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.projSumRight hp' hlook, hroot_ne⟩
  · intro k p h₀ ℓ w₀ hk _ hlook ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.derefMutBorrow hk hp' hlook, hroot_ne⟩
  · intro p h₀ h_loan ℓ w₀ _ hlook hloan ih hne
    obtain ⟨hp', hroot_ne₀⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne₀] at hlook
    have hroot_loan_ne : h_loan.root ≠ .id (.var y₀) :=
      State.root_ne_id_of_lookup_loanShr_of_canTakeMutBor (State.set_self Ω (.var y₀) v₀) hv₀ hloan
    rw [State.lookup_set_ne_root Ω v₀ hroot_loan_ne] at hloan
    exact ⟨.derefSharedBorrow hp' hlook hloan, hroot_loan_ne⟩
  · intro k p h₀ _ ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    exact ⟨.sub hp', hroot_ne⟩
  · intro p h₀ ℓ w₀ _ hlook ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.sharedLoan hp' hlook, hroot_ne⟩

private theorem ReadPlace.of_set_fresh_var {Ω : State} {y₀ : Var} {v₀ : Val}
    (hy₀ : Ω (.var y₀) = none) (hv₀ : v₀.canTakeMutBor = Bool.true)
    {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace (Ω.set (.var y₀) v₀) k p v)
    (hne_p : p.rootVar ≠ y₀) :
    ReadPlace Ω k p v := by
  cases hread with
  | mk hres hlook hsize =>
    obtain ⟨hres', hroot_ne⟩ := hres.of_set_fresh_var hy₀ hv₀ hne_p
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact .mk hres' hlook hsize

private theorem CopyVal.of_set_fresh_var {m : SymMode} {Ω : State} {y₀ : Var} {v₀ v v' : Val}
    (hy₀ : Ω (.var y₀) = none)
    (hcopy : CopyVal m (Ω.set (.var y₀) v₀) v v') :
    CopyVal m Ω v v' ∧ (∀ σ, v'.containsSym σ = Bool.true → v₀.containsSym σ = Bool.false) := by
  induction hcopy with
  | scalar l =>
    exact ⟨.scalar l, fun σ h => by simp [Val.containsSym] at h⟩
  | sharedBorrow ℓ =>
    exact ⟨.sharedBorrow ℓ, fun σ h => by simp [Val.containsSym] at h⟩
  | sharedLoan _ ih =>
    exact ⟨.sharedLoan ih.1, ih.2⟩
  | sumLeft _ ih =>
    exact ⟨.sumLeft ih.1, fun σ h => ih.2 σ (by simpa [Val.containsSym] using h)⟩
  | sumRight _ ih =>
    exact ⟨.sumRight ih.1, fun σ h => ih.2 σ (by simpa [Val.containsSym] using h)⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    refine ⟨.pair ih₀.1 ih₁.1 hdisj, ?_⟩
    intro σ h
    simp only [Val.containsSym, Bool.or_eq_true] at h
    exact h.elim (ih₀.2 σ) (ih₁.2 σ)
  | @sym σ σ' τ hm hfresh_set =>
    have hfresh : Ω.FreshSym σ' := by
      rintro (⟨id, u, hid, hcon⟩ | ⟨A, hA, hcon⟩)
      · have hne : id ≠ .var y₀ := by
          intro heq; subst heq; rw [hy₀] at hid; cases hid
        exact hfresh_set (Or.inl ⟨id, u, by rw [State.set_ne Ω v₀ hne, hid], hcon⟩)
      · exact hfresh_set (Or.inr ⟨A, hA, hcon⟩)
    refine ⟨.sym hm hfresh, ?_⟩
    intro σ₀ hcon
    simp only [Val.containsSym, beq_iff_eq] at hcon
    subst hcon
    cases hc : v₀.containsSym σ₀
    · rfl
    · exact False.elim (hfresh_set (Or.inl ⟨.var y₀, v₀, State.set_self Ω (.var y₀) v₀, hc⟩))

private theorem EvalOp.of_set_fresh_var {m : SymMode} {Ω₀ Ω₁' : State} {y₀ : Var} {v₀ v : Val} {op : Operand}
    (heval : EvalOp m (Ω₀.set (.var y₀) v₀) op v Ω₁')
    (hy₀ : Ω₀ (.var y₀) = none)
    (hv₀ : v₀.canTakeMutBor = Bool.true)
    (hop : op.containsVar y₀ = Bool.false) :
    ∃ Ω₁,
      Ω₁' = Ω₁.set (.var y₀) v₀ ∧
      Ω₁ (.var y₀) = none ∧
      EvalOp m Ω₀ op v Ω₁ ∧
      (∀ σ, v₀.containsSym σ = Bool.true →
        (∀ id w, Ω₀ id = some w → w.containsSym σ = Bool.false) →
        v.containsSym σ = Bool.false) := by
  induction op generalizing Ω₀ Ω₁' v with
  | move p =>
    simp only [Operand.containsVar, beq_eq_false_iff_ne] at hop
    cases heval with
    | @move _ _ _ h _ hres hlook hvalid hupd hsize =>
      obtain ⟨hres₀, hroot_ne⟩ := hres.of_set_fresh_var hy₀ hv₀ hop
      rw [State.lookup_set_ne_root Ω₀ v₀ hroot_ne] at hlook
      rw [State.update_set_ne_root Ω₀ v₀ (.bot p.ty) hroot_ne] at hupd
      cases hupd₀ : Ω₀.update h (.bot p.ty) with
      | none => simp [hupd₀] at hupd
      | some Ω₁ =>
        simp only [hupd₀, Option.map_some, Option.some.injEq] at hupd
        subst hupd
        have hy₀_1 : Ω₁ (.var y₀) = none :=
          (State.update_eq_none_iff hlook hupd₀ (.var y₀)).mpr hy₀
        have hroot_p := (hres₀.root_and_flags_of_ne_imm (by decide)).1
        refine ⟨Ω₁, rfl, hy₀_1, .move hres₀ hlook hvalid hupd₀ hsize, ?_⟩
        intro σ _ hno_Ω₀
        cases hcv : v.containsSym σ
        · rfl
        · obtain ⟨u, hu, hcu⟩ := State.env_containsSym_of_lookup_root_id hroot_p hlook hcv
          have hbad := hno_Ω₀ (.var p.rootVar) u hu
          rw [hcu] at hbad
          cases hbad
  | copy p =>
    simp only [Operand.containsVar, beq_eq_false_iff_ne] at hop
    cases heval with
    | copy hread hcopy =>
      have hread₀ := hread.of_set_fresh_var hy₀ hv₀ hop
      obtain ⟨hcopy₀, hdisj_copy⟩ := hcopy.of_set_fresh_var hy₀
      refine ⟨Ω₀, rfl, hy₀, .copy hread₀ hcopy₀, ?_⟩
      intro σ hv₀_sym _
      cases hcv : v.containsSym σ
      · rfl
      · have hbad := hdisj_copy σ hcv
        rw [hv₀_sym] at hbad
        cases hbad
  | lit l =>
    cases heval with
    | const _ =>
      exact ⟨Ω₀, rfl, hy₀, .const l, fun _ _ _ => rfl⟩
  | left op₀ τ₁ ih =>
    simp only [Operand.containsVar] at hop
    cases heval with
    | sumLeft heval₀ =>
      obtain ⟨Ω₁, rfl, hy₀_1, heval₀_un, havoid₀⟩ := ih heval₀ hy₀ hop
      exact ⟨Ω₁, rfl, hy₀_1, .sumLeft heval₀_un,
        fun σ hv₀_sym hno => by simpa [Val.containsSym] using havoid₀ σ hv₀_sym hno⟩
  | right op₀ τ₀ ih =>
    simp only [Operand.containsVar] at hop
    cases heval with
    | sumRight heval₀ =>
      obtain ⟨Ω₁, rfl, hy₀_1, heval₀_un, havoid₀⟩ := ih heval₀ hy₀ hop
      exact ⟨Ω₁, rfl, hy₀_1, .sumRight heval₀_un,
        fun σ hv₀_sym hno => by simpa [Val.containsSym] using havoid₀ σ hv₀_sym hno⟩
  | pair op_a op_b iha ihb =>
    simp only [Operand.containsVar, Bool.or_eq_false_iff] at hop
    cases heval with
    | @pair _ Ω_mid' _ _ _ v_a v_b heval_a heval_b hdisj_ab =>
      obtain ⟨Ω_mid, rfl, hy₀_mid, heval_a₀, havoid_a⟩ := iha heval_a hy₀ hop.1
      obtain ⟨Ω₁, rfl, hy₀_1, heval_b₀, havoid_b⟩ := ihb heval_b hy₀_mid hop.2
      have hdisj_ab₀ : ∀ σ, v_a.containsSym σ = Bool.true →
          (∀ id w, Ω_mid id = some w → w.containsSym σ = Bool.false) →
          v_b.containsSym σ = Bool.false := by
        intro σ hv_a hno_mid
        cases hv₀_sym : v₀.containsSym σ
        · apply hdisj_ab σ hv_a
          intro id w hlook
          simp only [State.set_apply] at hlook
          split at hlook
          · cases hlook; exact hv₀_sym
          · exact hno_mid id w hlook
        · exact havoid_b σ hv₀_sym hno_mid
      refine ⟨Ω₁, rfl, hy₀_1, .pair heval_a₀ heval_b₀ hdisj_ab₀, ?_⟩
      intro σ hv₀_sym hno_Ω₀
      have hva_false : v_a.containsSym σ = Bool.false := havoid_a σ hv₀_sym hno_Ω₀
      have hno_mid : ∀ id w, Ω_mid id = some w → w.containsSym σ = Bool.false := by
        intro id w hmid_w
        cases hcw : w.containsSym σ
        · rfl
        · obtain ⟨id₀, u₀, hu₀, hcu₀⟩ := heval_a₀.env_containsSym_subset hmid_w hcw
          have hbad := hno_Ω₀ id₀ u₀ hu₀
          rw [hcu₀] at hbad
          cases hbad
      have hvb_false : v_b.containsSym σ = Bool.false := havoid_b σ hv₀_sym hno_mid
      simp [Val.containsSym, hva_false, hvb_false]

/-! ### `RvalEdgeCaseHyp`, `EvalOp.preserves_rel`, and `PassArgs.preserves_rel` (Lemma C.1a) -/

/-- Hypothesis bundle capturing the remaining rvalue/copy preservation subcases across `StateRel`
    (discharged once the side-condition refinements in `Refinement.lean` / `Semantics.lean` are applied). -/
structure RvalEdgeCaseHyp : Prop where
  matchBranch_preserves :
    ∀ {Ω_l Ω_r : State} {p : Place} {v_r : Val} {s₀ s₁ s : Stmt},
      StateRel Ω_l Ω_r →
      ReadPlace Ω_r .imm p v_r →
      MatchBranch v_r s₀ s₁ s →
      ∃ v_l, ReadPlace Ω_l .imm p v_l ∧ MatchBranch v_l s₀ s₁ s

  copy_preserves :
    ∀ {Ω_l Ω_r : State} {p : Place} {v_r v'_r : Val},
      StateRel Ω_l Ω_r →
      ReadPlace Ω_r .imm p v_r →
      CopyVal .llbcPlus Ω_r v_r v'_r →
      ∃ v_l v'_l,
        ReadPlace Ω_l .imm p v_l ∧
        CopyVal .llbcPlus Ω_l v_l v'_l ∧
        ValStateRel v'_l Ω_l v'_r Ω_r

  mutBorrow_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole} {v_l v_r : Val} {ℓ_r : Loan} {τ : Ty},
      StateRel Ω_l Ω_r →
      ResolvePlace Ω_l .mut p h →
      ResolvePlace Ω_r .mut p h →
      Ω_l.lookup h = some v_l →
      Ω_r.lookup h = some v_r →
      v_l.canTakeMutBor = Bool.true →
      v_r.canTakeMutBor = Bool.true →
      Ω_r.FreshLoan ℓ_r →
      Ω_r.update h (.loanMut ℓ_r τ) = some Ω'_r →
      v_l.sizeof = τ.sizeof →
      v_r.sizeof = τ.sizeof →
      ∃ ℓ_l Ω'_l,
        Ω_l.FreshLoan ℓ_l ∧
        Ω_l.update h (.loanMut ℓ_l τ) = some Ω'_l ∧
        ValStateRel (.borrowMut ℓ_l v_l) Ω'_l (.borrowMut ℓ_r v_r) Ω'_r

  sharedBorrow_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {p : Place} {h_r : Hole} {v_r v'_r : Val} {ℓ_r : Loan},
      StateRel Ω_l Ω_r →
      ResolvePlace Ω_r .imm p h_r →
      Ω_r.lookup h_r = some v_r →
      v_r.canTakeImmBor = Bool.true →
      SharedLoanStep Ω_r v_r v'_r ℓ_r →
      Ω_r.update h_r v'_r = some Ω'_r →
      ∃ h_l v_l v'_l ℓ_l Ω'_l,
        ResolvePlace Ω_l .imm p h_l ∧
        Ω_l.lookup h_l = some v_l ∧
        v_l.canTakeImmBor = Bool.true ∧
        SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
        Ω_l.update h_l v'_l = some Ω'_l ∧
        ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r

  reservedBorrow_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole} {v_l v_r v'_r : Val} {ℓ_r : Loan},
      StateRel Ω_l Ω_r →
      ResolvePlace Ω_l .mut p h →
      ResolvePlace Ω_r .mut p h →
      Ω_l.lookup h = some v_l →
      Ω_r.lookup h = some v_r →
      v_l.canTakeImmBor = Bool.true →
      v_r.canTakeImmBor = Bool.true →
      SharedLoanStep Ω_r v_r v'_r ℓ_r →
      Ω_r.update h v'_r = some Ω'_r →
      ∃ v'_l ℓ_l Ω'_l,
        SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
        Ω_l.update h v'_l = some Ω'_l ∧
        ValStateRel (.borrowRes ℓ_l) Ω'_l (.borrowRes ℓ_r) Ω'_r

/-- `ReadPlace` with `MatchBranch` preserves `StateRel` (used in `StepEvalStmt.matchSum`). -/
theorem ReadPlace.matchBranch_preserves_rel (hhyp : RvalEdgeCaseHyp)
    {Ω_l Ω_r : State} {p : Place} {v_r : Val} {s₀ s₁ s : Stmt}
    (hrel : StateRel Ω_l Ω_r)
    (hread_r : ReadPlace Ω_r .imm p v_r)
    (hbranch_r : MatchBranch v_r s₀ s₁ s) :
    ∃ v_l, ReadPlace Ω_l .imm p v_l ∧ MatchBranch v_l s₀ s₁ s :=
  hhyp.matchBranch_preserves hrel hread_r hbranch_r

/-- `ReadPlace` + `CopyVal` preserves `StateRel` and produces `ValStateRel`-related copies. -/
theorem ReadPlace.copy_preserves_rel (hhyp : RvalEdgeCaseHyp)
    {Ω_l Ω_r : State} {p : Place} {v_r v'_r : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hread_r : ReadPlace Ω_r .imm p v_r)
    (hcopy_r : CopyVal .llbcPlus Ω_r v_r v'_r) :
    ∃ v_l v'_l,
      ReadPlace Ω_l .imm p v_l ∧
      CopyVal .llbcPlus Ω_l v_l v'_l ∧
      ValStateRel v'_l Ω_l v'_r Ω_r :=
  hhyp.copy_preserves hrel hread_r hcopy_r

/-- **Lemma C.1a (`EvalOp.preserves_rel`, arXiv:2404.02680)**:
    If `StateRel Ω_l Ω_r` and `EvalOp .llbcPlus Ω_r op v_r Ω'_r`, then there exist `v_l, Ω'_l`
    such that `EvalOp .llbcPlus Ω_l op v_l Ω'_l` and `ValStateRel v_l Ω'_l v_r Ω'_r`. -/
theorem EvalOp.preserves_rel (hhyp : RvalEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {op : Operand} {v_r : Val}
    (hrel : StateRel Ω_l Ω_r)
    (heval : EvalOp .llbcPlus Ω_r op v_r Ω'_r) :
    ∃ v_l Ω'_l, EvalOp .llbcPlus Ω_l op v_l Ω'_l ∧ ValStateRel v_l Ω'_l v_r Ω'_r := by
  induction op generalizing Ω_l Ω_r Ω'_r v_r with
  | move p =>
    cases heval with
    | move hres_r hlook_r hvalid_r hupd_r hsize_r =>
      exact EvalOp.move_preserves_rel hrel hres_r hlook_r hvalid_r hupd_r hsize_r
  | copy p =>
    cases heval with
    | copy hread_r hcopy_r =>
      obtain ⟨v_l, v'_l, hread_l, hcopy_l, hval_rel⟩ :=
        ReadPlace.copy_preserves_rel hhyp hrel hread_r hcopy_r
      exact ⟨v'_l, Ω_l, .copy hread_l hcopy_l, hval_rel⟩
  | lit l =>
    cases heval with
    | const _ =>
      exact ⟨.lit l, Ω_l, .const l, ValStateRel.of_isAnonClearable hrel rfl⟩
  | left op₀ τ₁ ih =>
    cases heval with
    | sumLeft heval₀ =>
      obtain ⟨v_l, Ω'_l, heval_l, hval_rel⟩ := ih hrel heval₀
      exact ⟨.left v_l τ₁, Ω'_l, .sumLeft heval_l, hval_rel.sumLeft τ₁⟩
  | right op₀ τ₀ ih =>
    cases heval with
    | sumRight heval₀ =>
      obtain ⟨v_l, Ω'_l, heval_l, hval_rel⟩ := ih hrel heval₀
      exact ⟨.right v_l τ₀, Ω'_l, .sumRight heval_l, hval_rel.sumRight τ₀⟩
  | pair op₀ op₁ ih₀ ih₁ =>
    cases heval with
    | @pair _ Ω₁_r Ω₂_r _ _ v₀_r v₁_r heval₀_r heval₁_r hdisj_r =>
      obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := ih₀ hrel heval₀_r
      let k₀ := max Ω₁_l.freshVarShift (max Ω₁_r.freshVarShift (op₁.maxVarLen + 1))
      let y₀ := shiftVar k₀ "_tmp"
      have hy₀_l : Ω₁_l (.var y₀) = none :=
        State.fresh_of_freshVarShift_le (Nat.le_max_left _ _) "_tmp"
      have hy₀_r : Ω₁_r (.var y₀) = none :=
        State.fresh_of_freshVarShift_le
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) "_tmp"
      have hop₁_y₀ : op₁.containsVar y₀ = Bool.false := by
        apply Operand.containsVar_false_of_maxVarLen_lt
        dsimp [y₀]
        rw [shiftVar_length]
        have hk₀ : op₁.maxVarLen + 1 ≤ k₀ :=
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        omega
      have havoid_r : ∀ σ, v₁_r.containsSym σ = Bool.true →
          (∀ id u, Ω₁_r id = some u → u.containsSym σ = Bool.false) →
          v₀_r.containsSym σ = Bool.false := by
        intro σ hv₁ hno₁
        cases hv₀ : v₀_r.containsSym σ
        · rfl
        · have hbad := hdisj_r σ hv₀ hno₁
          rw [hv₁] at hbad
          cases hbad
      have heval₁_r_set := heval₁_r.set_of_eq_none hy₀_r havoid_r
      obtain ⟨v₁_l, Ω₂_l', heval₁_l_set, hval₁⟩ := ih₁ (hval₀ y₀ hy₀_l hy₀_r) heval₁_r_set
      obtain ⟨Ω₂_l, rfl, hy₀_2_l, heval₁_l, hdisj_l⟩ :=
        EvalOp.of_set_fresh_var heval₁_l_set hy₀_l heval₀_l.canTakeMutBor_true hop₁_y₀
      have hy₀_2_r : Ω'_r (.var y₀) = none :=
        (heval₁_r.id_none_iff (.var y₀)).mpr hy₀_r
      obtain ⟨x₀, hne_x₀y₀, hx₀_l, hx₀_r⟩ := State.exists_fresh_var_ne Ω₂_l Ω'_r y₀
      have hne_y₀x₀ : y₀ ≠ x₀ := hne_x₀y₀.symm
      obtain ⟨y₁, hne_y₁y₀, hy₁_tmp_l, hy₁_tmp_r⟩ :=
        State.exists_fresh_var_ne
          ((Ω₂_l.set (.var y₀) v₀_l).set (.var x₀) .unit)
          ((Ω'_r.set (.var y₀) v₀_r).set (.var x₀) .unit)
          y₀
      have hne_y₁x₀ : y₁ ≠ x₀ := by
        intro heq
        subst heq
        rw [State.set_self] at hy₁_tmp_l
        cases hy₁_tmp_l
      have hy₁_set_l : (Ω₂_l.set (.var y₀) v₀_l) (.var y₁) = none := by
        rw [State.set_ne _ _ (fun h => hne_y₁x₀ (Ident.var.inj h))] at hy₁_tmp_l
        exact hy₁_tmp_l
      have hy₁_set_r : (Ω'_r.set (.var y₀) v₀_r) (.var y₁) = none := by
        rw [State.set_ne _ _ (fun h => hne_y₁x₀ (Ident.var.inj h))] at hy₁_tmp_r
        exact hy₁_tmp_r
      have hy₁_2_l : Ω₂_l (.var y₁) = none := by
        rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h))] at hy₁_set_l
        exact hy₁_set_l
      have hy₁_2_r : Ω'_r (.var y₁) = none := by
        rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h))] at hy₁_set_r
        exact hy₁_set_r
      have hrel_pair_x₀ : StateRel
          (Ω₂_l.set (.var x₀) (.pair v₀_l v₁_l))
          (Ω'_r.set (.var x₀) (.pair v₀_r v₁_r)) :=
        StateRel.double_swap hne_y₀x₀ hne_y₁x₀ hne_y₁y₀
          hx₀_l hx₀_r hy₀_2_l hy₀_2_r hy₁_2_l hy₁_2_r
          (hval₁ y₁ hy₁_set_l hy₁_set_r)
      exact ⟨.pair v₀_l v₁_l, Ω₂_l, .pair heval₀_l heval₁_l hdisj_l,
        ValStateRel.of_set_fresh_var hx₀_l hx₀_r hrel_pair_x₀⟩

/-- `PassArgs` preserves `StateRel` in `.llbcPlus`. -/
theorem PassArgs.preserves_rel (hhyp : RvalEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {params : List (Var × Ty)} {args : List Operand}
    (hrel : StateRel Ω_l Ω_r)
    (hpass : PassArgs .llbcPlus Ω_r params args Ω'_r) :
    ∃ Ω'_l, PassArgs .llbcPlus Ω_l params args Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hpass generalizing Ω_l with
  | nil _ =>
    exact ⟨Ω_l, .nil Ω_l, hrel⟩
  | @cons Ω₀_r Ω₁_r Ω₂_r x τ xs op ops v_r hop_r hfresh_r _ hsize_r ih =>
    obtain ⟨v_l, Ω₁_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hrel hop_r
    have hsize_l : v_l.sizeof = τ.sizeof := hval_rel.sizeof_eq.trans hsize_r
    have hfresh_l : Ω₁_l (.var x) = none := by
      cases hx_l : Ω₁_l (.var x) with
      | none => rfl
      | some w_l =>
        obtain ⟨y, _, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω₁_l Ω₁_r x
        have hrel_y := hval_rel y hy_l hy_r
        have hne_xy : Ident.var x ≠ .var y := by
          intro h; exact absurd (Ident.var.inj h).symm ‹y ≠ x›
        have hsome_l : ((Ω₁_l.set (.var y) v_l) (.var x)).isSome := by
          rw [State.set_ne _ _ hne_xy, hx_l]; rfl
        have hsome_r : ((Ω₁_r.set (.var y) v_r) (.var x)).isSome :=
          (hrel_y.inDom_iff x).mp hsome_l
        rw [State.set_ne _ _ hne_xy, hfresh_r] at hsome_r
        cases hsome_r
    have hrel₁ : StateRel (Ω₁_l.set (.var x) v_l) (Ω₁_r.set (.var x) v_r) :=
      hval_rel x hfresh_l hfresh_r
    obtain ⟨Ω₂_l, hrest_l, hrel₂⟩ := ih hrel₁
    exact ⟨Ω₂_l, .cons hop_l hfresh_l hrest_l hsize_l, hrel₂⟩

/-! ## Section 4: `EvalRval.preserves_rel` (Lemma C.1b of arXiv:2404.02680) -/

/-- **Lemma C.1b (`EvalRval.preserves_rel`, arXiv:2404.02680)**:
    If `StateRel Ω_l Ω_r` and `EvalRval .llbcPlus Ω_r rv v_r Ω'_r`, then there exist `v_l, Ω'_l`
    such that `EvalRval .llbcPlus Ω_l rv v_l Ω'_l` and `ValStateRel v_l Ω'_l v_r Ω'_r`. -/
theorem EvalRval.preserves_rel (hhyp : RvalEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {rv : Rval} {v_r : Val}
    (hΩ_l : Ω_l.isConcrete)
    (hrel : StateRel Ω_l Ω_r)
    (heval : EvalRval .llbcPlus Ω_r rv v_r Ω'_r) :
    ∃ v_l Ω'_l, EvalRval .llbcPlus Ω_l rv v_l Ω'_l ∧ ValStateRel v_l Ω'_l v_r Ω'_r := by
  cases heval with
  | op hop_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hrel hop_r
    exact ⟨v_l, Ω'_l, .op hop_l, hval_rel⟩
  | mutBorrow hres_r hlook_r hvalid_r hfresh_r hupd_r hsize_r =>
    have hk : (Cap.mut : Cap) ≠ .imm := by decide
    have hres_l : ResolvePlace Ω_l .mut _ _ := hres_r.of_stateRel_ne_imm hrel hk
    obtain ⟨hroot, _, hnotShr, _, _⟩ := hres_r.root_and_flags_of_ne_imm hk
    obtain ⟨v_l, hlook_l, href⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
    have hvalid_l : v_l.canTakeMutBor = Bool.true := href.2.2.1 hvalid_r
    have hsize_l : v_l.sizeof = _ := href.1.trans hsize_r
    obtain ⟨ℓ_l, Ω'_l, hfresh_l, hupd_l, hval_rel⟩ :=
      hhyp.mutBorrow_preserves hrel hres_l hres_r hlook_l hlook_r hvalid_l hvalid_r
        hfresh_r hupd_r hsize_l hsize_r
    exact ⟨.borrowMut ℓ_l v_l, Ω'_l,
      .mutBorrow hres_l hlook_l hvalid_l hfresh_l hupd_l hsize_l, hval_rel⟩
  | sharedBorrow hres_r hlook_r hvalid_r hloan_r hupd_r _ =>
    obtain ⟨h_l, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, hvalid_l, hloan_l, hupd_l, hval_rel⟩ :=
      hhyp.sharedBorrow_preserves hrel hres_r hlook_r hvalid_r hloan_r hupd_r
    exact ⟨.borrowShr ℓ_l, Ω'_l,
      .sharedBorrow hres_l hlook_l hvalid_l hloan_l hupd_l (Hole.uniqueAbsIn_of_abs_nil hΩ_l.1), hval_rel⟩
  | reservedBorrow hres_r hlook_r hvalid_r hloan_r hupd_r =>
    have hk : (Cap.mut : Cap) ≠ .imm := by decide
    have hres_l : ResolvePlace Ω_l .mut _ _ := hres_r.of_stateRel_ne_imm hrel hk
    obtain ⟨hroot, _, hnotShr, _, _⟩ := hres_r.root_and_flags_of_ne_imm hk
    obtain ⟨v_l, hlook_l, href⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
    have hvalid_l : v_l.canTakeImmBor = Bool.true := href.2.2.2.1 hvalid_r
    obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval_rel⟩ :=
      hhyp.reservedBorrow_preserves hrel hres_l hres_r hlook_l hlook_r hvalid_l hvalid_r
        hloan_r hupd_r
    exact ⟨.borrowRes ℓ_l, Ω'_l,
      .reservedBorrow hres_l hlook_l hvalid_l hloan_l hupd_l, hval_rel⟩
  | unOpNeg hop_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hrel hop_r
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨.int _, Ω'_l, .unOpNeg hop_l, ValStateRel.of_isAnonClearable hrel' rfl⟩
  | unOpNot hop_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hrel hop_r
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨.lit (.bool _), Ω'_l, .unOpNot hop_l, ValStateRel.of_isAnonClearable hrel' rfl⟩
  | binOpAdd heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.int _, Ω₂_l, .binOpAdd heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpSub heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.int _, Ω₂_l, .binOpSub heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpMul heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.int _, Ω₂_l, .binOpMul heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpLe heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.lit (.bool _), Ω₂_l, .binOpLe heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpEq heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.lit (.bool _), Ω₂_l, .binOpEq heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | unOpNegSym _ hop_r hfresh_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hrel hop_r
    have ⟨hv_conc, _, _⟩ := hop_l.to_llbc_of_isConcrete hΩ_l
    obtain ⟨n, rfl, hrel'⟩ := ValStateRel.int_inv_of_sym_int_of_isConcrete hval_rel hv_conc
    refine ⟨.int (-n), Ω'_l, .unOpNeg hop_l, ?_⟩
    exact ValStateRel.toSymbolic hrel' rfl hfresh_r rfl rfl rfl
  | unOpNotSym _ hop_r hfresh_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hrel hop_r
    have ⟨hv_conc, _, _⟩ := hop_l.to_llbc_of_isConcrete hΩ_l
    obtain ⟨b, rfl, hrel'⟩ := ValStateRel.bool_inv_of_sym_bool_of_isConcrete hval_rel hv_conc
    refine ⟨.lit (.bool (!b)), Ω'_l, .unOpNot hop_l, ?_⟩
    exact ValStateRel.toSymbolic hrel' rfl hfresh_r rfl rfl rfl
  | binOpArithSym _ hbop heval₀_r heval₁_r hv₀ hv₁ _ hfresh_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hrel heval₀_r
    have ⟨hv₀_conc, hΩ₁_conc, _⟩ := heval₀_l.to_llbc_of_isConcrete hΩ_l
    obtain ⟨n₀, rfl, hrel₁⟩ := ValStateRel.int_inv_of_isIntOrSymInt_of_isConcrete hval₀ hv₀ hv₀_conc
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp hrel₁ heval₁_r
    have ⟨hv₁_conc, _, _⟩ := heval₁_l.to_llbc_of_isConcrete hΩ₁_conc
    obtain ⟨n₁, rfl, hrel₂⟩ := ValStateRel.int_inv_of_isIntOrSymInt_of_isConcrete hval₁ hv₁ hv₁_conc
    exact test_binop_arith_concrete hbop heval₀_l heval₁_l hrel₂ hfresh_r
  | binOpCmpSym _ hbop heval₀_r heval₁_r hv₀ hv₁ _ hfresh_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hrel heval₀_r
    have ⟨hv₀_conc, hΩ₁_conc, _⟩ := heval₀_l.to_llbc_of_isConcrete hΩ_l
    obtain ⟨n₀, rfl, hrel₁⟩ := ValStateRel.int_inv_of_isIntOrSymInt_of_isConcrete hval₀ hv₀ hv₀_conc
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp hrel₁ heval₁_r
    have ⟨hv₁_conc, _, _⟩ := heval₁_l.to_llbc_of_isConcrete hΩ₁_conc
    obtain ⟨n₁, rfl, hrel₂⟩ := ValStateRel.int_inv_of_isIntOrSymInt_of_isConcrete hval₁ hv₁ hv₁_conc
    exact test_binop_cmp_concrete hbop heval₀_l heval₁_l hrel₂ hfresh_r

/-- Multi-step reorganization star closure `Ω₀ ⊢_m^* Ω₁`. -/
inductive ReorgStar (m : SymMode) : State → State → Prop where
  | refl (Ω : State) :
      ReorgStar m Ω Ω
  | step {Ω₀ Ω₁ Ω₂ : State}
      (hhead : Reorg m Ω₀ Ω₁)
      (htail : ReorgStar m Ω₁ Ω₂) :
      ReorgStar m Ω₀ Ω₂

/-- Prepending `ReorgStar m Ω₀ Ω₁` to `StepEvalStmt m prog (n + 1) Ω₁ s res`. -/
theorem StepEvalStmt.reorgStar {m : SymMode} {prog : Prog} {n : Nat}
    {Ω₀ Ω₁ : State} {s : Stmt} {res : StepResult}
    (hreorg : ReorgStar m Ω₀ Ω₁)
    (heval : StepEvalStmt m prog (n + 1) Ω₁ s res) :
    StepEvalStmt m prog (n + 1) Ω₀ s res := by
  induction hreorg with
  | refl _ => exact heval
  | step hhead _ ih => exact .reorg hhead (ih heval)

theorem ReorgStar.isConcrete {m : SymMode} {Ω Ω' : State}
    (hΩ : Ω.isConcrete) (h : ReorgStar m Ω Ω') : Ω'.isConcrete := by
  induction h with
  | refl _ => exact hΩ
  | step hhead _ ih => exact ih (hhead.to_llbc_of_isConcrete hΩ).1

/-! ## Section 5: `StepEvalStmt.preserves_rel_of_reorg` (Theorem C.4 of arXiv:2404.02680) -/

/-- **Theorem C.4 (`StepEvalStmt.preserves_rel_of_reorg`, Appendix C of arXiv:2404.02680)**:
    Parameterized by `Reorg .llbcPlus` preservation (`hreorg_pres`) and `RvalEdgeCaseHyp` (`hhyp`),
    step-indexed statement evaluation `StepEvalStmt .llbcPlus` preserves `StateRel`. -/
theorem StepEvalStmt.preserves_rel_of_reorg
    (hhyp : RvalEdgeCaseHyp)
    (hreorg_pres : ∀ {Ω_l Ω_r Ω'_r : State},
      StateRel Ω_l Ω_r → Reorg .llbcPlus Ω_r Ω'_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r)
    {prog : Prog} {n : Nat} {Ω_l Ω_r : State} {s : Stmt} {res_r : StepResult}
    (hΩ_l : Ω_l.isConcrete)
    (hrel : StateRel Ω_l Ω_r)
    (heval : StepEvalStmt .llbcPlus prog n Ω_r s res_r) :
    ∃ res_l, StepEvalStmt .llbcPlus prog n Ω_l s res_l ∧ StepResultRel res_l res_r := by
  induction heval generalizing Ω_l with
  | zero _ s₀ =>
    exact ⟨.div, .zero Ω_l s₀, .div⟩
  | reorg hreorg _ ih =>
    obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := hreorg_pres hrel hreorg
    have hΩ₁_l := (hreorg_l.to_llbc_of_isConcrete hΩ_l).1
    obtain ⟨res_l, heval_l, hres_rel⟩ := ih hΩ₁_l hrel₁
    exact ⟨res_l, .reorg hreorg_l heval_l, hres_rel⟩
  | skip n₀ _ =>
    exact ⟨.done .unit Ω_l, .skip n₀ Ω_l, .done hrel⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hΩ_l hrel
    cases hrel₀ with
    | done hrel₁ =>
      have hΩ₁_l := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l hs₀_l).1 _ _ rfl
      obtain ⟨res₁_l, hs₁_l, hrel₁'⟩ := ih₁ hΩ₁_l hrel₁
      exact ⟨res₁_l, .seqUnit hs₀_l hs₁_l, hrel₁'⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hΩ_l hrel
    cases hrel₀ with
    | done hrel₁ =>
      exact ⟨_, .seqPropagate hr hs₀_l, .done hrel₁⟩
  | seqDiv _ ih₀ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hΩ_l hrel
    cases hrel₀ with
    | div =>
      exact ⟨.div, .seqDiv hs₀_l, .div⟩
  | ifTrue hcond _ ih =>
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hrel hcond
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    have hΩ'_l := (hcond_l.to_llbc_of_isConcrete hΩ_l).2.1
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ'_l hrel'
    exact ⟨res_l, .ifTrue hcond_l hs_l, hres_rel⟩
  | ifFalse hcond _ ih =>
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hrel hcond
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    have hΩ'_l := (hcond_l.to_llbc_of_isConcrete hΩ_l).2.1
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ'_l hrel'
    exact ⟨res_l, .ifFalse hcond_l hs_l, hres_rel⟩
  | matchSum hread hbranch _ ih =>
    obtain ⟨v_l, hread_l, hbranch_l⟩ := ReadPlace.matchBranch_preserves_rel hhyp hrel hread hbranch
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hrel
    exact ⟨res_l, .matchSum hread_l hbranch_l hs_l, hres_rel⟩
  | output hread hcopy =>
    obtain ⟨v_l, v'_l, hread_l, hcopy_l, _⟩ := ReadPlace.copy_preserves_rel hhyp hrel hread hcopy
    exact ⟨.done .unit Ω_l, .output hread_l hcopy_l, .done hrel⟩
  | assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨v_l, Ω'_l, hrv_l, hval_rel⟩ := EvalRval.preserves_rel hhyp hΩ_l hrel hrv
    have hwrite_r : AssignWrite _ _ _ _ :=
      ⟨_, _, _, _, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v⟩
    obtain ⟨_, ⟨h_l, v_p_l, Ω''_l, u_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, rfl, hsize_p_l, hsize_v_l⟩, hrel_out⟩ :=
      AssignWrite.preserves_rel hval_rel hwrite_r hrv.canBeRval_true
    exact ⟨_, .assign hrv_l hres_l hlook_l hover_l hupd_l hfresh_l hsize_p_l hsize_v_l, .done hrel_out⟩
  | ret n₀ _ =>
    exact ⟨.done .ret Ω_l, .ret n₀ Ω_l, .done hrel⟩
  | panic n₀ _ =>
    exact ⟨.done .panic Ω_l, .panic n₀ Ω_l, .done hrel⟩
  | brk n₀ _ i =>
    exact ⟨.done (.brk i) Ω_l, .brk n₀ Ω_l i, .done hrel⟩
  | cont n₀ _ i =>
    exact ⟨.done (.cont i) Ω_l, .cont n₀ Ω_l i, .done hrel⟩
  | loopBreakInner _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopBreakInner hs_l, .done hrel'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopBreakOuter hs_l, .done hrel'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨res₁_l, hs₁_l, hrel₁⟩ := ih₁ hΩ_l hrel
    cases hrel₁ with
    | done hrel₁' =>
      have hΩ₁_l := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l hs₁_l).1 _ _ rfl
      obtain ⟨res₂_l, hs₂_l, hrel₂⟩ := ih₂ hΩ₁_l hrel₁'
      exact ⟨res₂_l, .loopContinueInner hs₁_l hs₂_l, hrel₂⟩
  | loopContinueOuter _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopContinueOuter hs_l, .done hrel'⟩
  | loopPanic _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopPanic hs_l, .done hrel'⟩
  | loopReturn _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopReturn hs_l, .done hrel'⟩
  | loopDiv _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hrel
    cases hres_rel with
    | div =>
      exact ⟨.div, .loopDiv hs_l, .div⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := PassArgs.preserves_rel hhyp hrel hargs
    have hΩ₁_l := (hargs_l.to_llbc_of_isConcrete hΩ_l).1
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    have hΩ₂_l := hinit_l.isConcrete hΩ₁_l
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hΩ₂_l hrel₂
    cases hrel₃ with
    | done hrel₃' =>
      obtain ⟨Ω₄_l, hdrop_l, hrel₄⟩ := hdrop.preserves_rel hrel₃'
      obtain ⟨Ω₅_l, hpop_l, hrel₅⟩ := hpop.preserves_rel hrel₄
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l hdrop_l hpop_l
      exact ⟨_, .callRet hfd hargs_l hinit_l hbody_l hdrop_l hpop_l, .done hrel₅⟩
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := PassArgs.preserves_rel hhyp hrel hargs
    have hΩ₁_l := (hargs_l.to_llbc_of_isConcrete hΩ_l).1
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    have hΩ₂_l := hinit_l.isConcrete hΩ₁_l
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hΩ₂_l hrel₂
    cases hrel₃ with
    | done hrel₃' =>
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l
      exact ⟨_, .callPanic hfd hargs_l hinit_l hbody_l, .done hrel₃'⟩
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := PassArgs.preserves_rel hhyp hrel hargs
    have hΩ₁_l := (hargs_l.to_llbc_of_isConcrete hΩ_l).1
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    have hΩ₂_l := hinit_l.isConcrete hΩ₁_l
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hΩ₂_l hrel₂
    cases hrel₃ with
    | div =>
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l
      exact ⟨.div, .callDiv hfd hargs_l hinit_l hbody_l, .div⟩

/-! ## Section 6: Discharging `RvalEdgeCaseHyp` (Milestone A-1: `matchBranch_preserves`, `copy_preserves`, `mutBorrow_preserves`) -/

/-! ### Part 1: Single-Step `State.ImmStepRel` Infrastructure and `matchBranch_preserves_holds` -/

private theorem Val.hasNoLoansOrBorrows_of_isPlainVal_priv {v : Val}
    (h : v.isPlainVal = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih =>
    exact ih (by simpa [Val.isPlainVal] using h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at h

private theorem Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows_priv {v : Val}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.hasNoLoansOrBorrows] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.hasNoLoansOrBorrows] at hv
    simp [Val.containsBorrowShrRes, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoLoansOrBorrows] at hv

private theorem Val.containsLoan_false_of_hasNoLoansOrBorrows_priv {v : Val}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.hasNoLoansOrBorrows] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.hasNoLoansOrBorrows] at hv
    simp [Val.containsLoan, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoLoansOrBorrows] at hv

private theorem State.containsLoan_of_lookup_any {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsLoan ℓ = Bool.true) :
    Ω.containsLoan ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A =>
      simp only [hA] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA,
        List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hcon⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hmatch (by simp [Val.containsLoan, hcon])

private theorem State.containsBorrowShrRes_of_lookup_any {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsBorrowShrRes ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A =>
      simp only [hA] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA,
        List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hcon⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hmatch (by simp [Val.containsBorrowShrRes, hcon])

private theorem State.containsSym_of_lookup_any {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A =>
      simp only [hA] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA,
        List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hcon⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hmatch (by simp [Val.containsSym, hcon])

private theorem MergeAbs.vals_subset_priv {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {w : Val} (hw : w ∈ A.vals) :
    w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction h with
  | union A₀ A₁ _ =>
    exact List.mem_append.mp hw
  | @mutCancel A₀ A₁ A ℓ τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ _ ih =>
    rcases ih hw with h₀ | h₁
    · left; rw [hvals₀]
      rcases List.mem_append.mp h₀ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf
    · right; rw [hvals₁]
      rcases List.mem_append.mp h₁ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf
  | @sharedCancel A₀ A₁ A ℓ v pre₁ suf₁ _ hvals₁ _ ih =>
    rcases ih hw with h₀ | h₁
    · exact Or.inl h₀
    · right; rw [hvals₁]
      rcases List.mem_append.mp h₁ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf

private theorem State.findAbs?_removeAbs_self_priv (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).findAbs? absId = none := by
  cases Ω with
  | mk env abs =>
    simp only [State.removeAbs, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.filter_cons]
      by_cases h : (B.absId != absId) = Bool.true
      · have hne : B.absId ≠ absId := bne_iff_ne.mp h
        have hfalse : (B.absId == absId) = Bool.false := beq_false_of_ne hne
        simp [h, hfalse, ih]
      · simp [h, ih]

private theorem State.findAbs?_removeAbs_ne_priv (Ω : State) {absId₁ absId₂ : AbsId}
    (hne : absId₁ ≠ absId₂) :
    (Ω.removeAbs absId₂).findAbs? absId₁ = Ω.findAbs? absId₁ := by
  cases Ω with
  | mk env abs =>
    simp only [State.removeAbs, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.filter_cons, List.find?_cons]
      by_cases h₁ : (B.absId == absId₁) = Bool.true
      · have heq : B.absId = absId₁ := eq_of_beq h₁
        have h₂ : (B.absId != absId₂) = Bool.true := bne_iff_ne.mpr (heq ▸ hne)
        simp [h₁, h₂]
      · by_cases h₂ : (B.absId != absId₂) = Bool.true <;> simp [h₁, h₂, ih]

private theorem State.findAbs?_substLoan_priv (Ω : State) (ℓ₁ ℓ₀ : Loan) (absId : AbsId) :
    (Ω.substLoan ℓ₁ ℓ₀).findAbs? absId = (Ω.findAbs? absId).map (RegionAbs.substLoan ℓ₁ ℓ₀) := by
  cases Ω with
  | mk env abs =>
    simp only [State.substLoan, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have habs : (B.substLoan ℓ₁ ℓ₀).absId = B.absId := rfl
      simp only [List.map_cons, List.find?_cons, habs]
      cases B.absId == absId <;> simp [ih]

private theorem Val.ImmValRel.refl_of_borrowShr {R : Loan → Loan → Prop} {v : Val}
    (hR : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → R ℓ ℓ) :
    Val.ImmValRel R v v := by
  induction v with
  | lit l => exact .lit l
  | bot τ => exact .bot τ (.bot τ) rfl
  | loanMut ℓ τ => exact .loanMut ℓ τ (.loanMut ℓ τ) rfl
  | sym σ τ => exact .sym σ τ (.sym σ τ) rfl rfl rfl
  | ignored τ => exact .ignored τ (.ignored τ) rfl
  | borrowRes ℓ => exact .borrowRes ℓ ℓ
  | borrowShr ℓ =>
    exact .borrowShr (hR ℓ (by simp [Val.containsBorrowShrRes]))
  | pair v₀ v₁ ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h])))
      (ih₁ (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h])))
  | left v τ₁ ih =>
    exact .left τ₁ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | right v τ₀ ih =>
    exact .right τ₀ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | borrowMut ℓ v ih =>
    exact .borrowMut (ih (fun ℓ' h => hR ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
  | loanShr ℓ v ih =>
    exact .loanShr_l (.loanShr_r (ih (fun ℓ' h => hR ℓ' (by simpa [Val.containsBorrowShrRes] using h))))

private theorem Val.ImmValRel.refl_eq (v : Val) : Val.ImmValRel Eq v v :=
  Val.ImmValRel.refl_of_borrowShr (fun _ _ => rfl)

private theorem Val.containsBorrowShrRes_imp_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes] at h
  | borrowShr ℓ' | borrowRes ℓ' =>
    simpa [Val.containsBorrowShrRes, Val.containsLoan] using h
  | left v _ ih | right v _ ih =>
    exact ih (by simpa [Val.containsBorrowShrRes] using h)
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    have hv := ih (by simpa [Val.containsBorrowShrRes] using h)
    simp [Val.containsLoan, hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · simp [Val.containsLoan, ih₀ h₀]
    · simp [Val.containsLoan, ih₁ h₁]

private theorem State.FreshLoan.ne_of_containsBorrowShrRes {Ω : State} {ℓ ℓ' : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hcon : Ω.containsBorrowShrRes ℓ') :
    ℓ' ≠ ℓ := by
  intro heq
  subst heq
  rcases hcon with ⟨id, u, hid, hc⟩ | ⟨A, hA, hc⟩
  · exact hfresh (Or.inl ⟨id, u, hid, Val.containsBorrowShrRes_imp_containsLoan hc⟩)
  · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
    obtain ⟨u, hu, hc_u⟩ := hc
    exact hfresh (Or.inr ⟨A, hA, List.any_eq_true.mpr
      ⟨u, hu, Val.containsBorrowShrRes_imp_containsLoan hc_u⟩⟩)

private theorem SharedReborrowVal.immValRel_keep {R : Loan → Loan → Prop} {Ω : State}
    {v v_k v_f : Val}
    (hpart : SharedReborrowVal Ω v v_k v_f)
    (hR : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ') :
    Val.ImmValRel R v v_k := by
  induction hpart with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr (hR ℓ (by simp [Val.containsBorrowShrRes]))
  | sym _ _ _ _ => exact Val.ImmValRel.refl_of_borrowShr hR
  | left τ _ ih =>
    exact .left τ (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))
  | right τ _ ih =>
    exact .right τ (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))
  | pair _ _ _ iha ihb =>
    exact .pair
      (iha fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc]))
      (ihb fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc]))
  | loanShr_keep _ ih =>
    exact .loanShr_l (.loanShr_r (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)))
  | loanShr_fresh _ ih =>
    exact .loanShr_l (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))

private theorem SharedReborrowVal.immValRel_fresh {R : Loan → Loan → Prop} {Ω : State}
    {v v_k v_f : Val}
    (hpart : SharedReborrowVal Ω v v_k v_f)
    (hR : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ') :
    Val.ImmValRel R v v_f := by
  induction hpart with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr (hR ℓ (by simp [Val.containsBorrowShrRes]))
  | sym hplain _ hsize hty => exact .sym _ _ _ hplain hsize hty
  | left τ _ ih =>
    exact .left τ (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))
  | right τ _ ih =>
    exact .right τ (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))
  | pair _ _ _ iha ihb =>
    exact .pair
      (iha fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc]))
      (ihb fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc]))
  | loanShr_keep _ ih =>
    exact .loanShr_l (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))
  | loanShr_fresh _ ih =>
    exact .loanShr_l (.loanShr_r (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)))

private theorem SharedReborrowVal.exists_lookup_loanShr_keep {R : Loan → Loan → Prop} {Ω : State}
    {v v_k v_f : Val}
    (hpart : SharedReborrowVal Ω v v_k v_f)
    (hR : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ')
    {vh : ValHole} {ℓ_r : Loan} {w_r : Val}
    (hsub : v_k.lookup vh = some (.loanShr ℓ_r w_r)) :
    ∃ vh_l w_l, v.lookup vh_l = some (.loanShr ℓ_r w_l) ∧ Val.ImmValRel R w_l w_r := by
  induction hpart generalizing vh with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hsub
    cases hEq
  | borrowShr ℓ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hsub
    cases hEq
  | sym hplain _ _ _ =>
    have hp := Val.isPlainVal_of_lookup hplain hsub
    simp [Val.isPlainVal] at hp
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨Hole.ValHole.prepend .left vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨Hole.ValHole.prepend .right vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | pair _ _ _ iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      · obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
          iha (fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc])) hsub
        exact ⟨Hole.ValHole.prepend .fst vh_l, w_l,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
      · obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
          ihb (fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc])) hsub
        exact ⟨Hole.ValHole.prepend .snd vh_l, w_l,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | @loanShr_keep ℓ v₀ v₀_k _ hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨.here, v₀, rfl, hinner.immValRel_keep
        (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | loanShr_fresh _ ih =>
    obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
      ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
    exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩

private theorem SharedReborrowVal.exists_lookup_loanShr_fresh {R : Loan → Loan → Prop} {Ω : State}
    {v v_k v_f : Val}
    (hpart : SharedReborrowVal Ω v v_k v_f)
    (hR : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ')
    {vh : ValHole} {ℓ_r : Loan} {w_r : Val}
    (hsub : v_f.lookup vh = some (.loanShr ℓ_r w_r)) :
    ∃ vh_l w_l, v.lookup vh_l = some (.loanShr ℓ_r w_l) ∧ Val.ImmValRel R w_l w_r := by
  induction hpart generalizing vh with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hsub
    cases hEq
  | borrowShr ℓ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hsub
    cases hEq
  | @sym _ σ τ _ _ _ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hsub
    cases hEq
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨Hole.ValHole.prepend .left vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨Hole.ValHole.prepend .right vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | pair _ _ _ iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      · obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
          iha (fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc])) hsub
        exact ⟨Hole.ValHole.prepend .fst vh_l, w_l,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
      · obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
          ihb (fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc])) hsub
        exact ⟨Hole.ValHole.prepend .snd vh_l, w_l,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | loanShr_keep _ ih =>
    obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
      ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
    exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | @loanShr_fresh ℓ v₀ _ v₀_f hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨.here, v₀, rfl, hinner.immValRel_fresh
        (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩

private theorem Val.ImmValRel.of_val_update {R : Loan → Loan → Prop} {v_l v_r u_l u_r : Val} {vh : ValHole}
    (hR : ∀ ℓ, v_l.containsBorrowShrRes ℓ = Bool.true → R ℓ ℓ)
    (hlook : v_l.lookup vh = some u_l)
    (hupd : v_l.update vh u_r = some v_r)
    (hu : Val.ImmValRel R u_l u_r) :
    Val.ImmValRel R v_l v_r := by
  induction vh generalizing u_l u_r v_r with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₁ : Val.ImmValRel R v₁ v₁ := Val.ImmValRel.refl_of_borrowShr fun ℓ hcon =>
        hR ℓ (Val.containsBorrowShrRes_of_lookup hmatch (by simp [Val.containsBorrowShrRes, hcon]))
      exact ih hmatch hupd (.pair hu hv₁)
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₀ : Val.ImmValRel R v₀ v₀ := Val.ImmValRel.refl_of_borrowShr fun ℓ hcon =>
        hR ℓ (Val.containsBorrowShrRes_of_lookup hmatch (by simp [Val.containsBorrowShrRes, hcon]))
      exact ih hmatch hupd (.pair hv₀ hu)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.left τ₁ hu)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.right τ₀ hu)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.borrowMut hu)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loanShr_l (.loanShr_r hu))

private theorem Val.ImmValRel.update_right_borrowShr {R : Loan → Loan → Prop}
    {w_l w₁ w₂ : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan}
    (himp : ∀ ℓ_l, R ℓ_l ℓ₀ → R ℓ_l ℓ₁)
    (hrel : Val.ImmValRel R w_l w₁)
    (hlook : w₁.lookup vh = some (.borrowShr ℓ₀))
    (hupd : w₁.update vh (.borrowShr ℓ₁) = some w₂) :
    Val.ImmValRel R w_l w₂ := by
  induction hrel generalizing vh w₂ with
  | loanShr_l _ ih =>
    exact .loanShr_l (ih hlook hupd)
  | lit l =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook
    cases hEq
  | bot _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook
    cases hEq
  | loanMut ℓ _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook
    cases hEq
  | sym σ τ _ _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hlook
    cases hEq
  | ignored τ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hlook
    cases hEq
  | borrowRes _ ℓ_r =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ_r) hlook
    cases hEq
  | @borrowShr ℓ_l ℓ_r hR =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ_r) hlook
    injection hEq with hEq'
    subst hEq'
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd
    exact .borrowShr (himp ℓ_l hR)
  | pair h₀ h₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      · obtain ⟨u', hu', rfl⟩ := hupd
        exact .pair (ih₀ hlook hu') h₁
      · obtain ⟨u', hu', rfl⟩ := hupd
        exact .pair h₀ (ih₁ hlook hu')
  | left τ₁ h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .left τ₁ (ih hlook hu')
  | right τ₀ h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .right τ₀ (ih hlook hu')
  | borrowMut h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .borrowMut (ih hlook hu')
  | loanShr_r h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .loanShr_r (ih hlook hu')

private theorem Val.ImmValRel.update_right_borrowRes {R : Loan → Loan → Prop}
    {w_l w₁ w₂ : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan}
    (hrel : Val.ImmValRel R w_l w₁)
    (hlook : w₁.lookup vh = some (.borrowRes ℓ₀))
    (hupd : w₁.update vh (.borrowRes ℓ₁) = some w₂) :
    Val.ImmValRel R w_l w₂ := by
  induction hrel generalizing vh w₂ with
  | loanShr_l _ ih =>
    exact .loanShr_l (ih hlook hupd)
  | lit l =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook
    cases hEq
  | bot _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook
    cases hEq
  | loanMut ℓ _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook
    cases hEq
  | sym σ τ _ _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hlook
    cases hEq
  | ignored τ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hlook
    cases hEq
  | borrowShr _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook
    cases hEq
  | @borrowRes ℓ_l ℓ_r =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ_r) hlook
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd
    exact .borrowRes ℓ_l ℓ₁
  | pair h₀ h₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      · obtain ⟨u', hu', rfl⟩ := hupd
        exact .pair (ih₀ hlook hu') h₁
      · obtain ⟨u', hu', rfl⟩ := hupd
        exact .pair h₀ (ih₁ hlook hu')
  | left τ₁ h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .left τ₁ (ih hlook hu')
  | right τ₀ h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .right τ₀ (ih hlook hu')
  | borrowMut h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .borrowMut (ih hlook hu')
  | loanShr_r h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .loanShr_r (ih hlook hu')

private theorem State.loanShr_strict_prefix_update_inv {Ω Ω' : State} {h_loan h₀ : Hole}
    {u w w' : Val} {ℓ : Loan}
    (hnot : ¬ h₀.IsPrefixOf h_loan)
    (hp : h_loan.IsPrefixOf h₀)
    (hlook₀ : Ω.lookup h₀ = some u)
    (hupd₀ : Ω.update h₀ w = some Ω')
    (hloan' : Ω'.lookup h_loan = some (.loanShr ℓ w')) :
    ∃ vh w₀,
      h₀ = (h_loan.step .loanShr).append vh ∧
      Ω.lookup h_loan = some (.loanShr ℓ w₀) ∧
      w₀.lookup vh = some u ∧
      w₀.update vh w = some w' := by
  obtain ⟨vh₀, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh, rfl⟩
  · exact False.elim (hnot (Hole.isPrefixOf_refl _))
  · cases hloan : Ω.lookup h_loan with
    | none =>
      rw [State.lookup_append_none hloan] at hlook₀
      cases hlook₀
    | some v_loan =>
      obtain ⟨v_loan', hv_upd, hΩ_upd⟩ :=
        State.update_append_inv hloan (Hole.ValHole.prepend δ₀ vh) hupd₀
      have hEq : v_loan' = .loanShr ℓ w' :=
        Option.some.inj ((State.lookup_of_update hΩ_upd).symm.trans hloan')
      subst hEq
      cases v_loan with
      | loanShr ℓ₀ w₀ =>
        cases δ₀ with
        | loanShr =>
          simp [Val.update_prepend] at hv_upd
          obtain ⟨hw_upd, rfl⟩ := hv_upd
          have hstep : Ω.lookup (h_loan.step .loanShr) = some w₀ := by
            simp [State.lookup, hloan]
          have hsub : w₀.lookup vh = some u := by
            rw [Hole.append_prepend, State.lookup_append hstep vh] at hlook₀
            exact hlook₀
          exact ⟨vh, w₀, Hole.append_prepend h_loan .loanShr vh, rfl, hsub, hw_upd⟩
        | _ => simp [Val.update_prepend] at hv_upd
      | _ =>
        cases δ₀ <;> simp [Val.update_prepend] at hv_upd

private theorem State.var_immValRel_of_update {R : Loan → Loan → Prop} {Ω_l Ω₁ : State}
    {h₀ : Hole} {u_l u_r : Val}
    (hΩ_R : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → R ℓ ℓ)
    (hlook₀ : Ω_l.lookup h₀ = some u_l)
    (hupd₀ : Ω_l.update h₀ u_r = some Ω₁)
    (hu : Val.ImmValRel R u_l u_r) :
    ∀ (x : Var) (v_r : Val), Ω₁ (.var x) = some v_r →
      ∃ v_l : Val, Ω_l (.var x) = some v_l ∧ Val.ImmValRel R v_l v_r := by
  intro x v_r hx_r
  by_cases hp : (Hole.id (.var x)).IsPrefixOf h₀
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    cases hx_l : Ω_l (.var x) with
    | none =>
      have hx_none : Ω_l.lookup (.id (.var x)) = none := hx_l
      rw [State.lookup_append_none hx_none vh] at hlook₀
      cases hlook₀
    | some v_l =>
      have hlook_x : Ω_l.lookup (.id (.var x)) = some v_l := hx_l
      have hsub : v_l.lookup vh = some u_l := by
        rw [← State.lookup_append hlook_x vh, hlook₀]
      obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_x vh hupd₀
      simp only [State.update, Option.some.injEq] at hΩ_upd
      subst hΩ_upd
      rw [State.set_self] at hx_r
      injection hx_r with hEq
      subst hEq
      exact ⟨v_l, rfl, Val.ImmValRel.of_val_update
        (fun ℓ hcon => hΩ_R ℓ (Or.inl ⟨.var x, v_l, hx_l, hcon⟩)) hsub hv_upd hu⟩
  · have hne : h₀.root ≠ .id (.var x) := by
      intro hr
      obtain ⟨vh, heq⟩ := Hole.exists_root_append h₀
      rw [hr, Hole.ofRoot] at heq
      exact hp (Hole.isPrefixOf_iff_append.mpr ⟨vh, heq⟩)
    have hx_l : Ω_l (.var x) = some v_r := by
      rw [← State.update_apply_ne_root hupd₀ hne, hx_r]
    exact ⟨v_r, hx_l, Val.ImmValRel.refl_of_borrowShr
      (fun ℓ hcon => hΩ_R ℓ (Or.inl ⟨.var x, v_r, hx_l, hcon⟩))⟩

private theorem State.loanShr_immValRel_of_update_atomic {R : Loan → Loan → Prop} {Ω_l Ω₁ : State}
    {h₀ h_loan_r : Hole} {u_l u_r w_r : Val} {ℓ : Loan}
    (hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → R ℓ' ℓ')
    (hlook₀ : Ω_l.lookup h₀ = some u_l)
    (hupd₀ : Ω_l.update h₀ u_r = some Ω₁)
    (hatom : u_r.IsAtomic)
    (hu : Val.ImmValRel R u_l u_r)
    (hloan_r : Ω₁.lookup h_loan_r = some (.loanShr ℓ w_r)) :
    ∃ w_l, Ω_l.lookup h_loan_r = some (.loanShr ℓ w_l) ∧ Val.ImmValRel R w_l w_r := by
  by_cases hp : h₀.IsPrefixOf h_loan_r
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook₀_r := State.lookup_of_update hupd₀
    rw [State.lookup_append hlook₀_r vh] at hloan_r
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic hatom hloan_r
    subst hEq
    have hbad := hatom .loanShr
    simp [Val.lookup] at hbad
  · by_cases hp' : h_loan_r.IsPrefixOf h₀
    · obtain ⟨vh, w₀, _, hloan_l, hsub, hw_upd⟩ :=
        State.loanShr_strict_prefix_update_inv hp hp' hlook₀ hupd₀ hloan_r
      refine ⟨w₀, hloan_l, Val.ImmValRel.of_val_update ?_ hsub hw_upd hu⟩
      intro ℓ' hcon
      exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
        (by simpa [Val.containsBorrowShrRes] using hcon))
    · have hdisj : h₀.Disjoint h_loan_r := ⟨hp, hp'⟩
      rw [State.lookup_of_update_disjoint hdisj hupd₀] at hloan_r
      refine ⟨w_r, hloan_r, Val.ImmValRel.refl_of_borrowShr fun ℓ' hcon => ?_⟩
      exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_r
        (by simpa [Val.containsBorrowShrRes] using hcon))

private theorem State.decompose_lookup {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) :
    (∃ id v₀ vh, h = (Hole.id id).append vh ∧ Ω id = some v₀ ∧ v₀.lookup vh = some u) ∨
    (∃ absId idx A v₀ vh, h = (Hole.abs absId idx).append vh ∧
      Ω.findAbs? absId = some A ∧ A.vals[idx]? = some v₀ ∧ v₀.lookup vh = some u) := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook
  have hsub : v₀.lookup vh = some u := by
    rw [← State.lookup_append hv₀ vh, ← h_eq, hlook]
  cases hr : h.root with
  | id id =>
    rw [hr, Hole.ofRoot] at h_eq hv₀
    exact Or.inl ⟨id, v₀, vh, h_eq, hv₀, hsub⟩
  | abs absId idx =>
    rw [hr, Hole.ofRoot] at h_eq hv₀
    simp only [State.lookup] at hv₀
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hv₀
    | some A =>
      simp only [hA] at hv₀
      exact Or.inr ⟨absId, idx, A, v₀, vh, h_eq, hA, hv₀, hsub⟩

private theorem State.exists_lookup_of_mem_abs {Ω : State} {A : RegionAbs} {v₀ u : Val} {vh : ValHole}
    (hA : Ω.findAbs? A.absId = some A)
    (hmem : v₀ ∈ A.vals)
    (hsub : v₀.lookup vh = some u) :
    ∃ h_l, Ω.lookup h_l = some u := by
  obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
  have hget? : A.vals[idx]? = some v₀ := by simp [hlt, hget]
  have hroot : Ω.lookup (.abs A.absId idx) = some v₀ := by
    simp [State.lookup, hA, hget?]
  exact ⟨(Hole.abs A.absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

private theorem ToAbs.exists_lookup_loanShr {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {A : RegionAbs} {u₀ : Val} {vh : ValHole} {ℓ : Loan} {w : Val}
    (hA : A ∈ As) (hu₀ : u₀ ∈ A.vals)
    (hsub : u₀.lookup vh = some (.loanShr ℓ w)) :
    ∃ vh', v.lookup vh' = some (.loanShr ℓ w) := by
  induction hto generalizing A u₀ vh with
  | empty _ =>
    nomatch hA
  | plain _ _ hplain =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    have hcon := Val.containsLoan_of_lookup hsub (by simp [Val.containsLoan] : (Val.loanShr ℓ w).containsLoan ℓ = Bool.true)
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows_priv (Val.hasNoLoansOrBorrows_of_isPlainVal_priv hplain) ℓ] at hcon
    cases hcon
  | sumLeft _ ih =>
    obtain ⟨vh', hvh'⟩ := ih hA hu₀ hsub
    exact ⟨Hole.ValHole.prepend .left vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | sumRight _ ih =>
    obtain ⟨vh', hvh'⟩ := ih hA hu₀ hsub
    exact ⟨Hole.ValHole.prepend .right vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hAl | hAr
    · obtain ⟨vh', hvh'⟩ := ihl hAl hu₀ hsub
      exact ⟨Hole.ValHole.prepend .fst vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
    · obtain ⟨vh', hvh'⟩ := ihr hAr hu₀ hsub
      exact ⟨Hole.ValHole.prepend .snd vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | sharedBorrow _ _ ℓ' =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hsub
    cases hEq
  | sharedLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    exact ⟨vh, hsub⟩
  | mutLoan _ _ ℓ' _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hsub
    cases hEq
  | @mutBorrow ℓ' v_in As_in _ _ τ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_cons, List.mem_flatMap] at hu₀
    rcases hu₀ with rfl | ⟨A_in, hA_in, hu_in⟩
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hsub
      · rw [Val.lookup_prepend] at hsub
        cases δ₀ <;> simp [Val.lookup] at hsub
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hsub
        cases hEq
    · obtain ⟨vh', hvh'⟩ := ih hA_in hu_in hsub
      exact ⟨Hole.ValHole.prepend .borrowMut vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩

private theorem State.ImmStepRel.of_var_eq_and_loanShr (Ω_l Ω_r : State)
    (hvar : ∀ x : Var, Ω_r (.var x) = Ω_l (.var x))
    (hloan : ∀ {h_r : Hole} {ℓ : Loan} {w : Val},
      Ω_r.lookup h_r = some (.loanShr ℓ w) →
      ∃ h_l, Ω_l.lookup h_l = some (.loanShr ℓ w)) :
    State.ImmStepRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ Ω_r.containsBorrowShrRes ℓ_r) Ω_l Ω_r := by
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    have hx_l : Ω_l (.var x) = some v_r := (hvar x).symm.trans hx_r
    exact ⟨v_r, hx_l, Val.ImmValRel.refl_of_borrowShr
      (fun ℓ hc => ⟨rfl, Or.inl ⟨.var x, v_r, hx_r, hc⟩⟩)⟩
  · intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, _⟩ hlook_r
    subst hEq
    obtain ⟨h_loan_l, hlook_l⟩ := hloan hlook_r
    exact ⟨h_loan_l, w_r, hlook_l, Val.ImmValRel.refl_of_borrowShr
      (fun ℓ hc => ⟨rfl, State.containsBorrowShrRes_of_lookup_any hlook_r
        (by simpa [Val.containsBorrowShrRes] using hc)⟩)⟩

private theorem State.findAbs?_pushAbsList_mem_or_old {Ω : State} {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.pushAbsList As).findAbs? absId = some A) :
    A ∈ As ∨ Ω.findAbs? absId = some A := by
  simp only [State.findAbs?, State.pushAbsList, List.find?_append] at hfind
  cases h : Ω.abs.find? (fun B => B.absId == absId) with
  | some A' =>
    rw [h] at hfind
    injection hfind with hEq
    subst hEq
    exact Or.inr h
  | none =>
    rw [h] at hfind
    exact Or.inl (List.mem_of_find?_eq_some hfind)

private theorem State.findAbs?_pushAbs_eq_or_old {Ω : State} {A₀ : RegionAbs}
    {absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.pushAbs A₀).findAbs? absId = some A) :
    A = A₀ ∨ Ω.findAbs? absId = some A := by
  rcases State.findAbs?_pushAbsList_mem_or_old (As := [A₀]) hfind with hmem | hold
  · exact Or.inl (List.mem_singleton.mp hmem)
  · exact Or.inr hold

private theorem State.findAbs?_removeAbs_imp {Ω : State} {remId absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.removeAbs remId).findAbs? absId = some A) :
    Ω.findAbs? absId = some A := by
  by_cases heq : absId = remId
  · subst heq
    rw [State.findAbs?_removeAbs_self_priv] at hfind
    cases hfind
  · rwa [State.findAbs?_removeAbs_ne_priv Ω heq] at hfind

private theorem Val.ImmValRel.substLoan (Ω_l : State) (ℓ_new ℓ_old : Loan) {v : Val}
    (hR : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω_l.containsBorrowShrRes ℓ ∧ ℓ ≠ ℓ_new) :
    Val.ImmValRel
      (fun ℓ_l ℓ_r => Ω_l.containsBorrowShrRes ℓ_l ∧ ℓ_l ≠ ℓ_new ∧ (if ℓ_l == ℓ_old then ℓ_new else ℓ_l) = ℓ_r)
      v (v.substLoan ℓ_new ℓ_old) := by
  induction v with
  | lit l => exact .lit l
  | bot τ => exact .bot τ (.bot τ) rfl
  | loanMut ℓ τ => exact .loanMut _ τ (.loanMut ℓ τ) rfl
  | sym σ τ => exact .sym σ τ (.sym σ τ) rfl rfl rfl
  | ignored τ => exact .ignored τ (.ignored τ) rfl
  | borrowRes ℓ => exact .borrowRes ℓ _
  | borrowShr ℓ =>
    obtain ⟨hcon, hne⟩ := hR ℓ (by simp [Val.containsBorrowShrRes])
    exact .borrowShr ⟨hcon, hne, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h])))
      (ih₁ (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h])))
  | left v τ₁ ih =>
    exact .left τ₁ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | right v τ₀ ih =>
    exact .right τ₀ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | borrowMut ℓ v ih =>
    exact .borrowMut (ih (fun ℓ' h => hR ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
  | loanShr ℓ v ih =>
    exact .loanShr_l (.loanShr_r (ih (fun ℓ' h => hR ℓ' (by simpa [Val.containsBorrowShrRes] using h))))

private theorem State.lookup_substLoan (Ω : State) (h : Hole) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).lookup h = (Ω.lookup h).map (Val.substLoan ℓ_new ℓ_old) := by
  induction h with
  | id i => simp [State.lookup]
  | abs absId idx =>
    simp only [State.lookup, State.findAbs?_substLoan_priv]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A => simp [RegionAbs.substLoan]
  | step h δ ih =>
    cases δ <;> simp only [State.lookup, ih] <;>
      cases Ω.lookup h <;> simp <;>
      rename_i v <;> cases v <;> rfl

private theorem RewriteBorrowShr.immStep_preserve {R : Loan → Loan → Prop} {ℓ₀ ℓ₁ : Loan}
    {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (himp : ∀ ℓ_l, R ℓ_l ℓ₀ → R ℓ_l ℓ₁) :
    (∀ (x : Var) (v₂ : Val), Ω₂ (.var x) = some v₂ →
      ∃ v₁, Ω₁ (.var x) = some v₁ ∧
        (∀ v_l, Val.ImmValRel R v_l v₁ → Val.ImmValRel R v_l v₂)) ∧
    (∀ {h_r : Hole} {ℓ : Loan} {w₂ : Val},
      Ω₂.lookup h_r = some (.loanShr ℓ w₂) →
      ∃ w₁, Ω₁.lookup h_r = some (.loanShr ℓ w₁) ∧
        (∀ w_l, Val.ImmValRel R w_l w₁ → Val.ImmValRel R w_l w₂)) := by
  induction hrew with
  | refl =>
    exact ⟨fun _ _ hx => ⟨_, hx, fun _ h => h⟩, fun hlook => ⟨_, hlook, fun _ h => h⟩⟩
  | @step Ω_mid Ω_end h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨ih_var, ih_loan⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x v₂ hx₂
      by_cases hp : (Hole.id (.var x)).IsPrefixOf h_b
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        cases hx_mid : Ω_mid (.var x) with
        | none =>
          have hx_none : Ω_mid.lookup (.id (.var x)) = none := hx_mid
          rw [State.lookup_append_none hx_none vh] at hlook_b
          cases hlook_b
        | some v_mid =>
          have hlook_x : Ω_mid.lookup (.id (.var x)) = some v_mid := hx_mid
          have hsub : v_mid.lookup vh = some (.borrowShr ℓ₀) := by
            rw [← State.lookup_append hlook_x vh, hlook_b]
          obtain ⟨v₂', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_x vh hupd_b
          simp only [State.update, Option.some.injEq] at hΩ_upd
          subst hΩ_upd
          rw [State.set_self] at hx₂
          injection hx₂ with hEq; subst hEq
          obtain ⟨v₁, hx₁, htrans⟩ := ih_var x v_mid hx_mid
          exact ⟨v₁, hx₁, fun v_l hv =>
            Val.ImmValRel.update_right_borrowShr himp (htrans v_l hv) hsub hv_upd⟩
      · have hne : h_b.root ≠ .id (.var x) := by
          intro hr
          obtain ⟨vh, heq⟩ := Hole.exists_root_append h_b
          rw [hr, Hole.ofRoot] at heq
          exact hp (Hole.isPrefixOf_iff_append.mpr ⟨vh, heq⟩)
        rw [State.update_apply_ne_root hupd_b hne] at hx₂
        exact ih_var x v₂ hx₂
    · intro h_r ℓ w₂ hloan_end
      by_cases hp : h_b.IsPrefixOf h_r
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hlook_end := State.lookup_of_update hupd_b
        rw [State.lookup_append hlook_end vh] at hloan_end
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hloan_end
        cases hEq
      · by_cases hp' : h_r.IsPrefixOf h_b
        · obtain ⟨vh, w_mid, _, hloan_mid, hsub, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hlook_b hupd_b hloan_end
          obtain ⟨w₁, hloan₁, htrans⟩ := ih_loan hloan_mid
          exact ⟨w₁, hloan₁, fun w_l hw =>
            Val.ImmValRel.update_right_borrowShr himp (htrans w_l hw) hsub hw_upd⟩
        · have hdisj : h_b.Disjoint h_r := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd_b] at hloan_end
          exact ih_loan hloan_end

private theorem RewriteBorrowShrRes.immStep_preserve {R : Loan → Loan → Prop} {ℓ₀ ℓ₁ : Loan}
    {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (himp : ∀ ℓ_l, R ℓ_l ℓ₀ → R ℓ_l ℓ₁) :
    (∀ (x : Var) (v₂ : Val), Ω₂ (.var x) = some v₂ →
      ∃ v₁, Ω₁ (.var x) = some v₁ ∧
        (∀ v_l, Val.ImmValRel R v_l v₁ → Val.ImmValRel R v_l v₂)) ∧
    (∀ {h_r : Hole} {ℓ : Loan} {w₂ : Val},
      Ω₂.lookup h_r = some (.loanShr ℓ w₂) →
      ∃ w₁, Ω₁.lookup h_r = some (.loanShr ℓ w₁) ∧
        (∀ w_l, Val.ImmValRel R w_l w₁ → Val.ImmValRel R w_l w₂)) := by
  induction hrew with
  | refl =>
    exact ⟨fun _ _ hx => ⟨_, hx, fun _ h => h⟩, fun hlook => ⟨_, hlook, fun _ h => h⟩⟩
  | @stepShr Ω_mid Ω_end h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨ih_var, ih_loan⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x v₂ hx₂
      by_cases hp : (Hole.id (.var x)).IsPrefixOf h_b
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        cases hx_mid : Ω_mid (.var x) with
        | none =>
          have hx_none : Ω_mid.lookup (.id (.var x)) = none := hx_mid
          rw [State.lookup_append_none hx_none vh] at hlook_b
          cases hlook_b
        | some v_mid =>
          have hlook_x : Ω_mid.lookup (.id (.var x)) = some v_mid := hx_mid
          have hsub : v_mid.lookup vh = some (.borrowShr ℓ₀) := by
            rw [← State.lookup_append hlook_x vh, hlook_b]
          obtain ⟨v₂', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_x vh hupd_b
          simp only [State.update, Option.some.injEq] at hΩ_upd
          subst hΩ_upd
          rw [State.set_self] at hx₂
          injection hx₂ with hEq; subst hEq
          obtain ⟨v₁, hx₁, htrans⟩ := ih_var x v_mid hx_mid
          exact ⟨v₁, hx₁, fun v_l hv =>
            Val.ImmValRel.update_right_borrowShr himp (htrans v_l hv) hsub hv_upd⟩
      · have hne : h_b.root ≠ .id (.var x) := by
          intro hr
          obtain ⟨vh, heq⟩ := Hole.exists_root_append h_b
          rw [hr, Hole.ofRoot] at heq
          exact hp (Hole.isPrefixOf_iff_append.mpr ⟨vh, heq⟩)
        rw [State.update_apply_ne_root hupd_b hne] at hx₂
        exact ih_var x v₂ hx₂
    · intro h_r ℓ w₂ hloan_end
      by_cases hp : h_b.IsPrefixOf h_r
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hlook_end := State.lookup_of_update hupd_b
        rw [State.lookup_append hlook_end vh] at hloan_end
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hloan_end
        cases hEq
      · by_cases hp' : h_r.IsPrefixOf h_b
        · obtain ⟨vh, w_mid, _, hloan_mid, hsub, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hlook_b hupd_b hloan_end
          obtain ⟨w₁, hloan₁, htrans⟩ := ih_loan hloan_mid
          exact ⟨w₁, hloan₁, fun w_l hw =>
            Val.ImmValRel.update_right_borrowShr himp (htrans w_l hw) hsub hw_upd⟩
        · have hdisj : h_b.Disjoint h_r := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd_b] at hloan_end
          exact ih_loan hloan_end
  | @stepRes Ω_mid Ω_end h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨ih_var, ih_loan⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x v₂ hx₂
      by_cases hp : (Hole.id (.var x)).IsPrefixOf h_b
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        cases hx_mid : Ω_mid (.var x) with
        | none =>
          have hx_none : Ω_mid.lookup (.id (.var x)) = none := hx_mid
          rw [State.lookup_append_none hx_none vh] at hlook_b
          cases hlook_b
        | some v_mid =>
          have hlook_x : Ω_mid.lookup (.id (.var x)) = some v_mid := hx_mid
          have hsub : v_mid.lookup vh = some (.borrowRes ℓ₀) := by
            rw [← State.lookup_append hlook_x vh, hlook_b]
          obtain ⟨v₂', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_x vh hupd_b
          simp only [State.update, Option.some.injEq] at hΩ_upd
          subst hΩ_upd
          rw [State.set_self] at hx₂
          injection hx₂ with hEq; subst hEq
          obtain ⟨v₁, hx₁, htrans⟩ := ih_var x v_mid hx_mid
          exact ⟨v₁, hx₁, fun v_l hv =>
            Val.ImmValRel.update_right_borrowRes (htrans v_l hv) hsub hv_upd⟩
      · have hne : h_b.root ≠ .id (.var x) := by
          intro hr
          obtain ⟨vh, heq⟩ := Hole.exists_root_append h_b
          rw [hr, Hole.ofRoot] at heq
          exact hp (Hole.isPrefixOf_iff_append.mpr ⟨vh, heq⟩)
        rw [State.update_apply_ne_root hupd_b hne] at hx₂
        exact ih_var x v₂ hx₂
    · intro h_r ℓ w₂ hloan_end
      by_cases hp : h_b.IsPrefixOf h_r
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hlook_end := State.lookup_of_update hupd_b
        rw [State.lookup_append hlook_end vh] at hloan_end
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ₁) hloan_end
        cases hEq
      · by_cases hp' : h_r.IsPrefixOf h_b
        · obtain ⟨vh, w_mid, _, hloan_mid, hsub, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hlook_b hupd_b hloan_end
          obtain ⟨w₁, hloan₁, htrans⟩ := ih_loan hloan_mid
          exact ⟨w₁, hloan₁, fun w_l hw =>
            Val.ImmValRel.update_right_borrowRes (htrans w_l hw) hsub hw_upd⟩
        · have hdisj : h_b.Disjoint h_r := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd_b] at hloan_end
          exact ih_loan hloan_end

private theorem immStepRel_toSymbolic {Ω_l Ω_r : State} {h₀ : Hole} {v : Val} {σ : SymId} {τ : Ty}
    (hlook : Ω_l.lookup h₀ = some v) (hplain : v.isPlainVal = Bool.true)
    (hupd : Ω_l.update h₀ (.sym σ τ) = some Ω_r)
    (hsize : v.sizeof = τ.sizeof) (hty : v.ty = τ) :
    State.ImmStepRel Eq Ω_l Ω_r := by
  refine ⟨State.var_immValRel_of_update (fun _ _ => rfl) hlook hupd (.sym σ τ v hplain hsize hty), ?_⟩
  intro ℓ_l ℓ_r h_loan_r w_r hEq hloan_r
  subst hEq
  obtain ⟨w_l, hloan_l, hw⟩ := State.loanShr_immValRel_of_update_atomic
    (fun _ _ => rfl) hlook hupd (Val.isAtomic_sym σ τ) (.sym σ τ v hplain hsize hty) hloan_r
  exact ⟨h_loan_r, w_l, hloan_l, hw⟩

private theorem immStepRel_moveValue {Ω_l Ω₁ : State} {h₀ : Hole} {v : Val} {u : Unnamed} {τ : Ty}
    (hlook : Ω_l.lookup h₀ = some v) (hupd : Ω_l.update h₀ (.bot τ) = some Ω₁)
    (hsize : v.sizeof = τ.sizeof) :
    State.ImmStepRel Eq Ω_l (Ω₁.set (.unnamed u) v) := by
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    rw [State.set_ne Ω₁ v (fun h => Ident.noConfusion h)] at hx_r
    exact State.var_immValRel_of_update (fun _ _ => rfl) hlook hupd (.bot τ v hsize) x v_r hx_r
  · intro ℓ_l ℓ_r h_loan_r w_r hEq hloan_r
    subst hEq
    by_cases hr : h_loan_r.root = .id (.unnamed u)
    · obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan_r
      rw [hr, Hole.ofRoot] at heq
      rw [heq] at hloan_r
      have hroot_u : (Ω₁.set (.unnamed u) v).lookup (.id (.unnamed u)) = some v :=
        State.set_self Ω₁ (.unnamed u) v
      rw [State.lookup_append hroot_u vh] at hloan_r
      exact ⟨h₀.append vh, w_r, by rw [State.lookup_append hlook vh, hloan_r],
        Val.ImmValRel.refl_eq w_r⟩
    · rw [State.lookup_set_ne_root Ω₁ v hr] at hloan_r
      obtain ⟨w_l, hloan_l, hw⟩ := State.loanShr_immValRel_of_update_atomic
        (fun _ _ => rfl) hlook hupd Val.isAtomic_bot (.bot τ v hsize) hloan_r
      exact ⟨h_loan_r, w_l, hloan_l, hw⟩

private theorem immStepRel_toAbs {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    (hu : Ω_l (.unnamed u) = some v) (hto : ToAbs v As) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ((Ω_l.erase (.unnamed u)).pushAbsList As).containsBorrowShrRes ℓ_r)
      Ω_l ((Ω_l.erase (.unnamed u)).pushAbsList As) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun x => by simp) ?_
  intro h_r ℓ w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A, v₀, vh, rfl, hfind, hget, hsub⟩
  · simp only [State.pushAbsList_apply] at hid
    by_cases heq : id = .unnamed u
    · subst heq; rw [State.erase_self] at hid; cases hid
    · rw [State.erase_ne Ω_l heq] at hid
      have hroot : Ω_l.lookup (.id id) = some v₀ := hid
      exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · rcases State.findAbs?_pushAbsList_mem_or_old hfind with hA_mem | hA_old
    · obtain ⟨vh', hvh'⟩ := hto.exists_lookup_loanShr hA_mem (List.mem_of_getElem? hget) hsub
      have hroot : Ω_l.lookup (.id (.unnamed u)) = some v := hu
      exact ⟨(Hole.id (.unnamed u)).append vh', by rw [State.lookup_append hroot vh', hvh']⟩
    · have hA_old' : Ω_l.findAbs? absId = some A := hA_old
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hA_old', hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

private theorem immStepRel_mergeAbs {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hmerge : MergeAbs A₀ A₁ A) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).containsBorrowShrRes ℓ_r)
      Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hfind_old
    · rcases MergeAbs.vals_subset_priv hmerge (List.mem_of_getElem? hget) with hmem₀ | hmem₁
      · exact State.exists_lookup_of_mem_abs hA₀ hmem₀ hsub
      · exact State.exists_lookup_of_mem_abs hA₁ hmem₁ hsub
    · have hfind_l := State.findAbs?_removeAbs_imp (State.findAbs?_removeAbs_imp hfind_old)
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind_l, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

private theorem immStepRel_clearAbs (Ω_l : State) (absId₀ : AbsId) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.removeAbs absId₀).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.removeAbs absId₀) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · have hfind_old := State.findAbs?_removeAbs_imp hfind
    have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind_old, hget]
    exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

private theorem immStepRel_freshMutLoan {Ω_l Ω₁ : State} {h₀ : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    (hlook : Ω_l.lookup h₀ = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h₀ (.loanMut ℓ τ) = some Ω₁) (hsize : v.sizeof = τ.sizeof) :
    State.ImmStepRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ) Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) := by
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → ℓ' = ℓ' ∧ ℓ' ≠ ℓ :=
    fun _ hcon => ⟨rfl, State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon⟩
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    rw [State.set_ne Ω₁ (.borrowMut ℓ v) (fun h => Ident.noConfusion h)] at hx_r
    exact State.var_immValRel_of_update hΩ_R hlook hupd (.loanMut ℓ τ v hsize) x v_r hx_r
  · intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, _⟩ hloan_r
    subst hEq
    by_cases hr : h_loan_r.root = .id (.unnamed u)
    · obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan_r
      rw [hr, Hole.ofRoot] at heq
      rw [heq] at hloan_r
      have hroot_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ v)).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ v) := State.set_self Ω₁ (.unnamed u) (.borrowMut ℓ v)
      rw [State.lookup_append hroot_u vh] at hloan_r
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hloan_r
      · rw [Val.lookup_prepend] at hloan_r
        cases δ₀ <;> simp [Val.lookup] at hloan_r
        have hloan_l : Ω_l.lookup (h₀.append vh') = some (.loanShr ℓ_l w_r) := by
          rw [State.lookup_append hlook vh', hloan_r]
        exact ⟨h₀.append vh', w_r, hloan_l, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
          hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · rw [State.lookup_set_ne_root Ω₁ (.borrowMut ℓ v) hr] at hloan_r
      obtain ⟨w_l, hloan_l, hw⟩ := State.loanShr_immValRel_of_update_atomic
        (R := fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ)
        hΩ_R hlook hupd (Val.isAtomic_loanMut ℓ) (.loanMut ℓ τ v hsize) hloan_r
      exact ⟨h_loan_r, w_l, hloan_l, hw⟩

private theorem immStepRel_freshSharedLoan {Ω_l Ω_r : State} {h₀ : Hole} {v : Val} {ℓ₀ : Loan}
    (hlook : Ω_l.lookup h₀ = some v) (hfreshLoan : Ω_l.FreshLoan ℓ₀)
    (hupd : Ω_l.update h₀ (.loanShr ℓ₀ v) = some Ω_r) :
    State.ImmStepRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₀) Ω_l Ω_r := by
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → ℓ' = ℓ' ∧ ℓ' ≠ ℓ₀ :=
    fun _ hcon => ⟨rfl, State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon⟩
  have hv_rel : Val.ImmValRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₀) v (.loanShr ℓ₀ v) :=
    .loanShr_r (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
      hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hlook hc))
  refine ⟨State.var_immValRel_of_update hΩ_R hlook hupd hv_rel, ?_⟩
  intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, hne⟩ hloan_r
  subst hEq
  by_cases hp : h₀.IsPrefixOf h_loan_r
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook_r := State.lookup_of_update hupd
    rw [State.lookup_append hlook_r vh] at hloan_r
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hloan_r
      exact False.elim (hne hloan_r.1.symm)
    · rw [Val.lookup_prepend] at hloan_r
      cases δ₀ <;> simp [Val.lookup] at hloan_r
      have hloan_l : Ω_l.lookup (h₀.append vh') = some (.loanShr ℓ_l w_r) := by
        rw [State.lookup_append hlook vh', hloan_r]
      exact ⟨h₀.append vh', w_r, hloan_l, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
        hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l (by simpa [Val.containsBorrowShrRes] using hc))⟩
  · by_cases hp' : h_loan_r.IsPrefixOf h₀
    · obtain ⟨vh, w₀, _, hloan_l, hsub, hw_upd⟩ :=
        State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan_r
      refine ⟨h_loan_r, w₀, hloan_l, Val.ImmValRel.of_val_update ?_ hsub hw_upd hv_rel⟩
      intro ℓ' hc
      exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
        (by simpa [Val.containsBorrowShrRes] using hc))
    · have hdisj : h₀.Disjoint h_loan_r := ⟨hp, hp'⟩
      rw [State.lookup_of_update_disjoint hdisj hupd] at hloan_r
      refine ⟨h_loan_r, w_r, hloan_r, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_⟩
      exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_r
        (by simpa [Val.containsBorrowShrRes] using hc))

private theorem immStepRel_reborrowMutBorrow {Ω_l Ω₁ : State} {h₀ : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    (hlook : Ω_l.lookup h₀ = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h₀ (.borrowMut ℓ₁ v) = some Ω₁) :
    State.ImmStepRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₁) Ω_l
      (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → ℓ' = ℓ' ∧ ℓ' ≠ ℓ₁ :=
    fun _ hcon => ⟨rfl, State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon⟩
  have hv_rel : Val.ImmValRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₁) (.borrowMut ℓ₀ v) (.borrowMut ℓ₁ v) :=
    .borrowMut (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
      hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hlook (by simpa [Val.containsBorrowShrRes] using hc)))
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    rw [State.set_ne Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) (fun h => Ident.noConfusion h)] at hx_r
    exact State.var_immValRel_of_update hΩ_R hlook hupd hv_rel x v_r hx_r
  · intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, _⟩ hloan_r
    subst hEq
    by_cases hr : h_loan_r.root = .id (.unnamed u)
    · obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan_r
      rw [hr, Hole.ofRoot] at heq
      rw [heq] at hloan_r
      have hroot_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) := State.set_self _ _ _
      rw [State.lookup_append hroot_u vh] at hloan_r
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hloan_r
      · rw [Val.lookup_prepend] at hloan_r
        cases δ₀ <;> simp [Val.lookup] at hloan_r
        obtain ⟨_, hEq'⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ₁) hloan_r
        cases hEq'
    · rw [State.lookup_set_ne_root Ω₁ _ hr] at hloan_r
      by_cases hp : h₀.IsPrefixOf h_loan_r
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hlook₁ := State.lookup_of_update hupd
        rw [State.lookup_append hlook₁ vh] at hloan_r
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp [Val.lookup] at hloan_r
        · rw [Val.lookup_prepend] at hloan_r
          cases δ₀ <;> simp [Val.lookup] at hloan_r
          have hstep_l : Ω_l.lookup (h₀.step .borrowMut) = some v := by simp [State.lookup, hlook]
          have hloan_l : Ω_l.lookup ((h₀.step .borrowMut).append vh') = some (.loanShr ℓ_l w_r) := by
            rw [State.lookup_append hstep_l vh', hloan_r]
          exact ⟨(h₀.step .borrowMut).append vh', w_r, hloan_l, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
            hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l (by simpa [Val.containsBorrowShrRes] using hc))⟩
      · by_cases hp' : h_loan_r.IsPrefixOf h₀
        · obtain ⟨vh, w₀, _, hloan_l, hsub, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan_r
          refine ⟨h_loan_r, w₀, hloan_l, Val.ImmValRel.of_val_update ?_ hsub hw_upd hv_rel⟩
          intro ℓ' hc
          exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
            (by simpa [Val.containsBorrowShrRes] using hc))
        · have hdisj : h₀.Disjoint h_loan_r := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd] at hloan_r
          refine ⟨h_loan_r, w_r, hloan_r, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_⟩
          exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_r
            (by simpa [Val.containsBorrowShrRes] using hc))

private theorem immStepRel_freshSharedBorrow (Ω_l : State) (ℓ : Loan) (u : Unnamed) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.set (.unnamed u) (.borrowShr ℓ)).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.set (.unnamed u) (.borrowShr ℓ)) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _
    (fun x => State.set_ne Ω_l (.borrowShr ℓ) (fun h => Ident.noConfusion h)) ?_
  intro h_r ℓ' w hloan_r
  by_cases hr : h_r.root = .id (.unnamed u)
  · obtain ⟨vh, heq⟩ := Hole.exists_root_append h_r
    rw [hr, Hole.ofRoot] at heq
    rw [heq] at hloan_r
    have hroot_u : (Ω_l.set (.unnamed u) (.borrowShr ℓ)).lookup (.id (.unnamed u)) =
        some (.borrowShr ℓ) := State.set_self _ _ _
    rw [State.lookup_append hroot_u vh] at hloan_r
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hloan_r
    cases hEq
  · rw [State.lookup_set_ne_root Ω_l (.borrowShr ℓ) hr] at hloan_r
    exact ⟨h_r, hloan_r⟩

private theorem immStepRel_reborrowSharedLoan {Ω_l Ω₁ Ω₂ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r)))
      Ω_l (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) := by
  let R : Loan → Loan → Prop := fun ℓ_l ℓ_r =>
    ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))
  have hℓ₀_ne : ℓ₀ ≠ ℓ₁ := by
    intro heq; subst heq
    exact hfreshLoan (State.containsLoan_of_lookup_any hlook (by simp [Val.containsLoan]))
  have himp : ∀ ℓ_l, R ℓ_l ℓ₀ → R ℓ_l ℓ₁ := by
    intro ℓ_l ⟨hne, hcases⟩
    rcases hcases with ⟨hbad, _⟩ | ⟨_, heq⟩
    · exact False.elim (hℓ₀_ne hbad)
    · exact ⟨hne, Or.inl ⟨rfl, heq⟩⟩
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → R ℓ' ℓ' := by
    intro ℓ' hcon
    have hne := State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon
    exact ⟨hne, Or.inr ⟨hne, rfl⟩⟩
  have hv_R : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ' :=
    fun ℓ' hc => hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hlook
      (by simpa [Val.containsBorrowShrRes] using hc))
  have hloan_upd_rel : Val.ImmValRel R (.loanShr ℓ₀ v) (.loanShr ℓ₁ v_fresh) :=
    .loanShr_l (.loanShr_r (hpart.immValRel_fresh hv_R))
  have hvar₁ := State.var_immValRel_of_update hΩ_R hlook hupd hloan_upd_rel
  obtain ⟨hrew_var, hrew_loan⟩ := hrew.immStep_preserve (R := R) himp
  have hstep_l : Ω_l.lookup (h_loan.step .loanShr) = some v := by
    simp [State.lookup, hlook]
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    obtain ⟨v₁, hx₁, htrans⟩ := hrew_var x v_r hx_r
    obtain ⟨v_l, hx_l, hv_l⟩ := hvar₁ x v₁ hx₁
    exact ⟨v_l, hx_l, htrans v_l hv_l⟩
  · intro ℓ_l ℓ_r h_loan_r w_r hR hloan_r
    rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨aId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
    · have hroot : Ω₂.lookup (.id id) = some v₀ := hid
      have hloan₂ : Ω₂.lookup ((Hole.id id).append vh) = some (.loanShr ℓ_r w_r) := by
        rw [State.lookup_append hroot vh, hsub]
      obtain ⟨w₁, hloan₁, htrans⟩ := hrew_loan hloan₂
      by_cases hp : h_loan.IsPrefixOf ((Hole.id id).append vh)
      · obtain ⟨vh_p, hEq_h⟩ := Hole.isPrefixOf_iff_append.mp hp
        rw [hEq_h] at hloan₁
        have hlook₁ := State.lookup_of_update hupd
        rw [State.lookup_append hlook₁ vh_p] at hloan₁
        rcases Hole.ValHole.cases_head vh_p with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hloan₁
          rcases hloan₁ with ⟨hℓ₁_eq, hw₁_eq⟩
          subst hℓ₁_eq hw₁_eq
          rcases hR.2 with ⟨_, hEq_l⟩ | ⟨hbad, _⟩
          · subst hEq_l
            exact ⟨h_loan, v, hlook, htrans v (hpart.immValRel_fresh hv_R)⟩
          · exact False.elim (hbad rfl)
        · rw [Val.lookup_prepend] at hloan₁
          cases δ₀ <;> simp [Val.lookup] at hloan₁
          obtain ⟨vh_l, w_l, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_fresh hv_R hloan₁
          have hloan_l : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_r w_l) := by
            rw [State.lookup_append hstep_l vh_l, hlook_vl]
          have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
          · exact False.elim (hne_r hbad)
          · subst hEq_l
            exact ⟨_, w_l, hloan_l, htrans w_l hw_rel⟩
      · by_cases hp' : ((Hole.id id).append vh).IsPrefixOf h_loan
        · obtain ⟨vh_s, w₀, _, hloan_l, hsub_s, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan₁
          have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
          · exact False.elim (hne_r hbad)
          · subst hEq_l
            refine ⟨_, w₀, hloan_l, htrans w₀ (Val.ImmValRel.of_val_update ?_ hsub_s hw_upd hloan_upd_rel)⟩
            intro ℓ' hc
            exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
              (by simpa [Val.containsBorrowShrRes] using hc))
        · have hdisj : h_loan.Disjoint ((Hole.id id).append vh) := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd] at hloan₁
          have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan₁ (by simp [Val.containsLoan]))
          rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
          · exact False.elim (hne_r hbad)
          · subst hEq_l
            refine ⟨_, w₁, hloan₁, htrans w₁ (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_)⟩
            exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan₁
              (by simpa [Val.containsBorrowShrRes] using hc))
    · rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hfind_old
      · have hmem : v₀ ∈ ([.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] : List Val) := List.mem_of_getElem? hget
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
        rcases hmem with rfl | rfl
        · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hsub
          cases hEq
        · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
          · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
            rcases hsub with ⟨rfl, rfl⟩
            rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
            · exact False.elim (hℓ₀_ne hbad)
            · subst hEq_l
              exact ⟨h_loan, v, hlook, hpart.immValRel_keep hv_R⟩
          · rw [Val.lookup_prepend] at hsub
            cases δ₀ <;> simp [Val.lookup] at hsub
            obtain ⟨vh_l, w_l, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_keep hv_R hsub
            have hloan_l : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_r w_l) := by
              rw [State.lookup_append hstep_l vh_l, hlook_vl]
            have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
              (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
            rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
            · exact False.elim (hne_r hbad)
            · subst hEq_l
              exact ⟨_, w_l, hloan_l, hw_rel⟩
      · have hroot : Ω₂.lookup (.abs aId idx) = some v₀ := by simp [State.lookup, hfind_old, hget]
        have hloan₂ : Ω₂.lookup ((Hole.abs aId idx).append vh) = some (.loanShr ℓ_r w_r) := by
          rw [State.lookup_append hroot vh, hsub]
        obtain ⟨w₁, hloan₁, htrans⟩ := hrew_loan hloan₂
        by_cases hp : h_loan.IsPrefixOf ((Hole.abs aId idx).append vh)
        · obtain ⟨vh_p, hEq_h⟩ := Hole.isPrefixOf_iff_append.mp hp
          rw [hEq_h] at hloan₁
          have hlook₁ := State.lookup_of_update hupd
          rw [State.lookup_append hlook₁ vh_p] at hloan₁
          rcases Hole.ValHole.cases_head vh_p with rfl | ⟨δ₀, vh', rfl⟩
          · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hloan₁
            rcases hloan₁ with ⟨hℓ₁_eq, hw₁_eq⟩
            subst hℓ₁_eq hw₁_eq
            rcases hR.2 with ⟨_, hEq_l⟩ | ⟨hbad, _⟩
            · subst hEq_l
              exact ⟨h_loan, v, hlook, htrans v (hpart.immValRel_fresh hv_R)⟩
            · exact False.elim (hbad rfl)
          · rw [Val.lookup_prepend] at hloan₁
            cases δ₀ <;> simp [Val.lookup] at hloan₁
            obtain ⟨vh_l, w_l, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_fresh hv_R hloan₁
            have hloan_l : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_r w_l) := by
              rw [State.lookup_append hstep_l vh_l, hlook_vl]
            have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
              (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
            rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
            · exact False.elim (hne_r hbad)
            · subst hEq_l
              exact ⟨_, w_l, hloan_l, htrans w_l hw_rel⟩
        · by_cases hp' : ((Hole.abs aId idx).append vh).IsPrefixOf h_loan
          · obtain ⟨vh_s, w₀, _, hloan_l, hsub_s, hw_upd⟩ :=
              State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan₁
            have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
              (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
            rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
            · exact False.elim (hne_r hbad)
            · subst hEq_l
              refine ⟨_, w₀, hloan_l, htrans w₀ (Val.ImmValRel.of_val_update ?_ hsub_s hw_upd hloan_upd_rel)⟩
              intro ℓ' hc
              exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
                (by simpa [Val.containsBorrowShrRes] using hc))
          · have hdisj : h_loan.Disjoint ((Hole.abs aId idx).append vh) := ⟨hp, hp'⟩
            rw [State.lookup_of_update_disjoint hdisj hupd] at hloan₁
            have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
              (heq ▸ State.containsLoan_of_lookup_any hloan₁ (by simp [Val.containsLoan]))
            rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
            · exact False.elim (hne_r hbad)
            · subst hEq_l
              refine ⟨_, w₁, hloan₁, htrans w₁ (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_)⟩
              exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan₁
                (by simpa [Val.containsBorrowShrRes] using hc))

private theorem immStepRel_reborrowSharedLoan_refl {Ω_l Ω₁ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₁)
      Ω_l (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) := by
  let R₀ : Loan → Loan → Prop := fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₁
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → R₀ ℓ' ℓ' :=
    fun _ hcon => ⟨rfl, State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon⟩
  have hv_R : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R₀ ℓ' ℓ' :=
    fun ℓ' hc => hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hlook
      (by simpa [Val.containsBorrowShrRes] using hc))
  have hloan_upd_rel : Val.ImmValRel R₀ (.loanShr ℓ₀ v) (.loanShr ℓ₁ v_fresh) :=
    .loanShr_l (.loanShr_r (hpart.immValRel_fresh hv_R))
  have hstep_l : Ω_l.lookup (h_loan.step .loanShr) = some v := by
    simp [State.lookup, hlook]
  refine ⟨fun x => by rw [State.pushAbs_apply]; exact State.var_immValRel_of_update hΩ_R hlook hupd hloan_upd_rel x, ?_⟩
  intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, hne₁⟩ hloan_r
  subst hEq
  have hcheck_Ω₁ : ∀ {h_r : Hole}, Ω₁.lookup h_r = some (.loanShr ℓ_l w_r) →
      ∃ h_loan_l w_l, Ω_l.lookup h_loan_l = some (.loanShr ℓ_l w_l) ∧ Val.ImmValRel R₀ w_l w_r := by
    intro h_r hloan₁
    by_cases hp : h_loan.IsPrefixOf h_r
    · obtain ⟨vh_p, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hlook₁ := State.lookup_of_update hupd
      rw [State.lookup_append hlook₁ vh_p] at hloan₁
      rcases Hole.ValHole.cases_head vh_p with rfl | ⟨δ₀, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hloan₁
        exact False.elim (hne₁ hloan₁.1.symm)
      · rw [Val.lookup_prepend] at hloan₁
        cases δ₀ <;> simp [Val.lookup] at hloan₁
        obtain ⟨vh_l, w_l, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_fresh hv_R hloan₁
        exact ⟨(h_loan.step .loanShr).append vh_l, w_l,
          by rw [State.lookup_append hstep_l vh_l, hlook_vl], hw_rel⟩
    · by_cases hp' : h_r.IsPrefixOf h_loan
      · obtain ⟨vh_s, w₀, _, hloan_l, hsub_s, hw_upd⟩ :=
          State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan₁
        refine ⟨h_r, w₀, hloan_l, Val.ImmValRel.of_val_update ?_ hsub_s hw_upd hloan_upd_rel⟩
        intro ℓ' hc
        exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
          (by simpa [Val.containsBorrowShrRes] using hc))
      · have hdisj : h_loan.Disjoint h_r := ⟨hp, hp'⟩
        rw [State.lookup_of_update_disjoint hdisj hupd] at hloan₁
        refine ⟨h_r, w_r, hloan₁, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_⟩
        exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan₁
          (by simpa [Val.containsBorrowShrRes] using hc))
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨aId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω₁.lookup (.id id) = some v₀ := hid
    exact hcheck_Ω₁ (by rw [State.lookup_append hroot vh, hsub])
  · rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hfind_old
    · have hmem : v₀ ∈ ([.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] : List Val) := List.mem_of_getElem? hget
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
      rcases hmem with rfl | rfl
      · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hsub
        cases hEq
      · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
          rcases hsub with ⟨rfl, rfl⟩
          exact ⟨h_loan, v, hlook, hpart.immValRel_keep hv_R⟩
        · rw [Val.lookup_prepend] at hsub
          cases δ₀ <;> simp [Val.lookup] at hsub
          obtain ⟨vh_l, w_l, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_keep hv_R hsub
          exact ⟨(h_loan.step .loanShr).append vh_l, w_l,
            by rw [State.lookup_append hstep_l vh_l, hlook_vl], hw_rel⟩
    · have hroot : Ω₁.lookup (.abs aId idx) = some v₀ := by simp [State.lookup, hfind_old, hget]
      exact hcheck_Ω₁ (by rw [State.lookup_append hroot vh, hsub])

private theorem immStepRel_absEndSharedLoan {Ω_l Ω_r : State} {h₀ : Hole} {ℓ : Loan} {v : Val}
    (hinAbs : h₀.insideAbs = Bool.true)
    (hlook : Ω_l.lookup h₀ = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd : Ω_l.update h₀ v = some Ω_r) :
    State.ImmStepRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ) Ω_l Ω_r := by
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → ℓ' = ℓ' ∧ ℓ' ≠ ℓ :=
    fun _ hcon => ⟨rfl, fun heq => hnoBor (heq ▸ hcon)⟩
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    have hne : h₀.root ≠ .id (.var x) := by
      intro hr; rw [Hole.insideAbs_eq_false_of_root_id hr] at hinAbs; cases hinAbs
    rw [State.update_apply_ne_root hupd hne] at hx_r
    exact ⟨v_r, hx_r, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
      hΩ_R ℓ' (Or.inl ⟨.var x, v_r, hx_r, hc⟩)⟩
  · intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, _⟩ hloan_r
    subst hEq
    by_cases hp : h₀.IsPrefixOf h_loan_r
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hlook_r := State.lookup_of_update hupd
      rw [State.lookup_append hlook_r vh] at hloan_r
      have hstep_l : Ω_l.lookup (h₀.step .loanShr) = some v := by simp [State.lookup, hlook]
      have hloan_l : Ω_l.lookup ((h₀.step .loanShr).append vh) = some (.loanShr ℓ_l w_r) := by
        rw [State.lookup_append hstep_l vh, hloan_r]
      exact ⟨(h₀.step .loanShr).append vh, w_r, hloan_l, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
        hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · by_cases hp' : h_loan_r.IsPrefixOf h₀
      · obtain ⟨vh, w₀, _, hloan_l, hsub, hw_upd⟩ :=
          State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan_r
        have hv_rel : Val.ImmValRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ) (.loanShr ℓ v) v :=
          .loanShr_l (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
            hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hlook (by simpa [Val.containsBorrowShrRes] using hc)))
        refine ⟨h_loan_r, w₀, hloan_l, Val.ImmValRel.of_val_update ?_ hsub hw_upd hv_rel⟩
        intro ℓ' hc
        exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
          (by simpa [Val.containsBorrowShrRes] using hc))
      · have hdisj : h₀.Disjoint h_loan_r := ⟨hp, hp'⟩
        rw [State.lookup_of_update_disjoint hdisj hupd] at hloan_r
        refine ⟨h_loan_r, w_r, hloan_r, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_⟩
        exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_r
          (by simpa [Val.containsBorrowShrRes] using hc))

private theorem immStepRel_absEndDupSharedBorrow {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ' w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ [.borrowShr ℓ] ++ suf := List.mem_of_getElem? hget
      have hmem : v₀ ∈ A.vals := by
        rw [hvals]
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem' ⊢
        rcases hmem' with (h | rfl) | h <;> simp [*]
      exact State.exists_lookup_of_mem_abs hA hmem hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω_l heq] at hfind
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

private theorem immStepRel_reborrowSharedBorrow {Ω_l Ω₁ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {absId : AbsId} {regions : List RegionVar}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω_r) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r)))
      Ω_l (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }) := by
  let R : Loan → Loan → Prop := fun ℓ_l ℓ_r =>
    ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))
  have hℓ₀_ne : ℓ₀ ≠ ℓ₁ := by
    intro heq; subst heq
    exact hfreshLoan (State.containsLoan_of_lookup_any hloan (by simp [Val.containsLoan]))
  have himp : ∀ ℓ_l, R ℓ_l ℓ₀ → R ℓ_l ℓ₁ := by
    intro ℓ_l ⟨hne, hcases⟩
    rcases hcases with ⟨hbad, _⟩ | ⟨_, heq⟩
    · exact False.elim (hℓ₀_ne hbad)
    · exact ⟨hne, Or.inl ⟨rfl, heq⟩⟩
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → R ℓ' ℓ' := by
    intro ℓ' hcon
    have hne := State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon
    exact ⟨hne, Or.inr ⟨hne, rfl⟩⟩
  have hv_R : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ' :=
    fun ℓ' hc => hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan
      (by simpa [Val.containsBorrowShrRes] using hc))
  have hloan_upd_rel : Val.ImmValRel R (.loanShr ℓ₀ v) (.loanShr ℓ₀ v_keep) :=
    .loanShr_l (.loanShr_r (hpart.immValRel_keep hv_R))
  have hvar₁ := State.var_immValRel_of_update hΩ_R hloan hupd hloan_upd_rel
  obtain ⟨hrew_var, hrew_loan⟩ := hrew.immStep_preserve (R := R) himp
  have hstep_l : Ω_l.lookup (h_loan.step .loanShr) = some v := by
    simp [State.lookup, hloan]
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    obtain ⟨v₁, hx₁, htrans⟩ := hrew_var x v_r hx_r
    obtain ⟨v_l, hx_l, hv_l⟩ := hvar₁ x v₁ hx₁
    exact ⟨v_l, hx_l, htrans v_l hv_l⟩
  · intro ℓ_l ℓ_r h_loan_r w_r hR hloan_r
    have hcheck_Ω_r : ∀ {h_r : Hole}, Ω_r.lookup h_r = some (.loanShr ℓ_r w_r) →
        ∃ h_loan_l w_l, Ω_l.lookup h_loan_l = some (.loanShr ℓ_l w_l) ∧ Val.ImmValRel R w_l w_r := by
      intro h_r hloan₂
      obtain ⟨w₁, hloan₁, htrans⟩ := hrew_loan hloan₂
      by_cases hp : h_loan.IsPrefixOf h_r
      · obtain ⟨vh_p, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hlook₁ := State.lookup_of_update hupd
        rw [State.lookup_append hlook₁ vh_p] at hloan₁
        rcases Hole.ValHole.cases_head vh_p with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hloan₁
          rcases hloan₁ with ⟨hℓ₀_eq, hw₁_eq⟩
          subst hℓ₀_eq hw₁_eq
          rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
          · exact False.elim (hℓ₀_ne hbad)
          · subst hEq_l
            exact ⟨h_loan, v, hloan, htrans v (hpart.immValRel_keep hv_R)⟩
        · rw [Val.lookup_prepend] at hloan₁
          cases δ₀ <;> simp [Val.lookup] at hloan₁
          obtain ⟨vh_l, w_l, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_keep hv_R hloan₁
          have hloan_l : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_r w_l) := by
            rw [State.lookup_append hstep_l vh_l, hlook_vl]
          have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
          · exact False.elim (hne_r hbad)
          · subst hEq_l
            exact ⟨_, w_l, hloan_l, htrans w_l hw_rel⟩
      · by_cases hp' : h_r.IsPrefixOf h_loan
        · obtain ⟨vh_s, w₀, _, hloan_l, hsub_s, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hloan hupd hloan₁
          have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
          · exact False.elim (hne_r hbad)
          · subst hEq_l
            refine ⟨h_r, w₀, hloan_l, htrans w₀ (Val.ImmValRel.of_val_update ?_ hsub_s hw_upd hloan_upd_rel)⟩
            intro ℓ' hc
            exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
              (by simpa [Val.containsBorrowShrRes] using hc))
        · have hdisj : h_loan.Disjoint h_r := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd] at hloan₁
          have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan₁ (by simp [Val.containsLoan]))
          rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
          · exact False.elim (hne_r hbad)
          · subst hEq_l
            refine ⟨h_r, w₁, hloan₁, htrans w₁ (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_)⟩
            exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan₁
              (by simpa [Val.containsBorrowShrRes] using hc))
    rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨aId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
    · have hroot : Ω_r.lookup (.id id) = some v₀ := hid
      exact hcheck_Ω_r (by rw [State.lookup_append hroot vh, hsub])
    · rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hfind_old
      · have hmem : v₀ ∈ ([.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] : List Val) := List.mem_of_getElem? hget
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
        rcases hmem with rfl | rfl
        · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hsub
          cases hEq
        · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
          · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
            rcases hsub with ⟨rfl, rfl⟩
            rcases hR.2 with ⟨_, hEq_l⟩ | ⟨hbad, _⟩
            · subst hEq_l
              exact ⟨h_loan, v, hloan, hpart.immValRel_fresh hv_R⟩
            · exact False.elim (hbad rfl)
          · rw [Val.lookup_prepend] at hsub
            cases δ₀ <;> simp [Val.lookup] at hsub
            obtain ⟨vh_l, w_l, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_fresh hv_R hsub
            have hloan_l : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_r w_l) := by
              rw [State.lookup_append hstep_l vh_l, hlook_vl]
            have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
              (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
            rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
            · exact False.elim (hne_r hbad)
            · subst hEq_l
              exact ⟨_, w_l, hloan_l, hw_rel⟩
      · have hroot : Ω_r.lookup (.abs aId idx) = some v₀ := by simp [State.lookup, hfind_old, hget]
        exact hcheck_Ω_r (by rw [State.lookup_append hroot vh, hsub])

private theorem immStepRel_splitSharedLoan {Ω_l Ω₁ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v)) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω_r) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r)))
      Ω_l Ω_r := by
  let R : Loan → Loan → Prop := fun ℓ_l ℓ_r =>
    ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))
  have hℓ₀_ne : ℓ₀ ≠ ℓ₁ := by
    intro heq; subst heq
    exact hfreshLoan (State.containsLoan_of_lookup_any hlook (by simp [Val.containsLoan]))
  have himp : ∀ ℓ_l, R ℓ_l ℓ₀ → R ℓ_l ℓ₁ := by
    intro ℓ_l ⟨hne, hcases⟩
    rcases hcases with ⟨hbad, _⟩ | ⟨_, heq⟩
    · exact False.elim (hℓ₀_ne hbad)
    · exact ⟨hne, Or.inl ⟨rfl, heq⟩⟩
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → R ℓ' ℓ' := by
    intro ℓ' hcon
    have hne := State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon
    exact ⟨hne, Or.inr ⟨hne, rfl⟩⟩
  have hv_refl : Val.ImmValRel R v v :=
    Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
      hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hlook (by simpa [Val.containsBorrowShrRes] using hc))
  have hloan_upd_rel : Val.ImmValRel R (.loanShr ℓ₀ v) (.loanShr ℓ₀ (.loanShr ℓ₁ v)) :=
    .loanShr_l (.loanShr_r (.loanShr_r hv_refl))
  have hvar₁ := State.var_immValRel_of_update hΩ_R hlook hupd hloan_upd_rel
  obtain ⟨hrew_var, hrew_loan⟩ := hrew.immStep_preserve (R := R) himp
  have hstep_l : Ω_l.lookup (h_loan.step .loanShr) = some v := by
    simp [State.lookup, hlook]
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    obtain ⟨v₁, hx₁, htrans⟩ := hrew_var x v_r hx_r
    obtain ⟨v_l, hx_l, hv_l⟩ := hvar₁ x v₁ hx₁
    exact ⟨v_l, hx_l, htrans v_l hv_l⟩
  · intro ℓ_l ℓ_r h_loan_r w_r hR hloan_r
    obtain ⟨w₁, hloan₁, htrans⟩ := hrew_loan hloan_r
    by_cases hp : h_loan.IsPrefixOf h_loan_r
    · obtain ⟨vh_p, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hlook₁ := State.lookup_of_update hupd
      rw [State.lookup_append hlook₁ vh_p] at hloan₁
      rcases Hole.ValHole.cases_head vh_p with rfl | ⟨δ₀, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hloan₁
        rcases hloan₁ with ⟨hℓ₀_eq, hw₁_eq⟩
        subst hℓ₀_eq hw₁_eq
        rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
        · exact False.elim (hℓ₀_ne hbad)
        · subst hEq_l
          exact ⟨h_loan, v, hlook, htrans _ (.loanShr_r hv_refl)⟩
      · rw [Val.lookup_prepend] at hloan₁
        cases δ₀ <;> simp [Val.lookup] at hloan₁
        rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₁, vh'', rfl⟩
        · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hloan₁
          rcases hloan₁ with ⟨hℓ₁_eq, hw₁_eq⟩
          subst hℓ₁_eq hw₁_eq
          rcases hR.2 with ⟨_, hEq_l⟩ | ⟨hbad, _⟩
          · subst hEq_l
            exact ⟨h_loan, v, hlook, htrans v hv_refl⟩
          · exact False.elim (hbad rfl)
        · rw [Val.lookup_prepend] at hloan₁
          cases δ₁ <;> simp [Val.lookup] at hloan₁
          have hloan_l : Ω_l.lookup ((h_loan.step .loanShr).append vh'') = some (.loanShr ℓ_r w₁) := by
            rw [State.lookup_append hstep_l vh'', hloan₁]
          have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
          · exact False.elim (hne_r hbad)
          · subst hEq_l
            refine ⟨_, w₁, hloan_l, htrans w₁ (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_)⟩
            exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
              (by simpa [Val.containsBorrowShrRes] using hc))
    · by_cases hp' : h_loan_r.IsPrefixOf h_loan
      · obtain ⟨vh_s, w₀, _, hloan_l, hsub_s, hw_upd⟩ :=
          State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan₁
        have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
          (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
        rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
        · exact False.elim (hne_r hbad)
        · subst hEq_l
          refine ⟨h_loan_r, w₀, hloan_l, htrans w₀ (Val.ImmValRel.of_val_update ?_ hsub_s hw_upd hloan_upd_rel)⟩
          intro ℓ' hc
          exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
            (by simpa [Val.containsBorrowShrRes] using hc))
      · have hdisj : h_loan.Disjoint h_loan_r := ⟨hp, hp'⟩
        rw [State.lookup_of_update_disjoint hdisj hupd] at hloan₁
        have hne_r : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
          (heq ▸ State.containsLoan_of_lookup_any hloan₁ (by simp [Val.containsLoan]))
        rcases hR.2 with ⟨hbad, _⟩ | ⟨_, hEq_l⟩
        · exact False.elim (hne_r hbad)
        · subst hEq_l
          refine ⟨h_loan_r, w₁, hloan₁, htrans w₁ (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_)⟩
          exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan₁
            (by simpa [Val.containsBorrowShrRes] using hc))

private theorem immStepRel_absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [v] ++ suf) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.updateAbsVals A.absId (pre ++ suf)).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf)) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ' w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ suf := List.mem_of_getElem? hget
      have hmem : v₀ ∈ A.vals := by
        rw [hvals]
        simp only [List.mem_append] at hmem' ⊢
        rcases hmem' with h | h <;> simp [h]
      exact State.exists_lookup_of_mem_abs hA hmem hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω_l heq] at hfind
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

private theorem immStepRel_absDeconstructPair {Ω_l : State} {A : RegionAbs} {a₀ a₁ : Val} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.pair a₀ a₁] ++ suf) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.updateAbsVals A.absId (pre ++ [a₀, a₁] ++ suf)).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [a₀, a₁] ++ suf)) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ' w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ [a₀, a₁] ++ suf := List.mem_of_getElem? hget
      have hpair_mem : Val.pair a₀ a₁ ∈ A.vals := by rw [hvals]; simp
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem'
      rcases hmem' with (hpre | rfl | rfl) | hsuf
      · exact State.exists_lookup_of_mem_abs hA (by rw [hvals]; simp [hpre]) hsub
      · exact State.exists_lookup_of_mem_abs hA hpair_mem
          (vh := Hole.ValHole.prepend .fst vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
      · exact State.exists_lookup_of_mem_abs hA hpair_mem
          (vh := Hole.ValHole.prepend .snd vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
      · exact State.exists_lookup_of_mem_abs hA (by rw [hvals]; simp [hsuf]) hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω_l heq] at hfind
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

private theorem immStepRel_absDeconstructSum {Ω_l : State} {A : RegionAbs} {w_sum v_in : Val} {τ : Ty} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hw : w_sum = .left v_in τ ∨ w_sum = .right v_in τ)
    (hvals : A.vals = pre ++ [w_sum] ++ suf) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.updateAbsVals A.absId (pre ++ [v_in] ++ suf)).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v_in] ++ suf)) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ' w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ [v_in] ++ suf := List.mem_of_getElem? hget
      have hsum_mem : w_sum ∈ A.vals := by rw [hvals]; simp
      simp only [List.mem_append, List.mem_singleton] at hmem'
      rcases hmem' with (hpre | rfl) | hsuf
      · exact State.exists_lookup_of_mem_abs hA (by rw [hvals]; simp [hpre]) hsub
      · rcases hw with rfl | rfl
        · exact State.exists_lookup_of_mem_abs hA hsum_mem
            (vh := Hole.ValHole.prepend .left vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
        · exact State.exists_lookup_of_mem_abs hA hsum_mem
            (vh := Hole.ValHole.prepend .right vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
      · exact State.exists_lookup_of_mem_abs hA (by rw [hvals]; simp [hsuf]) hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω_l heq] at hfind
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

private theorem immStepRel_anonValue {Ω_l : State} {u : Unnamed} {v : Val}
    (hclear : v.isAnonClearable = Bool.true) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.set (.unnamed u) v).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.set (.unnamed u) v) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _
    (fun x => State.set_ne Ω_l v (fun h => Ident.noConfusion h)) ?_
  intro h_r ℓ' w hloan_r
  by_cases hr : h_r.root = .id (.unnamed u)
  · obtain ⟨vh, heq⟩ := Hole.exists_root_append h_r
    rw [hr, Hole.ofRoot] at heq
    rw [heq] at hloan_r
    have hroot_u : (Ω_l.set (.unnamed u) v).lookup (.id (.unnamed u)) = some v :=
      State.set_self _ _ _
    rw [State.lookup_append hroot_u vh] at hloan_r
    have hcon := Val.containsLoan_of_lookup hloan_r (by simp [Val.containsLoan] : (Val.loanShr ℓ' w).containsLoan ℓ' = Bool.true)
    rw [Val.containsLoan_false_of_isAnonClearable hclear ℓ'] at hcon
    cases hcon
  · rw [State.lookup_set_ne_root Ω_l v hr] at hloan_r
    exact ⟨h_r, hloan_r⟩

private theorem immStepRel_absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals') :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.updateAbsVals A.absId vals').containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.updateAbsVals A.absId vals') := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ' w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      exact State.exists_lookup_of_mem_abs hA (hperm.mem_iff.mpr (List.mem_of_getElem? hget)) hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω_l heq] at hfind
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

private theorem immStepRel_substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω_l.FreshLoan ℓ_new) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => Ω_l.containsBorrowShrRes ℓ_l ∧ ℓ_l ≠ ℓ_new ∧ (if ℓ_l == ℓ_old then ℓ_new else ℓ_l) = ℓ_r)
      Ω_l (Ω_l.substLoan ℓ_new ℓ_old) := by
  have hΩ_R : ∀ {h' : Hole} {u : Val}, Ω_l.lookup h' = some u →
      ∀ ℓ, u.containsBorrowShrRes ℓ = Bool.true → Ω_l.containsBorrowShrRes ℓ ∧ ℓ ≠ ℓ_new := by
    intro h' u hlook' ℓ hc
    have hcon := State.containsBorrowShrRes_of_lookup_any hlook' hc
    exact ⟨hcon, State.FreshLoan.ne_of_containsBorrowShrRes hfresh hcon⟩
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    simp only [State.substLoan_apply] at hx_r
    cases hx_l : Ω_l (.var x) with
    | none => simp [hx_l] at hx_r
    | some v_l =>
      simp only [hx_l, Option.map_some, Option.some.injEq] at hx_r
      subst hx_r
      exact ⟨v_l, rfl, Val.ImmValRel.substLoan Ω_l ℓ_new ℓ_old (hΩ_R (h' := .id (.var x)) hx_l)⟩
  · intro ℓ_l ℓ_r h_loan_r w_r ⟨_, hne_l, hmap_l⟩ hloan_r
    rw [State.lookup_substLoan] at hloan_r
    cases hloan_l : Ω_l.lookup h_loan_r with
    | none => simp [hloan_l] at hloan_r
    | some u_l =>
      simp only [hloan_l, Option.map_some, Option.some.injEq] at hloan_r
      cases u_l <;> simp [Val.substLoan] at hloan_r
      rename_i ℓ' w_l
      rcases hloan_r with ⟨hmap', rfl⟩
      have hne' : ℓ' ≠ ℓ_new := by
        intro heq; subst heq
        exact hfresh (State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
      have hEq_loan : ℓ' = ℓ_l := by
        split at hmap_l <;> split at hmap'
        · rename_i h₁ h₂
          exact h₂.trans (eq_of_beq h₁).symm
        · exact False.elim (hne' (hmap'.trans hmap_l.symm))
        · exact False.elim (hne_l (hmap_l.trans hmap'.symm))
        · exact hmap'.trans hmap_l.symm
      subst hEq_loan
      exact ⟨h_loan_r, w_l, hloan_l, Val.ImmValRel.substLoan Ω_l ℓ_new ℓ_old fun ℓ'' hc =>
        hΩ_R hloan_l ℓ'' (by simpa [Val.containsBorrowShrRes] using hc)⟩

/-- Discharge of `RvalEdgeCaseHyp.matchBranch_preserves` across all 20 `StateRel` constructors. -/
theorem matchBranch_preserves_holds {Ω_l Ω_r : State} {p : Place} {v_r : Val} {s₀ s₁ s : Stmt}
    (hrel : StateRel Ω_l Ω_r)
    (hread_r : ReadPlace Ω_r .imm p v_r)
    (hbranch_r : MatchBranch v_r s₀ s₁ s) :
    ∃ v_l, ReadPlace Ω_l .imm p v_l ∧ MatchBranch v_l s₀ s₁ s := by
  induction hrel generalizing v_r with
  | refl _ =>
    exact ⟨v_r, hread_r, hbranch_r⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨v_mid, hread_mid, hbranch_mid⟩ := ih₂ hread_r hbranch_r
    exact ih₁ hread_mid hbranch_mid
  | toSymbolic hlook hplain _ hupd hsize hty _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_toSymbolic hlook hplain hupd hsize hty) hread_r hbranch_r
  | moveValue hlook _ _ _ hupd _ hsize =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_moveValue hlook hupd hsize) hread_r hbranch_r
  | toAbs hu hto _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_toAbs hu hto) hread_r hbranch_r
  | mergeAbs hA₀ hA₁ _ hmerge _ _ _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_mergeAbs hA₀ hA₁ hmerge) hread_r hbranch_r
  | clearAbs _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_clearAbs _ _) hread_r hbranch_r
  | freshMutLoan hlook hfresh hupd _ hsize _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_freshMutLoan hlook hfresh hupd hsize) hread_r hbranch_r
  | freshSharedLoan hlook hfresh hupd _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_freshSharedLoan hlook hfresh hupd) hread_r hbranch_r
  | reborrowMutBorrow hlook hfresh hupd _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_reborrowMutBorrow hlook hfresh hupd) hread_r hbranch_r
  | freshSharedBorrow _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_freshSharedBorrow _ _ _) hread_r hbranch_r
  | reborrowSharedLoan hlook hpart hfresh _ hupd _ hrew _ _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_reborrowSharedLoan hlook hpart hfresh hupd hrew) hread_r hbranch_r
  | absEndSharedLoan hinAbs hlook hnoBor hupd _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absEndSharedLoan hinAbs hlook hnoBor hupd) hread_r hbranch_r
  | absEndDupSharedBorrow hA hvals _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absEndDupSharedBorrow hA hvals) hread_r hbranch_r
  | reborrowSharedBorrow hloan hpart hfresh _ hupd hrew _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_reborrowSharedBorrow hloan hpart hfresh hupd hrew) hread_r hbranch_r
  | splitSharedLoan _ hlook hfresh hupd _ _ hrew _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_splitSharedLoan hlook hfresh hupd hrew) hread_r hbranch_r
  | absClearValue hA _ hvals _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absClearValue hA hvals) hread_r hbranch_r
  | absDeconstructPair hA hvals _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absDeconstructPair hA hvals) hread_r hbranch_r
  | absDeconstructSum hA hw hvals _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absDeconstructSum hA hw hvals) hread_r hbranch_r
  | anonValue _ hclear =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_anonValue hclear) hread_r hbranch_r
  | absPerm hA hperm _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absPerm hA hperm) hread_r hbranch_r
  | substLoan hfresh _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_substLoan hfresh) hread_r hbranch_r

/-! ### Part 2: `CopyVal` Lifting and `copy_preserves_holds` -/

private theorem List.le_of_foldr_max_le {α : Type} (f : α → Nat) {xs : List α} {b : Nat}
    (h : xs.foldr (fun x acc => max (f x) acc) 0 ≤ b) {x : α} (hx : x ∈ xs) :
    f x ≤ b := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldr, Nat.max_le] at h
    rcases List.mem_cons.mp hx with rfl | htl
    · exact h.1
    · exact ih h.2 htl

private def Val.maxSymBound : Val → Nat
  | .sym σ _ => σ + 1
  | .pair v₀ v₁ => max v₀.maxSymBound v₁.maxSymBound
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.maxSymBound
  | _ => 0

private theorem Val.containsSym_false_of_maxSymBound_le {v : Val} {σ : SymId}
    (h : v.maxSymBound ≤ σ) : v.containsSym σ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ => rfl
  | sym σ' _ =>
    simp only [Val.maxSymBound] at h
    simp only [Val.containsSym, beq_eq_false_iff_ne]
    intro heq; subst heq
    exact Nat.not_lt_of_ge h (Nat.lt_succ_self _)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.maxSymBound, Nat.max_le] at h
    simp [Val.containsSym, ih₀ h.1, ih₁ h.2]

private def RegionAbs.maxSymBound (A : RegionAbs) : Nat :=
  A.vals.foldr (fun v acc => max v.maxSymBound acc) 0

private theorem RegionAbs.containsSym_false_of_maxSymBound_le {A : RegionAbs} {σ : SymId}
    (h : A.maxSymBound ≤ σ) : A.containsSym σ = Bool.false := by
  cases hc : A.containsSym σ
  · rfl
  · obtain ⟨v, hv, hcon⟩ := List.any_eq_true.mp hc
    rw [Val.containsSym_false_of_maxSymBound_le (List.le_of_foldr_max_le Val.maxSymBound h hv)] at hcon
    cases hcon

private def State.maxSymBound (Ω : State) : Nat :=
  max
    ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun p acc => max p.2.maxSymBound acc) 0)
    (Ω.abs.foldr (fun A acc => max A.maxSymBound acc) 0)

private theorem State.freshSym_of_maxSymBound_le {Ω : State} {σ : SymId}
    (h : Ω.maxSymBound ≤ σ) : Ω.FreshSym σ := by
  simp only [State.maxSymBound, Nat.max_le] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hcon⟩ | ⟨A, hmem, hcon⟩)
  · have hmem_env : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    have hv_le : v.maxSymBound ≤ σ :=
      List.le_of_foldr_max_le (fun p : Ident × Val => p.2.maxSymBound) henv hmem_env
    rw [Val.containsSym_false_of_maxSymBound_le hv_le] at hcon
    cases hcon
  · have hA_le : A.maxSymBound ≤ σ :=
      List.le_of_foldr_max_le RegionAbs.maxSymBound habs hmem
    rw [RegionAbs.containsSym_false_of_maxSymBound_le hA_le] at hcon
    cases hcon

private def Val.maxLoanBound : Val → Nat
  | .loanMut ℓ _ | .borrowShr ℓ | .borrowRes ℓ => ℓ + 1
  | .borrowMut ℓ v | .loanShr ℓ v => max (ℓ + 1) v.maxLoanBound
  | .pair v₀ v₁ => max v₀.maxLoanBound v₁.maxLoanBound
  | .left v _ | .right v _ => v.maxLoanBound
  | _ => 0

private theorem Val.containsLoan_false_of_maxLoanBound_le {v : Val} {ℓ : Loan}
    (h : v.maxLoanBound ≤ ℓ) : v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | loanMut ℓ' _ | borrowShr ℓ' | borrowRes ℓ' =>
    simp only [Val.maxLoanBound] at h
    simp only [Val.containsLoan, beq_eq_false_iff_ne]
    intro heq; subst heq
    exact Nat.not_lt_of_ge h (Nat.lt_succ_self _)
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    simp only [Val.maxLoanBound, Nat.max_le] at h
    have hne : (ℓ == ℓ') = Bool.false :=
      beq_false_of_ne (fun heq => by subst heq; exact Nat.not_lt_of_ge h.1 (Nat.lt_succ_self _))
    simp [Val.containsLoan, hne, ih h.2]
  | left _ _ ih | right _ _ ih =>
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.maxLoanBound, Nat.max_le] at h
    simp [Val.containsLoan, ih₀ h.1, ih₁ h.2]

private def RegionAbs.maxLoanBound (A : RegionAbs) : Nat :=
  A.vals.foldr (fun v acc => max v.maxLoanBound acc) 0

private theorem RegionAbs.containsLoan_false_of_maxLoanBound_le {A : RegionAbs} {ℓ : Loan}
    (h : A.maxLoanBound ≤ ℓ) : A.containsLoan ℓ = Bool.false := by
  cases hc : A.containsLoan ℓ
  · rfl
  · obtain ⟨v, hv, hcon⟩ := List.any_eq_true.mp hc
    rw [Val.containsLoan_false_of_maxLoanBound_le (List.le_of_foldr_max_le Val.maxLoanBound h hv)] at hcon
    cases hcon

private def State.maxLoanBound (Ω : State) : Nat :=
  max
    ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun p acc => max p.2.maxLoanBound acc) 0)
    (Ω.abs.foldr (fun A acc => max A.maxLoanBound acc) 0)

private theorem State.freshLoan_of_maxLoanBound_le {Ω : State} {ℓ : Loan}
    (h : Ω.maxLoanBound ≤ ℓ) : Ω.FreshLoan ℓ := by
  simp only [State.maxLoanBound, Nat.max_le] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hcon⟩ | ⟨A, hmem, hcon⟩)
  · have hmem_env : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    have hv_le : v.maxLoanBound ≤ ℓ :=
      List.le_of_foldr_max_le (fun p : Ident × Val => p.2.maxLoanBound) henv hmem_env
    rw [Val.containsLoan_false_of_maxLoanBound_le hv_le] at hcon
    cases hcon
  · have hA_le : A.maxLoanBound ≤ ℓ :=
      List.le_of_foldr_max_le RegionAbs.maxLoanBound habs hmem
    rw [RegionAbs.containsLoan_false_of_maxLoanBound_le hA_le] at hcon
    cases hcon

private theorem Val.containsLoan_of_containsBorrowShrRes_priv {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowShr _ | borrowRes _ => exact h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => simp [Val.containsBorrowShrRes] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true]; exact Or.inr (ih h)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp ih₀ ih₁

private theorem RegionAbs.containsLoan_of_containsBorrowShrRes_priv {A : RegionAbs} {ℓ : Loan}
    (h : A.containsBorrowShrRes ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  obtain ⟨v, hv, hbr⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨v, hv, Val.containsLoan_of_containsBorrowShrRes_priv hbr⟩

private theorem State.containsLoan_of_containsBorrowShrRes_priv {Ω : State} {ℓ : Loan}
    (h : Ω.containsBorrowShrRes ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAbr⟩
  · exact Or.inl ⟨id, v, hid, Val.containsLoan_of_containsBorrowShrRes_priv hv⟩
  · exact Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsBorrowShrRes_priv hAbr⟩

private theorem State.FreshLoan.set_of_false {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (id : Ident) {v : Val} (hv : v.containsLoan ℓ = Bool.false) :
    (Ω.set id v).FreshLoan ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

private theorem State.FreshSym.set_of_false {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (id : Ident) {v : Val} (hv : v.containsSym σ = Bool.false) :
    (Ω.set id v).FreshSym σ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsBorrowShrRes_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (id : Ident) {v : Val}
    (hv : v.containsBorrowShrRes ℓ = Bool.false) :
    ¬ (Ω.set id v).containsBorrowShrRes ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsLoanShr_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (id : Ident) {v : Val}
    (hv : v.containsLoanShr ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanShr ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsLoanMut_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (id : Ident) {v : Val}
    (hv : v.containsLoanMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsBorrowMut_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) (id : Ident) {v : Val}
    (hv : v.containsBorrowMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsBorrowMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.containsBorrowShrRes_set_of_none_priv {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.set id v).containsBorrowShrRes ℓ := by
  rcases h with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
    exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

private theorem State.ValidSubstLoan.set_of_copyVal {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none)
    (hlm_no : v.containsLoanMut ℓ = Bool.false)
    (hbm_no : v.containsBorrowMut ℓ = Bool.false)
    (hls_no : v.containsLoanShr ℓ = Bool.false)
    (hbr_imp : ¬ Ω.containsBorrowShrRes ℓ → v.containsBorrowShrRes ℓ = Bool.false)
    (hvalid : Ω.ValidSubstLoan ℓ) :
    (Ω.set id v).ValidSubstLoan ℓ := by
  have hv_cnt : v.countBorrowMut ℓ = 0 := Val.countBorrowMut_eq_zero_of_containsBorrowMut_false hbm_no
  rcases hvalid with ⟨hlm, ⟨hcnt, hpair, habs, hcross⟩, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · refine Or.inl ⟨?_, ⟨?_, ?_, habs, ?_⟩,
      State.not_containsLoanShr_set_of_false hnls id hls_no,
      State.not_containsBorrowShrRes_set_of_false hnbr id (hbr_imp hnbr)⟩
    · rcases hlm with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
      · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
        exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
      · exact Or.inr ⟨A, hA, hcon⟩
    · intro id' w hlook
      simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; omega
      · exact hcnt id' w hlook
    · intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
      simp only [State.set_apply] at hlook₁ hlook₂
      split at hlook₁
      · cases hlook₁; rw [hbm_no] at hcon₁; cases hcon₁
      · split at hlook₂
        · cases hlook₂; exact hbm_no
        · exact hpair id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
    · rintro ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
      simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; rw [hbm_no] at hcon; cases hcon
      · exact hcross ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
  · refine Or.inr ⟨?_,
      State.not_containsLoanMut_set_of_false hnlm id hlm_no,
      State.not_containsBorrowMut_set_of_false hnbm id hbm_no⟩
    rcases hls with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
    · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
      exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩

private theorem State.FreshSym.containsSym_false_of_lookup_priv {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) {h : Hole} {u : Val} (hlook : Ω.lookup h = some u) :
    u.containsSym σ = Bool.false := by
  cases hc : u.containsSym σ
  · rfl
  · exact False.elim (hfresh (State.containsSym_of_lookup_any hlook hc))

private theorem State.FreshSym.of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hfresh : Ω.FreshSym σ)
    (hw : w.containsSym σ = Bool.false) :
    Ω'.FreshSym σ := by
  have habs : Ω'.abs = Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd
  rintro (⟨id, u', hlook', hcon'⟩ | ⟨A, hA, hcon⟩)
  · rcases State.env_containsSym_of_update_not_insideAbs hnotAbs hupd hlook' hcon' with
      ⟨id₀, u₀, hu₀, hcon₀⟩ | hw_con
    · exact hfresh (Or.inl ⟨id₀, u₀, hu₀, hcon₀⟩)
    · rw [hw] at hw_con; cases hw_con
  · rw [habs] at hA
    exact hfresh (Or.inr ⟨A, hA, hcon⟩)

private theorem StateRel.of_update_self_priv {Ω_cur Ω_next : State} {h : Hole} {u : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_cur.lookup h = some u)
    (hupd : Ω_cur.update h u = some Ω_next) :
    StateRel Ω_cur Ω_next := by
  rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook] at hupd
  injection hupd with hEq
  subst hEq
  exact .refl _

private theorem Val.exists_lookup_sym_of_containsSym {w : Val} {σ : SymId}
    (hc : w.containsSym σ = Bool.true) :
    ∃ vh τ, w.lookup vh = some (.sym σ τ) := by
  induction w with
  | sym σ' τ =>
    simp only [Val.containsSym, beq_iff_eq] at hc
    subst hc
    exact ⟨.here, τ, rfl⟩
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.containsSym] at hc
  | left v _ ih =>
    obtain ⟨vh, τ, hlook⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .left vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩
  | right v _ ih =>
    obtain ⟨vh, τ, hlook⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .right vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩
  | borrowMut _ v ih =>
    obtain ⟨vh, τ, hlook⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .borrowMut vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩
  | loanShr _ v ih =>
    obtain ⟨vh, τ, hlook⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .loanShr vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · obtain ⟨vh, τ, hlook⟩ := ih₀ hc₀
      exact ⟨Hole.ValHole.prepend .fst vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩
    · obtain ⟨vh, τ, hlook⟩ := ih₁ hc₁
      exact ⟨Hole.ValHole.prepend .snd vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩

private theorem Hole.disjoint_of_lookup_atomic_ne {Ω : State} {h₁ h₂ : Hole} {u₁ u₂ : Val}
    (hlook₁ : Ω.lookup h₁ = some u₁) (hlook₂ : Ω.lookup h₂ = some u₂)
    (hat₁ : u₁.IsAtomic) (hat₂ : u₂.IsAtomic)
    (hne : u₁ ≠ u₂) :
    h₁.Disjoint h₂ := by
  refine ⟨?_, ?_⟩
  · intro hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook₁ vh] at hlook₂
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic hat₁ hlook₂
    exact hne hEq.symm
  · intro hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook₂ vh] at hlook₁
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic hat₂ hlook₁
    exact hne hEq

private theorem RewriteBorrowShrRes.lookup_sym_preserve {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {h_sym : Hole} {σ : SymId} {τ : Ty}
    (hlook : Ω₁.lookup h_sym = some (.sym σ τ)) :
    Ω₂.lookup h_sym = some (.sym σ τ) := by
  induction hrew with
  | refl => exact hlook
  | stepShr _ hlook_b hupd_b _ ih =>
    have hdisj := Hole.disjoint_of_lookup_atomic_ne hlook_b ih
      (Val.isAtomic_borrowShr ℓ₀) (Val.isAtomic_sym σ τ) (by intro h; cases h)
    rw [State.lookup_of_update_disjoint hdisj hupd_b]
    exact ih
  | stepRes _ hlook_b hupd_b _ ih =>
    have hdisj := Hole.disjoint_of_lookup_atomic_ne hlook_b ih
      (Val.isAtomic_borrowRes ℓ₀) (Val.isAtomic_sym σ τ) (by intro h; cases h)
    rw [State.lookup_of_update_disjoint hdisj hupd_b]
    exact ih

private theorem State.containsSym_pushAbs_of_containsSym {Ω : State} {A : RegionAbs} {σ : SymId}
    (h : Ω.containsSym σ) : (Ω.pushAbs A).containsSym σ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨B, hB, hBs⟩
  · exact Or.inl ⟨id, v, hid, hv⟩
  · exact Or.inr ⟨B, List.mem_append_left _ hB, hBs⟩

private theorem SharedReborrowVal.set_of_not_containsSym_fresh {Ω : State} {v v_k v_f : Val}
    (h : SharedReborrowVal Ω v v_k v_f) (id : Ident) {u : Val}
    (hno : ∀ σ : SymId, v_f.containsSym σ = Bool.true → u.containsSym σ = Bool.false) :
    SharedReborrowVal (Ω.set id u) v v_k v_f := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr ℓ
  | @sym _ σ _ hplain hfs hsize hty =>
    exact .sym hplain (State.FreshSym.set_of_false hfs id (hno σ (by simp [Val.containsSym]))) hsize hty
  | left τ _ ih =>
    exact .left τ (ih fun σ hc => hno σ (by simpa [Val.containsSym] using hc))
  | right τ _ ih =>
    exact .right τ (ih fun σ hc => hno σ (by simpa [Val.containsSym] using hc))
  | pair _ _ hdisj ih₁ ih₂ =>
    exact .pair
      (ih₁ fun σ hc => hno σ (by simp [Val.containsSym, hc]))
      (ih₂ fun σ hc => hno σ (by simp [Val.containsSym, hc]))
      hdisj
  | loanShr_keep _ ih =>
    exact .loanShr_keep (ih hno)
  | loanShr_fresh _ ih =>
    exact .loanShr_fresh (ih fun σ hc => hno σ (by simpa [Val.containsSym] using hc))

private inductive ValCopyLoanRel (R : Loan → Loan → Prop) : Val → Val → Prop where
  | lit (l : Lit) : ValCopyLoanRel R (.lit l) (.lit l)
  | sym (σ : SymId) (τ : Ty) : ValCopyLoanRel R (.sym σ τ) (.sym σ τ)
  | borrowShr {ℓ_l ℓ_r : Loan} (hR : R ℓ_l ℓ_r) :
      ValCopyLoanRel R (.borrowShr ℓ_l) (.borrowShr ℓ_r)
  | left {u₀ w₀ : Val} (τ₁ : Ty) (h : ValCopyLoanRel R u₀ w₀) :
      ValCopyLoanRel R (.left u₀ τ₁) (.left w₀ τ₁)
  | right {u₀ w₀ : Val} (τ₀ : Ty) (h : ValCopyLoanRel R u₀ w₀) :
      ValCopyLoanRel R (.right u₀ τ₀) (.right w₀ τ₀)
  | pair {u₀ w₀ u₁ w₁ : Val} (h₀ : ValCopyLoanRel R u₀ w₀) (h₁ : ValCopyLoanRel R u₁ w₁) :
      ValCopyLoanRel R (.pair u₀ u₁) (.pair w₀ w₁)

private theorem ValCopyLoanRel.eq_of_imp_eq {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (himp : ∀ ℓ_l ℓ_r, R ℓ_l ℓ_r → ℓ_l = ℓ_r) : w = u := by
  induction h with
  | lit _ | sym _ _ => rfl
  | borrowShr hR => rw [himp _ _ hR]
  | left _ _ ih | right _ _ ih => rw [ih]
  | pair _ _ ih₀ ih₁ => rw [ih₀, ih₁]

private theorem ValCopyLoanRel.containsSym_eq {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (σ : SymId) : w.containsSym σ = u.containsSym σ := by
  induction h with
  | lit _ | sym _ _ | borrowShr _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.containsSym] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsSym, ih₀, ih₁]

private theorem ValCopyLoanRel.containsLoanShr_false_left {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (ℓ : Loan) : u.containsLoanShr ℓ = Bool.false := by
  induction h with
  | lit _ | sym _ _ | borrowShr _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.containsLoanShr] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsLoanShr, ih₀, ih₁]

private theorem ValCopyLoanRel.containsLoanMut_false_left {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (ℓ : Loan) : u.containsLoanMut ℓ = Bool.false := by
  induction h with
  | lit _ | sym _ _ | borrowShr _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.containsLoanMut] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsLoanMut, ih₀, ih₁]

private theorem ValCopyLoanRel.containsBorrowMut_false_left {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (ℓ : Loan) : u.containsBorrowMut ℓ = Bool.false := by
  induction h with
  | lit _ | sym _ _ | borrowShr _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.containsBorrowMut] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsBorrowMut, ih₀, ih₁]

private theorem ValCopyLoanRel.containsLoan_eq_containsBorrowShrRes_right {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (ℓ : Loan) : w.containsLoan ℓ = w.containsBorrowShrRes ℓ := by
  induction h with
  | lit _ | sym _ _ | borrowShr _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.containsLoan, Val.containsBorrowShrRes] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsLoan, Val.containsBorrowShrRes, ih₀, ih₁]

private theorem ValCopyLoanRel.containsLoan_false_left {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) {ℓ_bad : Loan}
    (hno : ∀ ℓ_l ℓ_r, R ℓ_l ℓ_r → ℓ_l ≠ ℓ_bad) :
    u.containsLoan ℓ_bad = Bool.false := by
  induction h with
  | lit _ | sym _ _ => rfl
  | borrowShr hR =>
    simp only [Val.containsLoan, beq_eq_false_iff_ne]
    exact (hno _ _ hR).symm
  | left _ _ ih | right _ _ ih => simpa [Val.containsLoan] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsLoan, ih₀, ih₁]

private theorem ValCopyLoanRel.containsBorrowShrRes_false_left {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) {ℓ_bad : Loan}
    (hno : ∀ ℓ_l ℓ_r, R ℓ_l ℓ_r → ℓ_l ≠ ℓ_bad) :
    u.containsBorrowShrRes ℓ_bad = Bool.false := by
  cases hc : u.containsBorrowShrRes ℓ_bad
  · rfl
  · have hloan := Val.containsLoan_of_containsBorrowShrRes_priv hc
    rw [h.containsLoan_false_left hno] at hloan
    cases hloan

private theorem ValCopyLoanRel.substLoan_eq {R : Loan → Loan → Prop} {ℓ_new ℓ_old : Loan} {u w : Val}
    (h : ValCopyLoanRel R u w)
    (hmap : ∀ ℓ_l ℓ_r, R ℓ_l ℓ_r → (if ℓ_l == ℓ_old then ℓ_new else ℓ_l) = ℓ_r) :
    w = u.substLoan ℓ_new ℓ_old := by
  induction h with
  | lit _ | sym _ _ => rfl
  | borrowShr hR => simp [Val.substLoan, ← hmap _ _ hR]
  | left _ _ ih | right _ _ ih => simp [Val.substLoan, ← ih]
  | pair _ _ ih₀ ih₁ => simp [Val.substLoan, ← ih₀, ← ih₁]

private theorem ValCopyLoanRel.rewriteBorrowShr {ℓ₀ ℓ₁ : Loan} {u w : Val}
    (hrel : ValCopyLoanRel
      (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))) u w)
    {h : Hole} {Ω_cur Ω_next : State}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_cur.lookup h = some u)
    (hupd : Ω_cur.update h w = some Ω_next) :
    RewriteBorrowShr ℓ₀ ℓ₁ Ω_cur Ω_next := by
  induction hrel generalizing h Ω_cur Ω_next with
  | lit _ | sym _ _ =>
    rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook] at hupd
    injection hupd with hEq; subst hEq
    exact .refl _
  | borrowShr hR =>
    rcases hR.2 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · exact .step (.refl _) hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    · rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook] at hupd
      injection hupd with hEq; subst hEq
      exact .refl _
  | left τ₁ _ ih =>
    exact ih (h := .step h .left) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
  | right τ₀ _ ih =>
    exact ih (h := .step h .right) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
  | @pair u₀ w₀ u₁ w₁ _ _ ih₀ ih₁ =>
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook (.pair w₀ u₁)
    have h₁ := ih₀ (h := .step h .fst) (Ω_cur := Ω_cur) (Ω_next := Ω_mid) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd_mid])
    have hupd_snd : Ω_mid.update (.step h .snd) w₁ = some Ω_next := by
      simp only [State.update, hlook_mid]
      exact (State.update_idem hupd_mid (.pair w₀ w₁)).trans hupd
    have h₂ := ih₁ (h := .step h .snd) (Ω_cur := Ω_mid) (Ω_next := Ω_next) hnotAbs
      (by simp [State.lookup, hlook_mid])
      hupd_snd
    exact RewriteBorrowShr.trans h₁ h₂

private theorem ValCopyLoanRel.rewriteBorrowShrRes {ℓ₀ ℓ₁ : Loan} {u w : Val}
    (hrel : ValCopyLoanRel
      (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))) u w)
    {h : Hole} {Ω_cur Ω_next : State}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_cur.lookup h = some u)
    (hupd : Ω_cur.update h w = some Ω_next) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ Ω_cur Ω_next := by
  induction hrel generalizing h Ω_cur Ω_next with
  | lit _ | sym _ _ =>
    rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook] at hupd
    injection hupd with hEq; subst hEq
    exact .refl _
  | borrowShr hR =>
    rcases hR.2 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · exact .stepShr (.refl _) hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    · rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook] at hupd
      injection hupd with hEq; subst hEq
      exact .refl _
  | left τ₁ _ ih =>
    exact ih (h := .step h .left) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
  | right τ₀ _ ih =>
    exact ih (h := .step h .right) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
  | @pair u₀ w₀ u₁ w₁ _ _ ih₀ ih₁ =>
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook (.pair w₀ u₁)
    have h₁ := ih₀ (h := .step h .fst) (Ω_cur := Ω_cur) (Ω_next := Ω_mid) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd_mid])
    have hupd_snd : Ω_mid.update (.step h .snd) w₁ = some Ω_next := by
      simp only [State.update, hlook_mid]
      exact (State.update_idem hupd_mid (.pair w₀ w₁)).trans hupd
    have h₂ := ih₁ (h := .step h .snd) (Ω_cur := Ω_mid) (Ω_next := Ω_next) hnotAbs
      (by simp [State.lookup, hlook_mid])
      hupd_snd
    exact RewriteBorrowShrRes.trans h₁ h₂

private inductive ValSymRel (Ω_r : State) : Val → Val → Prop where
  | lit (l : Lit) : ValSymRel Ω_r (.lit l) (.lit l)
  | borrowShr (ℓ : Loan) : ValSymRel Ω_r (.borrowShr ℓ) (.borrowShr ℓ)
  | sym (u : Val) (σ' : SymId) (τ : Ty)
      (hplain : u.isPlainVal = Bool.true)
      (hsz : u.sizeof = τ.sizeof)
      (hty : u.ty = τ)
      (hfresh : Ω_r.FreshSym σ') :
      ValSymRel Ω_r u (.sym σ' τ)
  | left {u₀ w₀ : Val} (τ₁ : Ty) (h : ValSymRel Ω_r u₀ w₀) :
      ValSymRel Ω_r (.left u₀ τ₁) (.left w₀ τ₁)
  | right {u₀ w₀ : Val} (τ₀ : Ty) (h : ValSymRel Ω_r u₀ w₀) :
      ValSymRel Ω_r (.right u₀ τ₀) (.right w₀ τ₀)
  | pair {u₀ w₀ u₁ w₁ : Val}
      (h₀ : ValSymRel Ω_r u₀ w₀)
      (h₁ : ValSymRel Ω_r u₁ w₁)
      (hdisj : ∀ σ, w₀.containsSym σ = Bool.true → w₁.containsSym σ = Bool.false) :
      ValSymRel Ω_r (.pair u₀ u₁) (.pair w₀ w₁)

private theorem ValSymRel.stateRel_of_update {Ω_base : State} {u w : Val}
    (hsym : ValSymRel Ω_base u w)
    {h : Hole} {Ω_cur Ω_next : State}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_cur.lookup h = some u)
    (hupd : Ω_cur.update h w = some Ω_next)
    (hfresh_all : ∀ σ, w.containsSym σ = Bool.true → Ω_cur.FreshSym σ) :
    StateRel Ω_cur Ω_next := by
  induction hsym generalizing h Ω_cur Ω_next with
  | lit _ | borrowShr _ =>
    exact StateRel.of_update_self_priv hnotAbs hlook hupd
  | sym u σ' τ hplain hsz hty _ =>
    exact StateRel.toSymbolic hlook hplain
      (hfresh_all σ' (by simp [Val.containsSym])) hupd hsz hty
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
  | left τ₁ _ ih =>
    exact ih (h := .step h .left) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
      (fun σ hσ => hfresh_all σ (by simpa [Val.containsSym] using hσ))
  | right τ₀ _ ih =>
    exact ih (h := .step h .right) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
      (fun σ hσ => hfresh_all σ (by simpa [Val.containsSym] using hσ))
  | @pair u₀ w₀ u₁ w₁ _ _ hdisj ih₀ ih₁ =>
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook (.pair w₀ u₁)
    have h₁ := ih₀ (h := .step h .fst) (Ω_cur := Ω_cur) (Ω_next := Ω_mid) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd_mid])
      (fun σ hσ => hfresh_all σ (by simp [Val.containsSym, hσ]))
    have hupd_snd : Ω_mid.update (.step h .snd) w₁ = some Ω_next := by
      simp only [State.update, hlook_mid]
      exact (State.update_idem hupd_mid (.pair w₀ w₁)).trans hupd
    have hfresh_mid : ∀ σ, w₁.containsSym σ = Bool.true → Ω_mid.FreshSym σ := by
      intro σ hσ₁
      have hfresh_cur := hfresh_all σ (by simp [Val.containsSym, hσ₁])
      have hw₀_no : w₀.containsSym σ = Bool.false := by
        cases hc : w₀.containsSym σ
        · rfl
        · rw [hdisj σ hc] at hσ₁; cases hσ₁
      have hu₁_look : Ω_cur.lookup (.step h .snd) = some u₁ := by simp [State.lookup, hlook]
      have hu₁_no : u₁.containsSym σ = Bool.false :=
        State.FreshSym.containsSym_false_of_lookup_priv hfresh_cur hu₁_look
      exact State.FreshSym.of_update_not_insideAbs hnotAbs hupd_mid hfresh_cur
        (by simp [Val.containsSym, hw₀_no, hu₁_no])
    have h₂ := ih₁ (h := .step h .snd) (Ω_cur := Ω_mid) (Ω_next := Ω_next) hnotAbs
      (by simp [State.lookup, hlook_mid])
      hupd_snd hfresh_mid
    exact StateRel.trans h₁ h₂

private def Val.copyPlainFrom : Val → Nat → Val × Nat
  | .lit l, s => (.lit l, s)
  | .sym _ τ, s => (.sym s τ, s + 1)
  | .left v τ₁, s =>
    let res := v.copyPlainFrom s
    (.left res.1 τ₁, res.2)
  | .right v τ₀, s =>
    let res := v.copyPlainFrom s
    (.right res.1 τ₀, res.2)
  | .pair v₀ v₁, s =>
    let res₀ := v₀.copyPlainFrom s
    let res₁ := v₁.copyPlainFrom res₀.2
    (.pair res₀.1 res₁.1, res₁.2)
  | v, s => (v, s)

private theorem Val.copyPlainFrom_spec {R : Loan → Loan → Prop} {Ω_l : State} {u : Val}
    (hplain : u.isPlainVal = Bool.true) {s : Nat} (hs : Ω_l.maxSymBound ≤ s) :
    s ≤ (u.copyPlainFrom s).2 ∧
    (∀ σ, (u.copyPlainFrom s).1.containsSym σ = Bool.true → s ≤ σ ∧ σ < (u.copyPlainFrom s).2) ∧
    CopyVal .llbcPlus Ω_l u (u.copyPlainFrom s).1 ∧
    (u.copyPlainFrom s).1.isPlainVal = Bool.true ∧
    (u.copyPlainFrom s).1.sizeof = u.sizeof ∧
    (u.copyPlainFrom s).1.ty = u.ty ∧
    ValCopyLoanRel R (u.copyPlainFrom s).1 (u.copyPlainFrom s).1 := by
  induction u generalizing s with
  | lit l =>
    refine ⟨Nat.le_refl s, ?_, .scalar l, rfl, rfl, rfl, .lit l⟩
    intro σ hc; simp [Val.copyPlainFrom, Val.containsSym] at hc
  | sym σ₀ τ =>
    refine ⟨by simp [Val.copyPlainFrom], ?_, .sym (Or.inl rfl) (State.freshSym_of_maxSymBound_le hs),
      rfl, rfl, rfl, .sym s τ⟩
    intro σ hc
    simp only [Val.copyPlainFrom, Val.containsSym, beq_iff_eq] at hc
    subst hc
    simp [Val.copyPlainFrom]
  | left v τ₁ ih =>
    simp only [Val.isPlainVal] at hplain
    obtain ⟨hle, hbounds, hcopy, hp', hsz', hty', hloan⟩ := ih hplain hs
    refine ⟨hle, ?_, .sumLeft hcopy, hp', ?_, ?_, .left τ₁ hloan⟩
    · intro σ hc
      exact hbounds σ (by simpa [Val.copyPlainFrom, Val.containsSym] using hc)
    · simp [Val.copyPlainFrom, Val.sizeof, hsz']
    · simp [Val.copyPlainFrom, Val.ty, hty']
  | right v τ₀ ih =>
    simp only [Val.isPlainVal] at hplain
    obtain ⟨hle, hbounds, hcopy, hp', hsz', hty', hloan⟩ := ih hplain hs
    refine ⟨hle, ?_, .sumRight hcopy, hp', ?_, ?_, .right τ₀ hloan⟩
    · intro σ hc
      exact hbounds σ (by simpa [Val.copyPlainFrom, Val.containsSym] using hc)
    · simp [Val.copyPlainFrom, Val.sizeof, hsz']
    · simp [Val.copyPlainFrom, Val.ty, hty']
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    obtain ⟨hle₀, hbounds₀, hcopy₀, hp₀, hsz₀, hty₀, hloan₀⟩ := ih₀ hplain.1 hs
    obtain ⟨hle₁, hbounds₁, hcopy₁, hp₁, hsz₁, hty₁, hloan₁⟩ :=
      ih₁ hplain.2 (Nat.le_trans hs hle₀)
    have hdisj : ∀ σ, (v₀.copyPlainFrom s).1.containsSym σ = Bool.true →
        (v₁.copyPlainFrom (v₀.copyPlainFrom s).2).1.containsSym σ = Bool.false := by
      intro σ hc₀
      cases hc₁ : (v₁.copyPlainFrom (v₀.copyPlainFrom s).2).1.containsSym σ
      · rfl
      · have hb₀ := hbounds₀ σ hc₀
        have hb₁ := hbounds₁ σ hc₁
        exact False.elim (Nat.not_lt_of_ge hb₁.1 hb₀.2)
    refine ⟨Nat.le_trans hle₀ hle₁, ?_, .pair hcopy₀ hcopy₁ hdisj,
      by simp [Val.copyPlainFrom, Val.isPlainVal, hp₀, hp₁],
      by simp [Val.copyPlainFrom, Val.sizeof, hsz₀, hsz₁],
      by simp [Val.copyPlainFrom, Val.ty, hty₀, hty₁],
      .pair hloan₀ hloan₁⟩
    intro σ hc
    simp only [Val.copyPlainFrom, Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · have hb₀ := hbounds₀ σ hc₀
      exact ⟨hb₀.1, Nat.lt_of_lt_of_le hb₀.2 hle₁⟩
    · have hb₁ := hbounds₁ σ hc₁
      exact ⟨Nat.le_trans hle₀ hb₁.1, hb₁.2⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem Val.ImmValRel.lift_copyVal {R : Loan → Loan → Prop} {Ω_l Ω_r : State}
    {v_l v_r v'_r : Val}
    (hrel_v : Val.ImmValRel R v_l v_r)
    (hcopy_r : CopyVal .llbcPlus Ω_r v_r v'_r)
    {s : Nat} (hs : Ω_l.maxSymBound ≤ s) :
    ∃ v'_l v'_mid : Val, ∃ next : Nat,
      s ≤ next ∧
      (∀ σ, v'_l.containsSym σ = Bool.true → s ≤ σ ∧ σ < next) ∧
      CopyVal .llbcPlus Ω_l v_l v'_l ∧
      ValCopyLoanRel R v'_l v'_mid ∧
      ValSymRel Ω_r v'_mid v'_r := by
  induction hrel_v generalizing v'_r s with
  | bot _ _ _ | loanMut _ _ _ _ | ignored _ _ _ | borrowRes _ _ | borrowMut _ =>
    cases hcopy_r
  | loanShr_l _ ih =>
    obtain ⟨v'_l, v'_mid, next, hle, hbounds, hcopy_l, hloan, hsym⟩ := ih hcopy_r hs
    exact ⟨v'_l, v'_mid, next, hle, hbounds, .sharedLoan hcopy_l, hloan, hsym⟩
  | loanShr_r _ ih =>
    cases hcopy_r with
    | sharedLoan hcopy₀_r =>
      exact ih hcopy₀_r hs
  | lit l =>
    cases hcopy_r with
    | scalar _ =>
      exact ⟨.lit l, .lit l, s, Nat.le_refl s,
        fun σ hc => by simp [Val.containsSym] at hc,
        .scalar l, .lit l, .lit l⟩
  | @borrowShr ℓ_l ℓ_r hR =>
    cases hcopy_r with
    | sharedBorrow _ =>
      exact ⟨.borrowShr ℓ_l, .borrowShr ℓ_r, s, Nat.le_refl s,
        fun σ hc => by simp [Val.containsSym] at hc,
        .sharedBorrow ℓ_l, .borrowShr hR, .borrowShr ℓ_r⟩
  | sym σ τ u_l hplain hsz hty =>
    cases hcopy_r with
    | @sym _ σ' _ _ hfresh_r =>
      obtain ⟨hle, hbounds, hcopy_l, hp', hsz', hty', hloan⟩ :=
        Val.copyPlainFrom_spec (R := R) hplain hs
      exact ⟨(u_l.copyPlainFrom s).1, (u_l.copyPlainFrom s).1, (u_l.copyPlainFrom s).2,
        hle, hbounds, hcopy_l, hloan,
        .sym _ σ' τ hp' (hsz'.trans hsz) (hty'.trans hty) hfresh_r⟩
  | left τ₁ _ ih =>
    cases hcopy_r with
    | sumLeft hcopy₀_r =>
      obtain ⟨u_l, u_mid, next, hle, hbounds, hcopy₀_l, hloan₀, hsym₀⟩ := ih hcopy₀_r hs
      exact ⟨.left u_l τ₁, .left u_mid τ₁, next, hle,
        fun σ hc => hbounds σ (by simpa [Val.containsSym] using hc),
        .sumLeft hcopy₀_l, .left τ₁ hloan₀, .left τ₁ hsym₀⟩
  | right τ₀ _ ih =>
    cases hcopy_r with
    | sumRight hcopy₀_r =>
      obtain ⟨u_l, u_mid, next, hle, hbounds, hcopy₀_l, hloan₀, hsym₀⟩ := ih hcopy₀_r hs
      exact ⟨.right u_l τ₀, .right u_mid τ₀, next, hle,
        fun σ hc => hbounds σ (by simpa [Val.containsSym] using hc),
        .sumRight hcopy₀_l, .right τ₀ hloan₀, .right τ₀ hsym₀⟩
  | pair _ _ ih₀ ih₁ =>
    cases hcopy_r with
    | pair hcopy₀_r hcopy₁_r hdisj_r =>
      obtain ⟨u₀_l, u₀_mid, mid, hle₀, hbounds₀, hcopy₀_l, hloan₀, hsym₀⟩ := ih₀ hcopy₀_r hs
      obtain ⟨u₁_l, u₁_mid, next, hle₁, hbounds₁, hcopy₁_l, hloan₁, hsym₁⟩ :=
        ih₁ hcopy₁_r (Nat.le_trans hs hle₀)
      have hdisj_l : ∀ σ, u₀_l.containsSym σ = Bool.true → u₁_l.containsSym σ = Bool.false := by
        intro σ hc₀
        cases hc₁ : u₁_l.containsSym σ
        · rfl
        · have hb₀ := hbounds₀ σ hc₀
          have hb₁ := hbounds₁ σ hc₁
          exact False.elim (Nat.not_lt_of_ge hb₁.1 hb₀.2)
      refine ⟨.pair u₀_l u₁_l, .pair u₀_mid u₁_mid, next, Nat.le_trans hle₀ hle₁, ?_,
        .pair hcopy₀_l hcopy₁_l hdisj_l, .pair hloan₀ hloan₁, .pair hsym₀ hsym₁ hdisj_r⟩
      intro σ hc
      simp only [Val.containsSym, Bool.or_eq_true] at hc
      rcases hc with hc₀ | hc₁
      · have hb₀ := hbounds₀ σ hc₀
        exact ⟨hb₀.1, Nat.lt_of_lt_of_le hb₀.2 hle₁⟩
      · have hb₁ := hbounds₁ σ hc₁
        exact ⟨Nat.le_trans hle₀ hb₁.1, hb₁.2⟩

private theorem ValSymRel.freshSym_of_containsSym {Ω_base : State} {u w : Val}
    (hsym : ValSymRel Ω_base u w) {σ : SymId}
    (hc : w.containsSym σ = Bool.true) :
    Ω_base.FreshSym σ := by
  induction hsym with
  | lit _ | borrowShr _ => simp [Val.containsSym] at hc
  | sym _ σ' _ _ _ _ hfresh =>
    simp only [Val.containsSym, beq_iff_eq] at hc
    subst hc
    exact hfresh
  | left _ _ ih | right _ _ ih =>
    exact ih (by simpa [Val.containsSym] using hc)
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    exact hc.elim ih₀ ih₁

private theorem Val.not_containsSym_of_ge_maxSymBound {v : Val} {σ : SymId}
    (hge : v.maxSymBound ≤ σ) (hc : v.containsSym σ = Bool.true) : False := by
  rw [Val.containsSym_false_of_maxSymBound_le hge] at hc
  cases hc

private theorem finish_copy_step {R : Loan → Loan → Prop} {Ω_l Ω_r : State}
    {p : Place} {v_r v'_r : Val}
    (hstep : State.ImmStepRel R Ω_l Ω_r)
    (hread_r : ReadPlace Ω_r .imm p v_r)
    (hcopy_r : CopyVal .llbcPlus Ω_r v_r v'_r)
    (hphase1 : ∀ {x : Var} {v'_l v'_mid : Val},
      Ω_l (.var x) = none →
      Ω_r (.var x) = none →
      ValCopyLoanRel R v'_l v'_mid →
      (∀ σ, v'_l.containsSym σ = Bool.true → Ω_r.maxSymBound ≤ σ) →
      StateRel (Ω_l.set (.var x) v'_l) (Ω_r.set (.var x) v'_mid)) :
    ∃ v_l v'_l,
      ReadPlace Ω_l .imm p v_l ∧
      CopyVal .llbcPlus Ω_l v_l v'_l ∧
      ValStateRel v'_l Ω_l v'_r Ω_r := by
  cases hread_r with
  | mk hres_r hlook_r hsize_r =>
    obtain ⟨h_l, v_l, hres_l, hlook_l, hrel_v⟩ := hres_r.of_immStepRel hstep hlook_r
    have hread_l : ReadPlace Ω_l .imm p v_l :=
      .mk hres_l hlook_l (hrel_v.sizeof_eq.trans hsize_r)
    let s := max Ω_l.maxSymBound (max Ω_r.maxSymBound v'_r.maxSymBound)
    obtain ⟨v'_l, v'_mid, _, _, hbounds, hcopy_l, hloan, hsym⟩ :=
      hrel_v.lift_copyVal hcopy_r (s := s) (Nat.le_max_left _ _)
    let k₀ := max Ω_l.freshVarShift Ω_r.freshVarShift
    let x₀ := shiftVar k₀ "_copy"
    have hx₀_l : Ω_l (.var x₀) = none :=
      State.fresh_of_freshVarShift_le (Nat.le_max_left _ _) "_copy"
    have hx₀_r : Ω_r (.var x₀) = none :=
      State.fresh_of_freshVarShift_le (Nat.le_max_right _ _) "_copy"
    have hrel₁ : StateRel (Ω_l.set (.var x₀) v'_l) (Ω_r.set (.var x₀) v'_mid) := by
      refine hphase1 hx₀_l hx₀_r hloan (fun σ hc => ?_)
      have hb := (hbounds σ hc).1
      have hs_r : Ω_r.maxSymBound ≤ s :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      exact Nat.le_trans hs_r hb
    have hfresh_phase2 : ∀ σ, v'_r.containsSym σ = Bool.true →
        (Ω_r.set (.var x₀) v'_mid).FreshSym σ := by
      intro σ hc_r
      have hfresh_r : Ω_r.FreshSym σ := hsym.freshSym_of_containsSym hc_r
      have hmid_no : v'_mid.containsSym σ = Bool.false := by
        rw [hloan.containsSym_eq σ]
        cases hc_l : v'_l.containsSym σ
        · rfl
        · have hb := (hbounds σ hc_l).1
          have hs_v : v'_r.maxSymBound ≤ s :=
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
          exact False.elim (Val.not_containsSym_of_ge_maxSymBound (Nat.le_trans hs_v hb) hc_r)
      exact State.FreshSym.set_of_false hfresh_r (.var x₀) hmid_no
    have hrel₂ : StateRel (Ω_r.set (.var x₀) v'_mid) (Ω_r.set (.var x₀) v'_r) :=
      hsym.stateRel_of_update (h := .id (.var x₀)) rfl
        (State.set_self Ω_r (.var x₀) v'_mid)
        (by simp [State.update, State.set_set_self])
        hfresh_phase2
    exact ⟨v_l, v'_l, hread_l, hcopy_l,
      ValStateRel.of_set_fresh_var hx₀_l hx₀_r (StateRel.trans hrel₁ hrel₂)⟩

/-- Discharge of `RvalEdgeCaseHyp.copy_preserves` across all 20 `StateRel` constructors. -/
theorem copy_preserves_holds {Ω_l Ω_r : State} {p : Place} {v_r v'_r : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hread_r : ReadPlace Ω_r .imm p v_r)
    (hcopy_r : CopyVal .llbcPlus Ω_r v_r v'_r) :
    ∃ v_l v'_l,
      ReadPlace Ω_l .imm p v_l ∧
      CopyVal .llbcPlus Ω_l v_l v'_l ∧
      ValStateRel v'_l Ω_l v'_r Ω_r := by
  have hne_uv : ∀ {x : Var} (u₀ : Unnamed), Ident.unnamed u₀ ≠ .var x :=
    fun _ h => Ident.noConfusion h
  induction hrel generalizing v_r v'_r with
  | refl Ω =>
    exact ⟨v_r, v'_r, hread_r, hcopy_r, fun x _ _ => StateRel.refl (Ω.set (.var x) v'_r)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨v_mid, v'_mid, hread_mid, hcopy_mid, hval₂⟩ := ih₂ hread_r hcopy_r
    obtain ⟨v_l, v'_l, hread_l, hcopy_l, hval₁⟩ := ih₁ hread_mid hcopy_mid
    exact ⟨v_l, v'_l, hread_l, hcopy_l, ValStateRel.trans hval₁ hval₂⟩
  | @toSymbolic Ω_l Ω_r h₀ w σ₀ τ hlook hplain hfreshSym hupd hsize hty huniq =>
    refine finish_copy_step (immStepRel_toSymbolic hlook hplain hupd hsize hty) hread_r hcopy_r ?_
    intro x v'_l v'_mid hx_l _ hloan hmax_r
    rw [hloan.eq_of_imp_eq (fun _ _ h => h)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hv_no_σ₀ : v'_l.containsSym σ₀ = Bool.false := by
      cases hc : v'_l.containsSym σ₀
      · rfl
      · have hcon_r : Ω_r.containsSym σ₀ :=
          State.containsSym_of_lookup_any (State.lookup_of_update hupd) (by simp [Val.containsSym])
        exact False.elim (State.freshSym_of_maxSymBound_le (hmax_r σ₀ hc) hcon_r)
    exact StateRel.toSymbolic
      (by rw [State.lookup_set_ne_root Ω_l v'_l hne, hlook])
      hplain
      (State.FreshSym.set_of_false hfreshSym (.var x) hv_no_σ₀)
      (by rw [State.update_set_ne_root Ω_l v'_l (.sym σ₀ τ) hne, hupd]; rfl)
      hsize hty
      ((Hole.uniqueAbsIn_set h₀ Ω_l (.var x) v'_l).mpr huniq)
  | @moveValue Ω_l Ω₁ h₀ w u₀ τ hlook hnoOuter hnotInShr hnotInAbs hupd hfreshAnon hsize =>
    refine finish_copy_step (immStepRel_moveValue hlook hupd hsize) hread_r hcopy_r ?_
    intro x v'_l v'_mid hx_l _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    rw [State.set_set_comm Ω₁ w v'_l (hne_uv u₀)]
    exact StateRel.moveValue
      (by rw [State.lookup_set_ne_root Ω_l v'_l hne, hlook])
      hnoOuter hnotInShr hnotInAbs
      (by rw [State.update_set_ne_root Ω_l v'_l (.bot τ) hne, hupd]; rfl)
      (by rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon])
      hsize
  | @toAbs Ω_l u₀ w As hu hto hnodup hfresh =>
    refine finish_copy_step (immStepRel_toAbs hu hto) hread_r hcopy_r ?_
    intro x v'_l v'_mid _ _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hcomm : ((Ω_l.erase (.unnamed u₀)).pushAbsList As).set (.var x) v'_l =
        (((Ω_l.set (.var x) v'_l).erase (.unnamed u₀)).pushAbsList As) := by
      apply State.ext
      · intro id'
        simp only [State.set_apply, State.pushAbsList_apply, State.erase_apply]
        by_cases h₁ : id' == .var x <;> by_cases h₂ : id' == .unnamed u₀
        · have e₁ := eq_of_beq h₁; subst e₁; simp at h₂
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
      · rfl
    rw [hcomm]
    exact StateRel.toAbs
      (by rw [State.set_ne _ _ (hne_uv u₀), hu])
      hto hnodup (fun A hA => (hfresh A hA).set (.var x) v'_l)
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    refine finish_copy_step (immStepRel_mergeAbs hA₀ hA₁ hmerge) hread_r hcopy_r ?_
    intro x v'_l v'_mid _ _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    refine StateRel.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs ?_ ?_
    · intro ℓ h₁ h₂
      exact State.not_containsLoanShr_set_of_false (hnoDupShr ℓ h₁ h₂) (.var x)
        (hloan.containsLoanShr_false_left ℓ)
    · intro ℓ h₁ h₂
      obtain ⟨hfl_rem, hA_no⟩ := hnoDupMut ℓ h₁ h₂
      have hno_r : ¬ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).containsBorrowShrRes ℓ := by
        intro hbr_r
        have hcl_r := State.containsLoan_of_containsBorrowShrRes_priv hbr_r
        rcases hcl_r with ⟨id', u', hid', hu'⟩ | ⟨B, hB, hB_con⟩
        · exact hfl_rem (Or.inl ⟨id', u', hid', hu'⟩)
        · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB_old | rfl
          · exact hfl_rem (Or.inr ⟨B, hB_old, hB_con⟩)
          · rw [hA_no] at hB_con; cases hB_con
      exact ⟨State.FreshLoan.set_of_false hfl_rem (.var x)
        (hloan.containsLoan_false_left fun _ _ hR => fun hEq => hno_r (hEq ▸ hR.1 ▸ hR.2)), hA_no⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    refine finish_copy_step (immStepRel_clearAbs _ _) hread_r hcopy_r ?_
    intro x v'_l v'_mid _ _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    exact StateRel.clearAbs hA hempty huniq
  | @freshMutLoan Ω_l Ω₁ h₀ w ℓ τ u₀ hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    refine finish_copy_step (immStepRel_freshMutLoan hlook hfreshLoan hupd hsize) hread_r hcopy_r ?_
    intro x v'_l v'_mid hx_l _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    rw [State.set_set_comm Ω₁ (.borrowMut ℓ w) v'_l (hne_uv u₀)]
    exact StateRel.freshMutLoan
      (by rw [State.lookup_set_ne_root Ω_l v'_l hne, hlook])
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root Ω_l v'_l (.loanMut ℓ τ) hne, hupd]; rfl)
      (by rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon])
      hsize hnotInShr hnotInAbs
  | @freshSharedLoan Ω_l Ω_r h₀ w ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq =>
    refine finish_copy_step (immStepRel_freshSharedLoan hlook hfreshLoan hupd) hread_r hcopy_r ?_
    intro x v'_l v'_mid hx_l _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    exact StateRel.freshSharedLoan
      (by rw [State.lookup_set_ne_root Ω_l v'_l hne, hlook])
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root Ω_l v'_l (.loanShr ℓ₀ w) hne, hupd]; rfl)
      hnotLoanShr
      ((Hole.uniqueAbsIn_set h₀ Ω_l (.var x) v'_l).mpr huniq)
  | @reborrowMutBorrow Ω_l Ω₁ h₀ ℓ₀ ℓ₁ w τ u₀ hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    refine finish_copy_step (immStepRel_reborrowMutBorrow hlook hfreshLoan hupd) hread_r hcopy_r ?_
    intro x v'_l v'_mid hx_l _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    rw [State.set_set_comm Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) v'_l (hne_uv u₀)]
    exact StateRel.reborrowMutBorrow
      (by rw [State.lookup_set_ne_root Ω_l v'_l hne, hlook])
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root Ω_l v'_l (.borrowMut ℓ₁ w) hne, hupd]; rfl)
      (by rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon])
      hsize
      ((Hole.uniqueAbsIn_set h₀ Ω_l (.var x) v'_l).mpr huniq)
  | @freshSharedBorrow Ω_l h₀ ℓ w u₀ hlook hfreshAnon =>
    refine finish_copy_step (immStepRel_freshSharedBorrow _ _ _) hread_r hcopy_r ?_
    intro x v'_l v'_mid hx_l _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    rw [State.set_set_comm Ω_l (.borrowShr ℓ) v'_l (hne_uv u₀)]
    exact StateRel.freshSharedBorrow
      (by rw [State.lookup_set_ne_root Ω_l v'_l hne, hlook])
      (by rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon])
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ w v_keep v_fresh absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq =>
    rcases hnoMut with rfl | hfn
    · refine finish_copy_step (immStepRel_reborrowSharedLoan_refl hlook hpart hfreshLoan hupd) hread_r hcopy_r ?_
      intro x v'_l v'_mid hx_l _ hloan hmax_r
      rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      have hpart' : SharedReborrowVal (Ω_l.set (.var x) v'_l) w v_keep v_fresh := by
        refine hpart.set_of_not_containsSym_fresh (.var x) (fun σ hσ => ?_)
        cases hc : v'_l.containsSym σ
        · rfl
        · have hcon₁ : Ω₁.containsSym σ :=
            State.containsSym_of_lookup_any (State.lookup_of_update hupd)
              (by simpa [Val.containsSym] using hσ)
          have hcon_r := State.containsSym_pushAbs_of_containsSym
            (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) hcon₁
          exact False.elim (State.freshSym_of_maxSymBound_le (hmax_r σ hc) hcon_r)
      refine StateRel.reborrowSharedLoan
        (by rw [State.lookup_set_ne_root Ω_l v'_l hne, hlook])
        hpart'
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2))
        hfreshAbs
        (by rw [State.update_set_ne_root Ω_l v'_l (.loanShr ℓ₁ v_fresh) hne, hupd]; rfl)
        (State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) (hloan.containsLoanShr_false_left ℓ₀))
        (.refl _)
        (Or.inl rfl)
        hnodupInner
        ?_
        ((Hole.uniqueAbsIn_set h_loan Ω_l (.var x) v'_l).mpr huniq)
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_set : (Ω_l.set (.var x) v'_l).update h_loan (.lit .unit) = some (Ω_c.set (.var x) v'_l) := by
        rw [State.update_set_ne_root Ω_l v'_l (.lit .unit) hne, hupd_c]; rfl
      rw [hupd_c_set] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (hloan.containsLoanShr_false_left ℓ'),
        State.not_containsLoanMut_set_of_false h₂ (.var x) (hloan.containsLoanMut_false_left ℓ'),
        State.not_containsBorrowMut_set_of_false h₃ (.var x) (hloan.containsBorrowMut_false_left ℓ')⟩
    · refine finish_copy_step (immStepRel_reborrowSharedLoan hlook hpart hfreshLoan hupd hrew) hread_r hcopy_r ?_
      intro x v'_l v'_mid hx_l _ hloan hmax_r
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      have hx₁ : Ω₁ (.var x) = none :=
        (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
      have hx₂ : Ω₂ (.var x) = none :=
        (hrew.eq_none_iff (.var x)).mp hx₁
      have hpart' : SharedReborrowVal (Ω_l.set (.var x) v'_l) w v_keep v_fresh := by
        refine hpart.set_of_not_containsSym_fresh (.var x) (fun σ hσ => ?_)
        cases hc : v'_l.containsSym σ
        · rfl
        · obtain ⟨vh_sym, τ_sym, hvh_sym⟩ := Val.exists_lookup_sym_of_containsSym hσ
          have hstep₁ : Ω₁.lookup (h_loan.step .loanShr) = some v_fresh := by
            simp [State.lookup, State.lookup_of_update hupd]
          have hlook_sym₁ : Ω₁.lookup ((h_loan.step .loanShr).append vh_sym) = some (.sym σ τ_sym) := by
            rw [State.lookup_append hstep₁ vh_sym, hvh_sym]
          have hlook_sym₂ := hrew.lookup_sym_preserve hlook_sym₁
          have hcon₂ : Ω₂.containsSym σ :=
            State.containsSym_of_lookup_any hlook_sym₂ (by simp [Val.containsSym])
          have hcon_r := State.containsSym_pushAbs_of_containsSym
            (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) hcon₂
          exact False.elim (State.freshSym_of_maxSymBound_le (hmax_r σ hc) hcon_r)
      have hrew₁ := hrew.set_ne_root hx₁ v'_l
      have hrew₂ := hloan.rewriteBorrowShrRes
        (h := .id (.var x))
        (Ω_cur := Ω₂.set (.var x) v'_l)
        (Ω_next := Ω₂.set (.var x) v'_mid)
        rfl
        (State.set_self Ω₂ (.var x) v'_l)
        (by simp [State.update, State.set_set_self])
      refine StateRel.reborrowSharedLoan
        (by rw [State.lookup_set_ne_root Ω_l v'_l hne, hlook])
        hpart'
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.1))
        hfreshAbs
        (by rw [State.update_set_ne_root Ω_l v'_l (.loanShr ℓ₁ v_fresh) hne, hupd]; rfl)
        (State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) (hloan.containsLoanShr_false_left ℓ₀))
        (RewriteBorrowShrRes.trans hrew₁ hrew₂)
        (Or.inr ?_)
        hnodupInner
        ?_
        ((Hole.uniqueAbsIn_set h_loan Ω_l (.var x) v'_l).mpr huniq)
      · intro hnoBor'
        have hfl₂ : Ω₂.FreshLoan ℓ₀ :=
          hfn fun hb => hnoBor' (State.containsBorrowShrRes_set_of_none_priv hx₂ hb)
        have hmid_br : v'_mid.containsBorrowShrRes ℓ₀ = Bool.false := by
          cases hc : v'_mid.containsBorrowShrRes ℓ₀
          · rfl
          · exact False.elim (hnoBor' (Or.inl ⟨.var x, v'_mid, State.set_self _ _ _, hc⟩))
        have hmid_cl : v'_mid.containsLoan ℓ₀ = Bool.false := by
          rw [hloan.containsLoan_eq_containsBorrowShrRes_right ℓ₀]
          exact hmid_br
        exact State.FreshLoan.set_of_false hfl₂ (.var x) hmid_cl
      · intro Ω_c' hupd_c' ℓ' hmem'
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        have hupd_c_set : (Ω_l.set (.var x) v'_l).update h_loan (.lit .unit) = some (Ω_c.set (.var x) v'_l) := by
          rw [State.update_set_ne_root Ω_l v'_l (.lit .unit) hne, hupd_c]; rfl
        rw [hupd_c_set] at hupd_c'
        injection hupd_c' with hEq; subst hEq
        obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
        exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (hloan.containsLoanShr_false_left ℓ'),
          State.not_containsLoanMut_set_of_false h₂ (.var x) (hloan.containsLoanMut_false_left ℓ'),
          State.not_containsBorrowMut_set_of_false h₃ (.var x) (hloan.containsBorrowMut_false_left ℓ')⟩
  | @absEndSharedLoan Ω_l Ω_r h₀ ℓ w hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    refine finish_copy_step (immStepRel_absEndSharedLoan hinAbs hlook hnoBor hupd) hread_r hcopy_r ?_
    intro x v'_l v'_mid hx_l _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    exact StateRel.absEndSharedLoan hinAbs
      (by rw [State.lookup_set_ne_root Ω_l v'_l hne, hlook])
      (State.not_containsBorrowShrRes_set_of_false hnoBor (.var x)
        (hloan.containsBorrowShrRes_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root Ω_l v'_l w hne, hupd]; rfl)
      (State.FreshLoan.set_of_false hfreshLoan (.var x)
        (hloan.containsLoan_false_left fun _ _ h => h.2))
      ((Hole.uniqueAbsIn_set h₀ Ω_l (.var x) v'_l).mpr huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals hloan_ex huniq =>
    refine finish_copy_step (immStepRel_absEndDupSharedBorrow hA hvals) hread_r hcopy_r ?_
    intro x v'_l v'_mid hx_l _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan_ex
    have hne_l := State.root_ne_id_of_lookup_of_eq_none hlook_l hx_l
    exact StateRel.absEndDupSharedBorrow hA hvals
      ⟨h_l, v_l, by rw [State.lookup_set_ne_root Ω_l v'_l hne_l, hlook_l]⟩ huniq
  | @reborrowSharedBorrow Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ w v_keep v_fresh absId regions
      hloan_look hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq =>
    refine finish_copy_step (immStepRel_reborrowSharedBorrow hloan_look hpart hfreshLoan hupd hrew) hread_r hcopy_r ?_
    intro x v'_l v'_mid hx_l _ hloan hmax_r
    have hne := State.root_ne_id_of_lookup_of_eq_none hloan_look hx_l
    have hx₁ : Ω₁ (.var x) = none :=
      (State.update_eq_none_iff hloan_look hupd (.var x)).mpr hx_l
    have hpart' : SharedReborrowVal (Ω_l.set (.var x) v'_l) w v_keep v_fresh := by
      refine hpart.set_of_not_containsSym_fresh (.var x) (fun σ hσ => ?_)
      cases hc : v'_l.containsSym σ
      · rfl
      · let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }
        have hcon_r : (Ω_r.pushAbs A_new).containsSym σ :=
          Or.inr ⟨A_new, by simp [State.pushAbs], by simp [A_new, RegionAbs.containsSym, Val.containsSym, hσ]⟩
        exact False.elim (State.freshSym_of_maxSymBound_le (hmax_r σ hc) hcon_r)
    have hrew₁ := hrew.set_ne_root hx₁ v'_l
    have hrew₂ := hloan.rewriteBorrowShr
      (h := .id (.var x))
      (Ω_cur := Ω_r.set (.var x) v'_l)
      (Ω_next := Ω_r.set (.var x) v'_mid)
      rfl
      (State.set_self Ω_r (.var x) v'_l)
      (by simp [State.update, State.set_set_self])
    refine StateRel.reborrowSharedBorrow
      (by rw [State.lookup_set_ne_root Ω_l v'_l hne, hloan_look])
      hpart'
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.1))
      hfreshAbs
      (by rw [State.update_set_ne_root Ω_l v'_l (.loanShr ℓ₀ v_keep) hne, hupd]; rfl)
      (RewriteBorrowShr.trans hrew₁ hrew₂)
      hnodupInner
      ?_
      ((Hole.uniqueAbsIn_set h_loan Ω_l (.var x) v'_l).mpr huniq)
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan_look (.lit .unit)
    have hupd_c_set : (Ω_l.set (.var x) v'_l).update h_loan (.lit .unit) = some (Ω_c.set (.var x) v'_l) := by
      rw [State.update_set_ne_root Ω_l v'_l (.lit .unit) hne, hupd_c]; rfl
    rw [hupd_c_set] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (hloan.containsLoanShr_false_left ℓ'),
      State.not_containsLoanMut_set_of_false h₂ (.var x) (hloan.containsLoanMut_false_left ℓ'),
      State.not_containsBorrowMut_set_of_false h₃ (.var x) (hloan.containsBorrowMut_false_left ℓ')⟩
  | @splitSharedLoan Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ w hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    refine finish_copy_step (immStepRel_splitSharedLoan hlook hfreshLoan hupd hrew) hread_r hcopy_r ?_
    intro x v'_l v'_mid hx_l _ hloan _
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hx₁ : Ω₁ (.var x) = none :=
      (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
    have hrew₁ := hrew.set_ne_root hx₁ v'_l
    have hrew₂ := hloan.rewriteBorrowShr
      (h := .id (.var x))
      (Ω_cur := Ω_r.set (.var x) v'_l)
      (Ω_next := Ω_r.set (.var x) v'_mid)
      rfl
      (State.set_self Ω_r (.var x) v'_l)
      (by simp [State.update, State.set_set_self])
    refine StateRel.splitSharedLoan hinShr
      (by rw [State.lookup_set_ne_root Ω_l v'_l hne, hlook])
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.1))
      (by rw [State.update_set_ne_root Ω_l v'_l (.loanShr ℓ₀ (.loanShr ℓ₁ w)) hne, hupd]; rfl)
      hnoInner
      ?_
      (RewriteBorrowShr.trans hrew₁ hrew₂)
      ((Hole.uniqueAbsIn_set h_loan Ω_l (.var x) v'_l).mpr huniq)
    intro Ω_c' hupd_c'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
    have hupd_c_set : (Ω_l.set (.var x) v'_l).update h_loan (.lit .unit) = some (Ω_c.set (.var x) v'_l) := by
      rw [State.update_set_ne_root Ω_l v'_l (.lit .unit) hne, hupd_c]; rfl
    rw [hupd_c_set] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := hnoOuter Ω_c hupd_c
    exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (hloan.containsLoanShr_false_left ℓ₀),
      State.not_containsLoanMut_set_of_false h₂ (.var x) (hloan.containsLoanMut_false_left ℓ₀),
      State.not_containsBorrowMut_set_of_false h₃ (.var x) (hloan.containsBorrowMut_false_left ℓ₀)⟩
  | @absClearValue Ω_l A w pre suf hA hplain hvals huniq =>
    refine finish_copy_step (immStepRel_absClearValue hA hvals) hread_r hcopy_r ?_
    intro x v'_l v'_mid _ _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    exact StateRel.absClearValue hA hplain hvals huniq
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    refine finish_copy_step (immStepRel_absDeconstructPair hA hvals) hread_r hcopy_r ?_
    intro x v'_l v'_mid _ _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    exact StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum Ω_l A w v₀ τ pre suf hA hw hvals hplain huniq =>
    refine finish_copy_step (immStepRel_absDeconstructSum hA hw hvals) hread_r hcopy_r ?_
    intro x v'_l v'_mid _ _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    exact StateRel.absDeconstructSum hA hw hvals hplain huniq
  | @anonValue Ω_l u₀ w hfreshAnon hclear =>
    refine finish_copy_step (immStepRel_anonValue hclear) hread_r hcopy_r ?_
    intro x v'_l v'_mid _ _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    rw [State.set_set_comm Ω_l w v'_l (hne_uv u₀)]
    exact StateRel.anonValue (by rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]) hclear
  | @absPerm Ω_l A vals' hA hperm huniq =>
    refine finish_copy_step (immStepRel_absPerm hA hperm) hread_r hcopy_r ?_
    intro x v'_l v'_mid _ _ hloan _
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    exact StateRel.absPerm hA hperm huniq
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    refine finish_copy_step (immStepRel_substLoan hfresh) hread_r hcopy_r ?_
    intro x v'_l v'_mid hx_l _ hloan _
    rw [hloan.substLoan_eq (fun _ _ h => h.2.2)]
    have hsub_eq : (Ω_l.substLoan ℓ_new ℓ_old).set (.var x) (v'_l.substLoan ℓ_new ℓ_old) =
        (Ω_l.set (.var x) v'_l).substLoan ℓ_new ℓ_old := by
      apply State.ext
      · intro id'
        simp only [State.set_apply, State.substLoan_apply]
        by_cases h₁ : id' == .var x <;> simp [h₁]
      · rfl
    rw [hsub_eq]
    exact StateRel.substLoan
      (State.FreshLoan.set_of_false hfresh (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2.1))
      (State.ValidSubstLoan.set_of_copyVal hx_l
        (hloan.containsLoanMut_false_left ℓ_old)
        (hloan.containsBorrowMut_false_left ℓ_old)
        (hloan.containsLoanShr_false_left ℓ_old)
        (fun hnbr => hloan.containsBorrowShrRes_false_left fun _ _ hR => fun hEq => hnbr (hEq ▸ hR.1))
        hvalid)

/-! ### Part 3: Mutable Borrow Lifting and `mutBorrow_preserves_holds` -/

private def Ty.dummyVal : Ty → Val
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ => .lit .unit
  | .pair τ₀ τ₁ => .pair τ₀.dummyVal τ₁.dummyVal
  | .sum τ₀ τ₁ => .left τ₀.dummyVal τ₁

private def Val.isPureLit : Val → Bool
  | .lit _ => Bool.true
  | .left v _ | .right v _ => v.isPureLit
  | .pair v₀ v₁ => v₀.isPureLit && v₁.isPureLit
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _
  | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => Bool.false

private theorem Ty.sizeof_dummyVal (τ : Ty) : τ.dummyVal.sizeof = τ.sizeof := by
  induction τ with
  | bool | int | unit | ref _ _ | refMut _ _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ => simp [Ty.dummyVal, Val.sizeof, Ty.sizeof, ih₀, ih₁]
  | sum τ₀ τ₁ ih₀ _ => simp [Ty.dummyVal, Val.sizeof, Ty.sizeof, ih₀]

private theorem Ty.isPureLit_dummyVal (τ : Ty) : τ.dummyVal.isPureLit = Bool.true := by
  induction τ with
  | bool | int | unit | ref _ _ | refMut _ _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ => simp [Ty.dummyVal, Val.isPureLit, ih₀, ih₁]
  | sum τ₀ τ₁ ih₀ _ => simp [Ty.dummyVal, Val.isPureLit, ih₀]

private theorem Val.isPureLit_of_lookup {d u : Val} {vh : ValHole}
    (hpure : d.isPureLit = Bool.true) (hlook : d.lookup vh = some u) :
    u.isPureLit = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook
    subst hlook
    exact hpure
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      have hp := ih hmatch
      simp only [Val.isPureLit, Bool.and_eq_true] at hp
      exact hp.1
    · rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      have hp := ih hmatch
      simp only [Val.isPureLit, Bool.and_eq_true] at hp
      exact hp.2
    · rename_i v₀ τ₁ hmatch
      injection hlook with hEq; subst hEq
      simpa [Val.isPureLit] using ih hmatch
    · rename_i v₀ τ₀ hmatch
      injection hlook with hEq; subst hEq
      simpa [Val.isPureLit] using ih hmatch
    · rename_i ℓ v₀ hmatch
      have hp := ih hmatch
      simp [Val.isPureLit] at hp
    · rename_i ℓ v₀ hmatch
      have hp := ih hmatch
      simp [Val.isPureLit] at hp

private theorem Val.canBeRval_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) :
    d.canBeRval = Bool.true := by
  induction d <;> simp_all [Val.isPureLit, Val.canBeRval]

private theorem Val.isAnonClearable_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) :
    d.isAnonClearable = Bool.true := by
  induction d <;> simp_all [Val.isPureLit, Val.isAnonClearable]

private theorem Val.containsLoan_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.containsLoan ℓ = Bool.false := by
  induction d <;> simp_all [Val.isPureLit, Val.containsLoan]

private theorem Val.containsLoanShr_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.containsLoanShr ℓ = Bool.false := by
  induction d <;> simp_all [Val.isPureLit, Val.containsLoanShr]

private theorem Val.containsLoanMut_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.containsLoanMut ℓ = Bool.false := by
  induction d <;> simp_all [Val.isPureLit, Val.containsLoanMut]

private theorem Val.containsBorrowMut_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.containsBorrowMut ℓ = Bool.false := by
  induction d <;> simp_all [Val.isPureLit, Val.containsBorrowMut]

private theorem Val.countBorrowMut_zero_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.countBorrowMut ℓ = 0 := by
  induction d <;> simp_all [Val.isPureLit, Val.countBorrowMut]

private theorem Val.containsBorrowShrRes_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.containsBorrowShrRes ℓ = Bool.false := by
  induction d <;> simp_all [Val.isPureLit, Val.containsBorrowShrRes]

private theorem Val.containsSym_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (σ : SymId) :
    d.containsSym σ = Bool.false := by
  induction d <;> simp_all [Val.isPureLit, Val.containsSym]

private theorem Val.substLoan_eq_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true)
    (ℓ_new ℓ_old : Loan) : d.substLoan ℓ_new ℓ_old = d := by
  induction d <;> simp_all [Val.isPureLit, Val.substLoan]

private theorem Val.isPureLit_substLoan (ℓ_new ℓ_old : Loan) (u : Val) :
    (u.substLoan ℓ_new ℓ_old).isPureLit = u.isPureLit := by
  induction u <;> simp_all [Val.substLoan, Val.isPureLit]

private theorem Val.substLoan_eq_self_of_containsLoan_false {v : Val} {ℓ_old : Loan}
    (h : v.containsLoan ℓ_old = Bool.false) (ℓ_new : Loan) :
    v.substLoan ℓ_new ℓ_old = v := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left v τ₁ ih =>
    simp [Val.substLoan, ih h]
  | right v τ₀ ih =>
    simp [Val.substLoan, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [Val.substLoan, ih₀ h.1, ih₁ h.2]
  | loanMut ℓ τ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.containsLoan, beq_eq_false_iff_ne] at h
    have hne : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne h.symm
    simp [Val.substLoan, hne]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hne : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne h.1.symm
    simp [Val.substLoan, hne, ih h.2]

private theorem RegionAbs.substLoan_eq_self_of_containsLoan_false {A : RegionAbs} {ℓ_old : Loan}
    (h : A.containsLoan ℓ_old = Bool.false) (ℓ_new : Loan) :
    A.substLoan ℓ_new ℓ_old = A := by
  rcases A with ⟨absId, regions, vals⟩
  simp only [RegionAbs.containsLoan, List.any_eq_false] at h
  simp only [RegionAbs.substLoan, RegionAbs.mk.injEq, true_and]
  induction vals with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.containsLoan ℓ_old = Bool.false := by simpa using h v (.head vs)
    have hvs : ∀ u ∈ vs, ¬ u.containsLoan ℓ_old = Bool.true := fun u hu => h u (.tail v hu)
    simp [Val.substLoan_eq_self_of_containsLoan_false hv ℓ_new, ih hvs]

private theorem State.substLoan_eq_self_of_freshLoan {Ω : State} {ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_old) (ℓ_new : Loan) :
    Ω.substLoan ℓ_new ℓ_old = Ω := by
  apply State.ext
  · intro id
    simp only [State.substLoan_apply]
    cases hid : Ω id with
    | none => rfl
    | some v =>
      have hv : v.containsLoan ℓ_old = Bool.false := by
        cases hc : v.containsLoan ℓ_old
        · rfl
        · exact False.elim (hfresh (Or.inl ⟨id, v, hid, hc⟩))
      simp [Val.substLoan_eq_self_of_containsLoan_false hv ℓ_new]
  · simp only [State.substLoan]
    have habs : ∀ A ∈ Ω.abs, A.substLoan ℓ_new ℓ_old = A := by
      intro A hA
      have hc : A.containsLoan ℓ_old = Bool.false := by
        cases hA_c : A.containsLoan ℓ_old
        · rfl
        · exact False.elim (hfresh (Or.inr ⟨A, hA, hA_c⟩))
      exact RegionAbs.substLoan_eq_self_of_containsLoan_false hc ℓ_new
    generalize Ω.abs = As at habs ⊢
    induction As with
    | nil => rfl
    | cons A As ih =>
      simp [habs A (.head As), ih (fun B hB => habs B (.tail A hB))]

private theorem Hole.disjoint_of_root_ne_priv {h₁ h₂ : Hole} (hne : h₁.root ≠ h₂.root) :
    h₁.Disjoint h₂ := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [Hole.root_append] at hne
    exact hne rfl
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [Hole.root_append] at hne
    exact hne rfl

private theorem Hole.disjoint_of_lookup_isPureLit {Ω : State} {h₀ h : Hole} {w d : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook₀ : Ω.lookup h₀ = some w)
    (hlook_h : Ω.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hw : (w.IsAtomic ∧ w.isPureLit = Bool.false) ∨ ∃ ℓ u, w = .loanShr ℓ u) :
    h₀.Disjoint h := by
  have hw_notPure : w.isPureLit = Bool.false := by
    rcases hw with ⟨_, hf⟩ | ⟨_, _, rfl⟩
    · exact hf
    · rfl
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook₀ vh] at hlook_h
    rcases hw with ⟨hatom, _⟩ | ⟨ℓ, u, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic hatom hlook_h
      rw [hpure] at hw_notPure
      cases hw_notPure
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlook_h
        subst hlook_h
        simp [Val.isPureLit] at hpure
      · rw [Val.lookup_prepend] at hlook_h
        cases δ₀ <;> simp [Val.lookup] at hlook_h
        rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotShr
        contradiction
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook_h vh] at hlook₀
    have hw_pure := Val.isPureLit_of_lookup hpure hlook₀
    rw [hw_pure] at hw_notPure
    cases hw_notPure

private theorem State.lookup_eq_of_isPureLit_of_update {Ω₀ Ω₁ : State} {h₀ h : Hole} {w d : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hupd : Ω₀.update h₀ w = some Ω₁)
    (hlook₁ : Ω₁.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hw : (w.IsAtomic ∧ w.isPureLit = Bool.false) ∨ ∃ ℓ u, w = .loanShr ℓ u) :
    Ω₀.lookup h = some d := by
  have hdisj := Hole.disjoint_of_lookup_isPureLit hnotShr (State.lookup_of_update hupd) hlook₁ hpure hw
  rw [← State.lookup_of_update_disjoint hdisj hupd]
  exact hlook₁

private theorem RewriteBorrowShr.lookup_eq_of_isPureLit {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {h : Hole} {d : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook₂ : Ω₂.lookup h = some d)
    (hpure : d.isPureLit = Bool.true) :
    Ω₁.lookup h = some d := by
  induction hrew with
  | refl => exact hlook₂
  | step _ _ hupd _ ih =>
    exact ih (State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₂ hpure
      (Or.inl ⟨Val.isAtomic_borrowShr ℓ₁, rfl⟩))

private theorem RewriteBorrowShrRes.lookup_eq_of_isPureLit {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {h : Hole} {d : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook₂ : Ω₂.lookup h = some d)
    (hpure : d.isPureLit = Bool.true) :
    Ω₁.lookup h = some d := by
  induction hrew with
  | refl => exact hlook₂
  | stepShr _ _ hupd _ ih =>
    exact ih (State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₂ hpure
      (Or.inl ⟨Val.isAtomic_borrowShr ℓ₁, rfl⟩))
  | stepRes _ _ hupd _ ih =>
    exact ih (State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₂ hpure
      (Or.inl ⟨Val.isAtomic_borrowRes ℓ₁, rfl⟩))

private theorem State.lookup_eq_of_root_id {Ω₁ Ω₂ : State} {h : Hole} {id : Ident} {d : Val}
    (hroot : h.root = .id id) (hlook : Ω₂.lookup h = some d) (heq : Ω₁ id = Ω₂ id) :
    Ω₁.lookup h = some d :=
  (State.lookup_congr_of_root_id hroot heq).trans hlook

private theorem StateRel.lookup_eq_of_isPureLit {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {h : Hole} {x : Var} {d : Val}
    (hroot : h.root = .id (.var x))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook_r : Ω_r.lookup h = some d)
    (hpure : d.isPureLit = Bool.true) :
    Ω_l.lookup h = some d := by
  induction hrel with
  | refl => exact hlook_r
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hlook_r)
  | @toSymbolic _ _ _ _ σ τ _ _ _ hupd _ _ _ =>
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
      (Or.inl ⟨Val.isAtomic_sym σ τ, rfl⟩)
  | @moveValue _ Ω₁ _ v u₀ τ _ _ _ _ hupd _ _ =>
    have hne : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root Ω₁ v hne] at hlook_r
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
      (Or.inl ⟨Val.isAtomic_bot, rfl⟩)
  | @toAbs Ω_a u₀ _ _ _ _ _ _ =>
    have hne : Ident.var x ≠ .unnamed u₀ := fun heq => Ident.noConfusion heq
    exact State.lookup_eq_of_root_id hroot hlook_r (State.erase_ne Ω_a hne).symm
  | mergeAbs _ _ _ _ _ _ _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | clearAbs _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @freshMutLoan _ Ω₁ _ v ℓ τ u₀ _ _ hupd _ _ _ _ =>
    have hne : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root Ω₁ (.borrowMut ℓ v) hne] at hlook_r
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
      (Or.inl ⟨Val.isAtomic_loanMut ℓ, rfl⟩)
  | @freshSharedLoan _ _ _ v ℓ _ _ hupd _ _ =>
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure (Or.inr ⟨ℓ, v, rfl⟩)
  | @reborrowMutBorrow Ω_a Ω₁ h₀ ℓ₀ ℓ₁ v τ u₀ hlook₀ _ hupd _ _ _ =>
    have hne : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) hne] at hlook_r
    have hlook₁ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ v) := State.lookup_of_update hupd
    have hnot_hp : ¬ h.IsPrefixOf h₀ := by
      intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [State.lookup_append hlook_r vh] at hlook₁
      have hbad := Val.isPureLit_of_lookup hpure hlook₁
      simp [Val.isPureLit] at hbad
    by_cases hp₀ : h₀.IsPrefixOf h
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · rw [Hole.append_here, hlook₁] at hlook_r
        injection hlook_r with hEq
        subst hEq
        simp [Val.isPureLit] at hpure
      · rw [Hole.append_prepend] at hlook_r ⊢
        have hδ : δ₀ = .borrowMut := by
          by_cases hd : δ₀ = .borrowMut
          · exact hd
          · have hnone : Ω₁.lookup (h₀.step δ₀) = none := by
              cases δ₀ <;> simp_all [State.lookup]
            rw [State.lookup_append_none hnone vh'] at hlook_r
            contradiction
        subst hδ
        have hstep₁ : Ω₁.lookup (h₀.step .borrowMut) = some v := by simp [State.lookup, hlook₁]
        have hstep_a : Ω_a.lookup (h₀.step .borrowMut) = some v := by simp [State.lookup, hlook₀]
        rw [State.lookup_append hstep₁ vh'] at hlook_r
        rw [State.lookup_append hstep_a vh', hlook_r]
    · have hdisj : h₀.Disjoint h := ⟨hp₀, hnot_hp⟩
      rw [← State.lookup_of_update_disjoint hdisj hupd]
      exact hlook_r
  | @freshSharedBorrow _ _ ℓ _ u₀ _ _ =>
    have hne : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root _ (.borrowShr ℓ) hne] at hlook_r
    exact hlook_r
  | @reborrowSharedLoan _ Ω₁ Ω₂ _ ℓ₀ ℓ₁ _ v_keep v_fresh absId regions _ _ _ _ hupd _ hrew _ _ _ _ =>
    have hlook₂ : Ω₂.lookup h = some d := State.lookup_eq_of_root_id hroot hlook_r rfl
    have hlook₁ := hrew.lookup_eq_of_isPureLit hnotShr hlook₂ hpure
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₁ hpure
      (Or.inr ⟨ℓ₁, v_fresh, rfl⟩)
  | @absEndSharedLoan _ _ h₀ _ _ hinAbs _ _ hupd _ _ =>
    have hne_root : h₀.root ≠ h.root := by
      intro heq
      rw [hroot] at heq
      rw [Hole.insideAbs_eq_false_of_root_id heq] at hinAbs
      cases hinAbs
    rw [← State.lookup_of_update_disjoint (Hole.disjoint_of_root_ne_priv hne_root) hupd]
    exact hlook_r
  | absEndDupSharedBorrow _ _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @reborrowSharedBorrow _ Ω₁ Ω₂ _ ℓ₀ ℓ₁ _ v_keep v_fresh absId regions _ _ _ _ hupd hrew _ _ _ =>
    have hlook₂ : Ω₂.lookup h = some d := State.lookup_eq_of_root_id hroot hlook_r rfl
    have hlook₁ := hrew.lookup_eq_of_isPureLit hnotShr hlook₂ hpure
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₁ hpure
      (Or.inr ⟨ℓ₀, v_keep, rfl⟩)
  | @splitSharedLoan _ Ω₁ _ _ ℓ₀ ℓ₁ v _ _ _ hupd _ _ hrew _ =>
    have hlook₁ := hrew.lookup_eq_of_isPureLit hnotShr hlook_r hpure
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₁ hpure
      (Or.inr ⟨ℓ₀, .loanShr ℓ₁ v, rfl⟩)
  | absClearValue _ _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | absDeconstructPair _ _ _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | absDeconstructSum _ _ _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @anonValue _ u₀ v _ _ =>
    have hne : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root _ v hne] at hlook_r
    exact hlook_r
  | absPerm _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @substLoan Ω_a ℓ_new ℓ_old _ _ =>
    rw [State.lookup_substLoan_of_root_id hroot] at hlook_r
    cases hl : Ω_a.lookup h with
    | none => simp [hl] at hlook_r
    | some u =>
      simp only [hl, Option.map_some, Option.some.injEq] at hlook_r
      have hu_pure : u.isPureLit = Bool.true := by
        rw [← Val.isPureLit_substLoan ℓ_new ℓ_old u, hlook_r, hpure]
      rw [Val.substLoan_eq_of_isPureLit hu_pure ℓ_new ℓ_old] at hlook_r
      subst hlook_r
      rfl

/-! #### `Hole.wrapBorrowMut` and `State.wrapBorrowMutHole` -/

private def Hole.wrapBorrowMut (y : Var) : Hole → Hole
  | .id i =>
    if i = .var y then .step (.id (.var y)) .borrowMut else .id i
  | .abs absId idx => .abs absId idx
  | .step h₀ δ => .step (h₀.wrapBorrowMut y) δ

@[simp]
private theorem Hole.root_wrapBorrowMut (y : Var) (h₀ : Hole) :
    (h₀.wrapBorrowMut y).root = h₀.root := by
  induction h₀ with
  | id i =>
    simp only [Hole.wrapBorrowMut]
    split
    · rename_i heq; subst heq; rfl
    · rfl
  | abs _ _ => rfl
  | step _ _ ih => exact ih

@[simp]
private theorem Hole.absId?_wrapBorrowMut (y : Var) (h₀ : Hole) :
    (h₀.wrapBorrowMut y).absId? = h₀.absId? := by
  induction h₀ with
  | id i =>
    simp only [Hole.wrapBorrowMut]
    split <;> rfl
  | abs _ _ => rfl
  | step _ _ ih => exact ih

@[simp]
private theorem Hole.insideAbs_wrapBorrowMut (y : Var) (h₀ : Hole) :
    (h₀.wrapBorrowMut y).insideAbs = h₀.insideAbs := by
  induction h₀ with
  | id i =>
    simp only [Hole.wrapBorrowMut]
    split <;> rfl
  | abs _ _ => rfl
  | step _ _ ih => simp [Hole.wrapBorrowMut, Hole.insideAbs, ih]

@[simp]
private theorem Hole.insideSharedValue_wrapBorrowMut (y : Var) (h₀ : Hole) :
    (h₀.wrapBorrowMut y).insideSharedValue = h₀.insideSharedValue := by
  induction h₀ with
  | id i =>
    simp only [Hole.wrapBorrowMut]
    split <;> rfl
  | abs _ _ => rfl
  | step _ _ ih => simp [Hole.wrapBorrowMut, Hole.insideSharedValue, ih]

private theorem Hole.wrapBorrowMut_of_root_ne {y : Var} {h₀ : Hole}
    (hne : h₀.root ≠ .id (.var y)) :
    h₀.wrapBorrowMut y = h₀ := by
  induction h₀ with
  | id i =>
    have hne_i : i ≠ .var y := fun heq => hne (by subst heq; rfl)
    simp [Hole.wrapBorrowMut, hne_i]
  | abs _ _ => rfl
  | step h₀ δ ih =>
    simp [Hole.wrapBorrowMut, ih hne]

private theorem Hole.wrapBorrowMut_id_var_append (y : Var) (vh : ValHole) :
    ((Hole.id (.var y)).append vh).wrapBorrowMut y =
      (Hole.step (.id (.var y)) .borrowMut).append vh := by
  induction vh with
  | here => simp [Hole.append, Hole.wrapBorrowMut]
  | step vh δ ih => simp [Hole.append, Hole.wrapBorrowMut, ih]

private def State.wrapBorrowMutHole (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty) (Ω : State) : State :=
  let Ω₀ : State := { env := Ω.env, abs := [] }
  let env' :=
    ((Ω₀ (.var y)).bind fun v =>
     (Ω₀.update h (.loanMut ℓ τ)).map fun Ω_mid =>
     (Ω_mid.set (.var y) (.borrowMut ℓ v)).env).getD Ω.env
  { env := env', abs := Ω.abs }

@[simp]
private theorem State.wrapBorrowMutHole_abs (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty) (Ω : State) :
    (Ω.wrapBorrowMutHole y h ℓ τ).abs = Ω.abs := rfl

@[simp]
private theorem State.findAbs?_wrapBorrowMutHole (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    (Ω : State) (absId : AbsId) :
    (Ω.wrapBorrowMutHole y h ℓ τ).findAbs? absId = Ω.findAbs? absId := rfl

private theorem State.FreshAbsId.wrapBorrowMutHole {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty) :
    (Ω.wrapBorrowMutHole y h ℓ τ).FreshAbsId absId :=
  hfresh

private theorem Hole.uniqueAbsIn_wrapBorrowMutHole (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    {h₀ : Hole} {Ω : State} (huniq : h₀.UniqueAbsIn Ω) :
    (h₀.wrapBorrowMut y).UniqueAbsIn (Ω.wrapBorrowMutHole y h ℓ τ) := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  rw [Hole.absId?_wrapBorrowMut]
  rcases ha : h₀.absId? with _ | a <;> rw [ha] at huniq <;> exact huniq

private theorem State.wrapBorrowMutHole_pushAbs (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    (Ω : State) (A : RegionAbs) :
    (Ω.pushAbs A).wrapBorrowMutHole y h ℓ τ = (Ω.wrapBorrowMutHole y h ℓ τ).pushAbs A := rfl

private theorem State.wrapBorrowMutHole_pushAbsList (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    (Ω : State) (As : List RegionAbs) :
    (Ω.pushAbsList As).wrapBorrowMutHole y h ℓ τ = (Ω.wrapBorrowMutHole y h ℓ τ).pushAbsList As := rfl

private theorem State.wrapBorrowMutHole_removeAbs (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).wrapBorrowMutHole y h ℓ τ = (Ω.wrapBorrowMutHole y h ℓ τ).removeAbs absId := rfl

private theorem State.wrapBorrowMutHole_updateAbsVals (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').wrapBorrowMutHole y h ℓ τ =
      (Ω.wrapBorrowMutHole y h ℓ τ).updateAbsVals absId vals' := rfl

private theorem State.wrapBorrowMutHole_eq_of_root_id (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (ℓ : Loan) (τ : Ty) (Ω : State) :
    Ω.wrapBorrowMutHole y h ℓ τ =
      ((Ω (.var y)).bind fun v =>
       (Ω.update h (.loanMut ℓ τ)).map fun Ω_mid =>
       Ω_mid.set (.var y) (.borrowMut ℓ v)).getD Ω := by
  have hy_eq : ({ env := Ω.env, abs := [] } : State) (.var y) = Ω (.var y) := rfl
  have hupd := State.update_withAbsEmpty_of_root_id (Ω := Ω) hroot (.loanMut ℓ τ)
  unfold State.wrapBorrowMutHole
  dsimp only
  rw [hy_eq]
  cases Ω (.var y) with
  | none => cases Ω; rfl
  | some v =>
    simp only [Option.bind_some, hupd]
    cases hu : Ω.update h (.loanMut ℓ τ) with
    | none => cases Ω; rfl
    | some Ω_mid =>
      have habs : Ω_mid.abs = Ω.abs :=
        State.update_abs_eq_of_not_insideAbs (Hole.insideAbs_eq_false_of_root_id hroot) hu
      apply State.ext
      · intro id; rfl
      · exact habs.symm

private theorem State.wrapBorrowMutHole_eq_of_update {Ω Ω_mid : State} {y : Var} {h : Hole}
    {id_p : Ident} {v : Val} {ℓ : Loan} {τ : Ty}
    (hroot : h.root = .id id_p)
    (hy : Ω (.var y) = some v)
    (hupd : Ω.update h (.loanMut ℓ τ) = some Ω_mid) :
    Ω.wrapBorrowMutHole y h ℓ τ = Ω_mid.set (.var y) (.borrowMut ℓ v) := by
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω, hy, hupd]
  rfl

private theorem State.wrapBorrowMutHole_apply_ne {Ω : State} {y : Var} {h : Hole}
    {id_p id : Ident} {ℓ : Loan} {τ : Ty}
    (hroot : h.root = .id id_p)
    (hne_y : id ≠ .var y) (hne_h : h.root ≠ .id id) :
    (Ω.wrapBorrowMutHole y h ℓ τ) id = Ω id := by
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases Ω (.var y) with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => rfl
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      rw [State.set_ne _ _ hne_y, State.update_apply_ne_root hupd hne_h]

private theorem State.wrapBorrowMutHole_apply_unnamed (y : Var) {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p)) (ℓ : Loan) (τ : Ty) (Ω : State) (u : Unnamed) :
    (Ω.wrapBorrowMutHole y h ℓ τ) (.unnamed u) = Ω (.unnamed u) :=
  State.wrapBorrowMutHole_apply_ne hroot (fun heq => Ident.noConfusion heq)
    (by rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq))

private theorem State.wrapBorrowMutHole_set_unnamed (y : Var) {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p)) (ℓ : Loan) (τ : Ty) (Ω : State) (u : Unnamed) (w : Val) :
    (Ω.set (.unnamed u) w).wrapBorrowMutHole y h ℓ τ =
      (Ω.wrapBorrowMutHole y h ℓ τ).set (.unnamed u) w := by
  have hne_yu : Ident.var y ≠ .unnamed u := fun heq => Ident.noConfusion heq
  have hne_hu : h.root ≠ .id (.unnamed u) := by
    rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ (Ω.set (.unnamed u) w),
      State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω,
      State.set_ne Ω w hne_yu, State.update_set_ne_root Ω w (.loanMut ℓ τ) hne_hu]
  cases Ω (.var y) with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    cases Ω.update h (.loanMut ℓ τ) with
    | none => rfl
    | some Ω_mid =>
      simp [State.set_set_comm Ω_mid w (.borrowMut ℓ v) hne_yu.symm]

private theorem State.wrapBorrowMutHole_erase_unnamed (y : Var) {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p)) (ℓ : Loan) (τ : Ty) (Ω : State) (u : Unnamed) :
    (Ω.erase (.unnamed u)).wrapBorrowMutHole y h ℓ τ =
      (Ω.wrapBorrowMutHole y h ℓ τ).erase (.unnamed u) := by
  have hne_yu : Ident.var y ≠ .unnamed u := fun heq => Ident.noConfusion heq
  have hne_hu : h.root ≠ .id (.unnamed u) := by
    rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ (Ω.erase (.unnamed u)),
      State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω,
      State.erase_ne Ω hne_yu, State.update_erase_ne_root Ω (.loanMut ℓ τ) hne_hu]
  cases Ω (.var y) with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    cases Ω.update h (.loanMut ℓ τ) with
    | none => rfl
    | some Ω_mid =>
      simp [State.erase_set_ne Ω_mid (.borrowMut ℓ v) hne_yu]

private theorem State.wrapBorrowMutHole_substLoan_ne (y : Var) {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p)) {ℓ ℓ_new ℓ_old : Loan} (hne : ℓ ≠ ℓ_old)
    (τ : Ty) (Ω : State) :
    (Ω.substLoan ℓ_new ℓ_old).wrapBorrowMutHole y h ℓ τ =
      (Ω.wrapBorrowMutHole y h ℓ τ).substLoan ℓ_new ℓ_old := by
  have hbeq : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne hne
  have hloan_eq : (Val.loanMut ℓ τ).substLoan ℓ_new ℓ_old = .loanMut ℓ τ := by
    simp [Val.substLoan, hbeq]
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ (Ω.substLoan ℓ_new ℓ_old),
      State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω,
      State.substLoan_apply]
  cases Ω (.var y) with
  | none => rfl
  | some v =>
    simp only [Option.map_some, Option.bind_some]
    have hupd := State.update_substLoan_of_root_id (Ω := Ω) hroot ℓ_new ℓ_old (.loanMut ℓ τ)
    rw [hloan_eq] at hupd
    rw [hupd]
    cases Ω.update h (.loanMut ℓ τ) with
    | none => rfl
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      apply State.ext
      · intro id
        simp only [State.set_apply, State.substLoan_apply]
        by_cases hi : id == .var y
        · simp [hi, Val.substLoan, hbeq]
        · simp [hi]
      · rfl

private theorem State.substLoan_wrapBorrowMutHole_self_of_freshLoan (y : Var) {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p)) {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (ℓ_r : Loan) (τ : Ty) :
    (Ω.wrapBorrowMutHole y h ℓ τ).substLoan ℓ_r ℓ = Ω.wrapBorrowMutHole y h ℓ_r τ := by
  have hsub_Ω : Ω.substLoan ℓ_r ℓ = Ω := State.substLoan_eq_self_of_freshLoan hfresh ℓ_r
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω,
      State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ_r τ Ω]
  cases hy : Ω (.var y) with
  | none =>
    simp only [Option.bind_none, Option.getD_none, hsub_Ω]
  | some v =>
    have hv_false : v.containsLoan ℓ = Bool.false := by
      cases hc : v.containsLoan ℓ
      · rfl
      · exact False.elim (hfresh (Or.inl ⟨.var y, v, hy, hc⟩))
    have hv_sub : v.substLoan ℓ_r ℓ = v := Val.substLoan_eq_self_of_containsLoan_false hv_false ℓ_r
    have hupd := State.update_substLoan_of_root_id (Ω := Ω) hroot ℓ_r ℓ (.loanMut ℓ τ)
    simp only [hsub_Ω, Val.substLoan, beq_self_eq_true, ↓reduceIte] at hupd
    simp only [Option.bind_some, hupd]
    cases Ω.update h (.loanMut ℓ τ) with
    | none =>
      simp [hsub_Ω]
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      apply State.ext
      · intro id
        simp only [State.substLoan_apply, State.set_apply]
        by_cases hi : id == .var y
        · simp [hi, Val.substLoan, hv_sub]
        · simp [hi]
      · rfl

/-! #### Lookup and Update Preservation Under `wrapBorrowMutHole` -/

private theorem State.lookup_wrapBorrowMutHole {Ω : State} {y x_p : Var} {h h₀ : Hole}
    {v_y d : Val} {ℓ : Loan} {τ : Ty}
    (_hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (hdisj : h₀.Disjoint h) :
    (Ω.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = Ω.lookup h₀ := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  obtain ⟨Ω_mid, hupd_h, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd (.loanMut ℓ τ)
  rw [State.wrapBorrowMutHole_eq_of_update hroot hy hupd_h]
  by_cases hy₀ : h₀.root = .id (.var y)
  · obtain ⟨vh, h₀_eq⟩ := Hole.exists_root_append h₀
    rw [hy₀, Hole.ofRoot] at h₀_eq
    subst h₀_eq
    rw [Hole.wrapBorrowMut_id_var_append]
    have hstep : (Ω_mid.set (.var y) (.borrowMut ℓ v_y)).lookup (.step (.id (.var y)) .borrowMut) =
        some v_y := by
      simp [State.lookup]
    have hy_look : Ω.lookup (.id (.var y)) = some v_y := hy
    rw [State.lookup_append hstep vh, State.lookup_append hy_look vh]
  · rw [Hole.wrapBorrowMut_of_root_ne hy₀,
        State.lookup_set_ne_root Ω_mid (.borrowMut ℓ v_y) hy₀,
        State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_h]

private theorem State.update_wrapBorrowMutHole {Ω Ω' : State} {y x_p : Var} {h h₀ : Hole}
    {v_y d w : Val}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (hdisj : h₀.Disjoint h)
    (hupd₀ : Ω.update h₀ w = some Ω')
    (ℓ : Loan) (τ : Ty) :
    (Ω.wrapBorrowMutHole y h ℓ τ).update (h₀.wrapBorrowMut y) w =
      some (Ω'.wrapBorrowMutHole y h ℓ τ) := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  obtain ⟨Ω_mid, hupd_h, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd (.loanMut ℓ τ)
  have hne_hy : h.root ≠ .id (.var y) := by
    rw [hroot]; intro heq; exact hne_yp (Ident.var.inj (HoleRoot.id.inj heq)).symm
  by_cases hy₀ : h₀.root = .id (.var y)
  · obtain ⟨vh, h₀_eq⟩ := Hole.exists_root_append h₀
    rw [hy₀, Hole.ofRoot] at h₀_eq
    subst h₀_eq
    have hy_look : Ω.lookup (.id (.var y)) = some v_y := hy
    obtain ⟨v_y', hv_upd, hupd_y'⟩ := State.update_append_inv hy_look vh hupd₀
    simp only [State.update, Option.some.injEq] at hupd_y'
    subst hupd_y'
    have hy' : (Ω.set (.var y) v_y') (.var y) = some v_y' := State.set_self Ω (.var y) v_y'
    have hupd_h' : (Ω.set (.var y) v_y').update h (.loanMut ℓ τ) = some (Ω_mid.set (.var y) v_y') := by
      rw [State.update_set_ne_root Ω v_y' (.loanMut ℓ τ) hne_hy, hupd_h]; rfl
    rw [State.wrapBorrowMutHole_eq_of_update hroot hy hupd_h,
        State.wrapBorrowMutHole_eq_of_update hroot hy' hupd_h',
        State.set_set_self, Hole.wrapBorrowMut_id_var_append]
    have hstep : (Ω_mid.set (.var y) (.borrowMut ℓ v_y)).lookup (.step (.id (.var y)) .borrowMut) =
        some v_y := by
      simp [State.lookup]
    rw [State.update_append hstep vh hv_upd]
    simp [State.update, State.lookup, State.set_set_self]
  · obtain ⟨Ω_mid', hupd_mid, hupd_h'⟩ :=
      State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_h hupd₀
    have hy' : Ω' (.var y) = some v_y := by
      rw [State.update_apply_ne_root hupd₀ hy₀, hy]
    rw [State.wrapBorrowMutHole_eq_of_update hroot hy hupd_h,
        State.wrapBorrowMutHole_eq_of_update hroot hy' hupd_h',
        Hole.wrapBorrowMut_of_root_ne hy₀,
        State.update_set_ne_root Ω_mid (.borrowMut ℓ v_y) w hy₀, hupd_mid]
    rfl

private theorem State.reborrowMutBorrow_wrapBorrowMutHole_of_isPrefixOf
    {Ω_a Ω₁ : State} {y x_p : Var} {h h₀ : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {u v_l d : Val} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy_a : Ω_a (.var y) = some v_l)
    (hd_a : Ω_a.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hd_sz : d.sizeof = τ.sizeof)
    (hlook₀ : Ω_a.lookup h₀ = some (.borrowMut ℓ₀ u))
    (hupd₀ : Ω_a.update h₀ (.borrowMut ℓ₁ u) = some Ω₁)
    (hp₀ : h₀.IsPrefixOf h) :
    ∃ u',
      u'.sizeof = u.sizeof ∧
      (Ω_a.wrapBorrowMutHole y h ℓ τ).lookup h₀ = some (.borrowMut ℓ₀ u') ∧
      (Ω_a.wrapBorrowMutHole y h ℓ τ).update h₀ (.borrowMut ℓ₁ u') =
        some (Ω₁.wrapBorrowMutHole y h ℓ τ) := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · rw [Hole.append_here, hlook₀] at hd_a
    injection hd_a with hEq; subst hEq
    simp [Val.isPureLit] at hpure
  · rw [Hole.append_prepend] at hd_a hroot ⊢
    have hδ : δ = .borrowMut := by
      by_cases htest : δ = .borrowMut
      · exact htest
      · have hnone : Ω_a.lookup (h₀.step δ) = none := by
          cases δ <;> simp_all [State.lookup]
        rw [State.lookup_append_none hnone vh'] at hd_a
        contradiction
    subst hδ
    have hlook_step : Ω_a.lookup (h₀.step .borrowMut) = some u := by
      simp [State.lookup, hlook₀]
    have hu_look : u.lookup vh' = some d := by
      rw [← State.lookup_append hlook_step vh']
      exact hd_a
    obtain ⟨u', hu_upd, _⟩ := Val.update_lookup_self u vh' hu_look (.loanMut ℓ τ)
    have hsize_u' : u'.sizeof = u.sizeof :=
      Val.update_sizeof_eq hu_look hu_upd (by simp [Val.sizeof, hd_sz])
    obtain ⟨Ω_a_mid, hupd_a_mid, hlook_a_mid⟩ := State.update_lookup_self hlook₀ (.borrowMut ℓ₀ u')
    have hupd_a_h : Ω_a.update ((h₀.step .borrowMut).append vh') (.loanMut ℓ τ) = some Ω_a_mid := by
      rw [State.update_append hlook_step vh' hu_upd]
      simp [State.update, hlook₀, hupd_a_mid]
    have hlook₁ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ u) := State.lookup_of_update hupd₀
    have hlook₁_step : Ω₁.lookup (h₀.step .borrowMut) = some u := by
      simp [State.lookup, hlook₁]
    have hroot₀ : h₀.root = .id (.var x_p) := by
      simpa [Hole.root] using hroot
    have hne_root₀ : h₀.root ≠ .id (.var y) := by
      rw [hroot₀]; intro heq; exact hne_yp (Ident.var.inj (HoleRoot.id.inj heq)).symm
    have hy₁ : Ω₁ (.var y) = some v_l := by
      rw [State.update_apply_ne_root hupd₀ hne_root₀, hy_a]
    obtain ⟨Ω₁_mid, hupd₁_mid, _⟩ := State.update_lookup_self hlook₀ (.borrowMut ℓ₁ u')
    have hupd₁_h : Ω₁.update ((h₀.step .borrowMut).append vh') (.loanMut ℓ τ) = some Ω₁_mid := by
      rw [State.update_append hlook₁_step vh' hu_upd]
      simp [State.update, hlook₁, State.update_idem hupd₀, hupd₁_mid]
    rw [State.wrapBorrowMutHole_eq_of_update hroot hy_a hupd_a_h,
        State.wrapBorrowMutHole_eq_of_update hroot hy₁ hupd₁_h]
    refine ⟨u', hsize_u', ?_, ?_⟩
    · rw [State.lookup_set_ne_root Ω_a_mid (.borrowMut ℓ v_l) hne_root₀, hlook_a_mid]
    · rw [State.update_set_ne_root Ω_a_mid (.borrowMut ℓ v_l) (.borrowMut ℓ₁ u') hne_root₀,
          State.update_idem hupd_a_mid (.borrowMut ℓ₁ u'), hupd₁_mid]
      rfl

/-! #### Freshness, Containment, and `ValidSubstLoan` Under `wrapBorrowMutHole` -/

private theorem State.containsLoanMut_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsLoanMut ℓ = Bool.true) :
    Ω.containsLoanMut ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoanMut, hcon])

private theorem State.containsLoanMut_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hcon : Ω'.containsLoanMut ℓ) :
    Ω.containsLoanMut ℓ ∨ w.containsLoanMut ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', u, hlook, hcon_u⟩ | ⟨A, hA, hcon_A⟩
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; exact Or.inr hcon_u
      · exact Or.inl (Or.inl ⟨id', u, hlook, hcon_u⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon_A⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoanMut, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inr h₁
        · exact Or.inl (State.containsLoanMut_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoanMut, h₂]))
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoanMut, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsLoanMut_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoanMut, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w

private theorem State.containsBorrowMut_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsBorrowMut ℓ = Bool.true) :
    Ω.containsBorrowMut ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsBorrowMut, hcon])

private theorem State.containsBorrowMut_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hcon : Ω'.containsBorrowMut ℓ) :
    Ω.containsBorrowMut ℓ ∨ w.containsBorrowMut ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', u, hlook, hcon_u⟩ | ⟨A, hA, hcon_A⟩
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; exact Or.inr hcon_u
      · exact Or.inl (Or.inl ⟨id', u, hlook, hcon_u⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon_A⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsBorrowMut, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inr h₁
        · exact Or.inl (State.containsBorrowMut_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsBorrowMut, h₂]))
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsBorrowMut, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsBorrowMut_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsBorrowMut, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rename_i ℓ' v₀ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsBorrowMut, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsBorrowMut_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsBorrowMut, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w

private theorem State.FreshSym.wrapBorrowMutHole {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (ℓ : Loan) (τ : Ty) :
    (Ω.wrapBorrowMutHole y h ℓ τ).FreshSym σ := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hfresh
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hfresh
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsSym_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsSym_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hfresh hcon_Ω
        · simp [Val.containsSym] at hcon_l
      · exact hfresh (Or.inl ⟨.var y, v, hy, hcon_v⟩)

private theorem State.FreshLoan.wrapBorrowMutHole_ne {Ω : State} {ℓ ℓ' : Loan}
    (hfresh : Ω.FreshLoan ℓ') (hne : ℓ' ≠ ℓ) (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (τ : Ty) :
    (Ω.wrapBorrowMutHole y h ℓ τ).FreshLoan ℓ' := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hfresh
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hfresh
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsLoan_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsLoan_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hfresh hcon_Ω
        · simp [Val.containsLoan, hbeq] at hcon_l
      · simp only [Val.containsLoan, hbeq, Bool.false_or] at hcon_v
        exact hfresh (Or.inl ⟨.var y, v, hy, hcon_v⟩)

private theorem State.not_containsBorrowShrRes_wrapBorrowMutHole {Ω : State} {ℓ' : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ') (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (ℓ : Loan) (τ : Ty) :
    ¬ (Ω.wrapBorrowMutHole y h ℓ τ).containsBorrowShrRes ℓ' := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hno
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hno
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsBorrowShrRes_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsBorrowShrRes_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hno hcon_Ω
        · simp [Val.containsBorrowShrRes] at hcon_l
      · exact hno (Or.inl ⟨.var y, v, hy, hcon_v⟩)

private theorem State.not_containsLoanShr_wrapBorrowMutHole {Ω : State} {ℓ' : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ') (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (ℓ : Loan) (τ : Ty) :
    ¬ (Ω.wrapBorrowMutHole y h ℓ τ).containsLoanShr ℓ' := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hno
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hno
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsLoanShr_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsLoanShr_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hno hcon_Ω
        · simp [Val.containsLoanShr] at hcon_l
      · exact hno (Or.inl ⟨.var y, v, hy, hcon_v⟩)

private theorem State.not_containsLoanMut_wrapBorrowMutHole_ne {Ω : State} {ℓ ℓ' : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ') (hne : ℓ' ≠ ℓ) (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (τ : Ty) :
    ¬ (Ω.wrapBorrowMutHole y h ℓ τ).containsLoanMut ℓ' := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hno
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hno
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsLoanMut_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsLoanMut_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hno hcon_Ω
        · simp [Val.containsLoanMut, hbeq] at hcon_l
      · exact hno (Or.inl ⟨.var y, v, hy, hcon_v⟩)

private theorem State.not_containsBorrowMut_wrapBorrowMutHole_ne {Ω : State} {ℓ ℓ' : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ') (hne : ℓ' ≠ ℓ) (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (τ : Ty) :
    ¬ (Ω.wrapBorrowMutHole y h ℓ τ).containsBorrowMut ℓ' := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hno
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hno
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsBorrowMut_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsBorrowMut_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hno hcon_Ω
        · simp [Val.containsBorrowMut] at hcon_l
      · simp only [Val.containsBorrowMut, hbeq, Bool.false_or] at hcon_v
        exact hno (Or.inl ⟨.var y, v, hy, hcon_v⟩)

private theorem State.wrapBorrowMutHole_decomp {Ω : State} {y x_p : Var} {h : Hole} {v_y d : Val}
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (ℓ : Loan) (τ : Ty) :
    ∃ vh_p v_xp v_xp',
      h = (Hole.id (.var x_p)).append vh_p ∧
      Ω (.var x_p) = some v_xp ∧
      v_xp.lookup vh_p = some d ∧
      v_xp.update vh_p (.loanMut ℓ τ) = some v_xp' ∧
      Ω.update h (.loanMut ℓ τ) = some (Ω.set (.var x_p) v_xp') ∧
      Ω.wrapBorrowMutHole y h ℓ τ =
        (Ω.set (.var x_p) v_xp').set (.var y) (.borrowMut ℓ v_y) := by
  obtain ⟨vh_p, hp_eq⟩ := Hole.exists_root_append h
  rw [hroot, Hole.ofRoot] at hp_eq
  cases hxp : Ω (.var x_p) with
  | none =>
    have hnone : Ω.lookup h = none := by
      rw [hp_eq]
      exact State.lookup_append_none (h := .id (.var x_p)) hxp vh_p
    rw [hnone] at hd
    cases hd
  | some v_xp =>
    have hd_sub : v_xp.lookup vh_p = some d := by
      rw [← State.lookup_append (h := .id (.var x_p)) hxp vh_p, ← hp_eq, hd]
    obtain ⟨v_xp', hv_upd, _⟩ := Val.update_lookup_self v_xp vh_p hd_sub (.loanMut ℓ τ)
    have hupd_h : Ω.update h (.loanMut ℓ τ) = some (Ω.set (.var x_p) v_xp') := by
      rw [hp_eq, State.update_append (h := .id (.var x_p)) hxp vh_p hv_upd]
      rfl
    exact ⟨vh_p, v_xp, v_xp', hp_eq, rfl, hd_sub, hv_upd, hupd_h,
      State.wrapBorrowMutHole_eq_of_update hroot hy hupd_h⟩

private theorem State.containsBorrowShrRes_wrapBorrowMutHole_of_contains
    {Ω : State} {y x_p : Var} {h : Hole} {v_y d : Val} {ℓ ℓ' : Loan} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hcon : Ω.containsBorrowShrRes ℓ') :
    (Ω.wrapBorrowMutHole y h ℓ τ).containsBorrowShrRes ℓ' := by
  obtain ⟨vh_p, v_xp, v_xp', _, hxp, hd_sub, hv_upd, _, hwrap_eq⟩ :=
    State.wrapBorrowMutHole_decomp hroot hy hd ℓ τ
  rw [hwrap_eq]
  rcases hcon with ⟨id', u, hid', hu⟩ | ⟨A, hA, hA_con⟩
  · by_cases hiy : id' = .var y
    · subst hiy
      rw [hy] at hid'; injection hid' with hEq; subst hEq
      exact Or.inl ⟨.var y, .borrowMut ℓ v_y, State.set_self _ _ _, hu⟩
    · by_cases hix : id' = .var x_p
      · subst hix
        rw [hxp] at hid'; injection hid' with hEq; subst hEq
        have hne_id : Ident.var x_p ≠ .var y := fun heq => hne_yp (Ident.var.inj heq).symm
        let f : Val → Nat := fun | .borrowShr ℓ'' | .borrowRes ℓ'' => if ℓ' == ℓ'' then 1 else 0 | _ => 0
        have hsum := Val.treeSum_update_add f hd_sub hv_upd
        have hd_zero : d.treeSum f = 0 := by
          cases hd_b : d.containsBorrowShrRes ℓ'
          · apply Classical.byContradiction
            intro hnz
            have htr := (Val.containsBorrowShrRes_iff_treeSum_pos ℓ' d).mpr (Nat.pos_of_ne_zero hnz)
            rw [hd_b] at htr; cases htr
          · rw [Val.containsBorrowShrRes_false_of_isPureLit hpure ℓ'] at hd_b; cases hd_b
        have hpos : 1 ≤ v_xp.treeSum f := (Val.containsBorrowShrRes_iff_treeSum_pos ℓ' v_xp).mp hu
        have hpos' : 1 ≤ v_xp'.treeSum f := by
          simp only [f, Val.treeSum] at hsum hd_zero hpos ⊢
          omega
        exact Or.inl ⟨.var x_p, v_xp',
          by rw [State.set_ne _ _ hne_id, State.set_self],
          (Val.containsBorrowShrRes_iff_treeSum_pos ℓ' v_xp').mpr hpos'⟩
      · exact Or.inl ⟨id', u,
          by rw [State.set_ne _ _ hiy, State.set_ne _ _ hix, hid'], hu⟩
  · exact Or.inr ⟨A, hA, hA_con⟩

private theorem State.ValidSubstLoan.wrapBorrowMutHole_ne
    {Ω : State} {y x_p : Var} {h : Hole} {v_y d : Val} {ℓ ℓ_old : Loan} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hne_loan : ℓ_old ≠ ℓ)
    (hvalid : Ω.ValidSubstLoan ℓ_old) :
    (Ω.wrapBorrowMutHole y h ℓ τ).ValidSubstLoan ℓ_old := by
  obtain ⟨vh_p, v_xp, v_xp', _, hxp, hd_sub, hv_upd, _, hwrap_eq⟩ :=
    State.wrapBorrowMutHole_decomp hroot hy hd ℓ τ
  have hbeq : (ℓ_old == ℓ) = Bool.false := beq_false_of_ne hne_loan
  have hne_id : Ident.var x_p ≠ .var y := fun heq => hne_yp (Ident.var.inj heq).symm
  have hcnt_xp : v_xp'.countBorrowMut ℓ_old = v_xp.countBorrowMut ℓ_old := by
    have hs := Val.treeSum_update_add
      (fun | .borrowMut ℓ'' _ => if ℓ_old == ℓ'' then 1 else 0 | _ => 0) hd_sub hv_upd
    simp only [Val.treeSum_borMut_eq] at hs
    rw [Val.countBorrowMut_zero_of_isPureLit hpure ℓ_old] at hs
    simp only [Val.countBorrowMut] at hs
    omega
  have hbm_xp : v_xp'.containsBorrowMut ℓ_old = v_xp.containsBorrowMut ℓ_old := by
    apply Bool.eq_iff_iff.mpr
    rw [Val.containsBorrowMut_iff_countBorrowMut_pos, Val.containsBorrowMut_iff_countBorrowMut_pos, hcnt_xp]
  have hcnt_y : (Val.borrowMut ℓ v_y).countBorrowMut ℓ_old = v_y.countBorrowMut ℓ_old := by
    simp [Val.countBorrowMut, hbeq]
  have hbm_y : (Val.borrowMut ℓ v_y).containsBorrowMut ℓ_old = v_y.containsBorrowMut ℓ_old := by
    simp [Val.containsBorrowMut, hbeq]
  have hpointwise : ∀ id' u',
      ((Ω.set (.var x_p) v_xp').set (.var y) (.borrowMut ℓ v_y)) id' = some u' →
      ∃ u, Ω id' = some u ∧
        u'.countBorrowMut ℓ_old = u.countBorrowMut ℓ_old ∧
        u'.containsBorrowMut ℓ_old = u.containsBorrowMut ℓ_old := by
    intro id' u' hlook'
    by_cases hiy : id' = .var y
    · subst hiy
      rw [State.set_self] at hlook'; injection hlook' with hEq; subst hEq
      exact ⟨v_y, hy, hcnt_y, hbm_y⟩
    · rw [State.set_ne _ _ hiy] at hlook'
      by_cases hix : id' = .var x_p
      · subst hix
        rw [State.set_self] at hlook'; injection hlook' with hEq; subst hEq
        exact ⟨v_xp, hxp, hcnt_xp, hbm_xp⟩
      · rw [State.set_ne _ _ hix] at hlook'
        exact ⟨u', hlook', rfl, rfl⟩
  rcases hvalid with ⟨hlm, hamo, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · left
    refine ⟨?_, ?_,
      State.not_containsLoanShr_wrapBorrowMutHole hnls y hroot ℓ τ,
      State.not_containsBorrowShrRes_wrapBorrowMutHole hnbr y hroot ℓ τ⟩
    · rw [hwrap_eq]
      rcases hlm with ⟨id', u, hid', hu⟩ | ⟨A, hA, hA_lm⟩
      · by_cases hiy : id' = .var y
        · subst hiy
          rw [hy] at hid'; injection hid' with hEq; subst hEq
          exact Or.inl ⟨.var y, .borrowMut ℓ v_y, State.set_self _ _ _, hu⟩
        · by_cases hix : id' = .var x_p
          · subst hix
            rw [hxp] at hid'; injection hid' with hEq; subst hEq
            let f : Val → Nat := fun | .loanMut ℓ'' _ => if ℓ_old == ℓ'' then 1 else 0 | _ => 0
            have hsum := Val.treeSum_update_add f hd_sub hv_upd
            have hd_zero : d.treeSum f = 0 := by
              cases hd_m : d.containsLoanMut ℓ_old
              · apply Classical.byContradiction
                intro hnz
                have htr := (Val.containsLoanMut_iff_treeSum_pos ℓ_old d).mpr (Nat.pos_of_ne_zero hnz)
                rw [hd_m] at htr; cases htr
              · rw [Val.containsLoanMut_false_of_isPureLit hpure ℓ_old] at hd_m; cases hd_m
            have hpos := (Val.containsLoanMut_iff_treeSum_pos ℓ_old v_xp).mp hu
            have hpos' : 1 ≤ v_xp'.treeSum f := by
              simp only [f, Val.treeSum, hbeq] at hsum hd_zero hpos ⊢
              omega
            exact Or.inl ⟨.var x_p, v_xp',
              by rw [State.set_ne _ _ hne_id, State.set_self],
              (Val.containsLoanMut_iff_treeSum_pos ℓ_old v_xp').mpr hpos'⟩
          · exact Or.inl ⟨id', u, by rw [State.set_ne _ _ hiy, State.set_ne _ _ hix, hid'], hu⟩
      · exact Or.inr ⟨A, hA, hA_lm⟩
    · rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
      rw [hwrap_eq]
      refine ⟨?_, ?_, habs, ?_⟩
      · intro id' u' hlook'
        obtain ⟨u, hid, hc, _⟩ := hpointwise id' u' hlook'
        rw [hc]
        exact hcnt id' u hid
      · intro id₁ id₂ u₁' u₂' hne₁₂ hlook₁ hlook₂ hb₁
        obtain ⟨u₁, hid₁, _, hb_eq₁⟩ := hpointwise id₁ u₁' hlook₁
        obtain ⟨u₂, hid₂, _, hb_eq₂⟩ := hpointwise id₂ u₂' hlook₂
        rw [hb_eq₁] at hb₁
        rw [hb_eq₂]
        exact hpair id₁ id₂ u₁ u₂ hne₁₂ hid₁ hid₂ hb₁
      · rintro ⟨⟨id', u', hlook', hb'⟩, habs_pos⟩
        obtain ⟨u, hid, _, hb_eq⟩ := hpointwise id' u' hlook'
        rw [hb_eq] at hb'
        exact hcross ⟨⟨id', u, hid, hb'⟩, habs_pos⟩
  · right
    refine ⟨?_,
      State.not_containsLoanMut_wrapBorrowMutHole_ne hnlm hne_loan y hroot τ,
      State.not_containsBorrowMut_wrapBorrowMutHole_ne hnbm hne_loan y hroot τ⟩
    rw [hwrap_eq]
    rcases hls with ⟨id', u, hid', hu⟩ | ⟨A, hA, hA_ls⟩
    · by_cases hiy : id' = .var y
      · subst hiy
        rw [hy] at hid'; injection hid' with hEq; subst hEq
        exact Or.inl ⟨.var y, .borrowMut ℓ v_y, State.set_self _ _ _, hu⟩
      · by_cases hix : id' = .var x_p
        · subst hix
          rw [hxp] at hid'; injection hid' with hEq; subst hEq
          let f : Val → Nat := fun | .loanShr ℓ'' _ => if ℓ_old == ℓ'' then 1 else 0 | _ => 0
          have hsum := Val.treeSum_update_add f hd_sub hv_upd
          have hd_zero : d.treeSum f = 0 := by
            cases hd_s : d.containsLoanShr ℓ_old
            · apply Classical.byContradiction
              intro hnz
              have htr := (Val.containsLoanShr_iff_treeSum_pos ℓ_old d).mpr (Nat.pos_of_ne_zero hnz)
              rw [hd_s] at htr; cases htr
            · rw [Val.containsLoanShr_false_of_isPureLit hpure ℓ_old] at hd_s; cases hd_s
          have hpos := (Val.containsLoanShr_iff_treeSum_pos ℓ_old v_xp).mp hu
          have hpos' : 1 ≤ v_xp'.treeSum f := by
            simp only [f, Val.treeSum] at hsum hd_zero hpos ⊢
            omega
          exact Or.inl ⟨.var x_p, v_xp',
            by rw [State.set_ne _ _ hne_id, State.set_self],
            (Val.containsLoanShr_iff_treeSum_pos ℓ_old v_xp').mpr hpos'⟩
        · exact Or.inl ⟨id', u, by rw [State.set_ne _ _ hiy, State.set_ne _ _ hix, hid'], hu⟩
    · exact Or.inr ⟨A, hA, hA_ls⟩

private theorem State.ValidSubstLoan.wrapBorrowMutHole_self_of_freshLoan
    {Ω : State} {y x_p : Var} {h : Hole} {v_y d : Val} {ℓ : Loan} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (hfresh : Ω.FreshLoan ℓ) :
    (Ω.wrapBorrowMutHole y h ℓ τ).ValidSubstLoan ℓ := by
  obtain ⟨vh_p, v_xp, v_xp', hp_eq, hxp, hd_sub, hv_upd, hupd_h, hwrap_eq⟩ :=
    State.wrapBorrowMutHole_decomp hroot hy hd ℓ τ
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  have hne_hy : h.root ≠ .id (.var y) := by
    rw [hroot]; intro heq; exact hne_yp (Ident.var.inj (HoleRoot.id.inj heq)).symm
  left
  refine ⟨?_, ?_,
    State.not_containsLoanShr_wrapBorrowMutHole (State.not_containsLoanShr_of_freshLoan hfresh) y hroot ℓ τ,
    State.not_containsBorrowShrRes_wrapBorrowMutHole
      (fun hc => hfresh (by
        rcases hc with ⟨id', u, hid', hu⟩ | ⟨A, hA, hA_br⟩
        · exact Or.inl ⟨id', u, hid', Val.containsLoan_of_containsBorrowShrRes_priv hu⟩
        · obtain ⟨w, hw, hbr⟩ := List.any_eq_true.mp hA_br
          exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, Val.containsLoan_of_containsBorrowShrRes_priv hbr⟩⟩))
      y hroot ℓ τ⟩
  · rw [hwrap_eq]
    have hlook_wrap : ((Ω.set (.var x_p) v_xp').set (.var y) (.borrowMut ℓ v_y)).lookup h =
        some (.loanMut ℓ τ) := by
      rw [State.lookup_set_ne_root _ _ hne_hy]
      exact State.lookup_of_update hupd_h
    exact State.containsLoanMut_of_lookup_not_insideAbs hnotAbs hlook_wrap (by simp [Val.containsLoanMut])
  · rw [hwrap_eq]
    have hno_bm_mid : ∀ id' u, (Ω.set (.var x_p) v_xp') id' = some u → u.containsBorrowMut ℓ = Bool.false := by
      intro id' u hid'
      cases hb : u.containsBorrowMut ℓ
      · rfl
      · rcases State.containsBorrowMut_of_update_not_insideAbs hnotAbs hupd_h (Or.inl ⟨id', u, hid', hb⟩) with hcon_Ω | hcon_l
        · exact False.elim (hfresh (State.containsLoan_of_containsBorrowMut hcon_Ω))
        · simp [Val.containsBorrowMut] at hcon_l
    have habs_zero : Ω.absCountBorrowMut ℓ = 0 := by
      unfold State.absCountBorrowMut
      have hall : ∀ A ∈ Ω.abs, A.countBorrowMut ℓ = 0 := by
        intro A hA
        apply Classical.byContradiction
        intro hnz
        have hbm := RegionAbs.containsBorrowMut_iff_countBorrowMut_pos.mpr (Nat.pos_of_ne_zero hnz)
        exact hfresh (Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsBorrowMut hbm⟩)
      generalize Ω.abs = As at hall ⊢
      induction As with
      | nil => rfl
      | cons A As ih =>
        simp [hall A (.head As), ih (fun B hB => hall B (.tail A hB))]
    have hvy_zero : v_y.countBorrowMut ℓ = 0 := by
      apply Val.countBorrowMut_eq_zero_of_containsBorrowMut_false
      cases hb : v_y.containsBorrowMut ℓ
      · rfl
      · exact False.elim (hfresh (Or.inl ⟨.var y, v_y, hy, Val.containsLoan_of_containsBorrowMut hb⟩))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro id' u hlook'
      by_cases hiy : id' = .var y
      · subst hiy
        rw [State.set_self] at hlook'; injection hlook' with hEq; subst hEq
        simp [Val.countBorrowMut, hvy_zero]
      · rw [State.set_ne _ _ hiy] at hlook'
        rw [Val.countBorrowMut_eq_zero_of_containsBorrowMut_false (hno_bm_mid id' u hlook')]
        omega
    · intro id₁ id₂ u₁ u₂ hne₁₂ hlook₁ hlook₂ hb₁
      by_cases hiy₁ : id₁ = .var y
      · subst hiy₁
        have hiy₂ : id₂ ≠ .var y := fun heq => hne₁₂ heq.symm
        rw [State.set_ne _ _ hiy₂] at hlook₂
        exact hno_bm_mid id₂ u₂ hlook₂
      · rw [State.set_ne _ _ hiy₁] at hlook₁
        rw [hno_bm_mid id₁ u₁ hlook₁] at hb₁
        cases hb₁
    · change Ω.absCountBorrowMut ℓ ≤ 1
      omega
    · change ¬ (_ ∧ 1 ≤ Ω.absCountBorrowMut ℓ)
      rw [habs_zero]
      intro ⟨_, hbad⟩
      omega

private theorem RewriteBorrowShr.wrapBorrowMutHole {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    {y x_p : Var} {h : Hole} {v_y₂ d : Val}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hy₂ : Ω₂ (.var y) = some v_y₂)
    (hd₂ : Ω₂.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (ℓ : Loan) (τ : Ty) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₁.wrapBorrowMutHole y h ℓ τ) (Ω₂.wrapBorrowMutHole y h ℓ τ) := by
  induction hrew generalizing v_y₂ with
  | refl => exact .refl _
  | @step Ω_b Ω_c h_b _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_yb, hy_b, _⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var y)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hy₂
    have hd_b : Ω_b.lookup h = some d :=
      State.lookup_eq_of_isPureLit_of_update hnotShr hupd_b hd₂ hpure
        (Or.inl ⟨Val.isAtomic_borrowShr ℓ₁, rfl⟩)
    have hdisj : h_b.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook_b hd_b hpure
        (Or.inl ⟨Val.isAtomic_borrowShr ℓ₀, rfl⟩)
    have hlook_b' : (Ω_b.wrapBorrowMutHole y h ℓ τ).lookup (h_b.wrapBorrowMut y) = some (.borrowShr ℓ₀) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj, hlook_b]
    have hupd_b' := State.update_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj hupd_b ℓ τ
    exact .step (ih hy_b hd_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)

private theorem RewriteBorrowShrRes.wrapBorrowMutHole {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    {y x_p : Var} {h : Hole} {v_y₂ d : Val}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hy₂ : Ω₂ (.var y) = some v_y₂)
    (hd₂ : Ω₂.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (ℓ : Loan) (τ : Ty) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₁.wrapBorrowMutHole y h ℓ τ) (Ω₂.wrapBorrowMutHole y h ℓ τ) := by
  induction hrew generalizing v_y₂ with
  | refl => exact .refl _
  | @stepShr Ω_b Ω_c h_b _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_yb, hy_b, _⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var y)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hy₂
    have hd_b : Ω_b.lookup h = some d :=
      State.lookup_eq_of_isPureLit_of_update hnotShr hupd_b hd₂ hpure
        (Or.inl ⟨Val.isAtomic_borrowShr ℓ₁, rfl⟩)
    have hdisj : h_b.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook_b hd_b hpure
        (Or.inl ⟨Val.isAtomic_borrowShr ℓ₀, rfl⟩)
    have hlook_b' : (Ω_b.wrapBorrowMutHole y h ℓ τ).lookup (h_b.wrapBorrowMut y) = some (.borrowShr ℓ₀) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj, hlook_b]
    have hupd_b' := State.update_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj hupd_b ℓ τ
    exact .stepShr (ih hy_b hd_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
  | @stepRes Ω_b Ω_c h_b _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_yb, hy_b, _⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var y)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id⟩ (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hy₂
    have hd_b : Ω_b.lookup h = some d :=
      State.lookup_eq_of_isPureLit_of_update hnotShr hupd_b hd₂ hpure
        (Or.inl ⟨Val.isAtomic_borrowRes ℓ₁, rfl⟩)
    have hdisj : h_b.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook_b hd_b hpure
        (Or.inl ⟨Val.isAtomic_borrowRes ℓ₀, rfl⟩)
    have hlook_b' : (Ω_b.wrapBorrowMutHole y h ℓ τ).lookup (h_b.wrapBorrowMut y) = some (.borrowRes ℓ₀) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj, hlook_b]
    have hupd_b' := State.update_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj hupd_b ℓ τ
    exact .stepRes (ih hy_b hd_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)

private theorem finish_wrap_borrowMutHole
    {Ω_a Ω_b : State} {y x_p : Var} {h : Hole} {v_r d : Val} {ℓ_r : Loan} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy_b : Ω_b (.var y) = some v_r)
    (hd_b : Ω_b.lookup h = some d)
    (hfresh_r : Ω_b.FreshLoan ℓ_r)
    (bound : Nat)
    (hstep : ∀ ℓ : Loan,
      Ω_a.FreshLoan ℓ → Ω_b.FreshLoan ℓ → bound ≤ ℓ →
      StateRel (Ω_a.wrapBorrowMutHole y h ℓ τ) (Ω_b.wrapBorrowMutHole y h ℓ τ)) :
    ∃ ℓ_l : Loan,
      Ω_a.FreshLoan ℓ_l ∧
      StateRel (Ω_a.wrapBorrowMutHole y h ℓ_l τ) (Ω_b.wrapBorrowMutHole y h ℓ_r τ) := by
  let ℓ : Nat := max Ω_a.maxLoanBound (max Ω_b.maxLoanBound (max (ℓ_r + 1) bound))
  have hmax₁ : Ω_a.maxLoanBound ≤ ℓ := Nat.le_max_left _ _
  have hmax_r1 : max Ω_b.maxLoanBound (max (ℓ_r + 1) bound) ≤ ℓ := Nat.le_max_right _ _
  have hmax₂ : Ω_b.maxLoanBound ≤ ℓ := Nat.le_trans (Nat.le_max_left _ _) hmax_r1
  have hmax_r2 : max (ℓ_r + 1) bound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmax_r1
  have hfresh_a : Ω_a.FreshLoan ℓ := State.freshLoan_of_maxLoanBound_le hmax₁
  have hfresh_b : Ω_b.FreshLoan ℓ := State.freshLoan_of_maxLoanBound_le hmax₂
  have hne_rl : ℓ_r ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hmax_r2)
  have hrel_step : StateRel (Ω_a.wrapBorrowMutHole y h ℓ τ) (Ω_b.wrapBorrowMutHole y h ℓ τ) :=
    hstep ℓ hfresh_a hfresh_b (Nat.le_trans (Nat.le_max_right _ _) hmax_r2)
  have hfresh_r_wrap : (Ω_b.wrapBorrowMutHole y h ℓ τ).FreshLoan ℓ_r :=
    hfresh_r.wrapBorrowMutHole_ne hne_rl y hroot τ
  have hvalid_wrap : (Ω_b.wrapBorrowMutHole y h ℓ τ).ValidSubstLoan ℓ :=
    State.ValidSubstLoan.wrapBorrowMutHole_self_of_freshLoan hne_yp hroot hy_b hd_b hfresh_b
  have hrel_subst : StateRel (Ω_b.wrapBorrowMutHole y h ℓ τ)
      ((Ω_b.wrapBorrowMutHole y h ℓ τ).substLoan ℓ_r ℓ) :=
    StateRel.substLoan hfresh_r_wrap hvalid_wrap
  rw [State.substLoan_wrapBorrowMutHole_self_of_freshLoan y hroot hfresh_b ℓ_r τ] at hrel_subst
  exact ⟨ℓ, hfresh_a, StateRel.trans hrel_step hrel_subst⟩

private theorem StateRel.wrap_var_borrowMutHole
    {Ω_a Ω_b : State} (hrel : StateRel Ω_a Ω_b)
    {y x_p : Var} {h : Hole} {v_r d : Val} {ℓ_r : Loan} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hy_b : Ω_b (.var y) = some v_r)
    (hvalid_r : v_r.canTakeMutBor = Bool.true)
    (hd_b : Ω_b.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hd_sz : d.sizeof = τ.sizeof)
    (hfresh_r : Ω_b.FreshLoan ℓ_r) :
    ∃ ℓ_l : Loan,
      Ω_a.FreshLoan ℓ_l ∧
      StateRel (Ω_a.wrapBorrowMutHole y h ℓ_l τ) (Ω_b.wrapBorrowMutHole y h ℓ_r τ) := by
  induction hrel generalizing v_r ℓ_r with
  | refl Ω =>
    exact ⟨ℓ_r, hfresh_r, StateRel.refl _⟩
  | @trans Ω_l Ω_mid Ω_r h₁ h₂ ih₁ ih₂ =>
    obtain ⟨v_mid, hy_mid, href_mid⟩ :=
      h₂.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hvalid_mid : v_mid.canTakeMutBor = Bool.true := href_mid.2.2.1 hvalid_r
    have hd_mid : Ω_mid.lookup h = some d := h₂.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    obtain ⟨ℓ_mid, hfresh_mid, hrel₂⟩ := ih₂ hy_b hvalid_r hd_b hfresh_r
    obtain ⟨ℓ_l, hfresh_l, hrel₁⟩ := ih₁ hy_mid hvalid_mid hd_mid hfresh_mid
    exact ⟨ℓ_l, hfresh_l, StateRel.trans hrel₁ hrel₂⟩
  | @toSymbolic Ω_l Ω_r h₀ u σ τ₀ hlook hplain hfreshSym hupd hsize hty huniq =>
    have hstep₀ := StateRel.toSymbolic hlook hplain hfreshSym hupd hsize hty huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr (State.lookup_of_update hupd) hd_b hpure
        (Or.inl ⟨Val.isAtomic_sym σ τ₀, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some u := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    exact StateRel.toSymbolic hlook' hplain (hfreshSym.wrapBorrowMutHole y hroot ℓ τ)
      hupd' hsize hty (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
  | @moveValue Ω_l Ω₁ h₀ u u₀ τ₀ hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon hsize =>
    have hstep₀ := StateRel.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon hsize
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hne_yu : Ident.var y ≠ .unnamed u₀ := fun heq => Ident.noConfusion heq
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    have hy₁ : Ω₁ (.var y) = some v_r := by
      rw [← State.set_ne Ω₁ u hne_yu, hy_b]
    have hd₁ : Ω₁.lookup h = some d := by
      rw [← State.lookup_set_ne_root Ω₁ u hne_hu, hd_b]
    have hlook₁ : Ω₁.lookup h₀ = some (.bot τ₀) := State.lookup_of_update hupd
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook₁ hd₁ hpure
        (Or.inl ⟨Val.isAtomic_bot, rfl⟩)
    have hne_y₀ : h₀.root ≠ .id (.var y) := by
      intro hr
      have hbad := State.canTakeMutBor_of_lookup_root_id hr hy₁ hvalid_r hlook₁
      simp [Val.canTakeMutBor] at hbad
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some u := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    have hfresh' : (Ω₁.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = none := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω₁ u₀, hfreshAnon]
    rw [State.wrapBorrowMutHole_set_unnamed y hroot ℓ τ Ω₁ u₀ u]
    exact StateRel.moveValue hlook' hnoOuter
      (by rw [Hole.wrapBorrowMut_of_root_ne hne_y₀, hnotInBor])
      (by rw [Hole.insideAbs_wrapBorrowMut, hnotInAbs])
      hupd' hfresh' hsize
  | @toAbs Ω_l u₀ u As hlook htoAbs hnodup hfresh =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = some u := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω_l u₀, hlook]
    rw [State.wrapBorrowMutHole_pushAbsList, State.wrapBorrowMutHole_erase_unnamed y hroot ℓ τ]
    exact StateRel.toAbs hlook' htoAbs hnodup (fun A hA => hfresh A hA)
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ hfresh_a _ _
    rw [State.wrapBorrowMutHole_pushAbs, State.wrapBorrowMutHole_removeAbs, State.wrapBorrowMutHole_removeAbs]
    refine StateRel.mergeAbs (by simpa using hA₀) (by simpa using hA₁) hne hmerge huniq₀ huniq₁
      hfreshAbs ?_ ?_
    · intro ℓ' h₁ h₂
      rw [← State.wrapBorrowMutHole_removeAbs, ← State.wrapBorrowMutHole_removeAbs]
      exact State.not_containsLoanShr_wrapBorrowMutHole (hnoDupShr ℓ' h₁ h₂) y hroot ℓ τ
    · intro ℓ' h₁ h₂
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ' h₁ h₂
      have hmem₀ : A₀ ∈ Ω_l.abs := List.mem_of_find?_eq_some hA₀
      have hne_l' : ℓ' ≠ ℓ := by
        intro heq; subst heq
        exact hfresh_a (Or.inr ⟨A₀, hmem₀, RegionAbs.containsLoan_of_containsLoanMut h₁⟩)
      rw [← State.wrapBorrowMutHole_removeAbs, ← State.wrapBorrowMutHole_removeAbs]
      exact ⟨hf.wrapBorrowMutHole_ne hne_l' y hroot τ, hc⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    rw [State.wrapBorrowMutHole_removeAbs]
    exact StateRel.clearAbs (by simpa using hA) hempty huniq
  | @freshMutLoan Ω_l Ω₁ h₀ u ℓ₀ τ₀ u₀ hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    have hstep₀ := StateRel.freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    have hd₁ : Ω₁.lookup h = some d := by
      rw [← State.lookup_set_ne_root Ω₁ (.borrowMut ℓ₀ u) hne_hu, hd_b]
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr (State.lookup_of_update hupd) hd₁ hpure
        (Or.inl ⟨Val.isAtomic_loanMut ℓ₀, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r (ℓ₀ + 1) ?_
    intro ℓ _ _ hbound
    have hne_l : ℓ₀ ≠ ℓ := Nat.ne_of_lt hbound
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some u := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    have hfresh' : (Ω₁.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = none := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω₁ u₀, hfreshAnon]
    rw [State.wrapBorrowMutHole_set_unnamed y hroot ℓ τ Ω₁ u₀ (.borrowMut ℓ₀ u)]
    exact StateRel.freshMutLoan hlook' (hfreshLoan.wrapBorrowMutHole_ne hne_l y hroot τ)
      hupd' hfresh' hsize
      (by rw [Hole.insideSharedValue_wrapBorrowMut, hnotInShr])
      (by rw [Hole.insideAbs_wrapBorrowMut, hnotInAbs])
  | @freshSharedLoan Ω_l Ω_r h₀ u ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq =>
    have hstep₀ := StateRel.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr (State.lookup_of_update hupd) hd_b hpure
        (Or.inr ⟨ℓ₀, u, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r (ℓ₀ + 1) ?_
    intro ℓ _ _ hbound
    have hne_l : ℓ₀ ≠ ℓ := Nat.ne_of_lt hbound
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some u := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    exact StateRel.freshSharedLoan hlook' (hfreshLoan.wrapBorrowMutHole_ne hne_l y hroot τ)
      hupd' hnotLoanShr (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
  | @reborrowMutBorrow Ω_l Ω₁ h₀ ℓ₀ ℓ₁ u τ₀ u₀ hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    have hstep₀ := StateRel.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    have hd₁ : Ω₁.lookup h = some d := by
      rw [← State.lookup_set_ne_root Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ₀)) hne_hu, hd_b]
    have hlook₁ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ u) := State.lookup_of_update hupd
    have hnot_hp : ¬ h.IsPrefixOf h₀ := by
      intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [State.lookup_append hd₁ vh] at hlook₁
      have hbad := Val.isPureLit_of_lookup hpure hlook₁
      simp [Val.isPureLit] at hbad
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r (ℓ₁ + 1) ?_
    intro ℓ _ _ hbound
    have hne_l : ℓ₁ ≠ ℓ := Nat.ne_of_lt hbound
    have hfresh' : (Ω₁.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = none := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω₁ u₀, hfreshAnon]
    rw [State.wrapBorrowMutHole_set_unnamed y hroot ℓ τ Ω₁ u₀ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ₀))]
    by_cases hp₀ : h₀.IsPrefixOf h
    · obtain ⟨u', hsize_u', hlook', hupd'⟩ :=
        State.reborrowMutBorrow_wrapBorrowMutHole_of_isPrefixOf
          hne_yp hroot hy_a hd_a hpure hd_sz hlook hupd hp₀
      have huniq' : h₀.UniqueAbsIn (Ω_l.wrapBorrowMutHole y h ℓ τ) := by
        unfold Hole.UniqueAbsIn at huniq ⊢
        rcases ha : h₀.absId? with _ | a <;> rw [ha] at huniq <;> exact huniq
      exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.wrapBorrowMutHole_ne hne_l y hroot τ)
        hupd' hfresh' (hsize_u'.trans hsize) huniq'
    · have hdisj : h₀.Disjoint h := ⟨hp₀, hnot_hp⟩
      have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some (.borrowMut ℓ₀ u) := by
        rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
      have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
      exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.wrapBorrowMutHole_ne hne_l y hroot τ)
        hupd' hfresh' hsize (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
  | @freshSharedBorrow Ω_l h₀ ℓ₀ u u₀ hlook hfreshAnon =>
    have hstep₀ := StateRel.freshSharedBorrow hlook hfreshAnon
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook hd_a hpure (Or.inr ⟨ℓ₀, u, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some (.loanShr ℓ₀ u) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hfresh' : (Ω_l.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = none := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω_l u₀, hfreshAnon]
    rw [State.wrapBorrowMutHole_set_unnamed y hroot ℓ τ Ω_l u₀ (.borrowShr ℓ₀)]
    exact StateRel.freshSharedBorrow hlook' hfresh'
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ u v_keep v_fresh absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq =>
    have hstep₀ := StateRel.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hy₂ : Ω₂ (.var y) = some v_r := hy_b
    have hd₂ : Ω₂.lookup h = some d := State.lookup_eq_of_root_id hroot hd_b rfl
    have hdisj : h_loan.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook hd_a hpure (Or.inr ⟨ℓ₀, u, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r
        (max (ℓ₀ + 1) (max (ℓ₁ + 1) u.maxLoanBound)) ?_
    intro ℓ _ _ hbound
    have hne_l₀ : ℓ₀ ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hbound)
    have hmax₁ : max (ℓ₁ + 1) u.maxLoanBound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hbound
    have hne_l₁ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hmax₁)
    have hu_max : u.maxLoanBound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmax₁
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h_loan.wrapBorrowMut y) =
        some (.loanShr ℓ₀ u) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    rw [State.wrapBorrowMutHole_pushAbs]
    refine StateRel.reborrowSharedLoan hlook'
      (hpart.mono_freshSym (fun _ hf => hf.wrapBorrowMutHole y hroot ℓ τ))
      (hfreshLoan.wrapBorrowMutHole_ne hne_l₁ y hroot τ)
      hfreshAbs
      hupd'
      (State.not_containsLoanShr_wrapBorrowMutHole hnoLoanShr y hroot ℓ τ)
      (hrew.wrapBorrowMutHole hne_yp hroot hnotShr hy₂ hd₂ hpure ℓ τ)
      ?_ hnodupInner ?_
      (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
    · rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor'
        have hnoBor₂ : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
          fun hc => hnoBor' (State.containsBorrowShrRes_wrapBorrowMutHole_of_contains
            hne_yp hroot hy₂ hd₂ hpure hc)
        exact (hfn hnoBor₂).wrapBorrowMutHole_ne hne_l₀ y hroot τ
    · intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_w := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd_c ℓ τ
      rw [hupd_c_w] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      have hne_l' : ℓ' ≠ ℓ := by
        intro heq; subst heq
        have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hmem')
        rw [Val.containsLoan_false_of_maxLoanBound_le hu_max] at hc
        cases hc
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_wrapBorrowMutHole h₁ y hroot ℓ τ,
        State.not_containsLoanMut_wrapBorrowMutHole_ne h₂ hne_l' y hroot τ,
        State.not_containsBorrowMut_wrapBorrowMutHole_ne h₃ hne_l' y hroot τ⟩
  | @absEndSharedLoan Ω_l Ω_r h₀ ℓ₀ u hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hstep₀ := StateRel.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hne_root : h₀.root ≠ h.root := by
      intro heq
      rw [hroot] at heq
      rw [Hole.insideAbs_eq_false_of_root_id heq] at hinAbs
      cases hinAbs
    have hdisj : h₀.Disjoint h := Hole.disjoint_of_root_ne_priv hne_root
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r (ℓ₀ + 1) ?_
    intro ℓ _ _ hbound
    have hne_l : ℓ₀ ≠ ℓ := Nat.ne_of_lt hbound
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some (.loanShr ℓ₀ u) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    exact StateRel.absEndSharedLoan
      (by rw [Hole.insideAbs_wrapBorrowMut, hinAbs])
      hlook'
      (State.not_containsBorrowShrRes_wrapBorrowMutHole hnoBor y hroot ℓ τ)
      hupd'
      (hfreshLoan.wrapBorrowMutHole_ne hne_l y hroot τ)
      (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ₀ pre suf hA hvals hloan huniq =>
    have hstep₀ := StateRel.absEndDupSharedBorrow hA hvals hloan huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    obtain ⟨h_l, w_l, hlook_l⟩ := hloan
    have hdisj : h_l.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook_l hd_a hpure (Or.inr ⟨ℓ₀, w_l, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook_l' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h_l.wrapBorrowMut y) = some (.loanShr ℓ₀ w_l) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook_l]
    rw [State.wrapBorrowMutHole_updateAbsVals]
    exact StateRel.absEndDupSharedBorrow (by simpa using hA) hvals ⟨_, w_l, hlook_l'⟩ huniq
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ u v_keep v_fresh absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq =>
    have hstep₀ := StateRel.reborrowSharedBorrow (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd hrew
      hnodupInner huniqInner huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hy₂ : Ω₂ (.var y) = some v_r := hy_b
    have hd₂ : Ω₂.lookup h = some d := State.lookup_eq_of_root_id hroot hd_b rfl
    have hdisj : h_loan.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hloan hd_a hpure (Or.inr ⟨ℓ₀, u, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r
        (max (ℓ₁ + 1) u.maxLoanBound) ?_
    intro ℓ _ _ hbound
    have hne_l₁ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hbound)
    have hu_max : u.maxLoanBound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hbound
    have hloan' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h_loan.wrapBorrowMut y) =
        some (.loanShr ℓ₀ u) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hloan]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    rw [State.wrapBorrowMutHole_pushAbs]
    refine StateRel.reborrowSharedBorrow hloan'
      (hpart.mono_freshSym (fun _ hf => hf.wrapBorrowMutHole y hroot ℓ τ))
      (hfreshLoan.wrapBorrowMutHole_ne hne_l₁ y hroot τ)
      hfreshAbs
      hupd'
      (hrew.wrapBorrowMutHole hne_yp hroot hnotShr hy₂ hd₂ hpure ℓ τ)
      hnodupInner ?_
      (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    have hupd_c_w := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd_c ℓ τ
    rw [hupd_c_w] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    have hne_l' : ℓ' ≠ ℓ := by
      intro heq; subst heq
      have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hmem')
      rw [Val.containsLoan_false_of_maxLoanBound_le hu_max] at hc
      cases hc
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_wrapBorrowMutHole h₁ y hroot ℓ τ,
      State.not_containsLoanMut_wrapBorrowMutHole_ne h₂ hne_l' y hroot τ,
      State.not_containsBorrowMut_wrapBorrowMutHole_ne h₃ hne_l' y hroot τ⟩
  | @splitSharedLoan Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ u hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    have hstep₀ := StateRel.splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hdisj : h_loan.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook hd_a hpure (Or.inr ⟨ℓ₀, u, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r
        (max (ℓ₀ + 1) (ℓ₁ + 1)) ?_
    intro ℓ _ _ hbound
    have hne_l₀ : ℓ₀ ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hbound)
    have hne_l₁ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_right _ _) hbound)
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h_loan.wrapBorrowMut y) =
        some (.loanShr ℓ₀ u) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    refine StateRel.splitSharedLoan
      (by rw [Hole.insideSharedValue_wrapBorrowMut, hinShr])
      hlook'
      (hfreshLoan.wrapBorrowMutHole_ne hne_l₁ y hroot τ)
      hupd' hnoInner ?_
      (hrew.wrapBorrowMutHole hne_yp hroot hnotShr hy_b hd_b hpure ℓ τ)
      (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
    intro Ω_c' hupd_c'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
    have hupd_c_w := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd_c ℓ τ
    rw [hupd_c_w] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := hnoOuter Ω_c hupd_c
    exact ⟨State.not_containsLoanShr_wrapBorrowMutHole h₁ y hroot ℓ τ,
      State.not_containsLoanMut_wrapBorrowMutHole_ne h₂ hne_l₀ y hroot τ,
      State.not_containsBorrowMut_wrapBorrowMutHole_ne h₃ hne_l₀ y hroot τ⟩
  | @absClearValue Ω_l A u pre suf hA hplain hvals huniq =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    rw [State.wrapBorrowMutHole_updateAbsVals]
    exact StateRel.absClearValue (by simpa using hA) hplain hvals huniq
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    rw [State.wrapBorrowMutHole_updateAbsVals]
    exact StateRel.absDeconstructPair (by simpa using hA) hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum Ω_l A w u τ₀ pre suf hA hw hvals hplain huniq =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    rw [State.wrapBorrowMutHole_updateAbsVals]
    exact StateRel.absDeconstructSum (by simpa using hA) hw hvals hplain huniq
  | @anonValue Ω_l u₀ u hfreshAnon hclear =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hfresh' : (Ω_l.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = none := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω_l u₀, hfreshAnon]
    rw [State.wrapBorrowMutHole_set_unnamed y hroot ℓ τ Ω_l u₀ u]
    exact StateRel.anonValue hfresh' hclear
  | @absPerm Ω_l A vals' hA hperm huniq =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    rw [State.wrapBorrowMutHole_updateAbsVals]
    exact StateRel.absPerm (by simpa using hA) hperm huniq
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    have hstep₀ := StateRel.substLoan hfresh hvalid
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r
        (max (ℓ_new + 1) (ℓ_old + 1)) ?_
    intro ℓ _ _ hbound
    have hne_new : ℓ_new ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hbound)
    have hne_old : ℓ_old ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_right _ _) hbound)
    rw [State.wrapBorrowMutHole_substLoan_ne y hroot hne_old.symm τ Ω_l]
    exact StateRel.substLoan
      (hfresh.wrapBorrowMutHole_ne hne_new y hroot τ)
      (hvalid.wrapBorrowMutHole_ne hne_yp hroot hy_a hd_a hpure hne_old)

theorem mutBorrow_preserves_holds
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole} {v_l v_r : Val} {ℓ_r : Loan} {τ : Ty}
    (hrel : StateRel Ω_l Ω_r)
    (_hres_l : ResolvePlace Ω_l .mut p h)
    (hres_r : ResolvePlace Ω_r .mut p h)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (_hvalid_l : v_l.canTakeMutBor = Bool.true)
    (hvalid_r : v_r.canTakeMutBor = Bool.true)
    (hfresh_r : Ω_r.FreshLoan ℓ_r)
    (hupd_r : Ω_r.update h (.loanMut ℓ_r τ) = some Ω'_r)
    (_hsz_l : v_l.sizeof = τ.sizeof)
    (hsz_r : v_r.sizeof = τ.sizeof) :
    ∃ ℓ_l Ω'_l,
      Ω_l.FreshLoan ℓ_l ∧
      Ω_l.update h (.loanMut ℓ_l τ) = some Ω'_l ∧
      ValStateRel (.borrowMut ℓ_l v_l) Ω'_l (.borrowMut ℓ_r v_r) Ω'_r := by
  have hk : (Cap.mut : Cap) ≠ .imm := by decide
  obtain ⟨hroot, hnotAbs, hnotShr, _, _⟩ := ResolvePlace.root_and_flags_of_ne_imm hres_r hk
  let d := τ.dummyVal
  have hpure : d.isPureLit = Bool.true := Ty.isPureLit_dummyVal τ
  have hd_sz : d.sizeof = τ.sizeof := Ty.sizeof_dummyVal τ
  obtain ⟨y, hne_yp, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r p.rootVar
  have hne_hy : h.root ≠ .id (.var y) := by
    rw [hroot]; intro heq; exact hne_yp (Ident.var.inj (HoleRoot.id.inj heq)).symm
  -- Step 1: set `.var y` to `d` and swap `y` with `h` across `StateRel`
  have hrel_set_d : StateRel (Ω_l.set (.var y) d) (Ω_r.set (.var y) d) :=
    hrel.set_var_of_isAnonClearable hy_l (Val.isAnonClearable_of_isPureLit hpure)
  obtain ⟨Ω_d_l, hupd_d_l, hlook_d_l⟩ :=
    State.update_lookup_self_of_not_insideAbs hnotAbs hlook_l d
  obtain ⟨Ω_d_r, hupd_d_r, hlook_d_r⟩ :=
    State.update_lookup_self_of_not_insideAbs hnotAbs hlook_r d
  have hy_set_l : (Ω_l.set (.var y) d) (.var y) = some d := State.set_self Ω_l (.var y) d
  have hy_set_r : (Ω_r.set (.var y) d) (.var y) = some d := State.set_self Ω_r (.var y) d
  have hp_set_l : (Ω_l.set (.var y) d).lookup h = some v_l := by
    rw [State.lookup_set_ne_root Ω_l d hne_hy, hlook_l]
  have hp_set_r : (Ω_r.set (.var y) d).lookup h = some v_r := by
    rw [State.lookup_set_ne_root Ω_r d hne_hy, hlook_r]
  have hupd_set_l : (Ω_l.set (.var y) d).update h d = some (Ω_d_l.set (.var y) d) := by
    rw [State.update_set_ne_root Ω_l d d hne_hy, hupd_d_l]; rfl
  have hupd_set_r : (Ω_r.set (.var y) d).update h d = some (Ω_d_r.set (.var y) d) := by
    rw [State.update_set_ne_root Ω_r d d hne_hy, hupd_d_r]; rfl
  have hswap_eq_l : (Ω_l.set (.var y) d).swapVarHole y h = Ω_d_l.set (.var y) v_l := by
    rw [State.swapVarHole_eq_of_update hroot hy_set_l hp_set_l hupd_set_l, State.set_set_self]
  have hswap_eq_r : (Ω_r.set (.var y) d).swapVarHole y h = Ω_d_r.set (.var y) v_r := by
    rw [State.swapVarHole_eq_of_update hroot hy_set_r hp_set_r hupd_set_r, State.set_set_self]
  have hrel_y : StateRel (Ω_d_l.set (.var y) v_l) (Ω_d_r.set (.var y) v_r) := by
    have hs := hrel_set_d.swapVarHole hne_yp hroot hnotShr
      (Or.inr (Val.canBeRval_of_isPureLit hpure)) hy_set_r hp_set_r (hd_sz.trans hsz_r.symm)
    rwa [hswap_eq_l, hswap_eq_r] at hs
  have hfresh_y_r : (Ω_d_r.set (.var y) v_r).FreshLoan ℓ_r := by
    have hf_set := State.FreshLoan.set_of_false hfresh_r (.var y)
      (Val.containsLoan_false_of_isPureLit hpure ℓ_r)
    have hf_sw := hf_set.swapVarHole y hroot
    rwa [hswap_eq_r] at hf_sw
  -- Step 2: replace `d` at `h` with `.loanMut` and wrap `.var y` in `.borrowMut` across `StateRel`
  have hy_dl_y : (Ω_d_l.set (.var y) v_l) (.var y) = some v_l := State.set_self Ω_d_l (.var y) v_l
  have hy_dr_y : (Ω_d_r.set (.var y) v_r) (.var y) = some v_r := State.set_self Ω_d_r (.var y) v_r
  have hd_dl : (Ω_d_l.set (.var y) v_l).lookup h = some d := by
    rw [State.lookup_set_ne_root Ω_d_l v_l hne_hy, hlook_d_l]
  have hd_dr : (Ω_d_r.set (.var y) v_r).lookup h = some d := by
    rw [State.lookup_set_ne_root Ω_d_r v_r hne_hy, hlook_d_r]
  obtain ⟨ℓ_l, hfresh_y_l, hrel_wrap⟩ :=
    hrel_y.wrap_var_borrowMutHole hne_yp hroot hnotShr hy_dr_y hvalid_r hd_dr hpure hd_sz hfresh_y_r
  -- Recover `Ω_l.FreshLoan ℓ_l` by swapping `y` and `h` back in `Ω_d_l.set (.var y) v_l`
  have hfresh_l : Ω_l.FreshLoan ℓ_l := by
    have hupd_back_l : (Ω_d_l.set (.var y) v_l).update h v_l = some (Ω_l.set (.var y) v_l) := by
      rw [State.update_set_ne_root Ω_d_l v_l v_l hne_hy, State.update_idem hupd_d_l v_l,
          State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l]
      rfl
    have hswap_back_l : (Ω_d_l.set (.var y) v_l).swapVarHole y h = Ω_l.set (.var y) d := by
      rw [State.swapVarHole_eq_of_update hroot hy_dl_y hd_dl hupd_back_l, State.set_set_self]
    have hf_back := hfresh_y_l.swapVarHole y hroot
    rw [hswap_back_l] at hf_back
    rintro (⟨id', u, hid', hu⟩ | ⟨A, hA, hAl⟩)
    · have hne_id : id' ≠ .var y := by
        intro heq; subst heq; rw [hy_l] at hid'; cases hid'
      exact hf_back (Or.inl ⟨id', u, by rw [State.set_ne _ _ hne_id, hid'], hu⟩)
    · exact hf_back (Or.inr ⟨A, hA, hAl⟩)
  -- Simplify `wrapBorrowMutHole` on both sides and conclude `ValStateRel`
  obtain ⟨Ω'_l, hupd_l, _⟩ :=
    State.update_lookup_self_of_not_insideAbs hnotAbs hlook_l (.loanMut ℓ_l τ)
  have hupd_wrap_l : (Ω_d_l.set (.var y) v_l).update h (.loanMut ℓ_l τ) = some (Ω'_l.set (.var y) v_l) := by
    rw [State.update_set_ne_root Ω_d_l v_l (.loanMut ℓ_l τ) hne_hy,
        State.update_idem hupd_d_l (.loanMut ℓ_l τ), hupd_l]
    rfl
  have hupd_wrap_r : (Ω_d_r.set (.var y) v_r).update h (.loanMut ℓ_r τ) = some (Ω'_r.set (.var y) v_r) := by
    rw [State.update_set_ne_root Ω_d_r v_r (.loanMut ℓ_r τ) hne_hy,
        State.update_idem hupd_d_r (.loanMut ℓ_r τ), hupd_r]
    rfl
  rw [State.wrapBorrowMutHole_eq_of_update hroot hy_dl_y hupd_wrap_l, State.set_set_self,
      State.wrapBorrowMutHole_eq_of_update hroot hy_dr_y hupd_wrap_r, State.set_set_self] at hrel_wrap
  have hy'_l : Ω'_l (.var y) = none := by
    rw [State.update_apply_ne_root hupd_l hne_hy, hy_l]
  have hy'_r : Ω'_r (.var y) = none := by
    rw [State.update_apply_ne_root hupd_r hne_hy, hy_r]
  exact ⟨ℓ_l, Ω'_l, hfresh_l, hupd_l, ValStateRel.of_set_fresh_var hy'_l hy'_r hrel_wrap⟩

/-! ### Part 4A: Milestone A-2 Shared Invariants (`AllUniqueAbs`, `NoMixedLoans`) and Loan Helpers -/

private def State.AllUniqueAbs (Ω : State) : Prop :=
  (Ω.abs.map RegionAbs.absId).Nodup

private theorem State.AllUniqueAbs.of_abs_nil {Ω : State} (h : Ω.abs = []) : Ω.AllUniqueAbs := by
  simp [State.AllUniqueAbs, h]

private theorem State.AllUniqueAbs.of_isConcrete {Ω : State} (h : Ω.isConcrete) : Ω.AllUniqueAbs :=
  State.AllUniqueAbs.of_abs_nil h.1

private theorem State.AllUniqueAbs.uniqueAbsAt {Ω : State} (h : Ω.AllUniqueAbs) (a : AbsId) :
    Ω.UniqueAbsAt a := by
  unfold State.UniqueAbsAt
  unfold State.AllUniqueAbs at h
  generalize Ω.abs = As at h ⊢
  induction As with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases h with ⟨hnot, hBs⟩
    simp only [List.countP_cons]
    by_cases hEq : (B.absId == a) = Bool.true
    · have ha : B.absId = a := eq_of_beq hEq
      have hzero : Bs.countP (fun C => C.absId == a) = 0 := by
        rw [List.countP_eq_zero]
        intro C hC
        simp only [beq_iff_eq]
        intro hCa
        exact hnot ⟨C, hC, hCa.trans ha.symm⟩
      simp [hEq, hzero]
    · simp only [Bool.not_eq_true] at hEq
      simpa [hEq] using ih hBs

private theorem State.AllUniqueAbs.uniqueAbsIn {Ω : State} (h : Ω.AllUniqueAbs) (h₀ : Hole) :
    h₀.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h₀.absId? with
  | none => trivial
  | some a => exact h.uniqueAbsAt a

private theorem State.abs_map_absId_updateAbsVals (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp only [State.updateAbsVals]
  generalize Ω.abs = As
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    cases hB : B.absId == absId <;>
      simp only [List.map_cons, hB, Bool.false_eq_true, ↓reduceIte, ih]

private theorem State.abs_map_absId_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd
    subst hupd
    exact State.abs_map_absId_updateAbsVals Ω absId _
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem RewriteBorrowShr.abs_map_absId_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  induction hrew with
  | refl => rfl
  | step _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih

private theorem RewriteBorrowShrRes.abs_map_absId_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  induction hrew with
  | refl => rfl
  | stepShr _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih
  | stepRes _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih

private theorem State.AllUniqueAbs.pushAbsList {Ω : State} {As : List RegionAbs}
    (h : Ω.AllUniqueAbs)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, Ω.FreshAbsId A.absId) :
    (Ω.pushAbsList As).AllUniqueAbs := by
  unfold State.AllUniqueAbs at h ⊢
  simp only [State.pushAbsList, List.map_append, List.nodup_append]
  refine ⟨h, hnodup, ?_⟩
  intro a ha b hb hEq
  subst hEq
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
  obtain ⟨A, hA, hA_eq⟩ := List.mem_map.mp hb
  exact hfresh A hA ⟨B, hB, hA_eq.symm⟩

private theorem State.AllUniqueAbs.pushAbs {Ω : State} {A : RegionAbs}
    (h : Ω.AllUniqueAbs) (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).AllUniqueAbs :=
  h.pushAbsList (As := [A]) (by simp) (by intro B hB; simp at hB; subst hB; exact hfresh)

private theorem State.AllUniqueAbs.removeAbs {Ω : State} (h : Ω.AllUniqueAbs) (a : AbsId) :
    (Ω.removeAbs a).AllUniqueAbs := by
  unfold State.AllUniqueAbs at h ⊢
  simp only [State.removeAbs]
  generalize Ω.abs = As at h ⊢
  induction As with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases h with ⟨hnot, hBs⟩
    simp only [List.filter_cons]
    cases hne : B.absId != a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hBs
    · simp only [↓reduceIte, List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih hBs⟩
      rintro ⟨C, hC, hCB⟩
      exact hnot ⟨C, (List.mem_filter.mp hC).1, hCB⟩

private theorem State.FreshAbsId.of_abs_map_eq {Ω₁ Ω₂ : State} {a : AbsId}
    (heq : Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId)
    (hf : Ω₁.FreshAbsId a) : Ω₂.FreshAbsId a := by
  rintro ⟨B, hB, rfl⟩
  have hmem : B.absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨B, hB, rfl⟩
  rw [heq] at hmem
  obtain ⟨C, hC, hEq⟩ := List.mem_map.mp hmem
  exact hf ⟨C, hC, hEq⟩

private theorem StateRel.preserves_allUniqueAbs {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (h : Ω_l.AllUniqueAbs) :
    Ω_r.AllUniqueAbs := by
  induction hrel with
  | refl => exact h
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | toSymbolic _ _ _ hupd _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | moveValue _ _ _ _ hupd _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | @toAbs Ω₀ u _ _ _ _ hnodup hfresh =>
    exact (show (Ω₀.erase (.unnamed u)).AllUniqueAbs from h).pushAbsList hnodup (fun A hA => hfresh A hA)
  | mergeAbs _ _ _ _ _ _ hfreshAbs _ _ =>
    exact ((h.removeAbs _).removeAbs _).pushAbs hfreshAbs
  | clearAbs _ _ _ =>
    exact h.removeAbs _
  | freshMutLoan _ _ hupd _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | freshSharedLoan _ _ hupd _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | reborrowMutBorrow _ _ hupd _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | freshSharedBorrow _ _ =>
    exact h
  | @reborrowSharedLoan _ _ Ω₂ _ _ _ _ _ _ _ _ _ _ _ hfreshAbs hupd _ hrew _ _ _ _ =>
    have heq : _ = _ := (hrew.abs_map_absId_eq).trans (State.abs_map_absId_update hupd)
    have h₂ : Ω₂.AllUniqueAbs := by unfold State.AllUniqueAbs at h ⊢; rwa [heq]
    exact h₂.pushAbs (State.FreshAbsId.of_abs_map_eq heq hfreshAbs)
  | absEndSharedLoan _ _ _ hupd _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | absEndDupSharedBorrow _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | @reborrowSharedBorrow _ _ Ω₂ _ _ _ _ _ _ _ _ _ _ _ hfreshAbs hupd hrew _ _ _ =>
    have heq : _ = _ := (hrew.abs_map_absId_eq).trans (State.abs_map_absId_update hupd)
    have h₂ : Ω₂.AllUniqueAbs := by unfold State.AllUniqueAbs at h ⊢; rwa [heq]
    exact h₂.pushAbs (State.FreshAbsId.of_abs_map_eq heq hfreshAbs)
  | splitSharedLoan _ _ _ hupd _ _ hrew _ =>
    have heq : _ = _ := (hrew.abs_map_absId_eq).trans (State.abs_map_absId_update hupd)
    unfold State.AllUniqueAbs at h ⊢; rwa [heq]
  | absClearValue _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | absDeconstructPair _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | absDeconstructSum _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | anonValue _ _ =>
    exact h
  | absPerm _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | @substLoan Ω₀ ℓ_new ℓ_old _ _ =>
    unfold State.AllUniqueAbs at h ⊢
    have heq : (Ω₀.substLoan ℓ_new ℓ_old).abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
      simp only [State.substLoan, List.map_map]
      congr 1
    rwa [heq]

/-! #### `State.NoMixedLoans` Preservation Across `StateRel` -/

private def State.AnyValTree (f : Val → Nat) (Ω : State) : Prop :=
  (∃ id u, Ω id = some u ∧ 1 ≤ u.treeSum f) ∨
  (∃ A ∈ Ω.abs, ∃ u ∈ A.vals, 1 ≤ u.treeSum f)

private def fLoanShr (ℓ : Loan) : Val → Nat
  | .loanShr ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

private def fLoanMut (ℓ : Loan) : Val → Nat
  | .loanMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

private def fBorMut (ℓ : Loan) : Val → Nat
  | .borrowMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

private theorem State.containsLoanShr_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsLoanShr ℓ ↔ Ω.AnyValTree (fLoanShr ℓ) := by
  simp only [State.containsLoanShr, State.AnyValTree, RegionAbs.containsLoanShr, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mpr hc⟩

private theorem State.containsLoanMut_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsLoanMut ℓ ↔ Ω.AnyValTree (fLoanMut ℓ) := by
  simp only [State.containsLoanMut, State.AnyValTree, RegionAbs.containsLoanMut, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mpr hc⟩

private theorem State.containsBorrowMut_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsBorrowMut ℓ ↔ Ω.AnyValTree (fBorMut ℓ) := by
  simp only [State.containsBorrowMut, State.AnyValTree, RegionAbs.containsBorrowMut, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq] at hu
      exact Or.inl ⟨id, u, hid, hu⟩
    · rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq] at hc
      exact Or.inr ⟨A, hA, u, hu, hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · refine Or.inl ⟨id, u, hid, ?_⟩
      rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq]; exact hu
    · refine Or.inr ⟨A, hA, u, hu, ?_⟩
      rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq]; exact hc

private theorem State.AnyValTree.of_lookup {f : Val → Nat} {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (hpos : 1 ≤ u.treeSum f) :
    Ω.AnyValTree f := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hpos⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hlook
    | some A =>
      simp only [hf] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hlook, hpos⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hm; cases hlook
      exact ih hm (by simp only [Val.treeSum]; omega)

private theorem State.AnyValTree.of_update {f : Val → Nat} {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω')
    (hany : Ω'.AnyValTree f) :
    Ω.AnyValTree f ∨ 1 ≤ w.treeSum f := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hany with ⟨id', u, hid', hpos⟩ | hA
    · by_cases heq : id' = i
      · subst heq; rw [State.set_self] at hid'; cases hid'; exact Or.inr hpos
      · rw [State.set_ne _ _ heq] at hid'; exact Or.inl (Or.inl ⟨id', u, hid', hpos⟩)
    · exact Or.inl (Or.inr hA)
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A₀ =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
      · exact Or.inl (Or.inl hE)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == absId
        · simp only [hEq, ↓reduceIte] at hu
          rcases List.mem_or_eq_of_mem_set hu with hmem₀ | rfl
          · exact Or.inl (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfind, u, hmem₀, hpos⟩)
          · exact Or.inr hpos
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hu
          exact Or.inl (Or.inr ⟨B, hB, u, hu, hpos⟩)
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hpair
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ w.treeSum f ∨ 1 ≤ v₁.treeSum f by omega) with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (State.AnyValTree.of_lookup hpair (by simp only [Val.treeSum]; omega))
    · rename_i v₀ v₁ hpair
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ v₀.treeSum f ∨ 1 ≤ w.treeSum f by omega) with hv₀ | hw
        · exact Or.inl (State.AnyValTree.of_lookup hpair (by simp only [Val.treeSum]; omega))
        · exact Or.inr hw
    · rename_i v₀ τ₁ hleft
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · exact Or.inr (by simpa [Val.treeSum] using hpos)
    · rename_i v₀ τ₀ hright
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · exact Or.inr (by simpa [Val.treeSum] using hpos)
    · rename_i ℓ' v₀ hbor
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ f (.borrowMut ℓ' .unit) ∨ 1 ≤ w.treeSum f by omega) with hb | hw
        · exact Or.inl (State.AnyValTree.of_lookup hbor (by simp only [Val.treeSum]; omega))
        · exact Or.inr hw
    · rename_i ℓ' v₀ hloan
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ f (.loanShr ℓ' .unit) ∨ 1 ≤ w.treeSum f by omega) with hl | hw
        · exact Or.inl (State.AnyValTree.of_lookup hloan (by simp only [Val.treeSum]; omega))
        · exact Or.inr hw

private theorem RewriteBorrowShr.anyValTree_imp {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf : ∀ ℓ, f (.borrowShr ℓ) = 0)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₂.AnyValTree f) : Ω₁.AnyValTree f := by
  induction hrew with
  | refl => exact hany
  | step _ _ hupd _ ih =>
    rcases State.AnyValTree.of_update hupd hany with h₁ | hpos
    · exact ih h₁
    · simp [Val.treeSum, hf] at hpos

private theorem RewriteBorrowShrRes.anyValTree_imp {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf_s : ∀ ℓ, f (.borrowShr ℓ) = 0)
    (hf_r : ∀ ℓ, f (.borrowRes ℓ) = 0)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₂.AnyValTree f) : Ω₁.AnyValTree f := by
  induction hrew with
  | refl => exact hany
  | stepShr _ _ hupd _ ih =>
    rcases State.AnyValTree.of_update hupd hany with h₁ | hpos
    · exact ih h₁
    · simp [Val.treeSum, hf_s] at hpos
  | stepRes _ _ hupd _ ih =>
    rcases State.AnyValTree.of_update hupd hany with h₁ | hpos
    · exact ih h₁
    · simp [Val.treeSum, hf_r] at hpos

private theorem ToAbs.treeSum_pos_imp {f : Val → Nat} {v : Val} {As : List RegionAbs}
    (hign : ∀ τ, f (.ignored τ) = 0)
    (hto : ToAbs v As) {A : RegionAbs} {u : Val}
    (hA : A ∈ As) (hu : u ∈ A.vals) (hpos : 1 ≤ u.treeSum f) :
    1 ≤ v.treeSum f := by
  induction hto generalizing A u with
  | empty _ => nomatch hA
  | plain _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu; subst hu; exact hpos
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.treeSum] using ih hA hu hpos
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hl | hr
    · have := ihl hl hu hpos; simp only [Val.treeSum]; omega
    · have := ihr hr hu hpos; simp only [Val.treeSum]; omega
  | sharedBorrow _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu; subst hu; exact hpos
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_cons, List.mem_flatMap] at hu
    rcases hu with rfl | ⟨A_in, hA_in, hu_in⟩
    · simp only [Val.treeSum, hign] at hpos ⊢; omega
    · have := ih hA_in hu_in hpos; simp only [Val.treeSum]; omega

private theorem SharedReborrowVal.treeSum_pos_imp {f : Val → Nat} {Ω : State} {v v_k v_f : Val}
    (hsym : ∀ σ τ, f (.sym σ τ) = 0)
    (hpart : SharedReborrowVal Ω v v_k v_f)
    (hpos : 1 ≤ v_k.treeSum f ∨ 1 ≤ v_f.treeSum f) :
    1 ≤ v.treeSum f := by
  induction hpart with
  | lit _ | borrowShr _ => rcases hpos with h | h <;> exact h
  | sym _ _ _ _ =>
    rcases hpos with hk | hf
    · exact hk
    · simp [Val.treeSum, hsym] at hf
  | left _ _ ih | right _ _ ih =>
    simp only [Val.treeSum] at hpos ⊢; exact ih hpos
  | @pair v₀ vk₀ vf₀ v₁ vk₁ vf₁ _ _ _ ih₁ ih₂ =>
    simp only [Val.treeSum] at hpos ⊢
    rcases (show (1 ≤ vk₀.treeSum f ∨ 1 ≤ vf₀.treeSum f) ∨ (1 ≤ vk₁.treeSum f ∨ 1 ≤ vf₁.treeSum f) by omega) with h₁ | h₂
    · have := ih₁ h₁; omega
    · have := ih₂ h₂; omega
  | @loanShr_keep ℓ' w wk wf _ ih =>
    simp only [Val.treeSum] at hpos ⊢
    rcases hpos with hk | hf
    · rcases (show 1 ≤ f (.loanShr ℓ' .unit) ∨ 1 ≤ wk.treeSum f by omega) with h₀ | h₁
      · omega
      · have := ih (Or.inl h₁); omega
    · have := ih (Or.inr hf); omega
  | @loanShr_fresh ℓ' w wk wf _ ih =>
    simp only [Val.treeSum] at hpos ⊢
    rcases hpos with hk | hf
    · have := ih (Or.inl hk); omega
    · rcases (show 1 ≤ f (.loanShr ℓ' .unit) ∨ 1 ≤ wf.treeSum f by omega) with h₀ | h₁
      · omega
      · have := ih (Or.inr h₁); omega

private theorem Val.treeSum_zero_of_hasNoLoansOrBorrows {f : Val → Nat}
    (h0 : (∀ l, f (.lit l) = 0) ∧ (∀ τ, f (.bot τ) = 0) ∧
      (∀ σ τ, f (.sym σ τ) = 0) ∧ (∀ τ, f (.ignored τ) = 0))
    {v : Val} (hv : v.hasNoLoansOrBorrows = Bool.true) :
    v.treeSum f = 0 := by
  induction v with
  | lit l => exact h0.1 l
  | bot τ => exact h0.2.1 τ
  | sym σ τ => exact h0.2.2.1 σ τ
  | ignored τ => exact h0.2.2.2 τ
  | left v _ ih | right v _ ih =>
    simp [Val.hasNoLoansOrBorrows] at hv; simpa [Val.treeSum] using ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.hasNoLoansOrBorrows] at hv; simp [Val.treeSum, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoLoansOrBorrows] at hv

private theorem State.AnyValTree.of_updateAbsVals {f : Val → Nat} {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (hsub : ∀ u ∈ vals', 1 ≤ u.treeSum f → ∃ w ∈ A.vals, 1 ≤ w.treeSum f)
    (hany : (Ω.updateAbsVals A.absId vals').AnyValTree f) :
    Ω.AnyValTree f := by
  rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
  · exact Or.inl hE
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · simp only [hEq, ↓reduceIte] at hu
      obtain ⟨w, hw, hw_pos⟩ := hsub u hu hpos
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA, w, hw, hw_pos⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hu
      exact Or.inr ⟨B, hB, u, hu, hpos⟩

private def State.NoMixedLoans (Ω : State) : Prop :=
  ∀ ℓ : Loan, Ω.containsLoanShr ℓ → ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ

private theorem Val.containsLoan_eq_four_or (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ =
      (v.containsLoanShr ℓ || v.containsBorrowShrRes ℓ || v.containsLoanMut ℓ || v.containsBorrowMut ℓ) := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ | loanMut _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut] using ih
  | borrowMut ℓ' v ih =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut, ih]
    cases (ℓ == ℓ') <;> cases v.containsLoanShr ℓ <;> cases v.containsBorrowShrRes ℓ <;>
      cases v.containsLoanMut ℓ <;> cases v.containsBorrowMut ℓ <;> rfl
  | loanShr ℓ' v ih =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut, ih]
    cases (ℓ == ℓ') <;> cases v.containsLoanShr ℓ <;> cases v.containsBorrowShrRes ℓ <;>
      cases v.containsLoanMut ℓ <;> cases v.containsBorrowMut ℓ <;> rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut, ih₀, ih₁]
    cases v₀.containsLoanShr ℓ <;> cases v₀.containsBorrowShrRes ℓ <;>
      cases v₀.containsLoanMut ℓ <;> cases v₀.containsBorrowMut ℓ <;>
      cases v₁.containsLoanShr ℓ <;> cases v₁.containsBorrowShrRes ℓ <;>
      cases v₁.containsLoanMut ℓ <;> cases v₁.containsBorrowMut ℓ <;> rfl

private theorem Val.containsLoan_iff_four {v : Val} {ℓ : Loan} :
    v.containsLoan ℓ = Bool.true ↔
      v.containsLoanShr ℓ = Bool.true ∨
      v.containsBorrowShrRes ℓ = Bool.true ∨
      v.containsLoanMut ℓ = Bool.true ∨
      v.containsBorrowMut ℓ = Bool.true := by
  rw [Val.containsLoan_eq_four_or]
  simp only [Bool.or_eq_true, or_assoc]

private theorem State.containsLoan_iff_four (Ω : State) (ℓ : Loan) :
    Ω.containsLoan ℓ ↔
      Ω.containsLoanShr ℓ ∨ Ω.containsBorrowShrRes ℓ ∨ Ω.containsLoanMut ℓ ∨ Ω.containsBorrowMut ℓ := by
  constructor
  · rintro (⟨id, u, hid, hc⟩ | ⟨A, hA, hc⟩)
    · rcases Val.containsLoan_iff_four.mp hc with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl ⟨id, u, hid, h1⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨id, u, hid, h2⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨id, u, hid, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨id, u, hid, h4⟩)))
    · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
      obtain ⟨u, hu, hc⟩ := hc
      rcases Val.containsLoan_iff_four.mp hc with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h1⟩⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h2⟩⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h3⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h4⟩⟩)))
  · rintro (h1 | h2 | h3 | h4)
    · exact State.containsLoan_of_containsLoanShr h1
    · rcases h2 with ⟨id, u, hid, hc⟩ | ⟨A, hA, hc⟩
      · exact Or.inl ⟨id, u, hid, Val.containsBorrowShrRes_imp_containsLoan hc⟩
      · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
        obtain ⟨u, hu, hc⟩ := hc
        exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, Val.containsBorrowShrRes_imp_containsLoan hc⟩⟩
    · exact State.containsLoan_of_containsLoanMut h3
    · exact State.containsLoan_of_containsBorrowMut h4

private theorem Val.substLoan_containsLoanShr_imp {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (v.substLoan ℓ_new ℓ_old).containsLoanShr ℓ = Bool.true) :
    (ℓ = ℓ_new ∧ v.containsLoanShr ℓ_old = Bool.true) ∨ (ℓ ≠ ℓ_old ∧ v.containsLoanShr ℓ = Bool.true) := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsLoanShr] at hc
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.substLoan, Val.containsLoanShr] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · rcases ih₀ h₀ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanShr, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanShr, h]⟩
    · rcases ih₁ h₁ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanShr, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanShr, h]⟩
  | loanShr ℓ' v ih =>
    simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with hhead | htail
    · by_cases heq : ℓ' = ℓ_old
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        exact Or.inl ⟨hhead, by simp [Val.containsLoanShr]⟩
      · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        subst hhead
        exact Or.inr ⟨heq, by simp [Val.containsLoanShr]⟩
    · rcases ih htail with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanShr, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanShr, h]⟩

private theorem Val.substLoan_containsLoanMut_imp {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (v.substLoan ℓ_new ℓ_old).containsLoanMut ℓ = Bool.true) :
    (ℓ = ℓ_new ∧ v.containsLoanMut ℓ_old = Bool.true) ∨ (ℓ ≠ ℓ_old ∧ v.containsLoanMut ℓ = Bool.true) := by
  induction v with
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsLoanMut] at hc
  | loanMut ℓ' _ =>
    simp only [Val.substLoan, Val.containsLoanMut] at hc
    by_cases heq : ℓ' = ℓ_old
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hc
      exact Or.inl ⟨hc, by simp [Val.containsLoanMut]⟩
    · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
      subst hc; exact Or.inr ⟨heq, by simp [Val.containsLoanMut]⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.containsLoanMut] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsLoanMut, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · rcases ih₀ h₀ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanMut, h]⟩
    · rcases ih₁ h₁ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanMut, h]⟩

private theorem Val.substLoan_containsBorrowMut_imp {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (v.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ = Bool.true) :
    (ℓ = ℓ_new ∧ v.containsBorrowMut ℓ_old = Bool.true) ∨ (ℓ ≠ ℓ_old ∧ v.containsBorrowMut ℓ = Bool.true) := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsBorrowMut] at hc
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.containsBorrowMut] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsBorrowMut, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · rcases ih₀ h₀ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsBorrowMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsBorrowMut, h]⟩
    · rcases ih₁ h₁ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsBorrowMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsBorrowMut, h]⟩
  | borrowMut ℓ' v ih =>
    simp only [Val.substLoan, Val.containsBorrowMut, Bool.or_eq_true] at hc
    rcases hc with hhead | htail
    · by_cases heq : ℓ' = ℓ_old
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        exact Or.inl ⟨hhead, by simp [Val.containsBorrowMut]⟩
      · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        subst hhead; exact Or.inr ⟨heq, by simp [Val.containsBorrowMut]⟩
    · rcases ih htail with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsBorrowMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsBorrowMut, h]⟩

private theorem State.substLoan_containsLoanShr_imp {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsLoanShr ℓ) :
    (ℓ = ℓ_new ∧ Ω.containsLoanShr ℓ_old) ∨ (ℓ ≠ ℓ_old ∧ Ω.containsLoanShr ℓ) := by
  rcases hc with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases Val.substLoan_containsLoanShr_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨id, v, hv, h⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨id, v, hv, h⟩⟩
  · simp only [State.substLoan, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.substLoan, RegionAbs.containsLoanShr, List.any_map, List.any_eq_true] at hu
    obtain ⟨v, hv, hu⟩ := hu
    rcases Val.substLoan_containsLoanShr_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩

private theorem State.substLoan_containsLoanMut_imp {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsLoanMut ℓ) :
    (ℓ = ℓ_new ∧ Ω.containsLoanMut ℓ_old) ∨ (ℓ ≠ ℓ_old ∧ Ω.containsLoanMut ℓ) := by
  rcases hc with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases Val.substLoan_containsLoanMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨id, v, hv, h⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨id, v, hv, h⟩⟩
  · simp only [State.substLoan, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.substLoan, RegionAbs.containsLoanMut, List.any_map, List.any_eq_true] at hu
    obtain ⟨v, hv, hu⟩ := hu
    rcases Val.substLoan_containsLoanMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩

private theorem State.substLoan_containsBorrowMut_imp {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ) :
    (ℓ = ℓ_new ∧ Ω.containsBorrowMut ℓ_old) ∨ (ℓ ≠ ℓ_old ∧ Ω.containsBorrowMut ℓ) := by
  rcases hc with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases Val.substLoan_containsBorrowMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨id, v, hv, h⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨id, v, hv, h⟩⟩
  · simp only [State.substLoan, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.substLoan, RegionAbs.containsBorrowMut, List.any_map, List.any_eq_true] at hu
    obtain ⟨v, hv, hu⟩ := hu
    rcases Val.substLoan_containsBorrowMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩

private theorem State.anyValTree_subset_of_step {f : Val → Nat} {Ω_l Ω_r : State}
    (h0 : (∀ l, f (.lit l) = 0) ∧ (∀ τ, f (.bot τ) = 0) ∧
      (∀ σ τ, f (.sym σ τ) = 0) ∧ (∀ τ, f (.ignored τ) = 0) ∧
      (∀ ℓ, f (.borrowShr ℓ) = 0) ∧ (∀ ℓ, f (.borrowRes ℓ) = 0))
    (hsub : Ω_r.AnyValTree f)
    (hcase :
      (∃ h w, Ω_l.update h w = some Ω_r ∧ w.treeSum f = 0) ∨
      (∃ h v u τ Ω₁, Ω_l.lookup h = some v ∧ Ω_l.update h (.bot τ) = some Ω₁ ∧ Ω_r = Ω₁.set (.unnamed u) v) ∨
      (∃ u v As, Ω_l (.unnamed u) = some v ∧ ToAbs v As ∧ Ω_r = (Ω_l.erase (.unnamed u)).pushAbsList As) ∨
      (∃ A₀ A₁ A, Ω_l.findAbs? A₀.absId = some A₀ ∧ Ω_l.findAbs? A₁.absId = some A₁ ∧
        MergeAbs A₀ A₁ A ∧ Ω_r = ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ∨
      (∃ A : RegionAbs, Ω_r = Ω_l.removeAbs A.absId)) :
    Ω_l.AnyValTree f := by
  rcases hcase with ⟨h, w, hupd, hw0⟩ | ⟨h, v, u, τ, Ω₁, hlook, hupd, rfl⟩ |
    ⟨u, v, As, hlook, hto, rfl⟩ | ⟨A₀, A₁, A, hA₀, hA₁, hmerge, rfl⟩ | ⟨A, rfl⟩
  · rcases State.AnyValTree.of_update hupd hsub with hΩ | hpos
    · exact hΩ
    · omega
  · rcases hsub with ⟨id', w, hid', hpos⟩ | hA
    · by_cases heq : id' = .unnamed u
      · subst heq; rw [State.set_self] at hid'; cases hid'
        exact State.AnyValTree.of_lookup hlook hpos
      · rw [State.set_ne _ _ heq] at hid'
        rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hbot
        · exact hΩ
        · simp [Val.treeSum, h0.2.1] at hbot
    · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hbot
      · exact hΩ
      · simp [Val.treeSum, h0.2.1] at hbot
  · rcases hsub with ⟨id', w, hid', hpos⟩ | ⟨B, hB, w, hw, hpos⟩
    · change (Ω_l.erase (.unnamed u)) id' = some w at hid'
      rw [State.erase_apply] at hid'
      split at hid'
      · contradiction
      · exact Or.inl ⟨id', w, hid', hpos⟩
    · simp only [State.pushAbsList, List.mem_append] at hB
      rcases hB with hold | hnew
      · exact Or.inr ⟨B, hold, w, hw, hpos⟩
      · exact Or.inl ⟨.unnamed u, v, hlook, hto.treeSum_pos_imp h0.2.2.2.1 hnew hw hpos⟩
  · rcases hsub with ⟨id', w, hid', hpos⟩ | ⟨B, hB, w, hw, hpos⟩
    · exact Or.inl ⟨id', w, hid', hpos⟩
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hold | rfl
      · simp only [State.removeAbs, List.mem_filter] at hold
        exact Or.inr ⟨B, hold.1.1, w, hw, hpos⟩
      · rcases MergeAbs.vals_subset_priv hmerge hw with h₀ | h₁
        · exact Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, w, h₀, hpos⟩
        · exact Or.inr ⟨A₁, List.mem_of_find?_eq_some hA₁, w, h₁, hpos⟩
  · rcases hsub with ⟨id', w, hid', hpos⟩ | ⟨B, hB, w, hw, hpos⟩
    · exact Or.inl ⟨id', w, hid', hpos⟩
    · simp only [State.removeAbs, List.mem_filter] at hB
      exact Or.inr ⟨B, hB.1, w, hw, hpos⟩

private theorem StateRel.preserves_noMixedLoans {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hno : Ω_l.NoMixedLoans) :
    Ω_r.NoMixedLoans := by
  have hf_shr : ∀ ℓ, (∀ l, fLoanShr ℓ (.lit l) = 0) ∧ (∀ τ, fLoanShr ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fLoanShr ℓ (.sym σ τ) = 0) ∧ (∀ τ, fLoanShr ℓ (.ignored τ) = 0) ∧
      (∀ ℓ', fLoanShr ℓ (.borrowShr ℓ') = 0) ∧ (∀ ℓ', fLoanShr ℓ (.borrowRes ℓ') = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hf_lm : ∀ ℓ, (∀ l, fLoanMut ℓ (.lit l) = 0) ∧ (∀ τ, fLoanMut ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fLoanMut ℓ (.sym σ τ) = 0) ∧ (∀ τ, fLoanMut ℓ (.ignored τ) = 0) ∧
      (∀ ℓ', fLoanMut ℓ (.borrowShr ℓ') = 0) ∧ (∀ ℓ', fLoanMut ℓ (.borrowRes ℓ') = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hf_bm : ∀ ℓ, (∀ l, fBorMut ℓ (.lit l) = 0) ∧ (∀ τ, fBorMut ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fBorMut ℓ (.sym σ τ) = 0) ∧ (∀ τ, fBorMut ℓ (.ignored τ) = 0) ∧
      (∀ ℓ', fBorMut ℓ (.borrowShr ℓ') = 0) ∧ (∀ ℓ', fBorMut ℓ (.borrowRes ℓ') = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  induction hrel with
  | refl => exact hno
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hno)
  | @toSymbolic Ω₀ _ _ _ _ _ _ _ _ hupd _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_shr ℓ) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr)
        (Or.inl ⟨_, _, hupd, rfl⟩))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_lm ℓ) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h)
          (Or.inl ⟨_, _, hupd, rfl⟩))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_bm ℓ) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)
          (Or.inl ⟨_, _, hupd, rfl⟩)))⟩
  | @moveValue Ω₀ Ω₁ _ _ _ _ hlook _ _ _ hupd _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_shr ℓ) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr)
        (Or.inr (Or.inl ⟨_, _, _, _, _, hlook, hupd, rfl⟩)))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_lm ℓ) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inl ⟨_, _, _, _, _, hlook, hupd, rfl⟩)))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_bm ℓ) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inl ⟨_, _, _, _, _, hlook, hupd, rfl⟩))))⟩
  | @toAbs Ω₀ _ _ _ hlook hto _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_shr ℓ) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr)
        (Or.inr (Or.inr (Or.inl ⟨_, _, _, hlook, hto, rfl⟩))))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_lm ℓ) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inl ⟨_, _, _, hlook, hto, rfl⟩))))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_bm ℓ) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inl ⟨_, _, _, hlook, hto, rfl⟩)))))⟩
  | @mergeAbs Ω₀ _ _ _ hA₀ hA₁ _ hmerge _ _ _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_shr ℓ) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hA₀, hA₁, hmerge, rfl⟩)))))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_lm ℓ) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hA₀, hA₁, hmerge, rfl⟩)))))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_bm ℓ) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hA₀, hA₁, hmerge, rfl⟩))))))⟩
  | @clearAbs Ω₀ A _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_shr ℓ) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, rfl⟩)))))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_lm ℓ) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, rfl⟩)))))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_bm ℓ) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, rfl⟩))))))⟩
  | @freshMutLoan Ω₀ Ω₁ h v ℓ₀ τ u hlook hfreshLoan hupd _ _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases hshr with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hpos
          exact State.AnyValTree.of_lookup hlook hpos
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hm
          · exact hΩ
          · simp [Val.treeSum, fLoanShr] at hm
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hm
        · exact hΩ
        · simp [Val.treeSum, fLoanShr] at hm
    have hne : ℓ ≠ ℓ₀ := fun heq => hfreshLoan (heq ▸ State.containsLoan_of_containsLoanShr hshr_l)
    have hbeq : (ℓ == ℓ₀) = Bool.false := beq_false_of_ne hne
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hpos
          exact State.AnyValTree.of_lookup hlook hpos
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hm
          · exact hΩ
          · simp [Val.treeSum, fLoanMut, hbeq] at hm
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hm
        · exact hΩ
        · simp [Val.treeSum, fLoanMut, hbeq] at hm
    · rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp only [Val.treeSum, fBorMut, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
          exact State.AnyValTree.of_lookup hlook hpos
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hm
          · exact hΩ
          · simp [Val.treeSum, fBorMut] at hm
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hm
        · exact hΩ
        · simp [Val.treeSum, fBorMut] at hm
  | @freshSharedLoan Ω₀ Ω₁ h v ℓ₀ hlook hfreshLoan hupd _ _ =>
    intro ℓ hshr
    have hlm_imp : Ω₁.containsLoanMut ℓ → Ω₀.containsLoanMut ℓ := by
      intro h; rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases State.AnyValTree.of_update hupd h with hΩ | hv
      · exact hΩ
      · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hv
        exact State.AnyValTree.of_lookup hlook hv
    have hbm_imp : Ω₁.containsBorrowMut ℓ → Ω₀.containsBorrowMut ℓ := by
      intro h; rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
      rcases State.AnyValTree.of_update hupd h with hΩ | hv
      · exact hΩ
      · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hv
        exact State.AnyValTree.of_lookup hlook hv
    by_cases heq : ℓ = ℓ₀
    · subst heq
      exact ⟨fun h => hfreshLoan (State.containsLoan_of_containsLoanMut (hlm_imp h)),
        fun h => hfreshLoan (State.containsLoan_of_containsBorrowMut (hbm_imp h))⟩
    · have hbeq : (ℓ == ℓ₀) = Bool.false := beq_false_of_ne heq
      have hshr_l : Ω₀.containsLoanShr ℓ := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd hshr with hΩ | hv
        · exact hΩ
        · simp only [Val.treeSum, fLoanShr, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook hv
      exact ⟨fun h => (hno ℓ hshr_l).1 (hlm_imp h), fun h => (hno ℓ hshr_l).2 (hbm_imp h)⟩
  | @reborrowMutBorrow Ω₀ Ω₁ h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases hshr with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp [Val.treeSum, fLoanShr] at hpos
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hv
          · exact hΩ
          · simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hv
            exact State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]; exact hv)
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hv
        · exact hΩ
        · simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]; exact hv)
    have hne : ℓ ≠ ℓ₁ := fun heq => hfreshLoan (heq ▸ State.containsLoan_of_containsLoanShr hshr_l)
    have hbeq : (ℓ == ℓ₁) = Bool.false := beq_false_of_ne hne
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp [Val.treeSum, fLoanMut, hbeq] at hpos
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hv
          · exact hΩ
          · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hv
            exact State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanMut]; exact hv)
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hv
        · exact hΩ
        · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanMut]; exact hv)
    · rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp only [Val.treeSum, fBorMut, Nat.add_zero] at hpos
          exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum, fBorMut]; omega)
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hv
          · exact hΩ
          · simp only [Val.treeSum, fBorMut, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
            exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum, fBorMut]; omega)
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hv
        · exact hΩ
        · simp only [Val.treeSum, fBorMut, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum, fBorMut]; omega)
  | @freshSharedBorrow Ω₀ _ ℓ₀ _ u _ hfreshAnon =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := by
      rcases hshr with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'; simp [Val.containsLoanShr] at hc
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'; simp [Val.containsLoanMut] at hc
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'; simp [Val.containsBorrowMut] at hc
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
  | @reborrowSharedLoan Ω₀ Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions hlook hpart hfreshLoan _ hupd _ hrew _ _ _ _ =>
    intro ℓ hshr
    have hpull_mut : ∀ f, (∀ σ τ, f (.sym σ τ) = 0) →
        (∀ ℓ', f (.borrowShr ℓ') = 0) → (∀ ℓ', f (.borrowRes ℓ') = 0) →
        (∀ ℓ', f (.loanShr ℓ' .unit) = 0) →
        (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).AnyValTree f →
        Ω₀.AnyValTree f := by
      intro f hsym hbs hbr hls hany
      have h₂ : Ω₂.AnyValTree f ∨ 1 ≤ v_keep.treeSum f := by
        rcases hany with hE | ⟨B, hB, w, hw, hpos⟩
        · exact Or.inl (Or.inl hE)
        · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hold | rfl
          · exact Or.inl (Or.inr ⟨B, hold, w, hw, hpos⟩)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · simp [Val.treeSum, hbs] at hpos
            · simp only [Val.treeSum, hls, Nat.zero_add] at hpos; exact Or.inr hpos
      rcases h₂ with h₂' | hvk
      · rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp hbs hbr h₂') with hΩ | hvf
        · exact hΩ
        · simp only [Val.treeSum, hls, Nat.zero_add] at hvf
          exact State.AnyValTree.of_lookup hlook (by
            simp only [Val.treeSum, hls, Nat.zero_add]
            exact hpart.treeSum_pos_imp hsym (Or.inr hvf))
      · exact State.AnyValTree.of_lookup hlook (by
          simp only [Val.treeSum, hls, Nat.zero_add]
          exact hpart.treeSum_pos_imp hsym (Or.inl hvk))
    have hlm_imp : (Ω₂.pushAbs _).containsLoanMut ℓ → Ω₀.containsLoanMut ℓ := fun h =>
      (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpull_mut (fLoanMut ℓ) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))
    have hbm_imp : (Ω₂.pushAbs _).containsBorrowMut ℓ → Ω₀.containsBorrowMut ℓ := fun h =>
      (State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull_mut (fBorMut ℓ) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h))
    by_cases heq : ℓ = ℓ₁
    · subst heq
      exact ⟨fun h => hfreshLoan (State.containsLoan_of_containsLoanMut (hlm_imp h)),
        fun h => hfreshLoan (State.containsLoan_of_containsBorrowMut (hbm_imp h))⟩
    · have hbeq₁ : (ℓ == ℓ₁) = Bool.false := beq_false_of_ne heq
      have hshr_l : Ω₀.containsLoanShr ℓ := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases hshr with hE | ⟨B, hB, w, hw, hpos⟩
        · rcases State.AnyValTree.of_update hupd
            (hrew.anyValTree_imp (fun _ => rfl) (fun _ => rfl) (Or.inl hE)) with hΩ | hvf
          · exact hΩ
          · simp only [Val.treeSum, fLoanShr, hbeq₁, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hvf
            exact State.AnyValTree.of_lookup hlook (by
              have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf)
              simp only [Val.treeSum]; omega)
        · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hold | rfl
          · rcases State.AnyValTree.of_update hupd
              (hrew.anyValTree_imp (fun _ => rfl) (fun _ => rfl) (Or.inr ⟨B, hold, w, hw, hpos⟩)) with hΩ | hvf
            · exact hΩ
            · simp only [Val.treeSum, fLoanShr, hbeq₁, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hvf
              exact State.AnyValTree.of_lookup hlook (by
                have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf)
                simp only [Val.treeSum]; omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · simp [Val.treeSum, fLoanShr] at hpos
            · simp only [Val.treeSum] at hpos
              rcases (show 1 ≤ fLoanShr ℓ (.loanShr ℓ₀ .unit) ∨ 1 ≤ v_keep.treeSum (fLoanShr ℓ) by omega) with h₀ | hvk
              · exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum]; omega)
              · exact State.AnyValTree.of_lookup hlook (by
                  have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inl hvk)
                  simp only [Val.treeSum]; omega)
      exact ⟨fun h => (hno ℓ hshr_l).1 (hlm_imp h), fun h => (hno ℓ hshr_l).2 (hbm_imp h)⟩
  | @absEndSharedLoan Ω₀ Ω₁ h ℓ₀ v _ hlook _ hupd _ _ =>
    intro ℓ hshr
    have hp : ∀ f, Ω₁.AnyValTree f → Ω₀.AnyValTree f := by
      intro f hany
      rcases State.AnyValTree.of_update hupd hany with hΩ | hv
      · exact hΩ
      · exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum]; omega)
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @absEndDupSharedBorrow Ω₀ A ℓ₀ pre suf hA hvals _ _ =>
    intro ℓ hshr
    have hp : ∀ f, (∀ ℓ', f (.borrowShr ℓ') = 0) →
        (Ω₀.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)).AnyValTree f → Ω₀.AnyValTree f := by
      intro f hbs
      refine State.AnyValTree.of_updateAbsVals hA ?_
      intro u hu hpos
      rw [hvals]
      rcases List.mem_append.mp hu with hps | hs
      · rcases List.mem_append.mp hps with hp' | hb
        · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp'), hpos⟩
        · simp only [List.mem_singleton] at hb; subst hb; simp [Val.treeSum, hbs] at hpos
      · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ (fun _ => rfl) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ (fun _ => rfl) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ (fun _ => rfl) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @reborrowSharedBorrow Ω₀ Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions hlook hpart hfreshLoan _ hupd hrew _ _ _ =>
    intro ℓ hshr
    have hpull_mut : ∀ f, (∀ σ τ, f (.sym σ τ) = 0) →
        (∀ ℓ', f (.borrowShr ℓ') = 0) → (∀ ℓ', f (.loanShr ℓ' .unit) = 0) →
        (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).AnyValTree f →
        Ω₀.AnyValTree f := by
      intro f hsym hbs hls hany
      have h₂ : Ω₂.AnyValTree f ∨ 1 ≤ v_fresh.treeSum f := by
        rcases hany with hE | ⟨B, hB, w, hw, hpos⟩
        · exact Or.inl (Or.inl hE)
        · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hold | rfl
          · exact Or.inl (Or.inr ⟨B, hold, w, hw, hpos⟩)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · simp [Val.treeSum, hbs] at hpos
            · simp only [Val.treeSum, hls, Nat.zero_add] at hpos; exact Or.inr hpos
      rcases h₂ with h₂' | hvf
      · rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp hbs h₂') with hΩ | hvk
        · exact hΩ
        · simp only [Val.treeSum, hls, Nat.zero_add] at hvk
          exact State.AnyValTree.of_lookup hlook (by
            simp only [Val.treeSum, hls, Nat.zero_add]
            exact hpart.treeSum_pos_imp hsym (Or.inl hvk))
      · exact State.AnyValTree.of_lookup hlook (by
          simp only [Val.treeSum, hls, Nat.zero_add]
          exact hpart.treeSum_pos_imp hsym (Or.inr hvf))
    have hlm_imp : (Ω₂.pushAbs _).containsLoanMut ℓ → Ω₀.containsLoanMut ℓ := fun h =>
      (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpull_mut (fLoanMut ℓ) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))
    have hbm_imp : (Ω₂.pushAbs _).containsBorrowMut ℓ → Ω₀.containsBorrowMut ℓ := fun h =>
      (State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull_mut (fBorMut ℓ) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
          ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h))
    by_cases heq : ℓ = ℓ₁
    · subst heq
      exact ⟨fun h => hfreshLoan (State.containsLoan_of_containsLoanMut (hlm_imp h)),
        fun h => hfreshLoan (State.containsLoan_of_containsBorrowMut (hbm_imp h))⟩
    · have hbeq₁ : (ℓ == ℓ₁) = Bool.false := beq_false_of_ne heq
      have hshr_l : Ω₀.containsLoanShr ℓ := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases hshr with hE | ⟨B, hB, w, hw, hpos⟩
        · rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp (fun _ => rfl) (Or.inl hE)) with hΩ | hvk
          · exact hΩ
          · simp only [Val.treeSum] at hvk
            rcases (show 1 ≤ fLoanShr ℓ (.loanShr ℓ₀ .unit) ∨ 1 ≤ v_keep.treeSum (fLoanShr ℓ) by omega) with h₀ | hvk'
            · exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum]; omega)
            · exact State.AnyValTree.of_lookup hlook (by
                have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inl hvk')
                simp only [Val.treeSum]; omega)
        · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hold | rfl
          · rcases State.AnyValTree.of_update hupd
              (hrew.anyValTree_imp (fun _ => rfl) (Or.inr ⟨B, hold, w, hw, hpos⟩)) with hΩ | hvk
            · exact hΩ
            · simp only [Val.treeSum] at hvk
              rcases (show 1 ≤ fLoanShr ℓ (.loanShr ℓ₀ .unit) ∨ 1 ≤ v_keep.treeSum (fLoanShr ℓ) by omega) with h₀ | hvk'
              · exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum]; omega)
              · exact State.AnyValTree.of_lookup hlook (by
                  have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inl hvk')
                  simp only [Val.treeSum]; omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · simp [Val.treeSum, fLoanShr] at hpos
            · simp only [Val.treeSum, fLoanShr, hbeq₁, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
              exact State.AnyValTree.of_lookup hlook (by
                have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hpos)
                simp only [Val.treeSum]; omega)
      exact ⟨fun h => (hno ℓ hshr_l).1 (hlm_imp h), fun h => (hno ℓ hshr_l).2 (hbm_imp h)⟩
  | @splitSharedLoan Ω₀ Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v _ hlook hfreshLoan hupd _ _ hrew _ =>
    intro ℓ hshr
    have hlm_imp : Ω₂.containsLoanMut ℓ → Ω₀.containsLoanMut ℓ := by
      intro h; rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp (fun _ => rfl) h) with hΩ | hv
      · exact hΩ
      · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hv
        exact State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fLoanMut] using hv)
    have hbm_imp : Ω₂.containsBorrowMut ℓ → Ω₀.containsBorrowMut ℓ := by
      intro h; rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
      rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp (fun _ => rfl) h) with hΩ | hv
      · exact hΩ
      · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hv
        exact State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fBorMut] using hv)
    by_cases heq : ℓ = ℓ₁
    · subst heq
      exact ⟨fun h => hfreshLoan (State.containsLoan_of_containsLoanMut (hlm_imp h)),
        fun h => hfreshLoan (State.containsLoan_of_containsBorrowMut (hbm_imp h))⟩
    · have hbeq₁ : (ℓ == ℓ₁) = Bool.false := beq_false_of_ne heq
      have hshr_l : Ω₀.containsLoanShr ℓ := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp (fun _ => rfl) hshr) with hΩ | hv
        · exact hΩ
        · simp only [Val.treeSum, fLoanShr, hbeq₁, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum, fLoanShr]; omega)
      exact ⟨fun h => (hno ℓ hshr_l).1 (hlm_imp h), fun h => (hno ℓ hshr_l).2 (hbm_imp h)⟩
  | @absClearValue Ω₀ A v pre suf hA _ hvals _ =>
    intro ℓ hshr
    have hp : ∀ f, (Ω₀.updateAbsVals A.absId (pre ++ suf)).AnyValTree f → Ω₀.AnyValTree f := fun _ =>
      State.AnyValTree.of_updateAbsVals hA fun u hu hpos => by
        rw [hvals]
        rcases List.mem_append.mp hu with hp' | hs
        · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp'), hpos⟩
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @absDeconstructPair Ω₀ A v₀ v₁ pre suf hA hvals _ _ _ =>
    intro ℓ hshr
    have hp : ∀ f, (Ω₀.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).AnyValTree f → Ω₀.AnyValTree f := fun _ =>
      State.AnyValTree.of_updateAbsVals hA fun u hu hpos => by
        rw [hvals]
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp' | hpair
          · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp'), hpos⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
            rcases hpair with rfl | rfl
            · exact ⟨.pair u v₁, List.mem_append_left _ (List.mem_append_right _ (by simp)), by simp only [Val.treeSum]; omega⟩
            · exact ⟨.pair v₀ u, List.mem_append_left _ (List.mem_append_right _ (by simp)), by simp only [Val.treeSum]; omega⟩
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @absDeconstructSum Ω₀ A w v τ pre suf hA hw hvals _ _ =>
    intro ℓ hshr
    have hp : ∀ f, (Ω₀.updateAbsVals A.absId (pre ++ [v] ++ suf)).AnyValTree f → Ω₀.AnyValTree f := fun _ =>
      State.AnyValTree.of_updateAbsVals hA fun u hu hpos => by
        rw [hvals]
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp' | hv'
          · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp'), hpos⟩
          · simp only [List.mem_singleton] at hv'; subst hv'
            refine ⟨w, List.mem_append_left _ (List.mem_append_right _ (by simp)), ?_⟩
            rcases hw with rfl | rfl <;> simpa [Val.treeSum] using hpos
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @anonValue Ω₀ u v _ hclear =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := by
      rcases hshr with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          rw [Val.containsLoanShr_false_of_isAnonClearable hclear ℓ] at hc; cases hc
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          have h0 := Val.containsLoan_false_of_isAnonClearable hclear ℓ
          rw [Val.containsLoan_of_containsLoanMut hc] at h0; cases h0
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          have h0 := Val.containsLoan_false_of_isAnonClearable hclear ℓ
          rw [Val.containsLoan_of_containsBorrowMut hc] at h0; cases h0
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
  | @absPerm Ω₀ A vals' hA hperm _ =>
    intro ℓ hshr
    have hp : ∀ f, (Ω₀.updateAbsVals A.absId vals').AnyValTree f → Ω₀.AnyValTree f := fun _ =>
      State.AnyValTree.of_updateAbsVals hA fun u hu hpos => ⟨u, hperm.symm.subset hu, hpos⟩
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @substLoan Ω₀ ℓ_new ℓ_old hfresh _ =>
    intro ℓ hshr
    rcases State.substLoan_containsLoanShr_imp hshr with ⟨rfl, hshr_old⟩ | ⟨hne, hshr_l⟩
    · obtain ⟨hlm_old, hbm_old⟩ := hno ℓ_old hshr_old
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases State.substLoan_containsLoanMut_imp h with ⟨_, hm⟩ | ⟨_, hm⟩
        · exact hlm_old hm
        · exact hfresh (State.containsLoan_of_containsLoanMut hm)
      · rcases State.substLoan_containsBorrowMut_imp h with ⟨_, hm⟩ | ⟨_, hm⟩
        · exact hbm_old hm
        · exact hfresh (State.containsLoan_of_containsBorrowMut hm)
    · obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
      have hne_new : ℓ ≠ ℓ_new := fun heq => hfresh (heq ▸ State.containsLoan_of_containsLoanShr hshr_l)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases State.substLoan_containsLoanMut_imp h with ⟨heq, _⟩ | ⟨_, hm⟩
        · exact hne_new heq
        · exact hlm hm
      · rcases State.substLoan_containsBorrowMut_imp h with ⟨heq, _⟩ | ⟨_, hm⟩
        · exact hne_new heq
        · exact hbm hm

private theorem StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans
    {Ω_l Ω₁ Ω₂ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoBor : ¬ Ω₂.containsBorrowShrRes ℓ₀) :
    Ω₂.FreshLoan ℓ₀ := by
  intro hcon
  have hshr_l : Ω_l.containsLoanShr ℓ₀ :=
    (State.containsLoanShr_iff_anyValTree _ ℓ₀).mpr
      (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  obtain ⟨hno_lm, hno_bm⟩ := hnoMixed ℓ₀ hshr_l
  rcases (State.containsLoan_iff_four Ω₂ ℓ₀).mp hcon with hls | hbs | hlm | hbm
  · apply hnoLoanShr
    rw [State.containsLoanShr_iff_anyValTree] at hls ⊢
    exact hrew.anyValTree_imp (fun _ => rfl) (fun _ => rfl) hls
  · exact hnoBor hbs
  · apply hno_lm
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    rcases State.AnyValTree.of_update hupd
        (hrew.anyValTree_imp (fun _ => rfl) (fun _ => rfl) hlm) with hΩ | hvf
    · exact hΩ
    · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hvf
      exact State.AnyValTree.of_lookup hlook (by
        simp only [Val.treeSum, fLoanMut, Nat.zero_add]
        exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))
  · apply hno_bm
    rw [State.containsBorrowMut_iff_anyValTree] at hbm ⊢
    rcases State.AnyValTree.of_update hupd
        (hrew.anyValTree_imp (fun _ => rfl) (fun _ => rfl) hbm) with hΩ | hvf
    · exact hΩ
    · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hvf
      exact State.AnyValTree.of_lookup hlook (by
        simp only [Val.treeSum, fBorMut, Nat.zero_add]
        exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))

/-! ### Part 4B: Shared Fresh-Loan Combinator and `Hole` Wrapping Algebra -/

private theorem State.substLoan_set_comm (Ω : State) (id : Ident) (w : Val) (ℓ_new ℓ_old : Loan) :
    (Ω.set id w).substLoan ℓ_new ℓ_old = (Ω.substLoan ℓ_new ℓ_old).set id (w.substLoan ℓ_new ℓ_old) := by
  apply State.ext
  · intro id'
    simp only [State.substLoan_apply, State.set_apply]
    split <;> rfl
  · rfl

private theorem State.findAbs?_substLoan (Ω : State) (absId : AbsId) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).findAbs? absId = (Ω.findAbs? absId).map (RegionAbs.substLoan ℓ_new ℓ_old) := by
  simp only [State.findAbs?, State.substLoan]
  generalize Ω.abs = As
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map, List.find?]
    have hid : (A.substLoan ℓ_new ℓ_old).absId = A.absId := rfl
    rw [hid]
    split
    · rfl
    · exact ih

private theorem State.substLoan_updateAbsVals_comm (Ω : State) (absId : AbsId) (vals' : List Val)
    (ℓ_new ℓ_old : Loan) :
    (Ω.updateAbsVals absId vals').substLoan ℓ_new ℓ_old =
      (Ω.substLoan ℓ_new ℓ_old).updateAbsVals absId (vals'.map (Val.substLoan ℓ_new ℓ_old)) := by
  apply State.ext
  · intro _; rfl
  · simp only [State.substLoan, State.updateAbsVals]
    generalize Ω.abs = As
    induction As with
    | nil => rfl
    | cons A As ih =>
      simp only [List.map_cons]
      have hid : (A.substLoan ℓ_new ℓ_old).absId = A.absId := rfl
      rw [hid, ih]
      split <;> rfl

private theorem State.lookup_substLoan_eq (Ω : State) (h : Hole) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).lookup h = (Ω.lookup h).map (Val.substLoan ℓ_new ℓ_old) := by
  induction h with
  | id i => simp [State.lookup]
  | abs absId idx =>
    simp only [State.lookup, State.findAbs?_substLoan]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A => simp [RegionAbs.substLoan]
  | step h δ ih =>
    cases δ <;> simp only [State.lookup, ih]
    all_goals
      cases Ω.lookup h with
      | none => rfl
      | some u => cases u <;> rfl

private theorem State.update_substLoan_comm {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).update h (w.substLoan ℓ_new ℓ_old) = some (Ω'.substLoan ℓ_new ℓ_old) := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    simp [State.update, State.substLoan_set_comm]
  | abs absId idx =>
    simp only [State.update] at hupd ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      rw [State.findAbs?_substLoan, hfind]
      simp only [Option.map, RegionAbs.substLoan, List.length_map, hlt, ↓reduceIte,
        State.substLoan_updateAbsVals_comm, List.map_set]
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    all_goals
      split at hupd <;> try contradiction
      rename_i hmatch
      rw [State.lookup_substLoan_eq, hmatch]
      exact ih hupd

private def fLoanAny (ℓ : Loan) : Val → Nat
  | .loanShr ℓ' _ => if ℓ == ℓ' then 1 else 0
  | .loanMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | .borrowShr ℓ' => if ℓ == ℓ' then 1 else 0
  | .borrowRes ℓ' => if ℓ == ℓ' then 1 else 0
  | .borrowMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

private theorem Val.containsLoan_iff_treeSum_fLoanAny (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.true ↔ 1 ≤ v.treeSum (fLoanAny ℓ) := by
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true, Val.treeSum, ih₀, ih₁]
    omega
  | left v₀ _ ih =>
    simpa [Val.containsLoan, Val.treeSum, fLoanAny] using ih
  | right v₀ _ ih =>
    simpa [Val.containsLoan, Val.treeSum, fLoanAny] using ih
  | borrowMut ℓ' v₀ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true, Val.treeSum, fLoanAny, ih]
    cases h : (ℓ == ℓ')
    · simp
    · simp only [↓reduceIte, true_or, true_iff]; omega
  | loanShr ℓ' v₀ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true, Val.treeSum, fLoanAny, ih]
    cases h : (ℓ == ℓ')
    · simp
    · simp only [↓reduceIte, true_or, true_iff]; omega
  | borrowShr ℓ' =>
    simp only [Val.containsLoan, Val.treeSum, fLoanAny]
    cases (ℓ == ℓ') <;> simp
  | borrowRes ℓ' =>
    simp only [Val.containsLoan, Val.treeSum, fLoanAny]
    cases (ℓ == ℓ') <;> simp
  | loanMut ℓ' _ =>
    simp only [Val.containsLoan, Val.treeSum, fLoanAny]
    cases (ℓ == ℓ') <;> simp
  | lit _ | bot | sym _ _ | ignored _ =>
    simp [Val.containsLoan, Val.treeSum, fLoanAny]

private theorem State.containsLoan_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsLoan ℓ ↔ Ω.AnyValTree (fLoanAny ℓ) := by
  simp only [State.containsLoan, State.AnyValTree, RegionAbs.containsLoan, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mpr hc⟩

private theorem Val.not_containsLoan_of_lookup_freshLoan {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hlook : Ω.lookup h = some v) :
    v.containsLoan ℓ = Bool.false := by
  cases hc : v.containsLoan ℓ with
  | false => rfl
  | true =>
    exfalso
    apply hfresh
    exact (State.containsLoan_iff_anyValTree Ω ℓ).mpr
      (State.AnyValTree.of_lookup hlook ((Val.containsLoan_iff_treeSum_fLoanAny v ℓ).mp hc))

private theorem State.substLoan_of_update_loanShr_fresh {Ω Ω_ℓ Ω_r' : State} {h : Hole} {v : Val}
    {ℓ ℓ_r : Loan}
    (hfresh : Ω.FreshLoan ℓ)
    (hlook : Ω.lookup h = some v)
    (hupd_ℓ : Ω.update h (.loanShr ℓ v) = some Ω_ℓ)
    (hupd_r : Ω.update h (.loanShr ℓ_r v) = some Ω_r') :
    Ω_ℓ.substLoan ℓ_r ℓ = Ω_r' := by
  have hv_no : v.containsLoan ℓ = Bool.false := Val.not_containsLoan_of_lookup_freshLoan hfresh hlook
  have hcomm := State.update_substLoan_comm hupd_ℓ ℓ_r ℓ
  rw [State.substLoan_eq_self_of_freshLoan hfresh ℓ_r] at hcomm
  simp only [Val.substLoan, beq_self_eq_true, ↓reduceIte,
    Val.substLoan_eq_self_of_containsLoan_false hv_no ℓ_r] at hcomm
  rw [hupd_r] at hcomm
  exact Option.some.inj hcomm.symm

private theorem State.freshLoan_of_update_loanShr_ne {Ω Ω' : State} {h : Hole} {v : Val}
    {ℓ ℓ' : Loan}
    (hfresh : Ω.FreshLoan ℓ')
    (hlook : Ω.lookup h = some v)
    (hne : ℓ' ≠ ℓ)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    Ω'.FreshLoan ℓ' := by
  intro hcon
  apply hfresh
  rw [State.containsLoan_iff_anyValTree] at hcon ⊢
  have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
  rcases State.AnyValTree.of_update hupd hcon with hΩ | hw
  · exact hΩ
  · simp only [Val.treeSum, fLoanAny, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hw
    exact State.AnyValTree.of_lookup hlook hw

private theorem finish_sharedLoan_fresh
    {mkBor : Loan → Val}
    (hmk_subst : ∀ ℓ ℓ', (mkBor ℓ).substLoan ℓ' ℓ = mkBor ℓ')
    (hmk_loan_ne : ∀ ℓ ℓ', ℓ' ≠ ℓ → (mkBor ℓ).containsLoan ℓ' = Bool.false)
    (hmk_no_lm : ∀ ℓ ℓ', (mkBor ℓ).containsLoanMut ℓ' = Bool.false)
    (hmk_no_bm : ∀ ℓ ℓ', (mkBor ℓ).containsBorrowMut ℓ' = Bool.false)
    {Ω_l Ω_r Ω'_r : State} {h_l h_r : Hole} {v_l v_r : Val} {ℓ_r : Loan}
    (hlook_l : Ω_l.lookup h_l = some v_l)
    (hnot_l : ∀ ℓ₀ w, v_l ≠ .loanShr ℓ₀ w)
    (hlook_r : Ω_r.lookup h_r = some v_r)
    (hfresh_r : Ω_r.FreshLoan ℓ_r)
    (hupd_r : Ω_r.update h_r (.loanShr ℓ_r v_r) = some Ω'_r)
    (bound : Nat)
    (hstep : ∀ ℓ : Loan, Ω_l.FreshLoan ℓ → Ω_r.FreshLoan ℓ → bound ≤ ℓ →
      ∀ Ω'_l Ω'_r_ℓ,
        Ω_l.update h_l (.loanShr ℓ v_l) = some Ω'_l →
        Ω_r.update h_r (.loanShr ℓ v_r) = some Ω'_r_ℓ →
        ∀ x : Var, Ω_l (.var x) = none → Ω_r (.var x) = none →
          StateRel (Ω'_l.set (.var x) (mkBor ℓ)) (Ω'_r_ℓ.set (.var x) (mkBor ℓ))) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (mkBor ℓ_l) Ω'_l (mkBor ℓ_r) Ω'_r := by
  let ℓ : Loan := max Ω_l.maxLoanBound (max Ω_r.maxLoanBound (max (ℓ_r + 1) bound))
  have hlt_l : Ω_l.maxLoanBound ≤ ℓ := Nat.le_max_left _ _
  have hmr : max Ω_r.maxLoanBound (max (ℓ_r + 1) bound) ≤ ℓ := Nat.le_max_right _ _
  have hlt_r : Ω_r.maxLoanBound ≤ ℓ := Nat.le_trans (Nat.le_max_left _ _) hmr
  have hmr2 : max (ℓ_r + 1) bound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmr
  have hlt_ℓr : ℓ_r < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self ℓ_r) (Nat.le_trans (Nat.le_max_left _ _) hmr2)
  have hle_b : bound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmr2
  have hne_r_ℓ : ℓ_r ≠ ℓ := Nat.ne_of_lt hlt_ℓr
  have hfresh_ℓ_l : Ω_l.FreshLoan ℓ := State.freshLoan_of_maxLoanBound_le hlt_l
  have hfresh_ℓ_r : Ω_r.FreshLoan ℓ := State.freshLoan_of_maxLoanBound_le hlt_r
  obtain ⟨Ω'_l, hupd_ℓ_l, _⟩ := State.update_lookup_self hlook_l (.loanShr ℓ v_l)
  obtain ⟨Ω'_r_ℓ, hupd_ℓ_r, hlook_ℓ_r⟩ := State.update_lookup_self hlook_r (.loanShr ℓ v_r)
  let shift : Nat := max Ω_l.freshVarShift (max Ω_r.freshVarShift (max Ω'_l.freshVarShift Ω'_r.freshVarShift))
  let x₀ : Var := shiftVar shift default
  have hx₀_l : Ω_l (.var x₀) = none := State.fresh_of_freshVarShift_le (Nat.le_max_left _ _) default
  have hxmr1 : max Ω_r.freshVarShift (max Ω'_l.freshVarShift Ω'_r.freshVarShift) ≤ shift := Nat.le_max_right _ _
  have hx₀_r : Ω_r (.var x₀) = none := State.fresh_of_freshVarShift_le (Nat.le_trans (Nat.le_max_left _ _) hxmr1) default
  have hxmr2 : max Ω'_l.freshVarShift Ω'_r.freshVarShift ≤ shift := Nat.le_trans (Nat.le_max_right _ _) hxmr1
  have hx₀_l' : Ω'_l (.var x₀) = none := State.fresh_of_freshVarShift_le (Nat.le_trans (Nat.le_max_left _ _) hxmr2) default
  have hx₀_r' : Ω'_r (.var x₀) = none := State.fresh_of_freshVarShift_le (Nat.le_trans (Nat.le_max_right _ _) hxmr2) default
  have hrel_ℓ := hstep ℓ hfresh_ℓ_l hfresh_ℓ_r hle_b Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x₀ hx₀_l hx₀_r
  have hfresh_set_r : (Ω'_r_ℓ.set (.var x₀) (mkBor ℓ)).FreshLoan ℓ_r :=
    State.FreshLoan.set_of_false
      (State.freshLoan_of_update_loanShr_ne hfresh_r hlook_r hne_r_ℓ hupd_ℓ_r)
      (.var x₀) (hmk_loan_ne ℓ ℓ_r hne_r_ℓ)
  have hne_root_r : h_r.root ≠ .id (.var x₀) := State.root_ne_id_of_lookup_of_eq_none hlook_r hx₀_r
  have hlook_set_r : (Ω'_r_ℓ.set (.var x₀) (mkBor ℓ)).lookup h_r = some (.loanShr ℓ v_r) := by
    rw [State.lookup_set_ne_root _ _ hne_root_r, hlook_ℓ_r]
  have hshr_set : (Ω'_r_ℓ.set (.var x₀) (mkBor ℓ)).containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.AnyValTree.of_lookup hlook_set_r (by simp [Val.treeSum, fLoanShr]))
  have hno_lm_r : ¬ Ω'_r_ℓ.containsLoanMut ℓ := by
    intro hlm
    apply hfresh_ℓ_r; apply State.containsLoan_of_containsLoanMut
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    rcases State.AnyValTree.of_update hupd_ℓ_r hlm with hΩ | hw
    · exact hΩ
    · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hw
      exact State.AnyValTree.of_lookup hlook_r hw
  have hno_bm_r : ¬ Ω'_r_ℓ.containsBorrowMut ℓ := by
    intro hbm
    apply hfresh_ℓ_r; apply State.containsLoan_of_containsBorrowMut
    rw [State.containsBorrowMut_iff_anyValTree] at hbm ⊢
    rcases State.AnyValTree.of_update hupd_ℓ_r hbm with hΩ | hw
    · exact hΩ
    · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hw
      exact State.AnyValTree.of_lookup hlook_r hw
  have hvalid : (Ω'_r_ℓ.set (.var x₀) (mkBor ℓ)).ValidSubstLoan ℓ :=
    Or.inr ⟨hshr_set,
      State.not_containsLoanMut_set_of_false hno_lm_r (.var x₀) (hmk_no_lm ℓ ℓ),
      State.not_containsBorrowMut_set_of_false hno_bm_r (.var x₀) (hmk_no_bm ℓ ℓ)⟩
  have hsubst_eq : (Ω'_r_ℓ.set (.var x₀) (mkBor ℓ)).substLoan ℓ_r ℓ = Ω'_r.set (.var x₀) (mkBor ℓ_r) := by
    rw [State.substLoan_set_comm, State.substLoan_of_update_loanShr_fresh hfresh_ℓ_r hlook_r hupd_ℓ_r hupd_r,
        hmk_subst ℓ ℓ_r]
  have hrel_final : StateRel (Ω'_l.set (.var x₀) (mkBor ℓ)) (Ω'_r.set (.var x₀) (mkBor ℓ_r)) := by
    have hs := hrel_ℓ.trans (StateRel.substLoan hfresh_set_r hvalid)
    rwa [hsubst_eq] at hs
  exact ⟨.loanShr ℓ v_l, ℓ, Ω'_l, Or.inr ⟨hnot_l, hfresh_ℓ_l, rfl⟩, hupd_ℓ_l,
    ValStateRel.of_set_fresh_var hx₀_l' hx₀_r' hrel_final⟩

/-- When `h_t` in `Ω` (holding `v_t`) is wrapped into `.loanShr ℓ v_t` (giving `Ω_w`), any hole
    `h₀ = h_t.append vh` (including `vh = .here`) relocates to `(h_t.step .loanShr).append vh`
    with identical lookup and commuting update. -/
private theorem State.wrapLoanShr_prefix_lookup_update
    {Ω Ω_w Ω₁ : State} {h_t : Hole} {vh : ValHole} {v_t w₀ : Val} (ℓ : Loan)
    (hlook_t : Ω.lookup h_t = some v_t)
    (hupd_w : Ω.update h_t (.loanShr ℓ v_t) = some Ω_w)
    (hupd₀ : Ω.update (h_t.append vh) w₀ = some Ω₁) :
    ∃ v_t' Ω₁_w,
      v_t.update vh w₀ = some v_t' ∧
      Ω₁.lookup h_t = some v_t' ∧
      Ω_w.lookup ((h_t.step .loanShr).append vh) = Ω.lookup (h_t.append vh) ∧
      Ω₁.update h_t (.loanShr ℓ v_t') = some Ω₁_w ∧
      Ω_w.update ((h_t.step .loanShr).append vh) w₀ = some Ω₁_w := by
  obtain ⟨v_t', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_t vh hupd₀
  have hlook₁_t : Ω₁.lookup h_t = some v_t' := State.lookup_of_update hΩ_upd
  have hlook_w_t : Ω_w.lookup h_t = some (.loanShr ℓ v_t) := State.lookup_of_update hupd_w
  have hlook_w_step : Ω_w.lookup (h_t.step .loanShr) = some v_t := by
    simp [State.lookup, hlook_w_t]
  have hlook_eq : Ω_w.lookup ((h_t.step .loanShr).append vh) = Ω.lookup (h_t.append vh) := by
    rw [State.lookup_append hlook_w_step vh, State.lookup_append hlook_t vh]
  obtain ⟨Ω₁_w, hupd₁_w, _⟩ := State.update_lookup_self hlook₁_t (.loanShr ℓ v_t')
  have hupd_w_step : Ω_w.update (h_t.step .loanShr) v_t' = some Ω₁_w := by
    simp only [State.update, hlook_w_t, State.update_idem hupd_w, ← State.update_idem hΩ_upd, hupd₁_w]
  have hupd_w_app : Ω_w.update ((h_t.step .loanShr).append vh) w₀ = some Ω₁_w := by
    rw [State.update_append hlook_w_step vh hv_upd]
    exact hupd_w_step
  exact ⟨v_t', Ω₁_w, hv_upd, hlook₁_t, hlook_eq, hupd₁_w, hupd_w_app⟩

/-- When `h₀` is disjoint from `h_t`, wrapping `h_t` in `.loanShr ℓ v_t` commutes with updating `h₀`. -/
private theorem State.wrapLoanShr_disjoint_lookup_update
    {Ω Ω_w Ω₁ : State} {h_t h₀ : Hole} {v_t w₀ : Val} (ℓ : Loan)
    (hdisj : h₀.Disjoint h_t)
    (hlook_t : Ω.lookup h_t = some v_t)
    (hupd_w : Ω.update h_t (.loanShr ℓ v_t) = some Ω_w)
    (hupd₀ : Ω.update h₀ w₀ = some Ω₁) :
    ∃ Ω₁_w,
      Ω₁.lookup h_t = some v_t ∧
      Ω_w.lookup h₀ = Ω.lookup h₀ ∧
      Ω₁.update h_t (.loanShr ℓ v_t) = some Ω₁_w ∧
      Ω_w.update h₀ w₀ = some Ω₁_w := by
  have hlook₁_t : Ω₁.lookup h_t = some v_t := by
    rw [State.lookup_of_update_disjoint hdisj hupd₀, hlook_t]
  have hlook_w₀ : Ω_w.lookup h₀ = Ω.lookup h₀ :=
    State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_w
  obtain ⟨Ω₁_w, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_w hupd₀
  exact ⟨Ω₁_w, hlook₁_t, hlook_w₀, h₂, h₁⟩

/-- Any hole `h₀` holding an atomic value in `Ω` (while `Ω.lookup h_t = some v_t`) is either inside `h_t`
    (`h₀ = h_t.append vh`) or disjoint from `h_t`. -/
private theorem Hole.prefix_or_disjoint_of_lookup_isAtomic
    {Ω : State} {h_t h₀ : Hole} {v_t u₀ : Val}
    (hlook_t : Ω.lookup h_t = some v_t)
    (hlook₀ : Ω.lookup h₀ = some u₀)
    (hatom : u₀.IsAtomic) :
    (∃ vh : ValHole, h₀ = h_t.append vh) ∨ h₀.Disjoint h_t := by
  by_cases hp : h_t.IsPrefixOf h₀
  · exact Or.inl (Hole.isPrefixOf_iff_append.mp hp)
  · right
    refine ⟨fun hp₀ => ?_, hp⟩
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
    rw [State.lookup_append hlook₀ vh] at hlook_t
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom hlook_t
    exact hp (Hole.isPrefixOf_refl h₀)

private theorem Hole.absId?_append (h : Hole) (vh : ValHole) :
    (h.append vh).absId? = h.absId? := by
  induction vh with
  | here => rfl
  | step _ _ ih => exact ih

/-- Wrapping `h_t` in `.loanShr ℓ _` commutes with an entire `RewriteBorrowShr` chain! -/
private theorem RewriteBorrowShr.of_wrapLoanShr
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω₁_w : State} {h_t : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h_t = some v₁)
    (hupd₁_w : Ω₁.update h_t (.loanShr ℓ v₁) = some Ω₁_w) :
    ∃ v₂ Ω₂_w,
      Ω₂.lookup h_t = some v₂ ∧
      Ω₂.update h_t (.loanShr ℓ v₂) = some Ω₂_w ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω₁_w Ω₂_w := by
  induction hrew with
  | refl => exact ⟨v₁, Ω₁_w, hlook₁, hupd₁_w, .refl _⟩
  | @step Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨v_a, Ω_a_w, hlook_at, hupd_aw, hrew_1a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_at hlook_b (Val.isAtomic_borrowShr ℓ₀) with ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, Ω_b_w, _, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      have huniq_wb : ((h_t.step .loanShr).append vh).UniqueAbsIn Ω_a_w :=
        (huniq_b.of_update hupd_aw).of_absId?_eq (by simp only [Hole.absId?_append]; rfl)
      exact ⟨v_b, Ω_b_w, hlook_bt, hupd_bw, .step hrew_1a hlook_wb hupd_wb huniq_wb⟩
    · obtain ⟨Ω_b_w, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      exact ⟨v_a, Ω_b_w, hlook_bt, hupd_bw, .step hrew_1a hlook_wb hupd_wb (huniq_b.of_update hupd_aw)⟩

/-- Wrapping `h_t` in `.loanShr ℓ _` commutes with an entire `RewriteBorrowShrRes` chain! -/
private theorem RewriteBorrowShrRes.of_wrapLoanShr
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω₁_w : State} {h_t : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h_t = some v₁)
    (hupd₁_w : Ω₁.update h_t (.loanShr ℓ v₁) = some Ω₁_w) :
    ∃ v₂ Ω₂_w,
      Ω₂.lookup h_t = some v₂ ∧
      Ω₂.update h_t (.loanShr ℓ v₂) = some Ω₂_w ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_w Ω₂_w := by
  induction hrew with
  | refl => exact ⟨v₁, Ω₁_w, hlook₁, hupd₁_w, .refl _⟩
  | @stepShr Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨v_a, Ω_a_w, hlook_at, hupd_aw, hrew_1a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_at hlook_b (Val.isAtomic_borrowShr ℓ₀) with ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, Ω_b_w, _, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      have huniq_wb : ((h_t.step .loanShr).append vh).UniqueAbsIn Ω_a_w :=
        (huniq_b.of_update hupd_aw).of_absId?_eq (by simp only [Hole.absId?_append]; rfl)
      exact ⟨v_b, Ω_b_w, hlook_bt, hupd_bw, .stepShr hrew_1a hlook_wb hupd_wb huniq_wb⟩
    · obtain ⟨Ω_b_w, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      exact ⟨v_a, Ω_b_w, hlook_bt, hupd_bw, .stepShr hrew_1a hlook_wb hupd_wb (huniq_b.of_update hupd_aw)⟩
  | @stepRes Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨v_a, Ω_a_w, hlook_at, hupd_aw, hrew_1a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_at hlook_b (Val.isAtomic_borrowRes ℓ₀) with ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, Ω_b_w, _, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      have huniq_wb : ((h_t.step .loanShr).append vh).UniqueAbsIn Ω_a_w :=
        (huniq_b.of_update hupd_aw).of_absId?_eq (by simp only [Hole.absId?_append]; rfl)
      exact ⟨v_b, Ω_b_w, hlook_bt, hupd_bw, .stepRes hrew_1a hlook_wb hupd_wb huniq_wb⟩
    · obtain ⟨Ω_b_w, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      exact ⟨v_a, Ω_b_w, hlook_bt, hupd_bw, .stepRes hrew_1a hlook_wb hupd_wb (huniq_b.of_update hupd_aw)⟩

private theorem Val.canTakeImmBor_of_lookup {v u : Val} {vh : ValHole}
    (himm : v.canTakeImmBor = Bool.true) (hlook : v.lookup vh = some u) :
    u.canTakeImmBor = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook
    subst hlook
    exact himm
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i v₀ v₁ hm; cases hlook
      have hp := ih hm; simp only [Val.canTakeImmBor, Bool.and_eq_true] at hp; exact hp.1
    · rename_i v₀ v₁ hm; cases hlook
      have hp := ih hm; simp only [Val.canTakeImmBor, Bool.and_eq_true] at hp; exact hp.2
    · rename_i v₀ _ hm; cases hlook
      simpa [Val.canTakeImmBor] using ih hm
    · rename_i v₀ _ hm; cases hlook
      simpa [Val.canTakeImmBor] using ih hm
    · rename_i _ v₀ hm; cases hlook
      simpa [Val.canTakeImmBor] using ih hm
    · rename_i _ v₀ hm; cases hlook
      simpa [Val.canTakeImmBor] using ih hm

/-- Any hole `h₀` holding `.bot` or `.loanMut` in `Ω` is disjoint from any hole `h` holding a value
    with `canTakeImmBor = true`. -/
private theorem Hole.disjoint_of_canTakeImmBor_bad_atomic
    {Ω : State} {h₀ h : Hole} {u₀ v : Val}
    (hlook₀ : Ω.lookup h₀ = some u₀)
    (hatom₀ : u₀.IsAtomic)
    (hbad₀ : u₀.canTakeImmBor = Bool.false)
    (hlook_h : Ω.lookup h = some v)
    (himm : v.canTakeImmBor = Bool.true) :
    h₀.Disjoint h := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook₀ vh] at hlook_h
    obtain ⟨_, rfl⟩ := Val.lookup_eq_of_isAtomic hatom₀ hlook_h
    rw [himm] at hbad₀; cases hbad₀
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook_h vh] at hlook₀
    have hu := Val.canTakeImmBor_of_lookup himm hlook₀
    rw [hu] at hbad₀; cases hbad₀

/-- Any hole `h₀ ≠ h` holding `.loanShr` is disjoint from `h` when `h.insideSharedValue = false`
    UNLESS `h` is a strict prefix of `h₀` (`h₀ = h.append vh`). In particular, `h₀` is never a
    strict prefix of `h`. -/
private theorem Hole.not_strict_prefix_of_loanShr_not_insideSharedValue
    {Ω : State} {h₀ h : Hole} {ℓ₀ : Loan} {w₀ v : Val}
    (hlook₀ : Ω.lookup h₀ = some (.loanShr ℓ₀ w₀))
    (hlook_h : Ω.lookup h = some v)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hp : h₀.IsPrefixOf h) :
    h₀ = h := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · rfl
  · rw [State.lookup_append hlook₀, Val.lookup_prepend] at hlook_h
    cases δ₀ <;> simp [Val.lookup] at hlook_h
    rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotShr
    cases hnotShr

private theorem State.noMixedLoans_of_update_loanShr_fresh
    {Ω Ω' : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hno : Ω.NoMixedLoans)
    (hfresh : Ω.FreshLoan ℓ)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    Ω'.NoMixedLoans := by
  intro ℓ' hshr
  have hlm_imp : Ω'.containsLoanMut ℓ' → Ω.containsLoanMut ℓ' := by
    intro hlm
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    rcases State.AnyValTree.of_update hupd hlm with hΩ | hw
    · exact hΩ
    · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hw
      exact State.AnyValTree.of_lookup hlook hw
  have hbm_imp : Ω'.containsBorrowMut ℓ' → Ω.containsBorrowMut ℓ' := by
    intro hbm
    rw [State.containsBorrowMut_iff_anyValTree] at hbm ⊢
    rcases State.AnyValTree.of_update hupd hbm with hΩ | hw
    · exact hΩ
    · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hw
      exact State.AnyValTree.of_lookup hlook hw
  by_cases heq : ℓ' = ℓ
  · subst heq
    exact ⟨fun hlm => hfresh (State.containsLoan_of_containsLoanMut (hlm_imp hlm)),
      fun hbm => hfresh (State.containsLoan_of_containsBorrowMut (hbm_imp hbm))⟩
  · have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne heq
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with hΩ | hw
      · exact hΩ
      · simp only [Val.treeSum, fLoanShr, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hw
        exact State.AnyValTree.of_lookup hlook hw
    exact ⟨fun hlm => (hno ℓ' hshr_Ω).1 (hlm_imp hlm),
      fun hbm => (hno ℓ' hshr_Ω).2 (hbm_imp hbm)⟩

/-- Unified combiner for `reservedBorrow_aux` whenever `h` (`h.insideAbs = false`) is disjoint from
    the `StateRel` step (`Ω_r.lookup h = Ω_l.lookup h`): reduces BOTH the Existing and Fresh branches
    of `SharedLoanStep` to a single obligation on `(Ω'_l, Ω'_r)` where both states already contain
    `.loanShr ℓ w` at `h`! -/
abbrev mkBor (isShr : Bool) (ℓ : Loan) : Val :=
  match isShr with
  | true => .borrowShr ℓ
  | false => .borrowRes ℓ

@[simp] theorem mkBor_substLoan (isShr : Bool) (ℓ_new ℓ_old ℓ : Loan) :
  (mkBor isShr ℓ).substLoan ℓ_new ℓ_old = mkBor isShr (if ℓ == ℓ_old then ℓ_new else ℓ) := by cases isShr <;> rfl

@[simp] theorem mkBor_containsLoan (isShr : Bool) (ℓ ℓ' : Loan) (hne : ℓ' ≠ ℓ) :
  (mkBor isShr ℓ).containsLoan ℓ' = Bool.false := by cases isShr <;> simp [Val.containsLoan, hne]

@[simp] theorem mkBor_containsLoanMut (isShr : Bool) (ℓ ℓ' : Loan) :
  (mkBor isShr ℓ).containsLoanMut ℓ' = Bool.false := by cases isShr <;> rfl

@[simp] theorem mkBor_containsBorrowMut (isShr : Bool) (ℓ ℓ' : Loan) :
  (mkBor isShr ℓ).containsBorrowMut ℓ' = Bool.false := by cases isShr <;> rfl

@[simp] theorem mkBor_containsSym (isShr : Bool) (ℓ : Loan) (σ : SymId) :
  (mkBor isShr ℓ).containsSym σ = Bool.false := by cases isShr <;> rfl

@[simp] theorem mkBor_containsLoanShr (isShr : Bool) (ℓ ℓ' : Loan) :
  (mkBor isShr ℓ).containsLoanShr ℓ' = Bool.false := by cases isShr <;> rfl

@[simp] theorem mkBor_containsBorrowShrRes (isShr : Bool) (ℓ ℓ' : Loan) (hne : ℓ' ≠ ℓ) :
  (mkBor isShr ℓ).containsBorrowShrRes ℓ' = Bool.false := by cases isShr <;> simp [Val.containsBorrowShrRes, hne]

theorem isAtomic_mkBor (isShr : Bool) (ℓ : Loan) :
  (mkBor isShr ℓ).IsAtomic := by cases isShr <;> intro δ <;> cases δ <;> rfl

theorem RewriteBorrowShrRes.step_mkBor (isShr : Bool) {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ Ω₂ : State} {h : Hole}
    (hprev : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hlook : Ω₁.lookup h = some (mkBor isShr ℓ₀))
    (hupd : Ω₁.update h (mkBor isShr ℓ₁) = some Ω₂)
    (huniq : h.UniqueAbsIn Ω₁ := by trivial) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₂ := by
  cases isShr
  · exact RewriteBorrowShrRes.stepRes hprev hlook hupd huniq
  · exact RewriteBorrowShrRes.stepShr hprev hlook hupd huniq

private theorem finish_borrowEdge_disjoint
    (isShr : Bool)
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {v_l v_r v'_r : Val} {ℓ_r : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hlook_eq : Ω_r.lookup h = Ω_l.lookup h)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r)
    (bound : Nat)
    (hlift : ∀ {ℓ : Loan} {w : Val} {Ω_a Ω_b : State} (x : Var),
      Ω_l.update h (.loanShr ℓ w) = some Ω_a →
      Ω_r.update h (.loanShr ℓ w) = some Ω_b →
      Ω_a.lookup h = some (.loanShr ℓ w) →
      Ω_b.lookup h = some (.loanShr ℓ w) →
      Ω_a.NoMixedLoans →
      Ω_a (.var x) = none →
      Ω_b (.var x) = none →
      (Ω_a = Ω_l ∧ Ω_b = Ω_r ∨ w = v_l ∧ bound ≤ ℓ ∧ Ω_l.FreshLoan ℓ ∧ Ω_r.FreshLoan ℓ) →
      StateRel (Ω_a.set (.var x) ((mkBor isShr ℓ))) (Ω_b.set (.var x) ((mkBor isShr ℓ)))) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel ((mkBor isShr ℓ_l)) Ω'_l ((mkBor isShr ℓ_r)) Ω'_r := by
  have hv_eq : v_l = v_r := by
    rw [hlook_l] at hlook_eq; rw [hlook_eq] at hlook_r; exact Option.some.inj hlook_r
  subst hv_eq
  rcases hloan_r with ⟨w, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
    rw [hupd_self_r] at hupd_r
    injection hupd_r with hEq; subst hEq
    have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
    refine ⟨.loanShr ℓ_r w, ℓ_r, Ω_l, Or.inl ⟨w, rfl, rfl⟩, hupd_self_l, fun x hx_l hx_r => ?_⟩
    exact hlift x hupd_self_l hupd_self_r hlook_l hlook_r hnoMixed hx_l hx_r (Or.inl ⟨rfl, rfl⟩)
  · refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ)
      (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
      (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
      (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
      hlook_l hnot_r hlook_r hfresh_r hupd_r bound ?_
    intro ℓ hfl_l hfl_r hle Ω_a Ω_b hupd_a hupd_b x hx_l hx_r
    have hx_a : Ω_a (.var x) = none := (State.update_eq_none_iff hlook_l hupd_a (.var x)).mpr hx_l
    have hx_b : Ω_b (.var x) = none := (State.update_eq_none_iff hlook_r hupd_b (.var x)).mpr hx_r
    exact hlift x hupd_a hupd_b (State.lookup_of_update hupd_a) (State.lookup_of_update hupd_b)
      (State.noMixedLoans_of_update_loanShr_fresh hnoMixed hfl_l hlook_l hupd_a)
      hx_a hx_b (Or.inr ⟨rfl, hle, hfl_l, hfl_r⟩)

private def fSym (σ : SymId) : Val → Nat
  | .sym σ' _ => if σ == σ' then 1 else 0
  | _ => 0

private theorem Val.containsSym_iff_treeSum_fSym (v : Val) (σ : SymId) :
    v.containsSym σ = Bool.true ↔ 1 ≤ v.treeSum (fSym σ) := by
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true, Val.treeSum, ih₀, ih₁]
    omega
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    simpa [Val.containsSym, Val.treeSum, fSym] using ih
  | sym σ' _ =>
    simp only [Val.containsSym, Val.treeSum, fSym]
    cases (σ == σ') <;> simp
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.containsSym, Val.treeSum, fSym]

private theorem State.containsSym_iff_anyValTree (Ω : State) (σ : SymId) :
    Ω.containsSym σ ↔ Ω.AnyValTree (fSym σ) := by
  simp only [State.containsSym, State.AnyValTree, RegionAbs.containsSym, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsSym_iff_treeSum_fSym u σ).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsSym_iff_treeSum_fSym u σ).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsSym_iff_treeSum_fSym u σ).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsSym_iff_treeSum_fSym u σ).mpr hc⟩

private theorem State.FreshSym.of_update_loanShr {Ω Ω' : State} {h : Hole} {v : Val} {ℓ : Loan} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    Ω'.FreshSym σ := by
  intro hcon
  apply hfresh
  rw [State.containsSym_iff_anyValTree] at hcon ⊢
  rcases State.AnyValTree.of_update hupd hcon with hΩ | hw
  · exact hΩ
  · simp only [Val.treeSum, fSym, Nat.zero_add] at hw
    exact State.AnyValTree.of_lookup hlook hw

private theorem SharedReborrowVal.of_update_loanShr {Ω Ω' : State} {h : Hole} {u v v_k v_f : Val} {ℓ : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h (.loanShr ℓ u) = some Ω') :
    SharedReborrowVal Ω' v v_k v_f :=
  hpart.mono_freshSym fun _ hs => hs.of_update_loanShr hlook hupd

private def fBorShrResAny (ℓ : Loan) : Val → Nat
  | .borrowShr ℓ' => if ℓ == ℓ' then 1 else 0
  | .borrowRes ℓ' => if ℓ == ℓ' then 1 else 0
  | _ => 0

private theorem Val.containsBorrowShrRes_iff_treeSum_fBorShrResAny (v : Val) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.true ↔ 1 ≤ v.treeSum (fBorShrResAny ℓ) := by
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true, Val.treeSum, ih₀, ih₁]
    omega
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    simpa [Val.containsBorrowShrRes, Val.treeSum, fBorShrResAny] using ih
  | borrowShr ℓ' | borrowRes ℓ' =>
    simp only [Val.containsBorrowShrRes, Val.treeSum, fBorShrResAny]
    cases (ℓ == ℓ') <;> simp
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes, Val.treeSum, fBorShrResAny]

private theorem State.containsBorrowShrRes_iff_anyValTree_priv (Ω : State) (ℓ : Loan) :
    Ω.containsBorrowShrRes ℓ ↔ Ω.AnyValTree (fBorShrResAny ℓ) := by
  simp only [State.containsBorrowShrRes, State.AnyValTree, RegionAbs.containsBorrowShrRes, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsBorrowShrRes_iff_treeSum_fBorShrResAny u ℓ).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsBorrowShrRes_iff_treeSum_fBorShrResAny u ℓ).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsBorrowShrRes_iff_treeSum_fBorShrResAny u ℓ).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsBorrowShrRes_iff_treeSum_fBorShrResAny u ℓ).mpr hc⟩

private theorem State.not_containsBorrowShrRes_of_update_loanShr {Ω Ω' : State} {h : Hole} {v : Val} {ℓ ℓ' : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ') (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    ¬ Ω'.containsBorrowShrRes ℓ' := by
  intro hcon
  apply hno
  rw [State.containsBorrowShrRes_iff_anyValTree_priv] at hcon ⊢
  rcases State.AnyValTree.of_update hupd hcon with hΩ | hw
  · exact hΩ
  · simp only [Val.treeSum, fBorShrResAny, Nat.zero_add] at hw
    exact State.AnyValTree.of_lookup hlook hw

private theorem State.not_containsLoanShr_of_update_loanShr_ne {Ω Ω' : State} {h : Hole} {v : Val} {ℓ ℓ' : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ') (hlook : Ω.lookup h = some v) (hne : ℓ' ≠ ℓ)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    ¬ Ω'.containsLoanShr ℓ' := by
  intro hcon
  apply hno
  have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
  rw [State.containsLoanShr_iff_anyValTree] at hcon ⊢
  rcases State.AnyValTree.of_update hupd hcon with hΩ | hw
  · exact hΩ
  · simp only [Val.treeSum, fLoanShr, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hw
    exact State.AnyValTree.of_lookup hlook hw

private theorem State.not_containsLoanMut_of_update_loanShr {Ω Ω' : State} {h : Hole} {v : Val} {ℓ ℓ' : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ') (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    ¬ Ω'.containsLoanMut ℓ' := by
  intro hcon
  apply hno
  rw [State.containsLoanMut_iff_anyValTree] at hcon ⊢
  rcases State.AnyValTree.of_update hupd hcon with hΩ | hw
  · exact hΩ
  · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hw
    exact State.AnyValTree.of_lookup hlook hw

private theorem State.not_containsBorrowMut_of_update_loanShr {Ω Ω' : State} {h : Hole} {v : Val} {ℓ ℓ' : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ') (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    ¬ Ω'.containsBorrowMut ℓ' := by
  intro hcon
  apply hno
  rw [State.containsBorrowMut_iff_anyValTree] at hcon ⊢
  rcases State.AnyValTree.of_update hupd hcon with hΩ | hw
  · exact hΩ
  · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hw
    exact State.AnyValTree.of_lookup hlook hw

private theorem State.FreshAbsId.of_update_priv {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (hupd : Ω.update h w = some Ω') :
    Ω'.FreshAbsId absId := by
  rintro ⟨A, hA, heq⟩
  have hmem : A.absId ∈ Ω'.abs.map RegionAbs.absId := List.mem_map_of_mem hA
  rw [State.abs_map_absId_update hupd, heq] at hmem
  obtain ⟨B, hB, hBeq⟩ := List.mem_map.mp hmem
  exact hfresh ⟨B, hB, hBeq⟩

private def Val.outerLoanShr? : Val → Option Loan
  | .loanShr ℓ _ => some ℓ
  | _ => none

private theorem Val.outerLoanShr?_of_update_prepend
    {v u' v' : Val} {δ₀ : ValStep} {vh : ValHole}
    (hupd : v.update (Hole.ValHole.prepend δ₀ vh) u' = some v') :
    v'.outerLoanShr? = v.outerLoanShr? := by
  induction vh generalizing u' v' with
  | here =>
    cases δ₀ <;> simp only [Hole.ValHole.prepend, Val.update, Val.lookup] at hupd <;>
      split at hupd <;> try contradiction
    all_goals rename_i hm; cases hm; simp only [Option.some.injEq] at hupd; subst hupd; rfl
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, Val.update] at hupd <;>
      split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem Val.not_loanShr_of_update_non_here
    {v u u' v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh u' = some v')
    (hnot_u : ∀ ℓ₀ w, u ≠ .loanShr ℓ₀ w)
    (hnot_v' : ∀ ℓ₀ w, v' ≠ .loanShr ℓ₀ w) :
    ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [Val.lookup] at hlook; subst hlook; exact hnot_u
  · rintro ℓ₀ w rfl
    have heq := Val.outerLoanShr?_of_update_prepend hupd
    cases v' with
    | loanShr ℓ' w' => exact hnot_v' ℓ' w' rfl
    | _ => simp [Val.outerLoanShr?] at heq

private theorem Val.loanShr_of_update_eq_loanShr
    {v v' : Val} {vh : ValHole} {u' w' : Val} {ℓ_r : Loan}
    (hupd : v.update vh u' = some v')
    (hv' : v' = .loanShr ℓ_r w')
    (hnot_u' : ∀ ℓ₀ w, u' ≠ .loanShr ℓ₀ w) :
    ∃ w, v = .loanShr ℓ_r w := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [Val.update] at hupd; subst hupd; exact False.elim (hnot_u' ℓ_r w' hv')
  · have heq := Val.outerLoanShr?_of_update_prepend hupd
    rw [hv'] at heq
    cases v with
    | loanShr ℓ₀ w =>
      simp [Val.outerLoanShr?] at heq
      exact ⟨w, by subst heq; rfl⟩
    | _ => simp [Val.outerLoanShr?] at heq

private theorem borrowEdge_toSymbolic
    (isShr : Bool)
    {Ω_l Ω_r Ω'_r : State} {h h₀ : Hole} {u v_l v_r v'_r : Val} {σ₀ : SymId} {τ : Ty} {ℓ_r : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h₀ = some u)
    (hplain : u.isPlainVal = Bool.true)
    (hfreshSym : Ω_l.FreshSym σ₀)
    (hupd : Ω_l.update h₀ (.sym σ₀ τ) = some Ω_r)
    (hsize : u.sizeof = τ.sizeof)
    (hty : u.ty = τ)
    (huniq : h₀.UniqueAbsIn Ω_l)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel ((mkBor isShr ℓ_l)) Ω'_l ((mkBor isShr ℓ_r)) Ω'_r := by
  have hlook_sym_r : Ω_r.lookup h₀ = some (.sym σ₀ τ) := State.lookup_of_update hupd
  rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_r hlook_sym_r (Val.isAtomic_sym σ₀ τ) with
    ⟨vh, rfl⟩ | hdisj
  · obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd
    have hlook_r' : Ω_r.lookup h = some v_r' := State.lookup_of_update hΩ_upd
    rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · obtain ⟨w_l, rfl⟩ := Val.loanShr_of_update_eq_loanShr (u' := .sym σ₀ τ) hv_upd rfl (by rintro _ _ ⟨⟩)
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r'
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      exact StateRel.toSymbolic
        (by rw [State.lookup_set_ne_root _ _ hne, hlook])
        hplain
        (State.FreshSym.set_of_false hfreshSym (.var x) (by cases isShr <;> rfl))
        (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
        hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    · have hnot_u : ∀ ℓ₀ w, u ≠ .loanShr ℓ₀ w := by
        rintro ℓ₀ w rfl; simp [Val.isPlainVal] at hplain
      have hlook_vh : v_l.lookup vh = some u := by
        rw [← State.lookup_append hlook_l vh]; exact hlook
      have hnot_l := Val.not_loanShr_of_update_non_here hlook_vh hv_upd hnot_u hnot_r
      refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ)
        (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
        (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
        (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
        hlook_l hnot_l hlook_r' hfresh_r hupd_r 0 ?_
      intro ℓ _ _ _ Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
      obtain ⟨v_r'', Ω_r_w, hv_upd', _, hlook_w, hupd_rw, hupd_w_step⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
      rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
      rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with hEq_Ω; subst hEq_Ω
      rw [hlook] at hlook_w
      have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
      have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
      have huniq_w : ((h.step .loanShr).append vh).UniqueAbsIn Ω'_l :=
        (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append]; rfl)
      exact StateRel.toSymbolic
        (by rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
        hplain
        (State.FreshSym.set_of_false (hfreshSym.of_update_loanShr hlook_l hupd_ℓ_l) (.var x) (by cases isShr <;> rfl))
        (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
        hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w)
  · have hlook_eq : Ω_r.lookup h = Ω_l.lookup h := State.lookup_of_update_disjoint hdisj hupd
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ hx_a _ hcases
    have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    have hfs_a : Ω_a.FreshSym σ₀ := by
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _, _, _⟩
      · exact hfreshSym
      · exact hfreshSym.of_update_loanShr hlook_l hupd_a
    exact StateRel.toSymbolic
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      hplain
      (State.FreshSym.set_of_false hfs_a (.var x) (by cases isShr <;> rfl))
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))

private theorem borrowEdge_freshSharedLoan
    (isShr : Bool)
    {Ω_l Ω_r Ω'_r : State} {h h₀ : Hole} {u v_l v_r v'_r : Val} {ℓ₀ ℓ_r : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h₀ = some u)
    (hfreshLoan : Ω_l.FreshLoan ℓ₀)
    (hupd : Ω_l.update h₀ (.loanShr ℓ₀ u) = some Ω_r)
    (hnotLoanShr : ∀ ℓ' w, u ≠ .loanShr ℓ' w)
    (huniq : h₀.UniqueAbsIn Ω_l)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel ((mkBor isShr ℓ_l)) Ω'_l ((mkBor isShr ℓ_r)) Ω'_r := by
  by_cases hp₀ : h₀.IsPrefixOf h
  · have heq := Hole.not_strict_prefix_of_loanShr_not_insideSharedValue
      (State.lookup_of_update hupd) hlook_r hnotShr hp₀
    subst heq
    rw [hlook] at hlook_l; injection hlook_l with hveq; subst hveq
    have hlook_r' := State.lookup_of_update hupd
    rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
    rcases hloan_r with ⟨w_r, heq_r, rfl⟩ | ⟨hnot_r, _, _⟩
    · injection heq_r with hℓ_eq _
      subst hℓ_eq
      rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r'] at hupd_r
      injection hupd_r with hEq; subst hEq
      exact ⟨.loanShr ℓ₀ u, ℓ₀, Ω_r, Or.inr ⟨hnotLoanShr, hfreshLoan, rfl⟩, hupd, ValStateRel.refl _ _⟩
    · exact False.elim (hnot_r ℓ₀ u rfl)
  · by_cases hp : h.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hvh_ne : vh ≠ .here := fun e => hp₀ (by subst e; exact Hole.isPrefixOf_refl _)
      obtain ⟨δ₀, vh', rfl⟩ : ∃ δ₀ vh', vh = Hole.ValHole.prepend δ₀ vh' := by
        rcases Hole.ValHole.cases_head vh with rfl | h
        · exact False.elim (hvh_ne rfl)
        · exact h
      obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ₀ vh') hupd
      have hlook_r' : Ω_r.lookup h = some v_r' := State.lookup_of_update hΩ_upd
      rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
      have houter := Val.outerLoanShr?_of_update_prepend hv_upd
      rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
      · cases v_l with
        | loanShr ℓ_l w_l =>
          simp only [Val.outerLoanShr?, Option.some.injEq] at houter; subst houter
          have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r'
          rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
          have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
          have hne_0r : ℓ₀ ≠ ℓ_r := fun e => by
            subst e
            have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
            simp [Val.containsLoan] at hc
          refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
          have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
          exact StateRel.freshSharedLoan
            (by rw [State.lookup_set_ne_root _ _ hne, hlook])
            (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_0r]))
            (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
            hnotLoanShr ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
        | _ => simp [Val.outerLoanShr?] at houter
      · have hnot_l : ∀ ℓ' w, v_l ≠ .loanShr ℓ' w := by
          rintro ℓ' w rfl
          cases v_r' with
          | loanShr ℓ'' w'' => exact hnot_r ℓ'' w'' rfl
          | _ => simp [Val.outerLoanShr?] at houter
        refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ)
          (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
          (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
          (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
          hlook_l hnot_l hlook_r' hfresh_r hupd_r (ℓ₀ + 1) ?_
        intro ℓ _ _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
        have hne_0ℓ : ℓ₀ ≠ ℓ := Nat.ne_of_lt hle
        obtain ⟨v_r'', Ω_r_w, hv_upd', _, hlook_w, hupd_rw, hupd_w_step⟩ :=
          State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
        rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
        rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with hEq_Ω; subst hEq_Ω
        rw [hlook] at hlook_w
        have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
        have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
        have huniq_w : ((h.step .loanShr).append (Hole.ValHole.prepend δ₀ vh')).UniqueAbsIn Ω'_l :=
          (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append]; rfl)
        exact StateRel.freshSharedLoan
          (by rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
          (State.FreshLoan.set_of_false
            (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_0ℓ hupd_ℓ_l)
            (.var x) (by simp [Val.containsLoan, hne_0ℓ]))
          (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
          hnotLoanShr ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w)
    · have hdisj : h₀.Disjoint h := ⟨hp₀, hp⟩
      have hlook_eq : Ω_r.lookup h = Ω_l.lookup h := State.lookup_of_update_disjoint hdisj hupd
      refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r (ℓ₀ + 1) ?_
      intro ℓ w Ω_a Ω_b x hupd_a hupd_b hlook_a _ _ hx_a _ hcases
      have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
        rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
      obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
      rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
      have hfl_a : Ω_a.FreshLoan ℓ₀ := by
        rcases hcases with ⟨rfl, _⟩ | ⟨rfl, hle, _, _⟩
        · exact hfreshLoan
        · exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l (Nat.ne_of_lt hle) hupd_a
      have hne_0ℓ : ℓ₀ ≠ ℓ := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_a hlook_a
        simp [Val.containsLoan] at hc
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
      exact StateRel.freshSharedLoan
        (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
        (State.FreshLoan.set_of_false hfl_a (.var x) (by simp [Val.containsLoan, hne_0ℓ]))
        (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
        hnotLoanShr ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))

private theorem borrowEdge_reborrowMutBorrow
    (isShr : Bool)
    {Ω_l Ω₁ Ω'_r : State} {x_p : Var} {h h₀ : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {u v_l v_r v'_r : Val}
    {τ : Ty} {u₀ : Unnamed}
    (hroot : h.root = .id (.var x_p))
    (hnotAbs : h.insideAbs = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h₀ = some (.borrowMut ℓ₀ u))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h₀ (.borrowMut ℓ₁ u) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u₀) = none)
    (hsize : u.sizeof = τ.sizeof)
    (huniq : h₀.UniqueAbsIn Ω_l)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).lookup h = some v_r)
    (hloan_r : SharedLoanStep (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) v_r v'_r ℓ_r)
    (hupd_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel ((mkBor isShr ℓ_l)) Ω'_l ((mkBor isShr ℓ_r)) Ω'_r := by
  have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
  have hne_uv : ∀ x : Var, Ident.unnamed u₀ ≠ Ident.var x := fun _ e => by cases e
  have hlook₁ : Ω₁.lookup h = some v_r := by
    rwa [State.lookup_set_ne_root _ _ hne_hu] at hlook_r
  by_cases hp : h.IsPrefixOf h₀
  · -- `h₀ = h.append vh` (including `h₀ = h`)
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd
    have hlook₁' : Ω₁.lookup h = some v_r' := State.lookup_of_update hΩ_upd
    rw [hlook₁'] at hlook₁; injection hlook₁ with hveq; subst hveq
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · obtain ⟨w_l, rfl⟩ := Val.loanShr_of_update_eq_loanShr (u' := .borrowMut ℓ₁ u) hv_upd rfl (by rintro _ _ ⟨⟩)
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      rw [State.set_set_comm Ω₁ _ _ (hne_uv x)]
      exact StateRel.reborrowMutBorrow
        (by rw [State.lookup_set_ne_root _ _ hne, hlook])
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_1r]))
        (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
        (by rw [State.set_ne _ _ (hne_uv x), hfreshAnon])
        hsize ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    · have hlook_vh : v_l.lookup vh = some (.borrowMut ℓ₀ u) := by
        rw [← State.lookup_append hlook_l vh]; exact hlook
      have hnot_l := Val.not_loanShr_of_update_non_here hlook_vh hv_upd (by rintro _ _ ⟨⟩) hnot_r
      refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ)
        (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
        (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
        (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
        hlook_l hnot_l hlook_r hfresh_r hupd_r (ℓ₁ + 1) ?_
      intro ℓ _ _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
      have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt hle
      obtain ⟨Ω₁_ℓ, hupd₁_ℓ, _⟩ := State.update_lookup_self hlook₁' (.loanShr ℓ v_r')
      have hupd_set_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update h (.loanShr ℓ v_r') =
          some (Ω₁_ℓ.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
        rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_ℓ]; rfl
      rw [hupd_set_r] at hupd_ℓ_r; injection hupd_ℓ_r with hEq_r; subst hEq_r
      obtain ⟨v_r'', Ω₁_w, hv_upd', _, hlook_w, hupd_1w, hupd_w_step⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
      rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
      rw [hupd₁_ℓ] at hupd_1w; injection hupd_1w with hEq_Ω; subst hEq_Ω
      rw [hlook] at hlook_w
      have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
      have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
      have huniq_w : ((h.step .loanShr).append vh).UniqueAbsIn Ω'_l :=
        (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append]; rfl)
      have hfreshAnon_w : Ω₁_ℓ (.unnamed u₀) = none := by
        rw [State.update_apply_ne_root hupd₁_ℓ hne_hu, hfreshAnon]
      rw [State.set_set_comm Ω₁_ℓ _ _ (hne_uv x)]
      exact StateRel.reborrowMutBorrow
        (by rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
        (State.FreshLoan.set_of_false
          (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
          (.var x) (by simp [Val.containsLoan, hne_1ℓ]))
        (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
        (by rw [State.set_ne _ _ (hne_uv x), hfreshAnon_w])
        hsize ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w)
  · by_cases hp₀ : h₀.IsPrefixOf h
    · -- `h₀` is a strict prefix of `h`: `h = (h₀.step .borrowMut).append vh'`, so `v_l = v_r`!
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
      have hvh_ne : vh ≠ .here := fun e => hp (by subst e; exact Hole.isPrefixOf_refl _)
      obtain ⟨δ₀, vh', rfl⟩ : ∃ δ₀ vh', vh = Hole.ValHole.prepend δ₀ vh' := by
        rcases Hole.ValHole.cases_head vh with rfl | hh
        · exact False.elim (hvh_ne rfl)
        · exact hh
      have hlook_l_vh : (Val.borrowMut ℓ₀ u).lookup (Hole.ValHole.prepend δ₀ vh') = some v_l := by
        rw [← State.lookup_append hlook]; exact hlook_l
      rw [Val.lookup_prepend] at hlook_l_vh
      cases δ₀ <;> simp [Val.lookup] at hlook_l_vh
      have hlook₁_h₀ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ u) := State.lookup_of_update hupd
      have hlook₁_vh : (Val.borrowMut ℓ₁ u).lookup (Hole.ValHole.prepend .borrowMut vh') = some v_r := by
        rw [← State.lookup_append hlook₁_h₀]; exact hlook₁
      rw [Val.lookup_prepend] at hlook₁_vh
      simp [Val.lookup] at hlook₁_vh
      have hv_eq : v_l = v_r := by rw [hlook_l_vh] at hlook₁_vh; exact Option.some.inj hlook₁_vh
      subst hv_eq
      rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
      · have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
        rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
        have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
        have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
          subst e
          have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
          simp [Val.containsLoan] at hc
        refine ⟨.loanShr ℓ_r w_r, ℓ_r, Ω_l, Or.inl ⟨w_r, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
        have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
        rw [State.set_set_comm Ω₁ _ _ (hne_uv x)]
        exact StateRel.reborrowMutBorrow
          (by rw [State.lookup_set_ne_root _ _ hne, hlook])
          (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_1r]))
          (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
          (by rw [State.set_ne _ _ (hne_uv x), hfreshAnon])
          hsize ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
      · refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ)
          (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
          (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
          (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
          hlook_l hnot_r hlook_r hfresh_r hupd_r (ℓ₁ + 1) ?_
        intro ℓ _ _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
        have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt hle
        obtain ⟨u', hu'_upd, _⟩ := Val.update_lookup_self u vh' hlook_l_vh (.loanShr ℓ v_l)
        have hu'_sz : u'.sizeof = τ.sizeof :=
          (Val.update_sizeof_eq hlook_l_vh hu'_upd rfl).trans hsize
        have hlook_step_l : Ω_l.lookup (h₀.step .borrowMut) = some u := by simp [State.lookup, hlook]
        have hlook_step₁ : Ω₁.lookup (h₀.step .borrowMut) = some u := by simp [State.lookup, hlook₁_h₀]
        have hupd_l_eq : Ω_l.update h₀ (.borrowMut ℓ₀ u') = some Ω'_l := by
          rw [Hole.append_prepend, State.update_append hlook_step_l vh' hu'_upd] at hupd_ℓ_l
          simpa [State.update, hlook] using hupd_ℓ_l
        obtain ⟨Ω₁_ℓ, hupd₁_ℓ, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ v_l)
        have hupd_set_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update
            (h₀.append (Hole.ValHole.prepend .borrowMut vh')) (.loanShr ℓ v_l) =
            some (Ω₁_ℓ.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
          rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_ℓ]; rfl
        rw [hupd_set_r] at hupd_ℓ_r; injection hupd_ℓ_r with hEq_r; subst hEq_r
        have hupd₁_eq : Ω'_l.update h₀ (.borrowMut ℓ₁ u') = some Ω₁_ℓ := by
          rw [Hole.append_prepend, State.update_append hlook_step₁ vh' hu'_upd] at hupd₁_ℓ
          simp only [State.update, hlook₁_h₀] at hupd₁_ℓ
          rw [State.update_idem hupd_l_eq, ← State.update_idem hupd]
          exact hupd₁_ℓ
        have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
        have hlook'_h₀ : Ω'_l.lookup h₀ = some (.borrowMut ℓ₀ u') := State.lookup_of_update hupd_l_eq
        have hne_h₀ := State.root_ne_id_of_lookup_of_eq_none hlook'_h₀ hx'_l
        have hfreshAnon_ℓ : Ω₁_ℓ (.unnamed u₀) = none := by
          rw [State.update_apply_ne_root hupd₁_ℓ hne_hu, hfreshAnon]
        rw [State.set_set_comm Ω₁_ℓ _ _ (hne_uv x)]
        exact StateRel.reborrowMutBorrow
          (by rw [State.lookup_set_ne_root _ _ hne_h₀, hlook'_h₀])
          (State.FreshLoan.set_of_false
            (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
            (.var x) (by simp [Val.containsLoan, hne_1ℓ]))
          (by rw [State.update_set_ne_root _ _ _ hne_h₀, hupd₁_eq]; rfl)
          (by rw [State.set_ne _ _ (hne_uv x), hfreshAnon_ℓ])
          hu'_sz ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_ℓ_l))
    · have hdisj : h₀.Disjoint h := ⟨hp₀, hp⟩
      have hlook_eq : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).lookup h = Ω_l.lookup h := by
        rw [State.lookup_set_ne_root _ _ hne_hu, State.lookup_of_update_disjoint hdisj hupd]
      refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r (ℓ₁ + 1) ?_
      intro ℓ w Ω_a Ω_b x hupd_a hupd_b hlook_a _ _ hx_a _ hcases
      obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ w)
      have hupd_set_b : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update h (.loanShr ℓ w) =
          some (Ω₁_b.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
        rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_b]; rfl
      rw [hupd_set_b] at hupd_b; injection hupd_b with hEq_b; subst hEq_b
      have hlook_a_h₀ : Ω_a.lookup h₀ = some (.borrowMut ℓ₀ u) := by
        rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
      obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
      rw [hupd₁_b] at h₂; injection h₂ with hEq; subst hEq
      have hfl_a : Ω_a.FreshLoan ℓ₁ := by
        rcases hcases with ⟨rfl, _⟩ | ⟨rfl, hle, _, _⟩
        · exact hfreshLoan
        · exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l (Nat.ne_of_lt hle) hupd_a
      have hne_1ℓ : ℓ₁ ≠ ℓ := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_a hlook_a
        simp [Val.containsLoan] at hc
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
      have hfreshAnon_b : Ω₁_b (.unnamed u₀) = none := by
        rw [State.update_apply_ne_root hupd₁_b hne_hu, hfreshAnon]
      rw [State.set_set_comm Ω₁_b _ _ (hne_uv x)]
      exact StateRel.reborrowMutBorrow
        (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
        (State.FreshLoan.set_of_false hfl_a (.var x) (by simp [Val.containsLoan, hne_1ℓ]))
        (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
        (by rw [State.set_ne _ _ (hne_uv x), hfreshAnon_b])
        hsize ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))

private theorem Val.outerLoanShr?_of_update_nonLoanShr
    {v u u' v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh u' = some v')
    (hu : u.outerLoanShr? = none)
    (hu' : u'.outerLoanShr? = none) :
    v'.outerLoanShr? = v.outerLoanShr? := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hu'.trans hu.symm
  · exact Val.outerLoanShr?_of_update_prepend hupd

private theorem RewriteBorrowShr.lookup_outerLoanShr?_eq
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ v₂.outerLoanShr? = v₁.outerLoanShr? := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, rfl⟩
  | @step Ω_a Ω_b h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, heq_a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_a hlook_b (Val.isAtomic_borrowShr ℓ₀) with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        (Val.outerLoanShr?_of_update_nonLoanShr hlook_vh hv_upd rfl rfl).trans heq_a⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], heq_a⟩

private theorem RewriteBorrowShrRes.lookup_outerLoanShr?_eq
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ v₂.outerLoanShr? = v₁.outerLoanShr? := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, rfl⟩
  | @stepShr Ω_a Ω_b h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, heq_a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_a hlook_b (Val.isAtomic_borrowShr ℓ₀) with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        (Val.outerLoanShr?_of_update_nonLoanShr hlook_vh hv_upd rfl rfl).trans heq_a⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], heq_a⟩
  | @stepRes Ω_a Ω_b h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, heq_a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_a hlook_b (Val.isAtomic_borrowRes ℓ₀) with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowRes ℓ₀) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        (Val.outerLoanShr?_of_update_nonLoanShr hlook_vh hv_upd rfl rfl).trans heq_a⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], heq_a⟩

private theorem Hole.insideSharedValue_mono_append {h : Hole} (vh : ValHole)
    (hin : h.insideSharedValue = Bool.true) :
    (h.append vh).insideSharedValue = Bool.true := by
  induction vh with
  | here => exact hin
  | step _ δ ih =>
    cases δ <;> simp [Hole.append, Hole.insideSharedValue, ih]

private theorem List.map_set_eq_of_getElem?_priv {α β : Type _} (xs : List α) (idx : Nat)
    {u₀ : α} (w₀ : α) (g : α → β)
    (hget : xs[idx]? = some u₀) (hgeq : g w₀ = g u₀) :
    (xs.set idx w₀).map g = xs.map g := by
  induction xs generalizing idx with
  | nil => simp at hget
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [hgeq]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      simp [ih i hget]

private theorem State.UniqueAbsAt.eq_of_findAbs?_priv {Ω : State} {absId : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt absId) (hf : Ω.findAbs? absId = some A) :
    ∀ B ∈ Ω.abs, (B.absId == absId) = Bool.true → B = A := by
  simp only [State.UniqueAbsAt, State.findAbs?] at huniq hf
  generalize Ω.abs = As at huniq hf
  induction As with
  | nil => simp at hf
  | cons C As ih =>
    simp only [List.find?] at hf
    cases hc : C.absId == absId
    · rw [hc] at hf
      have huniq' : As.countP (fun B => B.absId == absId) ≤ 1 := by
        simpa [List.countP_cons, hc] using huniq
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rw [hc] at hBeq; cases hBeq
      · exact ih huniq' hf B hB_tl hBeq
    · rw [hc] at hf; simp only [Option.some.injEq] at hf; subst hf
      have hzero : As.countP (fun B => B.absId == absId) = 0 := by
        simp only [List.countP_cons, hc, ↓reduceIte] at huniq; omega
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rfl
      · exfalso
        have hnone := List.countP_eq_zero.mp hzero B hB_tl
        exact hnone hBeq

private theorem State.map_countBorrowMut_of_update_same_count
    {Ω₀ Ω₁ : State} {h₀ : Hole} {u₀ w₀ : Val} (ℓ_old : Loan)
    (huniq : h₀.UniqueAbsIn Ω₀)
    (hl₀ : Ω₀.lookup h₀ = some u₀)
    (hu₀ : Ω₀.update h₀ w₀ = some Ω₁)
    (hcnt_eq : w₀.countBorrowMut ℓ_old = u₀.countBorrowMut ℓ_old)
    (hcon_eq : w₀.containsBorrowMut ℓ_old = u₀.containsBorrowMut ℓ_old)
    (hlm_eq : w₀.containsLoanMut ℓ_old = u₀.containsLoanMut ℓ_old)
    (hls_eq : w₀.containsLoanShr ℓ_old = u₀.containsLoanShr ℓ_old) :
    (∀ id, (Ω₁ id).map (Val.countBorrowMut ℓ_old) = (Ω₀ id).map (Val.countBorrowMut ℓ_old)) ∧
    (∀ id, (Ω₁ id).map (fun v => v.containsBorrowMut ℓ_old) = (Ω₀ id).map (fun v => v.containsBorrowMut ℓ_old)) ∧
    (Ω₁.containsLoanMut ℓ_old ↔ Ω₀.containsLoanMut ℓ_old) ∧
    (Ω₁.containsLoanShr ℓ_old ↔ Ω₀.containsLoanShr ℓ_old) ∧
    (Ω₁.absCountBorrowMut ℓ_old = Ω₀.absCountBorrowMut ℓ_old) ∧
    (Ω₁.abs.map (fun A => A.containsBorrowMut ℓ_old) = Ω₀.abs.map (fun A => A.containsBorrowMut ℓ_old)) := by
  induction h₀ generalizing u₀ w₀ Ω₁ with
  | id i =>
    simp only [State.lookup] at hl₀
    simp only [State.update, Option.some.injEq] at hu₀
    subst hu₀
    refine ⟨fun id => ?_, fun id => ?_, ?_, ?_, rfl, rfl⟩
    · simp only [State.set_apply]; split
      · rename_i heq; rw [eq_of_beq heq, hl₀]; simp [hcnt_eq]
      · rfl
    · simp only [State.set_apply]; split
      · rename_i heq; rw [eq_of_beq heq, hl₀]; simp [hcon_eq]
      · rfl
    · simp only [State.containsLoanMut, State.set_apply]; constructor <;>
        rintro (⟨id, v, hid, hv⟩ | hA)
      · split at hid
        · cases hid; exact Or.inl ⟨i, u₀, hl₀, by rwa [← hlm_eq]⟩
        · exact Or.inl ⟨id, v, hid, hv⟩
      · exact Or.inr hA
      · by_cases heq : id == i
        · rw [eq_of_beq heq] at hid; rw [hl₀] at hid; cases hid
          exact Or.inl ⟨i, w₀, by simp, by rwa [hlm_eq]⟩
        · exact Or.inl ⟨id, v, by simp [heq, hid], hv⟩
      · exact Or.inr hA
    · simp only [State.containsLoanShr, State.set_apply]; constructor <;>
        rintro (⟨id, v, hid, hv⟩ | hA)
      · split at hid
        · cases hid; exact Or.inl ⟨i, u₀, hl₀, by rwa [← hls_eq]⟩
        · exact Or.inl ⟨id, v, hid, hv⟩
      · exact Or.inr hA
      · by_cases heq : id == i
        · rw [eq_of_beq heq] at hid; rw [hl₀] at hid; cases hid
          exact Or.inl ⟨i, w₀, by simp, by rwa [hls_eq]⟩
        · exact Or.inl ⟨id, v, by simp [heq, hid], hv⟩
      · exact Or.inr hA
  | abs absId idx =>
    simp only [State.lookup] at hl₀
    simp only [State.update] at hu₀
    cases hf : Ω₀.findAbs? absId with
    | none => simp [hf] at hl₀
    | some A =>
      simp only [hf] at hl₀ hu₀
      split at hu₀ <;> try contradiction
      simp only [Option.some.injEq] at hu₀
      subst hu₀
      have hAe := State.UniqueAbsAt.eq_of_findAbs?_priv huniq hf
      let A' : RegionAbs := { absId := A.absId, regions := A.regions, vals := A.vals.set idx w₀ }
      have hany_eq : ∀ (g : Val → Bool),
          g w₀ = g u₀ → (A.vals.set idx w₀).any g = A.vals.any g := by
        intro g hgeq
        have hm := List.map_set_eq_of_getElem?_priv A.vals idx w₀ g hl₀ hgeq
        have hany_map : ∀ (xs : List Val), xs.any g = (xs.map g).any id := by
          intro xs; induction xs with
          | nil => rfl
          | cons _ _ ih => simp only [List.any_cons, List.map_cons, id]; rw [ih]
        rw [hany_map, hm, ← hany_map]
      have hlm_A : A'.containsLoanMut ℓ_old = A.containsLoanMut ℓ_old :=
        hany_eq (fun v => v.containsLoanMut ℓ_old) hlm_eq
      have hls_A : A'.containsLoanShr ℓ_old = A.containsLoanShr ℓ_old :=
        hany_eq (fun v => v.containsLoanShr ℓ_old) hls_eq
      have hbm_A : A'.containsBorrowMut ℓ_old = A.containsBorrowMut ℓ_old :=
        hany_eq (fun v => v.containsBorrowMut ℓ_old) hcon_eq
      have hcnt_A : A'.countBorrowMut ℓ_old = A.countBorrowMut ℓ_old := by
        simp only [A', RegionAbs.countBorrowMut,
          List.map_set_eq_of_getElem?_priv A.vals idx w₀ (Val.countBorrowMut ℓ_old) hl₀ hcnt_eq]
      refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · simp only [State.containsLoanMut, State.updateAbsVals, List.mem_map]; constructor
        · rintro (hE | ⟨B', ⟨B, hB, rfl⟩, hc⟩)
          · exact Or.inl hE
          · split at hc
            · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact Or.inr ⟨B, hB, hlm_A ▸ hc⟩
            · exact Or.inr ⟨B, hB, hc⟩
        · rintro (hE | ⟨B, hB, hc⟩)
          · exact Or.inl hE
          · refine Or.inr ⟨_, ⟨B, hB, rfl⟩, ?_⟩
            split
            · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact hlm_A.symm ▸ hc
            · exact hc
      · simp only [State.containsLoanShr, State.updateAbsVals, List.mem_map]; constructor
        · rintro (hE | ⟨B', ⟨B, hB, rfl⟩, hc⟩)
          · exact Or.inl hE
          · split at hc
            · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact Or.inr ⟨B, hB, hls_A ▸ hc⟩
            · exact Or.inr ⟨B, hB, hc⟩
        · rintro (hE | ⟨B, hB, hc⟩)
          · exact Or.inl hE
          · refine Or.inr ⟨_, ⟨B, hB, rfl⟩, ?_⟩
            split
            · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact hls_A.symm ▸ hc
            · exact hc
      · simp only [State.absCountBorrowMut, State.updateAbsVals]
        congr 1
        rw [List.map_map]
        exact List.map_congr_left fun B hB => by
          simp only [Function.comp]
          split
          · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact hcnt_A
          · rfl
      · simp only [State.updateAbsVals, List.map_map]
        exact List.map_congr_left fun B hB => by
          simp only [Function.comp]
          split
          · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact hbm_A
          · rfl
  | step h₀' δ ih =>
    cases δ <;> simp only [State.lookup] at hl₀ <;> simp only [State.update] at hu₀ <;>
      split at hl₀ <;> try contradiction
    all_goals
      rename_i hm; cases hl₀; rw [hm] at hu₀
      exact ih huniq hm hu₀
        (by simp [Val.countBorrowMut, hcnt_eq])
        (by simp [Val.containsBorrowMut, hcon_eq])
        (by simp [Val.containsLoanMut, hlm_eq])
        (by simp [Val.containsLoanShr, hls_eq])

private theorem State.validSubstLoan_of_update_loanShr_ne
    {Ω₀ Ω₁ : State} {h₀ : Hole} {u₀ : Val} {ℓ ℓ_old : Loan}
    (huniq : h₀.UniqueAbsIn Ω₀)
    (hl₀ : Ω₀.lookup h₀ = some u₀)
    (hne : ℓ_old ≠ ℓ)
    (hu₀ : Ω₀.update h₀ (.loanShr ℓ u₀) = some Ω₁)
    (hvalid : Ω₀.ValidSubstLoan ℓ_old) :
    Ω₁.ValidSubstLoan ℓ_old := by
  have hbeq : (ℓ_old == ℓ) = Bool.false := beq_false_of_ne hne
  obtain ⟨hcnt_env, hbm_env, hlm_iff, hls_iff, habs_cnt, _⟩ :=
    State.map_countBorrowMut_of_update_same_count ℓ_old huniq hl₀ hu₀ rfl rfl rfl
      (by simp [Val.containsLoanShr, hbeq])
  rcases hvalid with ⟨hlm, ⟨hcnt, hpair, habs_ub, hcross⟩, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · refine Or.inl ⟨hlm_iff.mpr hlm, ⟨?_, ?_, by rw [habs_cnt]; exact habs_ub, ?_⟩,
      fun h => hnls (hls_iff.mp h),
      State.not_containsBorrowShrRes_of_update_loanShr hnbr hl₀ hu₀⟩
    · intro id v hv
      have hm := hcnt_env id; rw [hv] at hm
      cases h₀_id : Ω₀ id with
      | none => rw [h₀_id] at hm; cases hm
      | some v₀ => rw [h₀_id] at hm; simp only [Option.map, Option.some.injEq] at hm; rw [hm]; exact hcnt id v₀ h₀_id
    · intro id₁ id₂ v₁ v₂ hne_id hv₁ hv₂ hc₁
      have hm₁ := hbm_env id₁; rw [hv₁] at hm₁
      have hm₂ := hbm_env id₂; rw [hv₂] at hm₂
      cases h₀_1 : Ω₀ id₁ <;> rw [h₀_1] at hm₁ <;> try cases hm₁
      cases h₀_2 : Ω₀ id₂ <;> rw [h₀_2] at hm₂ <;> try cases hm₂
      rename_i w₁ w₂
      simp only [Option.map, Option.some.injEq] at hm₁ hm₂
      rw [hm₂]
      exact hpair id₁ id₂ w₁ w₂ hne_id h₀_1 h₀_2 (hm₁ ▸ hc₁)
    · rintro ⟨⟨id, v, hv, hc⟩, habs₁⟩
      have hm := hbm_env id; rw [hv] at hm
      cases h₀_id : Ω₀ id <;> rw [h₀_id] at hm <;> try cases hm
      rename_i v₀; simp only [Option.map, Option.some.injEq] at hm
      exact hcross ⟨⟨id, v₀, h₀_id, hm ▸ hc⟩, habs_cnt ▸ habs₁⟩
  · exact Or.inr ⟨hls_iff.mpr hls,
      State.not_containsLoanMut_of_update_loanShr hnlm hl₀ hu₀,
      State.not_containsBorrowMut_of_update_loanShr hnbm hl₀ hu₀⟩

private theorem borrowEdge_substLoan
    (isShr : Bool)
    {Ω_l Ω'_r : State} {h : Hole} {v_l v_r v'_r : Val} {ℓ_new ℓ_old ℓ_r : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hfresh : Ω_l.FreshLoan ℓ_new)
    (hvalid : Ω_l.ValidSubstLoan ℓ_old)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : (Ω_l.substLoan ℓ_new ℓ_old).lookup h = some v_r)
    (hloan_r : SharedLoanStep (Ω_l.substLoan ℓ_new ℓ_old) v_r v'_r ℓ_r)
    (hupd_r : (Ω_l.substLoan ℓ_new ℓ_old).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel ((mkBor isShr ℓ_l)) Ω'_l ((mkBor isShr ℓ_r)) Ω'_r := by
  have hlook_sub : (Ω_l.substLoan ℓ_new ℓ_old).lookup h = some (v_l.substLoan ℓ_new ℓ_old) := by
    rw [State.lookup_substLoan_eq, hlook_l]; rfl
  rw [hlook_sub] at hlook_r; injection hlook_r with hveq; subst hveq
  rcases hloan_r with ⟨w_r, heq_r, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · cases v_l with
    | loanShr ℓ_l w_l =>
      simp only [Val.substLoan, Val.loanShr.injEq] at heq_r
      obtain ⟨hℓ_map, _⟩ := heq_r
      subst hℓ_map
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_sub
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      have hne_ln : ℓ_l ≠ ℓ_new := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfresh hlook_l
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_l w_l, ℓ_l, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hvalid_set : (Ω_l.set (.var x) ((mkBor isShr ℓ_l))).ValidSubstLoan ℓ_old := by
        by_cases heq_old : ℓ_l = ℓ_old
        · subst heq_old
          have hshr_l : Ω_l.containsLoanShr ℓ_l :=
            (State.containsLoanShr_iff_anyValTree _ ℓ_l).mpr
              (State.AnyValTree.of_lookup hlook_l (by simp [Val.treeSum, fLoanShr]))
          obtain ⟨hnlm, hnbm⟩ := hnoMixed ℓ_l hshr_l
          have hne_hx := State.root_ne_id_of_lookup_of_eq_none hlook_l hx_l
          have hlook_set : (Ω_l.set (.var x) ((mkBor isShr ℓ_l))).lookup h = some (.loanShr ℓ_l w_l) := by
            rw [State.lookup_set_ne_root _ _ hne_hx, hlook_l]
          exact Or.inr ⟨(State.containsLoanShr_iff_anyValTree _ ℓ_l).mpr
              (State.AnyValTree.of_lookup hlook_set (by simp [Val.treeSum, fLoanShr])),
            State.not_containsLoanMut_set_of_false hnlm (.var x) (by cases isShr <;> rfl),
            State.not_containsBorrowMut_set_of_false hnbm (.var x) (by cases isShr <;> rfl)⟩
        · exact State.ValidSubstLoan.set_of_copyVal hx_l (by cases isShr <;> rfl) (by cases isShr <;> rfl) (by cases isShr <;> rfl)
            (fun _ => by simp [Val.containsBorrowShrRes, Ne.symm heq_old]) hvalid
      have hstep := StateRel.substLoan (ℓ_new := ℓ_new) (ℓ_old := ℓ_old)
        (State.FreshLoan.set_of_false hfresh (.var x) (by simp [Val.containsLoan, hne_ln.symm]))
        hvalid_set
      rw [State.substLoan_set_comm] at hstep
      simpa [Val.substLoan] using hstep
    | _ => simp [Val.substLoan] at heq_r
  · have hnot_l : ∀ ℓ' w, v_l ≠ .loanShr ℓ' w := by
      rintro ℓ' w rfl
      exact hnot_r (if ℓ' == ℓ_old then ℓ_new else ℓ') (w.substLoan ℓ_new ℓ_old) rfl
    refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ)
      (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
      (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
      (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
      hlook_l hnot_l hlook_sub hfresh_r hupd_r (max (ℓ_new + 1) (ℓ_old + 1)) ?_
    intro ℓ _ _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
    have hne_new : ℓ_new ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_left _ _) hle))
    have hne_old : ℓ_old ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_right _ _) hle))
    have hcomm := State.update_substLoan_comm hupd_ℓ_l ℓ_new ℓ_old
    have hbeq : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne hne_old.symm
    simp only [Val.substLoan, hbeq, Bool.false_eq_true, ↓reduceIte] at hcomm
    rw [hupd_ℓ_r] at hcomm; injection hcomm with hEq; subst hEq
    have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
    have huniq_h : h.UniqueAbsIn Ω_l := by
      have hnone : ∀ (h₀ : Hole), h₀.insideAbs = Bool.false → h₀.absId? = none := by
        intro h₀ hn
        induction h₀ with
        | id _ => rfl
        | abs _ _ => cases hn
        | step _ _ ih => exact ih hn
      simp [Hole.UniqueAbsIn, hnone h hnotAbs]
    have hvalid' : Ω'_l.ValidSubstLoan ℓ_old :=
      State.validSubstLoan_of_update_loanShr_ne huniq_h hlook_l hne_old hupd_ℓ_l hvalid
    have hvalid_set : (Ω'_l.set (.var x) ((mkBor isShr ℓ))).ValidSubstLoan ℓ_old :=
      State.ValidSubstLoan.set_of_copyVal hx'_l (by cases isShr <;> rfl) (by cases isShr <;> rfl) (by cases isShr <;> rfl)
        (fun _ => by simp [Val.containsBorrowShrRes, hne_old]) hvalid'
    have hfresh' : Ω'_l.FreshLoan ℓ_new :=
      State.freshLoan_of_update_loanShr_ne hfresh hlook_l hne_new hupd_ℓ_l
    have hstep := StateRel.substLoan (ℓ_new := ℓ_new) (ℓ_old := ℓ_old)
      (State.FreshLoan.set_of_false hfresh' (.var x) (by simp [Val.containsLoan, hne_new]))
      hvalid_set
    rw [State.substLoan_set_comm] at hstep
    simpa [Val.substLoan, hbeq] using hstep

private theorem State.lookup_pushAbs_of_not_insideAbs
    (Ω : State) (A : RegionAbs) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hnotAbs]

private theorem State.update_pushAbs_of_not_insideAbs
    (Ω : State) (A : RegionAbs) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbs A).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbs A) := by
  induction h generalizing w with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step h' δ ih =>
    have hlook_eq := State.lookup_pushAbs_of_not_insideAbs Ω A (h := h') hnotAbs
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hnotAbs]

private theorem borrowEdge_splitSharedLoan
    (isShr : Bool)
    {Ω_l Ω₁ Ω_r Ω'_r : State} {h h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {w v_l v_r v'_r : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hinShr : h_loan.insideSharedValue = Bool.true)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ w))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ w)) = some Ω₁)
    (hnoInner : w.containsLoanShr ℓ₀ = Bool.false ∧ w.containsLoanMut ℓ₀ = Bool.false ∧ w.containsBorrowMut ℓ₀ = Bool.false)
    (hnoOuter : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ₀ ∧ ¬ Ω_c.containsLoanMut ℓ₀ ∧ ¬ Ω_c.containsBorrowMut ℓ₀)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω_r)
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel ((mkBor isShr ℓ_l)) Ω'_l ((mkBor isShr ℓ_r)) Ω'_r := by
  have hnot_p₀ : ¬ h_loan.IsPrefixOf h := by
    intro hp₀
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
    rw [Hole.insideSharedValue_mono_append vh hinShr] at hnotShr
    cases hnotShr
  have h1_info : ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.outerLoanShr? = v_l.outerLoanShr? := by
    by_cases hp : h.IsPrefixOf h_loan
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp only [Hole.append] at hinShr; rw [hinShr] at hnotShr; cases hnotShr
      · obtain ⟨v₁, hv₁, hΩ₁⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ₀ vh') hupd
        exact ⟨v₁, State.lookup_of_update hΩ₁, Val.outerLoanShr?_of_update_prepend hv₁⟩
    · have hdisj : h_loan.Disjoint h := ⟨hnot_p₀, hp⟩
      exact ⟨v_l, by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l], rfl⟩
  obtain ⟨v₁, hlook₁, hout₁⟩ := h1_info
  obtain ⟨v₂, hlook₂, hout₂⟩ := hrew.lookup_outerLoanShr?_eq hlook₁
  rw [hlook₂] at hlook_r; injection hlook_r with hveq; subst hveq
  have hout : v₂.outerLoanShr? = v_l.outerLoanShr? := hout₂.trans hout₁
  rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · cases v_l with
    | loanShr ℓ_l w_l =>
      simp only [Val.outerLoanShr?, Option.some.injEq] at hout; subst hout
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook₂
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
      refine StateRel.splitSharedLoan hinShr
        (by rw [State.lookup_set_ne_root _ _ hne, hlook])
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_1r]))
        (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
        hnoInner ?_
        (hrew.set_ne_root hx₁ ((mkBor isShr ℓ_r)))
        ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
      intro Ω_c' hupd_c'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := hnoOuter Ω_c hupd_c
      exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
        State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
        State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩
    | _ => simp [Val.outerLoanShr?] at hout
  · have hnot_l : ∀ ℓ' y, v_l ≠ .loanShr ℓ' y := by
      rintro ℓ' y rfl
      cases v₂ with
      | loanShr ℓ'' y'' => exact hnot_r ℓ'' y'' rfl
      | _ => simp [Val.outerLoanShr?] at hout
    refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ)
      (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
      (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
      (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
      hlook_l hnot_l hlook₂ hfresh_r hupd_r (max (ℓ₀ + 1) (ℓ₁ + 1)) ?_
    intro ℓ _ _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
    have hne_0ℓ : ℓ₀ ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_left _ _) hle))
    have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_right _ _) hle))
    have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
    -- Relocate `h_loan` across wrapping `h` in `.loanShr ℓ v_l`
    have hreloc : ∃ h_loan' Ω₁_w,
        h_loan'.insideSharedValue = Bool.true ∧
        h_loan'.UniqueAbsIn Ω'_l ∧
        Ω'_l.lookup h_loan' = some (.loanShr ℓ₀ w) ∧
        Ω'_l.update h_loan' (.loanShr ℓ₀ (.loanShr ℓ₁ w)) = some Ω₁_w ∧
        Ω₁.update h (.loanShr ℓ v₁) = some Ω₁_w ∧
        (∀ Ω_c', Ω'_l.update h_loan' (.lit .unit) = some Ω_c' →
          ¬ Ω_c'.containsLoanShr ℓ₀ ∧ ¬ Ω_c'.containsLoanMut ℓ₀ ∧ ¬ Ω_c'.containsBorrowMut ℓ₀) := by
      by_cases hp : h.IsPrefixOf h_loan
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        obtain ⟨v₁', Ω₁_w, _, hlook₁', hlook_w, hupd_1w, hupd_w_step⟩ :=
          State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
        rw [hlook₁] at hlook₁'; injection hlook₁' with heqv; subst heqv
        rw [hlook] at hlook_w
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        obtain ⟨v_c, Ω_c_w, _, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
          State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd_c
        refine ⟨(h.step .loanShr).append vh, Ω₁_w,
          Hole.insideSharedValue_step_loanShr_append h vh,
          (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append]; rfl),
          hlook_w, hupd_w_step, hupd_1w, ?_⟩
        intro Ω_c' hc'
        rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
        obtain ⟨h₁, h₂, h₃⟩ := hnoOuter Ω_c hupd_c
        exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct hne_0ℓ hupd_cw,
          State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
          State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
      · have hdisj : h_loan.Disjoint h := ⟨hnot_p₀, hp⟩
        obtain ⟨Ω₁_w, _, hlook_w, hupd_1w, hupd_w_step⟩ :=
          State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd
        rw [hlook] at hlook_w
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        obtain ⟨Ω_c_w, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
          State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd_c
        refine ⟨h_loan, Ω₁_w, hinShr, huniq.of_update hupd_ℓ_l, hlook_w, hupd_w_step, ?_, ?_⟩
        · have hv_eq : v₁ = v_l := by
            rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l] at hlook₁
            exact (Option.some.inj hlook₁).symm
          rwa [hv_eq]
        · intro Ω_c' hc'
          rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
          obtain ⟨h₁, h₂, h₃⟩ := hnoOuter Ω_c hupd_c
          exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct hne_0ℓ hupd_cw,
            State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
            State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
    obtain ⟨h_loan', Ω₁_w, hinShr', huniq', hlook_w, hupd_w_step, hupd_1w, hnoOuter'⟩ := hreloc
    obtain ⟨v₂', Ω_r_w, hlook₂', hupd_rw, hrew_w⟩ := hrew.of_wrapLoanShr hlook₁ hupd_1w
    rw [hlook₂] at hlook₂'; injection hlook₂' with heqv; subst heqv
    rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with heqΩ; subst heqΩ
    have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
    have hx₁_w : Ω₁_w (.var x) = none := (State.update_eq_none_iff hlook_w hupd_w_step (.var x)).mpr hx'_l
    refine StateRel.splitSharedLoan hinShr'
      (by rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
      (State.FreshLoan.set_of_false
        (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
        (.var x) (by simp [Val.containsLoan, hne_1ℓ]))
      (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
      hnoInner ?_
      (hrew_w.set_ne_root hx₁_w ((mkBor isShr ℓ)))
      ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq')
    intro Ω_c' hupd_c'
    obtain ⟨Ω_c_w, hupd_cw, _⟩ := State.update_lookup_self hlook_w (.lit .unit)
    rw [State.update_set_ne_root _ _ _ hne_w, hupd_cw] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := hnoOuter' Ω_c_w hupd_cw
    exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
      State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
      State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩

private theorem Val.containsLoan_true_of_mem_allLoansShr {w : Val} {ℓ' : Loan}
    (hmem : ℓ' ∈ w.allLoansShr) : w.containsLoan ℓ' = Bool.true := by
  induction w with
  | loanShr ℓ₀ u ih =>
    simp only [Val.allLoansShr, List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · simp [Val.containsLoan]
    · simp [Val.containsLoan, ih htl]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.allLoansShr, List.mem_append] at hmem
    rcases hmem with h₀ | h₁
    · simp [Val.containsLoan, ih₀ h₀]
    · simp [Val.containsLoan, ih₁ h₁]
  | left v₀ _ ih | right v₀ _ ih =>
    simpa [Val.allLoansShr, Val.containsLoan] using ih hmem
  | borrowMut _ v₀ ih =>
    simp [Val.allLoansShr] at hmem
    simp [Val.containsLoan, ih hmem]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.allLoansShr] at hmem

private theorem State.NoMixedLoans.set_of_no_loans {Ω : State} (hno : Ω.NoMixedLoans)
    (id : Ident) {w : Val}
    (hls : ∀ ℓ, w.containsLoanShr ℓ = Bool.false)
    (hlm : ∀ ℓ, w.containsLoanMut ℓ = Bool.false)
    (hbm : ∀ ℓ, w.containsBorrowMut ℓ = Bool.false) :
    (Ω.set id w).NoMixedLoans := by
  intro ℓ hshr
  have hshr_Ω : Ω.containsLoanShr ℓ := by
    rcases hshr with ⟨id', u, hid, hc⟩ | hA
    · simp only [State.set_apply] at hid
      split at hid
      · cases hid; rw [hls ℓ] at hc; cases hc
      · exact Or.inl ⟨id', u, hid, hc⟩
    · exact Or.inr hA
  exact ⟨State.not_containsLoanMut_set_of_false (hno ℓ hshr_Ω).1 id (hlm ℓ),
    State.not_containsBorrowMut_set_of_false (hno ℓ hshr_Ω).2 id (hbm ℓ)⟩

private theorem State.set_pushAbs_comm (Ω : State) (id : Ident) (w : Val) (A : RegionAbs) :
    (Ω.pushAbs A).set id w = (Ω.set id w).pushAbs A :=
  State.ext (fun _ => rfl) rfl

private theorem borrowEdge_reborrowSharedBorrow
    (isShr : Bool)
    {Ω_l Ω₁ Ω₂ Ω'_r : State} {h h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {w v_keep v_fresh v_l v_r v'_r : Val} {absId : AbsId} {regions : List RegionVar}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ w))
    (hpart : SharedReborrowVal Ω_l w v_keep v_fresh)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : w.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).lookup h = some v_r)
    (hloan_r : SharedLoanStep (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel ((mkBor isShr ℓ_l)) Ω'_l ((mkBor isShr ℓ_r)) Ω'_r := by
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }
  have hlook₂_h : Ω₂.lookup h = some v_r := by
    rwa [State.lookup_pushAbs_of_not_insideAbs Ω₂ A_new hnotAbs] at hlook_r
  by_cases hp₀ : h_loan.IsPrefixOf h
  · have heq := Hole.not_strict_prefix_of_loanShr_not_insideSharedValue hlook hlook_l hnotShr hp₀
    subst heq
    rw [hlook] at hlook_l; injection hlook_l with hveq; subst hveq
    have hlook₁_h : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
    obtain ⟨v₂, hlook₂', hout₂⟩ := hrew.lookup_outerLoanShr?_eq hlook₁_h
    rw [hlook₂'] at hlook₂_h; injection hlook₂_h with hveq; subst hveq
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, _, _⟩
    · simp only [Val.outerLoanShr?, Option.some.injEq] at hout₂; subst hout₂
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook
      have hne_10 : ℓ₁ ≠ ℓ_r := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_r w, ℓ_r, Ω_l, Or.inl ⟨w, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
      rw [State.set_pushAbs_comm]
      refine StateRel.reborrowSharedBorrow (regions := regions)
        (by rw [State.lookup_set_ne_root _ _ hne, hlook])
        (hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl)
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_10]))
        hfreshAbs
        (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
        (hrew.set_ne_root hx₁ ((mkBor isShr ℓ_r)))
        hnodupInner ?_
        ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
        State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
        State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩
    · cases v₂ with
      | loanShr ℓ' y' => exact False.elim (hnot_r ℓ' y' rfl)
      | _ => simp [Val.outerLoanShr?] at hout₂
  · have h1_info : ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.outerLoanShr? = v_l.outerLoanShr? := by
      by_cases hp : h.IsPrefixOf h_loan
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · exact False.elim (hp₀ (Hole.isPrefixOf_refl _))
        · obtain ⟨v₁, hv₁, hΩ₁⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ₀ vh') hupd
          exact ⟨v₁, State.lookup_of_update hΩ₁, Val.outerLoanShr?_of_update_prepend hv₁⟩
      · have hdisj : h_loan.Disjoint h := ⟨hp₀, hp⟩
        exact ⟨v_l, by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l], rfl⟩
    obtain ⟨v₁, hlook₁, hout₁⟩ := h1_info
    obtain ⟨v₂, hlook₂', hout₂⟩ := hrew.lookup_outerLoanShr?_eq hlook₁
    rw [hlook₂'] at hlook₂_h; injection hlook₂_h with hveq; subst hveq
    have hout : v₂.outerLoanShr? = v_l.outerLoanShr? := hout₂.trans hout₁
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · cases v_l with
      | loanShr ℓ_l w_l =>
        simp only [Val.outerLoanShr?, Option.some.injEq] at hout; subst hout
        have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
        rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
        have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
        have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
          subst e
          have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
          simp [Val.containsLoan] at hc
        refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
        have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
        have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
        rw [State.set_pushAbs_comm]
        refine StateRel.reborrowSharedBorrow (regions := regions)
          (by rw [State.lookup_set_ne_root _ _ hne, hlook])
          (hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl)
          (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_1r]))
          hfreshAbs
          (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
          (hrew.set_ne_root hx₁ ((mkBor isShr ℓ_r)))
          hnodupInner ?_
          ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
        intro Ω_c' hupd_c' ℓ' hmem'
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
        injection hupd_c' with hEq; subst hEq
        obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
        exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
          State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
          State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩
      | _ => simp [Val.outerLoanShr?] at hout
    · have hnot_l : ∀ ℓ' y, v_l ≠ .loanShr ℓ' y := by
        rintro ℓ' y rfl
        cases v₂ with
        | loanShr ℓ'' y'' => exact hnot_r ℓ'' y'' rfl
        | _ => simp [Val.outerLoanShr?] at hout
      refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ)
        (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
        (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
        (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
        hlook_l hnot_l hlook_r hfresh_r hupd_r (ℓ₁ + 1) ?_
      intro ℓ hfl_l _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
      have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt hle
      have hne_mem : ∀ ℓ' ∈ w.allLoansShr, ℓ' ≠ ℓ := by
        intro ℓ' hmem heq; subst heq
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_l hlook
        simp [Val.containsLoan, Val.containsLoan_true_of_mem_allLoansShr hmem] at hc
      have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
      have hreloc : ∃ h_loan' Ω₁_w,
          h_loan'.UniqueAbsIn Ω'_l ∧
          Ω'_l.lookup h_loan' = some (.loanShr ℓ₀ w) ∧
          Ω'_l.update h_loan' (.loanShr ℓ₀ v_keep) = some Ω₁_w ∧
          Ω₁.update h (.loanShr ℓ v₁) = some Ω₁_w ∧
          (∀ Ω_c', Ω'_l.update h_loan' (.lit .unit) = some Ω_c' →
            ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ') := by
        by_cases hp : h.IsPrefixOf h_loan
        · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
          obtain ⟨v₁', Ω₁_w, _, hlook₁', hlook_w, hupd_1w, hupd_w_step⟩ :=
            State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
          rw [hlook₁] at hlook₁'; injection hlook₁' with heqv; subst heqv
          rw [hlook] at hlook_w
          obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
          obtain ⟨v_c, Ω_c_w, _, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
            State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd_c
          refine ⟨(h.step .loanShr).append vh, Ω₁_w,
            (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append]; rfl),
            hlook_w, hupd_w_step, hupd_1w, ?_⟩
          intro Ω_c' hc' ℓ' hmem'
          rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
          obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
          exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct (hne_mem ℓ' hmem') hupd_cw,
            State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
            State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
        · have hdisj : h_loan.Disjoint h := ⟨hp₀, hp⟩
          obtain ⟨Ω₁_w, _, hlook_w, hupd_1w, hupd_w_step⟩ :=
            State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd
          rw [hlook] at hlook_w
          obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
          obtain ⟨Ω_c_w, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
            State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd_c
          refine ⟨h_loan, Ω₁_w, huniq.of_update hupd_ℓ_l, hlook_w, hupd_w_step, ?_, ?_⟩
          · have hv_eq : v₁ = v_l := by
              rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l] at hlook₁
              exact (Option.some.inj hlook₁).symm
            rwa [hv_eq]
          · intro Ω_c' hc' ℓ' hmem'
            rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
            obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
            exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct (hne_mem ℓ' hmem') hupd_cw,
              State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
              State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
      obtain ⟨h_loan', Ω₁_w, huniq', hlook_w, hupd_w_step, hupd_1w, huniqInner'⟩ := hreloc
      obtain ⟨v₂', Ω₂_w, hlook₂'', hupd_2w, hrew_w⟩ := hrew.of_wrapLoanShr hlook₁ hupd_1w
      rw [hlook₂'] at hlook₂''; injection hlook₂'' with heqv; subst heqv
      rw [State.update_pushAbs_of_not_insideAbs Ω₂ A_new _ hnotAbs, hupd_2w] at hupd_ℓ_r
      injection hupd_ℓ_r with heqΩ; subst heqΩ
      have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
      have hx₁_w : Ω₁_w (.var x) = none := (State.update_eq_none_iff hlook_w hupd_w_step (.var x)).mpr hx'_l
      rw [State.set_pushAbs_comm]
      refine StateRel.reborrowSharedBorrow (regions := regions)
        (by rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
        ((hpart.of_update_loanShr hlook_l hupd_ℓ_l).set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl)
        (State.FreshLoan.set_of_false
          (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
          (.var x) (by simp [Val.containsLoan, hne_1ℓ]))
        ((hfreshAbs.of_update_priv hupd_ℓ_l).set (.var x) ((mkBor isShr ℓ)))
        (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
        (hrew_w.set_ne_root hx₁_w ((mkBor isShr ℓ)))
        hnodupInner ?_
        ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq')
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c_w, hupd_cw, _⟩ := State.update_lookup_self hlook_w (.lit .unit)
      rw [State.update_set_ne_root _ _ _ hne_w, hupd_cw] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner' Ω_c_w hupd_cw ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
        State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
        State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩

private theorem borrowEdge_reborrowSharedLoan
    (isShr : Bool)
    {Ω_l Ω₁ Ω₂ Ω'_r : State} {h h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {w v_keep v_fresh v_l v_r v'_r : Val} {absId : AbsId} {regions : List RegionVar}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ w))
    (hpart : SharedReborrowVal Ω_l w v_keep v_fresh)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : w.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h = some v_r)
    (hloan_r : SharedLoanStep (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel ((mkBor isShr ℓ_l)) Ω'_l ((mkBor isShr ℓ_r)) Ω'_r := by
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }
  have hlook₂_h : Ω₂.lookup h = some v_r := by
    rwa [State.lookup_pushAbs_of_not_insideAbs Ω₂ A_new hnotAbs] at hlook_r
  by_cases hp₀ : h_loan.IsPrefixOf h
  · have heq := Hole.not_strict_prefix_of_loanShr_not_insideSharedValue hlook hlook_l hnotShr hp₀
    subst heq
    rw [hlook] at hlook_l; injection hlook_l with hveq; subst hveq
    have hlook₁_h : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
    obtain ⟨v₂, hlook₂', hout₂⟩ := hrew.lookup_outerLoanShr?_eq hlook₁_h
    rw [hlook₂'] at hlook₂_h; injection hlook₂_h with hveq; subst hveq
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, _, _⟩
    · simp only [Val.outerLoanShr?, Option.some.injEq] at hout₂; subst hout₂
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook
      have hne_r0 : ℓ_r ≠ ℓ₀ := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ₀ w, ℓ₀, Ω_l, Or.inl ⟨w, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
      have hrew₁ := hrew.set_ne_root hx₁ ((mkBor isShr ℓ₀))
      have hrew_full : RewriteBorrowShrRes ℓ₀ ℓ_r (Ω₁.set (.var x) ((mkBor isShr ℓ₀))) (Ω₂.set (.var x) ((mkBor isShr ℓ_r))) :=
        .step_mkBor isShr hrew₁ (h := .id (.var x))
          (State.set_self Ω₂ (.var x) ((mkBor isShr ℓ₀)))
          (by simp [State.update, State.set_set_self])
          trivial
      have hlook_set : (Ω_l.set (.var x) ((mkBor isShr ℓ₀))).lookup h_loan = some (.loanShr ℓ₀ w) := by
        rw [State.lookup_set_ne_root _ _ hne, hlook]
      have hpart_set : SharedReborrowVal (Ω_l.set (.var x) ((mkBor isShr ℓ₀))) w v_keep v_fresh :=
        hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl
      have hupd_set : (Ω_l.set (.var x) ((mkBor isShr ℓ₀))).update h_loan (.loanShr ℓ_r v_fresh) =
          some (Ω₁.set (.var x) ((mkBor isShr ℓ₀))) := by
        rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl
      have hnoLS_set : ¬ (Ω₁.set (.var x) ((mkBor isShr ℓ₀))).containsLoanShr ℓ₀ :=
        State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) (by cases isShr <;> rfl)
      have hnoMixed_set : (Ω_l.set (.var x) ((mkBor isShr ℓ₀))).NoMixedLoans :=
        hnoMixed.set_of_no_loans (.var x) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl)
      rw [State.set_pushAbs_comm]
      refine StateRel.reborrowSharedLoan (regions := regions)
        hlook_set hpart_set
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_r0]))
        (hfreshAbs.set (.var x) ((mkBor isShr ℓ₀)))
        hupd_set hnoLS_set hrew_full
        (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set
          hlook_set hpart_set hupd_set hnoLS_set hrew_full))
        hnodupInner ?_
        ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
        State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
        State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩
    · cases v₂ with
      | loanShr ℓ' y' => exact False.elim (hnot_r ℓ' y' rfl)
      | _ => simp [Val.outerLoanShr?] at hout₂
  · have h1_info : ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.outerLoanShr? = v_l.outerLoanShr? := by
      by_cases hp : h.IsPrefixOf h_loan
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · exact False.elim (hp₀ (Hole.isPrefixOf_refl _))
        · obtain ⟨v₁, hv₁, hΩ₁⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ₀ vh') hupd
          exact ⟨v₁, State.lookup_of_update hΩ₁, Val.outerLoanShr?_of_update_prepend hv₁⟩
      · have hdisj : h_loan.Disjoint h := ⟨hp₀, hp⟩
        exact ⟨v_l, by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l], rfl⟩
    obtain ⟨v₁, hlook₁, hout₁⟩ := h1_info
    obtain ⟨v₂, hlook₂', hout₂⟩ := hrew.lookup_outerLoanShr?_eq hlook₁
    rw [hlook₂'] at hlook₂_h; injection hlook₂_h with hveq; subst hveq
    have hout : v₂.outerLoanShr? = v_l.outerLoanShr? := hout₂.trans hout₁
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · cases v_l with
      | loanShr ℓ_l w_l =>
        simp only [Val.outerLoanShr?, Option.some.injEq] at hout; subst hout
        have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
        rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
        have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
        have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
          subst e
          have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
          simp [Val.containsLoan] at hc
        refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
        have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
        have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
        have hlook_set : (Ω_l.set (.var x) ((mkBor isShr ℓ_r))).lookup h_loan = some (.loanShr ℓ₀ w) := by
          rw [State.lookup_set_ne_root _ _ hne, hlook]
        have hpart_set : SharedReborrowVal (Ω_l.set (.var x) ((mkBor isShr ℓ_r))) w v_keep v_fresh :=
          hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl
        have hupd_set : (Ω_l.set (.var x) ((mkBor isShr ℓ_r))).update h_loan (.loanShr ℓ₁ v_fresh) =
            some (Ω₁.set (.var x) ((mkBor isShr ℓ_r))) := by
          rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl
        have hnoLS_set : ¬ (Ω₁.set (.var x) ((mkBor isShr ℓ_r))).containsLoanShr ℓ₀ :=
          State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) (by cases isShr <;> rfl)
        have hrew_set := hrew.set_ne_root hx₁ ((mkBor isShr ℓ_r))
        have hnoMixed_set : (Ω_l.set (.var x) ((mkBor isShr ℓ_r))).NoMixedLoans :=
          hnoMixed.set_of_no_loans (.var x) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl)
        rw [State.set_pushAbs_comm]
        refine StateRel.reborrowSharedLoan (regions := regions)
          hlook_set hpart_set
          (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_1r]))
          (hfreshAbs.set (.var x) ((mkBor isShr ℓ_r)))
          hupd_set hnoLS_set hrew_set
          (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set
            hlook_set hpart_set hupd_set hnoLS_set hrew_set))
          hnodupInner ?_
          ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
        intro Ω_c' hupd_c' ℓ' hmem'
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
        injection hupd_c' with hEq; subst hEq
        obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
        exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
          State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
          State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩
      | _ => simp [Val.outerLoanShr?] at hout
    · have hnot_l : ∀ ℓ' y, v_l ≠ .loanShr ℓ' y := by
        rintro ℓ' y rfl
        cases v₂ with
        | loanShr ℓ'' y'' => exact hnot_r ℓ'' y'' rfl
        | _ => simp [Val.outerLoanShr?] at hout
      refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ)
        (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
        (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
        (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
        hlook_l hnot_l hlook_r hfresh_r hupd_r (max (ℓ₀ + 1) (ℓ₁ + 1)) ?_
      intro ℓ hfl_l _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
      have hne_0ℓ : ℓ₀ ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_trans (Nat.le_max_left _ _) hle))
      have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_trans (Nat.le_max_right _ _) hle))
      have hne_mem : ∀ ℓ' ∈ w.allLoansShr, ℓ' ≠ ℓ := by
        intro ℓ' hmem heq; subst heq
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_l hlook
        simp [Val.containsLoan, Val.containsLoan_true_of_mem_allLoansShr hmem] at hc
      have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
      have hreloc : ∃ h_loan' Ω₁_w,
          h_loan'.UniqueAbsIn Ω'_l ∧
          Ω'_l.lookup h_loan' = some (.loanShr ℓ₀ w) ∧
          Ω'_l.update h_loan' (.loanShr ℓ₁ v_fresh) = some Ω₁_w ∧
          Ω₁.update h (.loanShr ℓ v₁) = some Ω₁_w ∧
          (∀ Ω_c', Ω'_l.update h_loan' (.lit .unit) = some Ω_c' →
            ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ') := by
        by_cases hp : h.IsPrefixOf h_loan
        · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
          obtain ⟨v₁', Ω₁_w, _, hlook₁', hlook_w, hupd_1w, hupd_w_step⟩ :=
            State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
          rw [hlook₁] at hlook₁'; injection hlook₁' with heqv; subst heqv
          rw [hlook] at hlook_w
          obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
          obtain ⟨v_c, Ω_c_w, _, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
            State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd_c
          refine ⟨(h.step .loanShr).append vh, Ω₁_w,
            (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append]; rfl),
            hlook_w, hupd_w_step, hupd_1w, ?_⟩
          intro Ω_c' hc' ℓ' hmem'
          rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
          obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
          exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct (hne_mem ℓ' hmem') hupd_cw,
            State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
            State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
        · have hdisj : h_loan.Disjoint h := ⟨hp₀, hp⟩
          obtain ⟨Ω₁_w, _, hlook_w, hupd_1w, hupd_w_step⟩ :=
            State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd
          rw [hlook] at hlook_w
          obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
          obtain ⟨Ω_c_w, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
            State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd_c
          refine ⟨h_loan, Ω₁_w, huniq.of_update hupd_ℓ_l, hlook_w, hupd_w_step, ?_, ?_⟩
          · have hv_eq : v₁ = v_l := by
              rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l] at hlook₁
              exact (Option.some.inj hlook₁).symm
            rwa [hv_eq]
          · intro Ω_c' hc' ℓ' hmem'
            rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
            obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
            exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct (hne_mem ℓ' hmem') hupd_cw,
              State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
              State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
      obtain ⟨h_loan', Ω₁_w, huniq', hlook_w, hupd_w_step, hupd_1w, huniqInner'⟩ := hreloc
      obtain ⟨v₂', Ω₂_w, hlook₂'', hupd_2w, hrew_w⟩ := hrew.of_wrapLoanShr hlook₁ hupd_1w
      rw [hlook₂'] at hlook₂''; injection hlook₂'' with heqv; subst heqv
      rw [State.update_pushAbs_of_not_insideAbs Ω₂ A_new _ hnotAbs, hupd_2w] at hupd_ℓ_r
      injection hupd_ℓ_r with heqΩ; subst heqΩ
      have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
      have hx₁_w : Ω₁_w (.var x) = none := (State.update_eq_none_iff hlook_w hupd_w_step (.var x)).mpr hx'_l
      have hlook_set : (Ω'_l.set (.var x) ((mkBor isShr ℓ))).lookup h_loan' = some (.loanShr ℓ₀ w) := by
        rw [State.lookup_set_ne_root _ _ hne_w, hlook_w]
      have hpart_set : SharedReborrowVal (Ω'_l.set (.var x) ((mkBor isShr ℓ))) w v_keep v_fresh :=
        (hpart.of_update_loanShr hlook_l hupd_ℓ_l).set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl
      have hupd_set : (Ω'_l.set (.var x) ((mkBor isShr ℓ))).update h_loan' (.loanShr ℓ₁ v_fresh) =
          some (Ω₁_w.set (.var x) ((mkBor isShr ℓ))) := by
        rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl
      have hnoLS_set : ¬ (Ω₁_w.set (.var x) ((mkBor isShr ℓ))).containsLoanShr ℓ₀ :=
        State.not_containsLoanShr_set_of_false
          (State.not_containsLoanShr_of_update_loanShr_ne hnoLoanShr hlook₁ hne_0ℓ hupd_1w)
          (.var x) (by cases isShr <;> rfl)
      have hrew_set := hrew_w.set_ne_root hx₁_w ((mkBor isShr ℓ))
      have hnoMixed_set : (Ω'_l.set (.var x) ((mkBor isShr ℓ))).NoMixedLoans :=
        (State.noMixedLoans_of_update_loanShr_fresh hnoMixed hfl_l hlook_l hupd_ℓ_l).set_of_no_loans
          (.var x) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl)
      rw [State.set_pushAbs_comm]
      refine StateRel.reborrowSharedLoan (regions := regions)
        hlook_set hpart_set
        (State.FreshLoan.set_of_false
          (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
          (.var x) (by simp [Val.containsLoan, hne_1ℓ]))
        ((hfreshAbs.of_update_priv hupd_ℓ_l).set (.var x) ((mkBor isShr ℓ)))
        hupd_set hnoLS_set hrew_set
        (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set
          hlook_set hpart_set hupd_set hnoLS_set hrew_set))
        hnodupInner ?_
        ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq')
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c_w, hupd_cw, _⟩ := State.update_lookup_self hlook_w (.lit .unit)
      rw [State.update_set_ne_root _ _ _ hne_w, hupd_cw] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner' Ω_c_w hupd_cw ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
        State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
        State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩

private theorem State.exists_lookup_loanShr_of_update_loanShr
    {Ω Ω' : State} {h_l h_t : Hole} {ℓ₀ ℓ : Loan} {u₀ v_t : Val}
    (hlook_l0 : Ω.lookup h_l = some (.loanShr ℓ₀ u₀))
    (hlook_t : Ω.lookup h_t = some v_t)
    (hupd : Ω.update h_t (.loanShr ℓ v_t) = some Ω') :
    ∃ h_l' u₀', Ω'.lookup h_l' = some (.loanShr ℓ₀ u₀') := by
  by_cases hp : h_t.IsPrefixOf h_l
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hstep : Ω'.lookup (h_t.step .loanShr) = some v_t := by
      simp [State.lookup, State.lookup_of_update hupd]
    refine ⟨(h_t.step .loanShr).append vh, u₀, ?_⟩
    rw [State.lookup_append hstep vh, ← State.lookup_append hlook_t vh, hlook_l0]
  · by_cases hp' : h_l.IsPrefixOf h_t
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hp (Hole.isPrefixOf_refl _))
      · obtain ⟨z, hz_upd, hΩ_upd⟩ := State.update_append_inv hlook_l0 (Hole.ValHole.prepend δ₀ vh') hupd
        have hout := Val.outerLoanShr?_of_update_prepend hz_upd
        cases z with
        | loanShr ℓ' u' =>
          simp only [Val.outerLoanShr?, Option.some.injEq] at hout; subst hout
          exact ⟨h_l, u', State.lookup_of_update hΩ_upd⟩
        | _ => simp [Val.outerLoanShr?] at hout
    · have hdisj : h_t.Disjoint h_l := ⟨hp, hp'⟩
      exact ⟨h_l, u₀, by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l0]⟩

private theorem State.lookup_removeAbs_of_not_insideAbs
    (Ω : State) (absId : AbsId) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.removeAbs absId).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hnotAbs]

private theorem State.update_removeAbs_of_not_insideAbs
    (Ω : State) (absId : AbsId) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.removeAbs absId).update h w = (Ω.update h w).map (fun Ω' => Ω'.removeAbs absId) := by
  induction h generalizing w with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step h' δ ih =>
    have hlook_eq := State.lookup_removeAbs_of_not_insideAbs Ω absId (h := h') hnotAbs
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hnotAbs]

private theorem Hole.insideAbs_append_eq (h : Hole) (vh : ValHole) :
    (h.append vh).insideAbs = h.insideAbs := by
  induction vh with
  | here => rfl
  | step _ _ ih => exact ih

private theorem State.lookup_updateAbsVals_not_insideAbs_priv
    (Ω : State) (absId : AbsId) (vals' : List Val) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.updateAbsVals absId vals').lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hnotAbs]

private theorem State.update_updateAbsVals_not_insideAbs_priv
    (Ω : State) (absId : AbsId) (vals' : List Val) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.updateAbsVals absId vals').update h w = (Ω.update h w).map (fun Ω' => Ω'.updateAbsVals absId vals') := by
  induction h generalizing w with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step h' δ ih =>
    have hlook_eq := State.lookup_updateAbsVals_not_insideAbs_priv Ω absId vals' (h := h') hnotAbs
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hnotAbs]

private theorem State.lookup_pushAbsList_of_not_insideAbs
    (Ω : State) (As : List RegionAbs) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbsList As).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hnotAbs]

private theorem State.update_pushAbsList_of_not_insideAbs
    (Ω : State) (As : List RegionAbs) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbsList As).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbsList As) := by
  induction h generalizing w with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step h' δ ih =>
    have hlook_eq := State.lookup_pushAbsList_of_not_insideAbs Ω As (h := h') hnotAbs
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hnotAbs]

private theorem State.lookup_erase_ne_root_priv
    (Ω : State) {i : Ident} {h : Hole} (hne : h.root ≠ .id i) :
    (Ω.erase i).lookup h = Ω.lookup h := by
  induction h with
  | id j =>
    have hji : j ≠ i := fun e => hne (by rw [e]; rfl)
    simp [State.lookup, State.erase_apply, beq_false_of_ne hji]
  | abs _ _ => rfl
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hne]

private theorem State.update_erase_ne_root_priv
    (Ω : State) {i : Ident} {h : Hole} (w : Val) (hne : h.root ≠ .id i) :
    (Ω.erase i).update h w = (Ω.update h w).map (fun Ω' => Ω'.erase i) := by
  induction h generalizing w with
  | id j =>
    have hji : j ≠ i := fun e => hne (by rw [e]; rfl)
    simp only [State.update, Option.map]
    apply congrArg some
    apply State.ext
    · intro k
      simp only [State.set_apply, State.erase_apply]
      by_cases hk₁ : k == j <;> by_cases hk₂ : k == i
      · exfalso; exact hji ((eq_of_beq hk₁).symm.trans (eq_of_beq hk₂))
      · simp [hk₁, hk₂]
      · simp [hk₁, hk₂]
      · simp [hk₁, hk₂]
    · rfl
  | abs absId idx =>
    simp only [State.update]
    have hf : (Ω.erase i).findAbs? absId = Ω.findAbs? absId := rfl
    rw [hf]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A =>
      simp only []
      split <;> rfl
  | step h' δ ih =>
    have hlook_eq := State.lookup_erase_ne_root_priv Ω (h := h') hne
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hne]

/-- Core `StateRel`-induction engine for `borrowEdge_preserves_holds`. -/
private theorem borrowEdge_aux
    (isShr : Bool)
    {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p))
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    {v_l v_r v'_r : Val} {ℓ_r : Loan} {Ω'_r : State}
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel ((mkBor isShr ℓ_l)) Ω'_l ((mkBor isShr ℓ_r)) Ω'_r := by
  have hne_uv : ∀ (u₀ : Unnamed) (x : Var), Ident.unnamed u₀ ≠ Ident.var x := fun _ _ e => by cases e
  induction hrel generalizing v_l v_r v'_r ℓ_r Ω'_r with
  | refl Ω =>
    rw [hlook_l] at hlook_r; injection hlook_r with hveq; subst hveq
    exact ⟨v'_r, ℓ_r, Ω'_r, hloan_r, hupd_r, ValStateRel.refl _ _⟩
  | @trans Ω₀ Ω_mid Ω₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨v_mid, hlook_mid, href_mid⟩ := h₂.lookup_refinesAtHole hroot hnotShr hlook_r
    have himm_mid : v_mid.canTakeImmBor = Bool.true := href_mid.2.2.2.1 himm_r
    have hnoMixed_mid : Ω_mid.NoMixedLoans := h₁.preserves_noMixedLoans hnoMixed
    obtain ⟨v'_mid, ℓ_mid, Ω'_mid, hloan_mid, hupd_mid, hval₂⟩ :=
      ih₂ hnoMixed_mid hlook_mid hlook_r himm_r hloan_r hupd_r
    obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval₁⟩ :=
      ih₁ hnoMixed hlook_l hlook_mid himm_mid hloan_mid hupd_mid
    exact ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, ValStateRel.trans hval₁ hval₂⟩
  | @toSymbolic Ω_l Ω_r h₀ u σ₀ τ hlook hplain hfreshSym hupd hsize hty huniq =>
    exact borrowEdge_toSymbolic isShr hnotAbs hnoMixed hlook hplain hfreshSym hupd hsize hty huniq
      hlook_l hlook_r hloan_r hupd_r
  | @moveValue Ω_l Ω₁ h₀ u u₀ τ hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon hsize =>
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook₁ : Ω₁.lookup h = some v_r := by
      rwa [State.lookup_set_ne_root _ _ hne_hu] at hlook_r
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_canTakeImmBor_bad_atomic (State.lookup_of_update hupd)
        Val.isAtomic_bot rfl hlook₁ himm_r
    have hlook_eq : (Ω₁.set (.unnamed u₀) u).lookup h = Ω_l.lookup h := by
      rw [State.lookup_set_ne_root _ _ hne_hu, State.lookup_of_update_disjoint hdisj hupd]
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ hx_a _ _
    obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ w)
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_b] at hupd_b
    injection hupd_b with hEq_b; subst hEq_b
    have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd₁_b] at h₂; injection h₂ with hEq; subst hEq
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    have hfreshAnon_b : Ω₁_b (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd₁_b hne_hu, hfreshAnon]
    rw [State.set_set_comm Ω₁_b u _ (hne_uv u₀ x)]
    exact StateRel.moveValue
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      hnoOuter hnotInBor hnotInAbs
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      (by rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_b])
      hsize
  | @toAbs Ω_l u₀ u As hu hto hnodup hfresh =>
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook_eq : ((Ω_l.erase (.unnamed u₀)).pushAbsList As).lookup h = Ω_l.lookup h := by
      rw [State.lookup_pushAbsList_of_not_insideAbs _ _ hnotAbs, State.lookup_erase_ne_root_priv _ hne_hu]
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_pushAbsList_of_not_insideAbs _ _ _ hnotAbs,
        State.update_erase_ne_root_priv _ _ hne_hu, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have hcomm : ((Ω_a.erase (.unnamed u₀)).pushAbsList As).set (.var x) ((mkBor isShr ℓ)) =
        (((Ω_a.set (.var x) ((mkBor isShr ℓ))).erase (.unnamed u₀)).pushAbsList As) := by
      apply State.ext
      · intro id'
        simp only [State.set_apply, State.pushAbsList_apply, State.erase_apply]
        by_cases h₁ : id' == .var x <;> by_cases h₂ : id' == .unnamed u₀
        · have e₁ := eq_of_beq h₁; subst e₁; simp at h₂
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
      · rfl
    rw [hcomm]
    have hu_a : Ω_a (.unnamed u₀) = some u := by
      rw [State.update_apply_ne_root hupd_a hne_hu, hu]
    exact StateRel.toAbs
      (by rw [State.set_ne _ _ (hne_uv u₀ x), hu_a])
      hto hnodup (fun A hA => ((hfresh A hA).of_update_priv hupd_a).set (.var x) ((mkBor isShr ℓ)))
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne_abs hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hlook_eq : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h = Ω_l.lookup h := by
      rw [State.lookup_pushAbs_of_not_insideAbs _ _ hnotAbs,
          State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs,
          State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs]
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b hlook_a _ hnoMixed_a _ _ hcases
    rw [State.update_pushAbs_of_not_insideAbs _ _ _ hnotAbs,
        State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs,
        State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA₀_a : Ω_a.findAbs? A₀.absId = some A₀ := by simp [State.findAbs?, habs_a] at hA₀ ⊢; exact hA₀
    have hA₁_a : Ω_a.findAbs? A₁.absId = some A₁ := by simp [State.findAbs?, habs_a] at hA₁ ⊢; exact hA₁
    have huniq₀_a : Ω_a.UniqueAbsAt A₀.absId := huniq₀.of_update hupd_a
    have huniq₁_a : Ω_a.UniqueAbsAt A₁.absId := huniq₁.of_update hupd_a
    have hfreshAbs_a : ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by
      simpa [State.FreshAbsId, State.containsAbsId, State.removeAbs, habs_a] using hfreshAbs
    refine StateRel.mergeAbs hA₀_a hA₁_a hne_abs hmerge
      ((State.uniqueAbsAt_set _ _ _ _).mpr huniq₀_a)
      ((State.uniqueAbsAt_set _ _ _ _).mpr huniq₁_a)
      hfreshAbs_a ?_ ?_
    · intro ℓ' h₁ h₂
      have hno_rem : ¬ ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ' := by
        rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, hfl_l, _⟩
        · exact hnoDupShr ℓ' h₁ h₂
        · subst hw_eq
          have hne_ℓ : ℓ' ≠ ℓ := fun e => by
            subst e
            exact hfl_l (State.containsLoan_of_containsBorrowShrRes_priv
              (Or.inr ⟨A₁, List.mem_of_find?_eq_some hA₁, h₁⟩))
          have hupd_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).update h (.loanShr ℓ w) =
              some ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId) := by
            rw [State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs,
                State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a]; rfl
          have hlook_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup h = some w := by
            rw [State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs,
                State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs, hlook_l]
          exact State.not_containsLoanShr_of_update_loanShr_ne (hnoDupShr ℓ' h₁ h₂) hlook_rem hne_ℓ hupd_rem
      exact State.not_containsLoanShr_set_of_false hno_rem (.var x) (by cases isShr <;> rfl)
    · intro ℓ' h₁ h₂
      obtain ⟨hfl_rem, hA_no⟩ := hnoDupMut ℓ' h₁ h₂
      have hshr_a : Ω_a.containsLoanShr ℓ :=
        (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.of_lookup hlook_a (by simp [Val.treeSum, fLoanShr]))
      have hlm_a : Ω_a.containsLoanMut ℓ' :=
        Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀_a, h₁⟩
      have hne_ℓ : ℓ' ≠ ℓ := fun e => (hnoMixed_a ℓ hshr_a).1 (e ▸ hlm_a)
      have hfl_rem_a : ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ' := by
        rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
        · exact hfl_rem
        · subst hw_eq
          have hupd_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).update h (.loanShr ℓ w) =
              some ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId) := by
            rw [State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs,
                State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a]; rfl
          have hlook_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup h = some w := by
            rw [State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs,
                State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs, hlook_l]
          exact State.freshLoan_of_update_loanShr_ne hfl_rem hlook_rem hne_ℓ hupd_rem
      exact ⟨State.FreshLoan.set_of_false hfl_rem_a (.var x) (by simp [Val.containsLoan, hne_ℓ]), hA_no⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    have hlook_eq : (Ω_l.removeAbs A.absId).lookup h = Ω_l.lookup h :=
      State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    exact StateRel.clearAbs hA_a hempty ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @freshMutLoan Ω_l Ω₁ h₀ u ℓ₀ τ u₀ hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook₁ : Ω₁.lookup h = some v_r := by
      rwa [State.lookup_set_ne_root _ _ hne_hu] at hlook_r
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_canTakeImmBor_bad_atomic (State.lookup_of_update hupd)
        (Val.isAtomic_loanMut ℓ₀) rfl hlook₁ himm_r
    have hlook_eq : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ u)).lookup h = Ω_l.lookup h := by
      rw [State.lookup_set_ne_root _ _ hne_hu, State.lookup_of_update_disjoint hdisj hupd]
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r (ℓ₀ + 1) ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b hlook_a _ _ hx_a _ hcases
    obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ w)
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_b] at hupd_b
    injection hupd_b with hEq_b; subst hEq_b
    have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd₁_b] at h₂; injection h₂ with hEq; subst hEq
    have hfl_a : Ω_a.FreshLoan ℓ₀ := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, hle, _, _⟩
      · exact hfreshLoan
      · subst hw_eq
        exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l (Nat.ne_of_lt hle) hupd_a
    have hne_0ℓ : ℓ₀ ≠ ℓ := fun e => by
      subst e
      have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_a hlook_a
      simp [Val.containsLoan] at hc
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    have hfreshAnon_b : Ω₁_b (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd₁_b hne_hu, hfreshAnon]
    rw [State.set_set_comm Ω₁_b _ _ (hne_uv u₀ x)]
    exact StateRel.freshMutLoan
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      (State.FreshLoan.set_of_false hfl_a (.var x) (by simp [Val.containsLoan, hne_0ℓ]))
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      (by rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_b])
      hsize hnotInShr hnotInAbs
  | @freshSharedLoan Ω_l Ω_r h₀ u ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq =>
    exact borrowEdge_freshSharedLoan isShr hnotAbs hnotShr hnoMixed hlook hfreshLoan hupd hnotLoanShr huniq
      hlook_l hlook_r hloan_r hupd_r
  | @reborrowMutBorrow Ω_l Ω₁ h₀ ℓ₀ ℓ₁ u τ u₀ hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact borrowEdge_reborrowMutBorrow isShr hroot hnotAbs hnoMixed hlook hfreshLoan hupd hfreshAnon hsize huniq
      hlook_l hlook_r hloan_r hupd_r
  | @freshSharedBorrow Ω_l h₀ ℓ₀ u u₀ hlook hfreshAnon =>
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook_eq : (Ω_l.set (.unnamed u₀) (.borrowShr ℓ₀)).lookup h = Ω_l.lookup h :=
      State.lookup_set_ne_root _ _ hne_hu
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ hx_a _ hcases
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have hloan_a : ∃ h₀' u', Ω_a.lookup h₀' = some (.loanShr ℓ₀ u') := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
      · exact ⟨h₀, u, hlook⟩
      · subst hw_eq
        exact State.exists_lookup_loanShr_of_update_loanShr hlook hlook_l hupd_a
    obtain ⟨h₀', u', hlook_a₀⟩ := hloan_a
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a₀ hx_a
    have hfreshAnon_a : Ω_a (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd_a hne_hu, hfreshAnon]
    rw [State.set_set_comm Ω_a _ _ (hne_uv u₀ x)]
    exact StateRel.freshSharedBorrow
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a₀])
      (by rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_a])
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ w v_keep v_fresh absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnodupInner huniqInner huniq =>
    exact borrowEdge_reborrowSharedLoan isShr hnotAbs hnotShr hnoMixed hlook hpart hfreshLoan hfreshAbs
      hupd hnoLoanShr hrew hnodupInner huniqInner huniq hlook_l hlook_r hloan_r hupd_r
  | @absEndSharedLoan Ω_l Ω_r h₀ ℓ₀ u hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hdisj : h₀.Disjoint h := by
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hin := Hole.insideAbs_append_eq h₀ vh
        rw [hinAbs, hnotAbs] at hin; cases hin
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hout := Hole.insideAbs_append_eq h vh
        rw [hnotAbs, hinAbs] at hout; cases hout
    have hlook_eq : Ω_r.lookup h = Ω_l.lookup h := State.lookup_of_update_disjoint hdisj hupd
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r (ℓ₀ + 1) ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ hlook_b _ hx_a _ hcases
    have hlook_a_h₀ : Ω_a.lookup h₀ = some (.loanShr ℓ₀ u) := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hfl_b : Ω_b.FreshLoan ℓ₀ := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨hw_eq, hle, _, _⟩
      · exact hfreshLoan
      · subst hw_eq
        have hlook_rw : Ω_r.lookup h = some w := hlook_eq.trans hlook_l
        exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_rw (Nat.ne_of_lt hle) hupd_b
    have hne_0ℓ : ℓ₀ ≠ ℓ := fun e => by
      subst e
      have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_b hlook_b
      simp [Val.containsLoan] at hc
    have hnoBor_a : ¬ Ω_a.containsBorrowShrRes ℓ₀ := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
      · exact hnoBor
      · subst hw_eq
        exact State.not_containsBorrowShrRes_of_update_loanShr hnoBor hlook_l hupd_a
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    exact StateRel.absEndSharedLoan hinAbs
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      (State.not_containsBorrowShrRes_set_of_false hnoBor_a (.var x) (by simp [Val.containsBorrowShrRes, hne_0ℓ]))
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      (State.FreshLoan.set_of_false hfl_b (.var x) (by simp [Val.containsLoan, hne_0ℓ]))
      ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @absEndDupSharedBorrow Ω_l A ℓ₀ pre suf hA hvals hloan_ex huniq =>
    have hlook_eq : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ hx_a _ hcases
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    obtain ⟨h_l0, u₀, hlook_l0⟩ := hloan_ex
    have hloan_a : ∃ h_l' u₀', Ω_a.lookup h_l' = some (.loanShr ℓ₀ u₀') := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
      · exact ⟨h_l0, u₀, hlook_l0⟩
      · subst hw_eq
        exact State.exists_lookup_loanShr_of_update_loanShr hlook_l0 hlook_l hupd_a
    obtain ⟨h_l', u₀', hlook_a₀⟩ := hloan_a
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a₀ hx_a
    exact StateRel.absEndDupSharedBorrow hA_a hvals
      ⟨h_l', u₀', by rw [State.lookup_set_ne_root _ _ hne, hlook_a₀]⟩
      ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ w v_keep v_fresh absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq =>
    exact borrowEdge_reborrowSharedBorrow isShr hnotAbs hnotShr hlook hpart hfreshLoan hfreshAbs
      hupd hrew hnodupInner huniqInner huniq hlook_l hlook_r hloan_r hupd_r
  | @splitSharedLoan Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ w hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    exact borrowEdge_splitSharedLoan isShr hnotAbs hnotShr hinShr hlook hfreshLoan hupd hnoInner hnoOuter
      hrew huniq hlook_l hlook_r hloan_r hupd_r
  | @absClearValue Ω_l A u pre suf hA hplain hvals huniq =>
    have hlook_eq : (Ω_l.updateAbsVals A.absId (pre ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    exact StateRel.absClearValue hA_a hplain hvals ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    have hlook_eq : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    exact StateRel.absDeconstructPair hA_a hvals hplain₀ hplain₁
      ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @absDeconstructSum Ω_l A u v₀ τ pre suf hA hw hvals hplain huniq =>
    have hlook_eq : (Ω_l.updateAbsVals A.absId (pre ++ [v₀] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    exact StateRel.absDeconstructSum hA_a hw hvals hplain
      ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @anonValue Ω_l u₀ u hfreshAnon hclear =>
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook_eq : (Ω_l.set (.unnamed u₀) u).lookup h = Ω_l.lookup h :=
      State.lookup_set_ne_root _ _ hne_hu
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have hfreshAnon_a : Ω_a (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd_a hne_hu, hfreshAnon]
    rw [State.set_set_comm Ω_a u _ (hne_uv u₀ x)]
    exact StateRel.anonValue (by rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_a]) hclear
  | @absPerm Ω_l A vals' hA hperm huniq =>
    have hlook_eq : (Ω_l.updateAbsVals A.absId vals').lookup h = Ω_l.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_borrowEdge_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    exact StateRel.absPerm hA_a hperm ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    exact borrowEdge_substLoan isShr hnotAbs hnoMixed hfresh hvalid hlook_l hlook_r hloan_r hupd_r

/-- Discharges `RvalEdgeCaseHyp.borrowEdge_preserves isShr` (`LLBCPlusPreservation.lean:5181-5195`)
    under the preserved state invariant `Ω_l.NoMixedLoans`. -/
theorem borrowEdge_preserves_holds
    (isShr : Bool)
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole}
    {v_l v_r v'_r : Val} {ℓ_r : Loan}
    (hnoMixed : Ω_l.NoMixedLoans)
    (hrel : StateRel Ω_l Ω_r)
    (hres_l : ResolvePlace Ω_l .mut p h)
    (hlook_l : Ω_l.lookup h = some v_l)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (hres_r : ResolvePlace Ω_r .mut p h)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hsz_r : v_r.sizeof = p.ty.sizeof)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel ((mkBor isShr ℓ_l)) Ω'_l ((mkBor isShr ℓ_r)) Ω'_r := by
  have _ := himm_l
  have _ := hres_r
  have _ := hsz_r
  obtain ⟨hroot, hnotAbs, hnotShr, _⟩ := ResolvePlace.root_and_flags_of_ne_imm hres_l (by decide)
  exact borrowEdge_aux isShr hrel hroot hnotAbs hnotShr hnoMixed hlook_l hlook_r himm_r hloan_r hupd_r

theorem reservedBorrow_preserves_holds
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole}
    {v_l v_r v'_r : Val} {ℓ_r : Loan}
    (hnoMixed : Ω_l.NoMixedLoans)
    (hrel : StateRel Ω_l Ω_r)
    (hres_l : ResolvePlace Ω_l .mut p h)
    (hlook_l : Ω_l.lookup h = some v_l)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (hres_r : ResolvePlace Ω_r .mut p h)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hsz_r : v_r.sizeof = p.ty.sizeof)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (.borrowRes ℓ_l) Ω'_l (.borrowRes ℓ_r) Ω'_r := by
  exact borrowEdge_preserves_holds false hnoMixed hrel hres_l hlook_l himm_l hres_r hlook_r hsz_r himm_r hloan_r hupd_r




theorem Val.ImmValRel.canTakeImmBor_of_right_true {R} {v_l v_r : Val} (hrel : Val.ImmValRel R v_l v_r) (h : v_r.canTakeImmBor = Bool.true) : v_l.canTakeImmBor = Bool.true := by
  induction hrel with
  | lit _ => rfl
  | bot _ _ _ => contradiction
  | loanMut _ _ _ _ => contradiction
  | sym _ _ _ hplain _ _ => exact Val.canTakeImmBor_of_isPlainVal hplain
  | ignored _ _ _ => contradiction
  | borrowRes _ _ => contradiction
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canTakeImmBor, Bool.and_eq_true] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ ih => exact ih h
  | loanShr_l _ ih => exact ih h
  | loanShr_r _ ih => exact ih h
  | borrowShr _ => rfl

private theorem finish_sharedBorrow_step {R : Loan → Loan → Prop} {Ω_l Ω_r Ω'_r : State}
    {p : Place} {h_r : Hole} {v_r v'_r : Val} {ℓ_r : Loan}
    (hstep : State.ImmStepRel R Ω_l Ω_r)
    (hres_r : ResolvePlace Ω_r .imm p h_r)
    (hlook_r : Ω_r.lookup h_r = some v_r)
    (hsz_r : v_r.sizeof = p.ty.sizeof)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h_r v'_r = some Ω'_r)
    (hphase1 : ∀ {x : Var} {ℓ_l : Loan} {v'_l : Val} {Ω'_l : State} {h_l : Hole} {v_l : Val},
      Ω_l.lookup h_l = some v_l →
      SharedLoanStep Ω_l v_l v'_l ℓ_l →
      Ω_l.update h_l v'_l = some Ω'_l →
      Ω_l (.var x) = none →
      Ω_r (.var x) = none →
      Ω'_l (.var x) = none →
      Ω'_r (.var x) = none →
      StateRel (Ω'_l.set (.var x) (.borrowShr ℓ_l)) (Ω'_r.set (.var x) (.borrowShr ℓ_r))) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.sizeof = p.ty.sizeof ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r := by
  obtain ⟨h_l, v_l, hres_l, hlook_l, hrel_v⟩ := hres_r.of_immStepRel hstep hlook_r
  have himm_l : v_l.canTakeImmBor = Bool.true := Val.ImmValRel.canTakeImmBor_of_right_true hrel_v himm_r
  have hsz_l : v_l.sizeof = p.ty.sizeof := hrel_v.sizeof_eq.trans hsz_r
  by_cases hloan_l_case : ∃ ℓ_l' w_l, v_l = .loanShr ℓ_l' w_l
  · rcases hloan_l_case with ⟨ℓ_l', w_l, rfl⟩
    have hloan_l : SharedLoanStep Ω_l (.loanShr ℓ_l' w_l) (.loanShr ℓ_l' w_l) ℓ_l' := Or.inl ⟨w_l, rfl, rfl⟩
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.loanShr ℓ_l' w_l)
    refine ⟨h_l, .loanShr ℓ_l' w_l, .loanShr ℓ_l' w_l, ℓ_l', Ω'_l, hres_l, hlook_l, hsz_l, himm_l, hloan_l, hupd_l, ?_⟩
    intro x hx_l hx_r
    have hnone_l : Ω_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_l _).mp hx_l
    have hnone_r : Ω_r (.var x) = none := (State.update_eq_none_iff hlook_r hupd_r _).mp hx_r
    exact hphase1 hlook_l hloan_l hupd_l hnone_l hnone_r hx_l hx_r
  · have hnot : ∀ ℓ₀ w, v_l ≠ .loanShr ℓ₀ w := fun ℓ₀ w heq => hloan_l_case ⟨ℓ₀, w, heq⟩
    let ℓ_l := max Ω_l.maxLoanBound ℓ_r
    have hfresh_l : Ω_l.FreshLoan ℓ_l := State.freshLoan_of_maxLoanBound_le (Nat.le_max_left _ _)
    have hloan_l : SharedLoanStep Ω_l v_l (.loanShr ℓ_l v_l) ℓ_l := Or.inr ⟨hnot, hfresh_l, rfl⟩
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.loanShr ℓ_l v_l)
    refine ⟨h_l, v_l, .loanShr ℓ_l v_l, ℓ_l, Ω'_l, hres_l, hlook_l, hsz_l, himm_l, hloan_l, hupd_l, ?_⟩
    intro x hx_l hx_r
    have hnone_l : Ω_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_l _).mp hx_l
    have hnone_r : Ω_r (.var x) = none := (State.update_eq_none_iff hlook_r hupd_r _).mp hx_r
    exact hphase1 hlook_l hloan_l hupd_l hnone_l hnone_r hx_l hx_r




private theorem ResolvePlace.imm_cases_of_not_mut {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω .imm p h)
    (hnotMut : ¬ ResolvePlace Ω .mut p h) :
    h.insideSharedValue = Bool.true ∨
    (∃ p' h_bor ℓ v, p = .deref p' ∧ ResolvePlaceIn Ω .imm p' h_bor ∧
      Ω.lookup h_bor = some (.borrowShr ℓ) ∧ Ω.lookup h = some (.loanShr ℓ v)) := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => k = .imm → ¬ ResolvePlace Ω .mut p h →
      h.insideSharedValue = Bool.true ∨
      (∃ p' h_bor ℓ v, p = .deref p' ∧ ResolvePlaceIn Ω .imm p' h_bor ∧
        Ω.lookup h_bor = some (.borrowShr ℓ) ∧ Ω.lookup h = some (.loanShr ℓ v)))
    (fun k p h _ => k = .imm → ¬ ResolvePlaceIn Ω .mut p h →
      h.insideSharedValue = Bool.true ∨
      (∃ p' h_bor ℓ v, p = .deref p' ∧ ResolvePlaceIn Ω .imm p' h_bor ∧
        Ω.lookup h_bor = some (.borrowShr ℓ) ∧ Ω.lookup h = some (.loanShr ℓ v)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p h hres rfl hnotMut
  · intro _ _ _ hdom _ hnotMut
    exact False.elim (hnotMut (.base hdom))
  · intro _ _ _ _ _ _ hlook' ih hk hnotMut
    rcases ih hk (fun hp_mut => hnotMut (.projPairFst hp_mut hlook')) with h_in | ⟨_, _, _, _, _, _, _, hlook_loan⟩
    · exact Or.inl (by simp [Hole.insideSharedValue, h_in])
    · rw [hlook'] at hlook_loan; cases hlook_loan
  · intro _ _ _ _ _ _ hlook' hfst ih hk hnotMut
    rcases ih hk (fun hp_mut => hnotMut (.projPairSnd hp_mut hlook' hfst)) with h_in | ⟨_, _, _, _, _, _, _, hlook_loan⟩
    · exact Or.inl (by simp [Hole.insideSharedValue, h_in])
    · rw [hlook'] at hlook_loan; cases hlook_loan
  · intro _ _ _ _ _ _ hlook' ih hk hnotMut
    rcases ih hk (fun hp_mut => hnotMut (.projSumLeft hp_mut hlook')) with h_in | ⟨_, _, _, _, _, _, _, hlook_loan⟩
    · exact Or.inl (by simp [Hole.insideSharedValue, h_in])
    · rw [hlook'] at hlook_loan; cases hlook_loan
  · intro _ _ _ _ _ _ hlook' ih hk hnotMut
    rcases ih hk (fun hp_mut => hnotMut (.projSumRight hp_mut hlook')) with h_in | ⟨_, _, _, _, _, _, _, hlook_loan⟩
    · exact Or.inl (by simp [Hole.insideSharedValue, h_in])
    · rw [hlook'] at hlook_loan; cases hlook_loan
  · intro _ _ _ _ _ _ _ hlook' ih hk hnotMut
    rcases ih hk (fun hp_mut => hnotMut (.derefMutBorrow (Or.inr rfl) hp_mut hlook')) with h_in | ⟨_, _, _, _, _, _, _, hlook_loan⟩
    · exact Or.inl (by simp [Hole.insideSharedValue, h_in])
    · rw [hlook'] at hlook_loan; cases hlook_loan
  · intro p' h' _ ℓ v' hp' hlook_bor hlook_loan _ _ _
    exact Or.inr ⟨p', h', ℓ, v', rfl, hp', hlook_bor, hlook_loan⟩
  · intro _ _ _ _ ih hk hnotMut
    exact ih hk (fun hp_mut => hnotMut (.sub hp_mut))
  · intro _ _ _ _ _ _ _ _ _
    exact Or.inl (by simp [Hole.insideSharedValue, ValStep.isShared])

private theorem ResolvePlace.imm_of_mut {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω .mut p h) : ResolvePlace Ω .imm p h := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => k = .mut → ResolvePlace Ω .imm p h)
    (fun k p h _ => k = .mut → ResolvePlaceIn Ω .imm p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .mut p h hres rfl
  · intro _ _ _ hdom _
    exact .base hdom
  · intro _ _ _ _ _ _ hlook ih hk
    exact .projPairFst (ih hk) hlook
  · intro _ _ _ _ _ _ hlook hfst ih hk
    exact .projPairSnd (ih hk) hlook hfst
  · intro _ _ _ _ _ _ hlook ih hk
    exact .projSumLeft (ih hk) hlook
  · intro _ _ _ _ _ _ hlook ih hk
    exact .projSumRight (ih hk) hlook
  · intro _ _ _ _ _ _ _ hlook ih hk
    exact .derefMutBorrow (Or.inl rfl) (ih hk) hlook
  · intro _ _ _ _ _ _ _ _ _ hk
    cases hk
  · intro _ _ _ _ ih hk
    exact .sub (ih hk)
  · intro _ _ _ _ _ _ _ hk
    cases hk

theorem sharedBorrow_preserves_holds
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h_r : Hole}
    {v_r v'_r : Val} {ℓ_r : Loan}
    (hnoMixed : Ω_l.NoMixedLoans)
    (hrel : StateRel Ω_l Ω_r)
    (hres_r : ResolvePlace Ω_r .imm p h_r)
    (hlook_r : Ω_r.lookup h_r = some v_r)
    (hsz_r : v_r.sizeof = p.ty.sizeof)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h_r v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.sizeof = p.ty.sizeof ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r := by
  by_cases h_mut : ResolvePlace Ω_r .mut p h_r
  · have hres_l_mut : ResolvePlace Ω_l .mut p h_r :=
      ResolvePlace.of_stateRel_ne_imm hrel (by decide) h_mut
    have ⟨hroot, _, hnotShr, _, _⟩ :=
      ResolvePlace.root_and_flags_of_ne_imm h_mut (by decide)
    obtain ⟨v_l, hlook_l, hrel_v⟩ := StateRel.lookup_refinesAtHole hrel hroot hnotShr hlook_r
    have himm_l : v_l.canTakeImmBor = Bool.true := hrel_v.2.2.2.1 himm_r
    obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
      borrowEdge_preserves_holds true hnoMixed hrel hres_l_mut hlook_l himm_l h_mut hlook_r hsz_r himm_r hloan_r hupd_r
    exact ⟨h_r, v_l, v'_l, ℓ_l, Ω'_l, ResolvePlace.imm_of_mut hres_l_mut, hlook_l,
      hrel_v.1.trans hsz_r, himm_l, hloan_l, hupd_l, hval⟩
  · rcases ResolvePlace.imm_cases_of_not_mut hres_r h_mut with
      hin | ⟨p', h_bor, ℓ_bor, w_r, rfl, hp_bor, hlook_bor, hlook_loan⟩
    · -- Subcase 2a: h_r.insideSharedValue = true
      sorry
    · -- Subcase 2b: p = .deref p' via .derefSharedBorrow
      sorry

end LeanDev.LLBCSharp
