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

end LeanDev.LLBCSharp
