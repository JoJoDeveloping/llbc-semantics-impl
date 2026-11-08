/-
  Preservation of `StateRel` (`≤`) by `LLBC+` Place Resolution (`k ≠ .imm`),
  `DropVars`, `AssignSwapVar`, `AssignWrite` (Lemma C.2), `PopReturn`, and `EvalOp.move`.
-/
import LeanDev.LLBCSharp.LLBCPlus.RenameAnon
import LeanDev.LLBCSharp.Basic.Simulation
import LeanDev.LLBCSharp.StateWF.Semantics
import LeanDev.LLBCSharp.Reborrow.Split
import LeanDev.LLBCSharp.Reborrow.Closure
import LeanDev.LLBCSharp.SubstAndFrame.SubstPreservation

namespace LeanDev.LLBCSharp

/-! ## 0. Value Lookup/Update Helpers & `Val.canBeRval` Preservation -/

theorem Val.isPlainVal_of_lookup' {v u : Val} {vh : ValHole}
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

theorem SharedReborrowVal.sizeof_and_canTakeImmBor {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    v.sizeof = v_k.sizeof ∧
    v.sizeof = v_f.sizeof ∧
    (v_k.canTakeImmBor = Bool.true → v.canTakeImmBor = Bool.true) ∧
    (v_f.canTakeImmBor = Bool.true → v.canTakeImmBor = Bool.true) := by
  induction h with
  | lit _ | borrowShr _ =>
    exact ⟨rfl, rfl, id, id⟩
  | sym hplain _ hsize _ =>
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
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    exact ih

/-! ## 1. Exact Hole Preservation for `ResolvePlace` with `k ≠ .imm` -/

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
    {hs_bor : List Hole} {ℓ₁ : Loan} {τ₁ : Ty}
    (hk : k ≠ .imm)
    (hbors : ∀ h' ∈ hs_bor, ∃ ℓ' τ', Ω.lookup h' = some (.borrowShr ℓ' τ'))
    (hupds : Ω.updateAll hs_bor (.borrowShr ℓ₁ τ₁) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h := by
  induction hs_bor generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact hres
  | cons h_b hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω.update h_b (.borrowShr ℓ₁ τ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ_b, τ_b, hlook_b⟩ := hbors h_b (.head hs)
      have hbors₁ : ∀ h' ∈ hs, ∃ ℓ' τ', Ω₁.lookup h' = some (.borrowShr ℓ' τ') := by
        intro h' hh'
        by_cases heq : h_b = h'
        · subst heq
          exact ⟨ℓ₁, τ₁, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', τ', hlook'⟩ := hbors h' (.tail h_b hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook_b (Val.isAtomic_borrowShr ℓ_b) hlook' (Val.isAtomic_borrowShr ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', τ', hlook'⟩
      have hres₁ := ih hbors₁ hupds
      exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook_b hupd₁ rfl
        (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hres₁

theorem ResolvePlace.of_updateAll_borrowShr_ne_imm {Ω Ω' : State} {k : Cap} {p : Place} {h : Hole}
    {hs_bor : List Hole} {ℓ₀ ℓ₁ : Loan} {τ₀ τ₁ : Ty}
    (hk : k ≠ .imm)
    (hbors : Ω.lookupAll hs_bor (.borrowShr ℓ₀ τ₀))
    (hupds : Ω.updateAll hs_bor (.borrowShr ℓ₁ τ₁) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h :=
  ResolvePlace.of_updateAll_borrowShr_ne_imm_aux hk (fun h' hh' => ⟨ℓ₀, τ₀, hbors h' hh'⟩) hupds hres

theorem ResolvePlace.of_updateAll_borrowRes_ne_imm_aux {Ω Ω' : State} {k : Cap} {p : Place} {h : Hole}
    {hs_res : List Hole} {ℓ₁ : Loan} {τ₁ : Ty}
    (hk : k ≠ .imm)
    (hbors : ∀ h' ∈ hs_res, ∃ ℓ' τ', Ω.lookup h' = some (.borrowRes ℓ' τ'))
    (hupds : Ω.updateAll hs_res (.borrowRes ℓ₁ τ₁) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h := by
  induction hs_res generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact hres
  | cons h_b hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω.update h_b (.borrowRes ℓ₁ τ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ_b, τ_b, hlook_b⟩ := hbors h_b (.head hs)
      have hbors₁ : ∀ h' ∈ hs, ∃ ℓ' τ', Ω₁.lookup h' = some (.borrowRes ℓ' τ') := by
        intro h' hh'
        by_cases heq : h_b = h'
        · subst heq
          exact ⟨ℓ₁, τ₁, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', τ', hlook'⟩ := hbors h' (.tail h_b hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook_b (Val.isAtomic_borrowRes ℓ_b) hlook' (Val.isAtomic_borrowRes ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', τ', hlook'⟩
      have hres₁ := ih hbors₁ hupds
      exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook_b hupd₁ rfl
        (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hres₁

theorem ResolvePlace.of_updateAll_borrowRes_ne_imm {Ω Ω' : State} {k : Cap} {p : Place} {h : Hole}
    {hs_res : List Hole} {ℓ₀ ℓ₁ : Loan} {τ₀ τ₁ : Ty}
    (hk : k ≠ .imm)
    (hbors : Ω.lookupAll hs_res (.borrowRes ℓ₀ τ₀))
    (hupds : Ω.updateAll hs_res (.borrowRes ℓ₁ τ₁) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h :=
  ResolvePlace.of_updateAll_borrowRes_ne_imm_aux hk (fun h' hh' => ⟨ℓ₀, τ₀, hbors h' hh'⟩) hupds hres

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
    {ℓ₀ ℓ' : Loan} {τ' : Ty} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hplain : v.isPlainVal = Bool.true)
    (hbor : Ω.lookup h_bor = some (.borrowShr ℓ' τ')) :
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
        have hp := Val.isPlainVal_of_lookup' hplain hbor
        simp [Val.isPlainVal] at hp
      | fst | snd | left | right | borrowMut =>
        rw [State.lookup_append_none (by simp [State.lookup, hloan]) vh'] at hbor
        contradiction
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
    rw [State.lookup_append hbor vh] at hloan
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hloan
    cases hEq

theorem Hole.disjoint_of_loanShr_isPlainVal_borrowRes {Ω : State} {h_loan h_bor : Hole}
    {ℓ₀ ℓ' : Loan} {τ' : Ty} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hplain : v.isPlainVal = Bool.true)
    (hbor : Ω.lookup h_bor = some (.borrowRes ℓ' τ')) :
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
        have hp := Val.isPlainVal_of_lookup' hplain hbor
        simp [Val.isPlainVal] at hp
      | fst | snd | left | right | borrowMut =>
        rw [State.lookup_append_none (by simp [State.lookup, hloan]) vh'] at hbor
        contradiction
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
    rw [State.lookup_append hbor vh] at hloan
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ') hloan
    cases hEq

theorem State.lookup_updateAll_borrowShr_of_borrowRes {Ω Ω' : State} {hs_bor : List Hole}
    {h_res : Hole} {_ℓ₀ ℓ₁ ℓ_r : Loan} {τ₁ τ_r : Ty}
    (hbors : ∀ h' ∈ hs_bor, ∃ ℓ' τ', Ω.lookup h' = some (.borrowShr ℓ' τ'))
    (hres : Ω.lookup h_res = some (.borrowRes ℓ_r τ_r))
    (hupds : Ω.updateAll hs_bor (.borrowShr ℓ₁ τ₁) = some Ω') :
    Ω'.lookup h_res = some (.borrowRes ℓ_r τ_r) := by
  induction hs_bor generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact hres
  | cons h_b hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω.update h_b (.borrowShr ℓ₁ τ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ_b, τ_b, hlook_b⟩ := hbors h_b (.head hs)
      have hne_br : h_b ≠ h_res := by
        intro heq; subst heq; rw [hlook_b] at hres; cases hres
      have hdisj_br := Hole.disjoint_of_lookup_isAtomic_ne
        hlook_b (Val.isAtomic_borrowShr ℓ_b) hres (Val.isAtomic_borrowRes ℓ_r) hne_br
      have hres₁ : Ω₁.lookup h_res = some (.borrowRes ℓ_r τ_r) := by
        rw [State.lookup_of_update_disjoint hdisj_br hupd₁, hres]
      have hbors₁ : ∀ h' ∈ hs, ∃ ℓ' τ', Ω₁.lookup h' = some (.borrowShr ℓ' τ') := by
        intro h' hh'
        by_cases heq : h_b = h'
        · subst heq; exact ⟨ℓ₁, τ₁, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', τ', hlook'⟩ := hbors h' (.tail h_b hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook_b (Val.isAtomic_borrowShr ℓ_b) hlook' (Val.isAtomic_borrowShr ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', τ', hlook'⟩
      exact ih hbors₁ hres₁ hupds

theorem ResolvePlace.of_rewriteBorrowShr_ne_imm {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (hres : ResolvePlace Ω₁ k p h) :
    ResolvePlace Ω₀ k p h := by
  induction hrew with
  | refl => exact hres
  | step _ hlook hupd _ ih =>
    exact ih (ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd rfl
      (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hres)

theorem ResolvePlace.of_rewriteBorrowShrRes_ne_imm {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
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

theorem ResolvePlace.of_rewriteBorrowShrList_ne_imm {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm) (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) (hres : ResolvePlace Ω₁ k p h) :
    ResolvePlace Ω₀ k p h := by
  induction hrew with
  | nil => exact hres
  | cons hstep _ ih =>
    exact ResolvePlace.of_rewriteBorrowShr_ne_imm hk hstep (ih hres)

/-- **Exact Hole Preservation for `ResolvePlace` (`k ≠ .imm`) Across `StateRel`**:
    If `Ω_l ≤ Ω_r` and `Ω_r ⊢ p ⇒^k h` with `k ≠ .imm` (i.e. `.mut` or `.mov`),
    then `Ω_l ⊢ p ⇒^k h` at the **exact same hole** `h`. -/
theorem ResolvePlace.of_stateRelEnv_ne_imm {S_l S_r : EnvState} {k : Cap} {p : Place} {h : Hole}
    (hrel : StateRelEnv S_l S_r) (hk : k ≠ .imm) (hres : ResolvePlace S_r.Ω k p h) :
    ResolvePlace S_l.Ω k p h := by
  induction hrel with
  | refl _ => exact hres
  | envEquiv => exact hres
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hres)
  | toSymbolic hlook _ _ hupd _ hsize _ _ =>
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd hsize.symm
      (Or.inl (Val.isAtomic_sym _ _)) hres
  | moveValue hlook _ _ _ hupd _ _ _ hsize _ _ =>
    have hres₁ := (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd hsize.symm
      (Or.inl Val.isAtomic_bot) hres₁
  | toAbs _ _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres (by simp)
  | mergeAbs _ _ _ _ _ _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | clearAbs _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | freshMutLoan hlook _ hupd _ _ _ hsize _ _ _ =>
    have hres₁ := (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd hsize.symm
      (Or.inl (Val.isAtomic_loanMut _)) hres₁
  | freshSharedLoan hlook _ hupd _ _ _ _ =>
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd rfl
      (Or.inr ⟨_, _, rfl⟩) hres
  | reborrowMutBorrow hlook _ hupd _ _ _ _ _ =>
    have hres₁ := (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
    exact ResolvePlace.of_update_reborrowMutBorrow_ne_imm hk hlook hupd hres₁
  | freshSharedBorrow _ _ _ _ =>
    exact (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
    have hres₂ := ResolvePlace.of_rewriteBorrowShrList_ne_imm hk hrewSplits (ResolvePlace.of_var_eq hk hres rfl)
    have hres₁ := ResolvePlace.of_rewriteBorrowShrRes_ne_imm hk hrew hres₂
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd
      hpart.sizeof_and_canTakeImmBor.2.1.symm (Or.inr ⟨_, _, rfl⟩) hres₁
  | @absEndSharedLoan S_l Ω_r h₀ ℓ v hinAbs _ _ hupd _ _ =>
    have hvar : S_l.Ω (.var p.rootVar) = Ω_r (.var p.rootVar) := by
      have hne : h₀.root ≠ .id (.var p.rootVar) := by
        intro hr
        rw [Hole.insideAbs_eq_false_of_root_id hr] at hinAbs
        contradiction
      exact (State.update_apply_ne_root hupd hne).symm
    exact ResolvePlace.of_var_eq hk hres hvar
  | absEndDupSharedBorrow _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | reborrowSharedBorrow hloan hpart _ _ hupd hrew _ _ _ _ _ _ _ hrewSplits =>
    have hres₂ := ResolvePlace.of_rewriteBorrowShrList_ne_imm hk hrewSplits (ResolvePlace.of_var_eq hk hres rfl)
    have hres₁ := ResolvePlace.of_rewriteBorrowShr_ne_imm hk hrew hres₂
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hloan hupd
      hpart.sizeof_and_canTakeImmBor.1.symm (Or.inr ⟨_, _, rfl⟩) hres₁
  | absClearValue _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | absDeconstructPair _ _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | absDeconstructSum _ _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | anonValue _ _ _ =>
    exact (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
  | absPerm _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | substLoan _ _ =>
    exact (ResolvePlace.of_substLoan_ne_imm _ _ hk).mp hres
  | botCongr hlook hupd hty _ =>
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd
      (sizeof_eq_of_eqUpToRegions hty).symm (Or.inl Val.isAtomic_bot) hres
  | borrowCongr hv hlook hupd _ _ =>
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd rfl
        (Or.inl (Val.isAtomic_borrowShr _)) hres
    · exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd rfl
        (Or.inl (Val.isAtomic_borrowRes _)) hres


/-! ## Section 2: Hole Value Refinement, `DropVars.preserves_rel`, `AssignSwapVar.preserves_rel`, `AssignWrite.preserves_rel`, and `PopReturn.preserves_rel` -/

/-- Value refinement at a non-shared, non-abstraction hole across `StateRel`:
    preserves `sizeof` and `EqUpToRegions` on `.ty`, and reflects `hasOuterLoan = false`,
    `canTakeMutBor = true`, `canTakeImmBor = true`, and literal equality (`v_r = .lit l → v_l = .lit l`)
    from `v_r` to `v_l`. -/
def Val.RefinesAtHole (v_l v_r : Val) : Prop :=
  v_l.sizeof = v_r.sizeof ∧
  (v_r.hasOuterLoan = Bool.false → v_l.hasOuterLoan = Bool.false) ∧
  (v_r.canTakeMutBor = Bool.true → v_l.canTakeMutBor = Bool.true) ∧
  (v_r.canTakeImmBor = Bool.true → v_l.canTakeImmBor = Bool.true) ∧
  (∀ l : Lit, v_r = .lit l → v_l = .lit l) ∧
  (v_r.isPlainVal = Bool.true → v_l.isPlainVal = Bool.true ∧ v_l.ty = v_r.ty) ∧
  (v_r.canBeRval = Bool.true → v_l.canBeRval = Bool.true) ∧
  EqUpToRegions v_l.ty v_r.ty

theorem Val.RefinesAtHole.eqUpToRegions {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) :
    EqUpToRegions v_l.ty v_r.ty :=
  h.2.2.2.2.2.2.2

theorem Val.RefinesAtHole.refl (v : Val) : Val.RefinesAtHole v v :=
  ⟨rfl, id, id, id, fun _ => id, fun h => ⟨h, rfl⟩, id, .refl _⟩

theorem Val.RefinesAtHole.trans {v₁ v₂ v₃ : Val}
    (h₁ : Val.RefinesAtHole v₁ v₂) (h₂ : Val.RefinesAtHole v₂ v₃) :
    Val.RefinesAtHole v₁ v₃ :=
  ⟨h₁.1.trans h₂.1, fun h => h₁.2.1 (h₂.2.1 h), fun h => h₁.2.2.1 (h₂.2.2.1 h),
    fun h => h₁.2.2.2.1 (h₂.2.2.2.1 h), fun l h => h₁.2.2.2.2.1 l (h₂.2.2.2.2.1 l h),
    fun h => let ⟨h_mid, e_mid⟩ := h₂.2.2.2.2.2.1 h
             let ⟨h_l, e_l⟩ := h₁.2.2.2.2.2.1 h_mid
             ⟨h_l, e_l.trans e_mid⟩,
    fun h => h₁.2.2.2.2.2.2.1 (h₂.2.2.2.2.2.2.1 h),
    h₁.2.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2.2⟩

theorem Val.hasOuterLoan_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasOuterLoan = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.hasOuterLoan, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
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

private theorem Val.isPlainVal_substLoan_priv (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).isPlainVal = v.isPlainVal := by
  induction v <;> simp_all [Val.substLoan, Val.isPlainVal]

theorem Val.RefinesAtHole.substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    Val.RefinesAtHole v (v.substLoan ℓ_new ℓ_old) := by
  refine ⟨(Val.sizeof_substLoan ℓ_new ℓ_old v).symm, by simp, by simp, by simp, ?_, ?_, by simp,
    by rw [Val.ty_substLoan]⟩
  · intro l hl
    cases v <;> simp [Val.substLoan] at hl ⊢
    exact hl
  · intro h
    rw [Val.isPlainVal_substLoan_priv] at h
    exact ⟨h, (Val.ty_substLoan ℓ_new ℓ_old v).symm⟩

theorem Val.RefinesAtHole.pair_left {v₀_l v₀_r : Val} (h : Val.RefinesAtHole v₀_l v₀_r) (v₁ : Val) :
    Val.RefinesAtHole (.pair v₀_l v₁) (.pair v₀_r v₁) := by
  rcases h with ⟨hsz, hout, hmut, himm, hlit, hplain, hrval, hty⟩
  refine ⟨by simp [Val.sizeof, hsz], ?_, ?_, ?_, by nofun, ?_, ?_, .pair hty (.refl _)⟩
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
  rcases h with ⟨hsz, hout, hmut, himm, hlit, hplain, hrval, hty⟩
  refine ⟨by simp [Val.sizeof, hsz], ?_, ?_, ?_, by nofun, ?_, ?_, .pair (.refl _) hty⟩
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
  rcases h with ⟨hsz, hout, hmut, himm, hlit, hplain, hrval, hty⟩
  refine ⟨by simp [Val.sizeof, hsz], hout, hmut, himm, by nofun, ?_, hrval, .sum hty (.refl _)⟩
  simp only [Val.isPlainVal]
  intro h
  obtain ⟨hp, e⟩ := hplain h
  exact ⟨hp, by simp [Val.ty, e]⟩

theorem Val.RefinesAtHole.right_congr {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) (τ₀ : Ty) :
    Val.RefinesAtHole (.right v_l τ₀) (.right v_r τ₀) := by
  rcases h with ⟨hsz, hout, hmut, himm, hlit, hplain, hrval, hty⟩
  refine ⟨by simp [Val.sizeof, hsz], hout, hmut, himm, by nofun, ?_, hrval, .sum (.refl _) hty⟩
  simp only [Val.isPlainVal]
  intro h
  obtain ⟨hp, e⟩ := hplain h
  exact ⟨hp, by simp [Val.ty, e]⟩

theorem Val.RefinesAtHole.borrowMut_congr (ℓ : Loan) {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) :
    Val.RefinesAtHole (.borrowMut ℓ v_l) (.borrowMut ℓ v_r) := by
  rcases h with ⟨_, _, hmut, himm, _, _, hrval, hty⟩
  exact ⟨rfl, fun _ => rfl, hmut, himm, by nofun, by nofun, hrval, .refMut 0 0 hty⟩

theorem Val.RefinesAtHole.loanShr_congr (ℓ : Loan) {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) :
    Val.RefinesAtHole (.loanShr ℓ v_l) (.loanShr ℓ v_r) := by
  rcases h with ⟨hsz, _, _, himm, _, _, _, hty⟩
  exact ⟨hsz, (fun h => by cases h), (fun h => by cases h), himm, by nofun, by nofun,
    (fun h => by cases h), hty⟩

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
    {ℓ₁ : Loan} {τ₁ : Ty} {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hbors : ∀ h' ∈ hs, ∃ ℓ' τ', EqUpToRegions τ' τ₁ ∧ Ω_l.lookup h' = some (.borrowShr ℓ' τ'))
    (hupds : Ω_l.updateAll hs (.borrowShr ℓ₁ τ₁) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  induction hs generalizing Ω_l v_r with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | cons h₀ hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω_l.update h₀ (.borrowShr ℓ₁ τ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω_mid =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ₀, τ₀, hty₀, hlook₀⟩ := hbors h₀ (.head hs)
      have hbors_mid : ∀ h' ∈ hs, ∃ ℓ' τ', EqUpToRegions τ' τ₁ ∧ Ω_mid.lookup h' = some (.borrowShr ℓ' τ') := by
        intro h' hh'
        by_cases heq : h₀ = h'
        · subst heq
          exact ⟨ℓ₁, τ₁, .refl _, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', τ', hty', hlook'⟩ := hbors h' (.tail h₀ hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook₀ (Val.isAtomic_borrowShr ℓ₀) hlook' (Val.isAtomic_borrowShr ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', τ', hty', hlook'⟩
      obtain ⟨v_mid, hlook_mid, href_mid⟩ := ih hbors_mid hupds hlook_r
      obtain ⟨v_l, hlook_l, href_l⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₁
        ⟨rfl, id, id, id, by nofun, by nofun, id, .ref 0 0 hty₀⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hlook_mid
      exact ⟨v_l, hlook_l, href_l.trans href_mid⟩

theorem State.lookup_refinesAtHole_of_updateAll_borrowShr {Ω_l Ω₁ : State} {hs : List Hole}
    {ℓ₀ ℓ₁ : Loan} {τ : Ty} {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hbors : Ω_l.lookupAll hs (.borrowShr ℓ₀ τ))
    (hupds : Ω_l.updateAll hs (.borrowShr ℓ₁ τ) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r :=
  State.lookup_refinesAtHole_of_updateAll_borrowShr_aux hnotShr
    (fun h' hh' => ⟨ℓ₀, τ, .refl _, hbors h' hh'⟩) hupds hlook_r

theorem State.lookup_refinesAtHole_of_updateAll_borrowRes_aux {Ω_l Ω₁ : State} {hs : List Hole}
    {ℓ₁ : Loan} {τ₁ : Ty} {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hbors : ∀ h' ∈ hs, ∃ ℓ' τ', EqUpToRegions τ' τ₁ ∧ Ω_l.lookup h' = some (.borrowRes ℓ' τ'))
    (hupds : Ω_l.updateAll hs (.borrowRes ℓ₁ τ₁) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  induction hs generalizing Ω_l v_r with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | cons h₀ hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω_l.update h₀ (.borrowRes ℓ₁ τ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω_mid =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ₀, τ₀, hty₀, hlook₀⟩ := hbors h₀ (.head hs)
      have hbors_mid : ∀ h' ∈ hs, ∃ ℓ' τ', EqUpToRegions τ' τ₁ ∧ Ω_mid.lookup h' = some (.borrowRes ℓ' τ') := by
        intro h' hh'
        by_cases heq : h₀ = h'
        · subst heq
          exact ⟨ℓ₁, τ₁, .refl _, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', τ', hty', hlook'⟩ := hbors h' (.tail h₀ hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook₀ (Val.isAtomic_borrowRes ℓ₀) hlook' (Val.isAtomic_borrowRes ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', τ', hty', hlook'⟩
      obtain ⟨v_mid, hlook_mid, href_mid⟩ := ih hbors_mid hupds hlook_r
      obtain ⟨v_l, hlook_l, href_l⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₁
        ⟨rfl, id, id, id, by nofun, by nofun, id, .refMut 0 0 hty₀⟩ (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hlook_mid
      exact ⟨v_l, hlook_l, href_l.trans href_mid⟩

theorem State.lookup_refinesAtHole_of_updateAll_borrowRes {Ω_l Ω₁ : State} {hs : List Hole}
    {ℓ₀ ℓ₁ : Loan} {τ : Ty} {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hbors : Ω_l.lookupAll hs (.borrowRes ℓ₀ τ))
    (hupds : Ω_l.updateAll hs (.borrowRes ℓ₁ τ) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r :=
  State.lookup_refinesAtHole_of_updateAll_borrowRes_aux hnotShr
    (fun h' hh' => ⟨ℓ₀, τ, .refl _, hbors h' hh'⟩) hupds hlook_r

theorem State.lookup_refinesAtHole_of_update_reborrowMutBorrow {Ω_l Ω₁ : State} {h₀ h : Hole}
    {ℓ₀ ℓ₁ : Loan} {v v_r : Val}
    (hlook₀ : Ω_l.lookup h₀ = some (.borrowMut ℓ₀ v))
    (hupd₀ : Ω_l.update h₀ (.borrowMut ℓ₁ v) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  have href₀ : Val.RefinesAtHole (.borrowMut ℓ₀ v) (.borrowMut ℓ₁ v) :=
    ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩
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

theorem State.lookup_refinesAtHole_of_rewriteBorrowShr {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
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
      ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hlook_r
    obtain ⟨v_l, hlook_l, href_l⟩ := ih hlook_mid
    exact ⟨v_l, hlook_l, href_l.trans href_mid⟩

theorem State.lookup_refinesAtHole_of_rewriteBorrowShrRes {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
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
      ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hlook_r
    obtain ⟨v_l, hlook_l, href_l⟩ := ih hlook_mid
    exact ⟨v_l, hlook_l, href_l.trans href_mid⟩
  | stepRes _ hlook₀ hupd₀ _ ih =>
    obtain ⟨v_mid, hlook_mid, href_mid⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hlook_r
    obtain ⟨v_l, hlook_l, href_l⟩ := ih hlook_mid
    exact ⟨v_l, hlook_l, href_l.trans href_mid⟩

theorem State.lookup_refinesAtHole_of_rewriteBorrowShrList {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω₀.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  induction hrew generalizing v_r with
  | nil =>
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | cons hstep _ ih =>
    obtain ⟨v_mid, hlook_mid, href_mid⟩ := ih hlook_r
    obtain ⟨v_l, hlook_l, href_l⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShr hnotShr hstep hlook_mid
    exact ⟨v_l, hlook_l, href_l.trans href_mid⟩

/-- For any hole `h` rooted at a named variable (`h.root = .id (.var x)`) and not inside a shared
    value (`h.insideSharedValue = Bool.false`), any lookup `Ω_r.lookup h = some v_r` across
    `StateRel Ω_l Ω_r` lifts to a lookup `Ω_l.lookup h = some v_l` with `Val.RefinesAtHole v_l v_r`. -/
theorem StateRelEnv.lookup_refinesAtHole {S_l S_r : EnvState} (hrel : StateRelEnv S_l S_r)
    {h : Hole} {x : Var} (hroot : h.root = .id (.var x))
    (hnotShr : h.insideSharedValue = Bool.false)
    {v_r : Val} (hlook_r : S_r.lookup h = some v_r) :
    ∃ v_l, S_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  have hne_unnamed : ∀ u : Unnamed, h.root ≠ .id (.unnamed u) := by
    intro u hr; rw [hroot] at hr; exact Ident.noConfusion (HoleRoot.id.inj hr)
  change S_r.Ω.lookup h = some v_r at hlook_r
  change ∃ v_l, S_l.Ω.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r
  induction hrel generalizing v_r with
  | refl _ =>
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | envEquiv =>
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨v_mid, hlook_mid, href₂⟩ := ih₂ hlook_r
    obtain ⟨v_l, hlook_l, href₁⟩ := ih₁ hlook_mid
    exact ⟨v_l, hlook_l, href₁.trans href₂⟩
  | toSymbolic hlook₀ hplain _ hupd₀ _ hsize hty _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨hsize, fun _ => Val.hasOuterLoan_false_of_isPlainVal hplain,
        fun _ => Val.canTakeMutBor_of_isPlainVal hplain,
        fun _ => Val.canTakeImmBor_of_isPlainVal hplain, by nofun,
        fun _ => ⟨hplain, hty⟩,
        fun _ => Val.canBeRval_of_isPlainVal hplain,
        by simp [Val.ty, hty]; exact .refl _⟩
      (Or.inl (Val.isAtomic_sym _ _)) hlook_r
  | moveValue hlook₀ hnoOuter _ _ hupd₀ _ _ _ hsize _ hty =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨hsize, (fun _ => hnoOuter), (fun h => by cases h), (fun h => by cases h),
        by nofun, by nofun, (fun h => by cases h), eqUpToRegions_stateValTy_iff.mp hty⟩
      (Or.inl Val.isAtomic_bot) hlook_r
  | @toAbs S_l u _ As _ _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    have hcongr : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).lookup h = S_l.Ω.lookup h :=
      State.lookup_congr_of_root_id hroot (by simp)
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @mergeAbs S_l A₀ A₁ A _ _ _ _ _ _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    have hcongr : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h = S_l.Ω.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @clearAbs S_l A _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    have hcongr : (S_l.Ω.removeAbs A.absId).lookup h = S_l.Ω.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | freshMutLoan hlook₀ _ hupd₀ _ _ _ hsize _ _ hty =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨hsize, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        by nofun, by nofun, (fun h => by cases h), eqUpToRegions_stateValTy_iff.mp hty⟩
      (Or.inl (Val.isAtomic_loanMut _)) hlook_r
  | freshSharedLoan hlook₀ _ hupd₀ _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨rfl, (fun h => by cases h), (fun h => by cases h), id, by nofun, by nofun,
        (fun h => by cases h), .refl _⟩
      (Or.inr ⟨_, _, rfl⟩) hlook_r
  | reborrowMutBorrow hlook₀ _ hupd₀ _ _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact State.lookup_refinesAtHole_of_update_reborrowMutBorrow hlook₀ hupd₀ hlook_r
  | freshSharedBorrow _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hlook₀ hpart _ _ hupd₀ _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    have hcongr : (Ω₃.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h =
        Ω₃.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    obtain ⟨v₂, hlook₂, href₃⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList hnotShr hrewSplits hlook_r
    obtain ⟨v₁, hlook₁, href₂⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrRes hnotShr hrew hlook₂
    obtain ⟨_, hsz_f, _, himm_f⟩ := hpart.sizeof_and_canTakeImmBor
    obtain ⟨v_l, hlook_l, href₁⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨hsz_f, (fun h => by cases h), (fun h => by cases h), himm_f,
        by nofun, by nofun, (fun h => by cases h), by simp [Val.ty, hpart.ty_eq.2]; exact .refl _⟩
      (Or.inr ⟨_, _, rfl⟩) hlook₁
    exact ⟨v_l, hlook_l, (href₁.trans href₂).trans href₃⟩
  | @absEndSharedLoan S_l Ω_r h₀ ℓ v hinAbs _ _ hupd _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    have hne : h₀.root ≠ .id (.var x) := by
      intro hr
      rw [Hole.insideAbs_eq_false_of_root_id hr] at hinAbs
      contradiction
    have hcongr : Ω_r.lookup h = S_l.Ω.lookup h :=
      State.lookup_congr_of_root_id hroot (State.update_apply_ne_root hupd hne)
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absEndDupSharedBorrow S_l A ℓ τ₁ τ₂ pre suf _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    have hcongr : (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).lookup h = S_l.Ω.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hloan hpart _ _ hupd₀ hrew _ _ _ _ _ _ _ hrewSplits =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    have hcongr : (Ω_r.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).lookup h =
        Ω_r.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    obtain ⟨v₂, hlook₂, href₃⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList hnotShr hrewSplits hlook_r
    obtain ⟨v₁, hlook₁, href₂⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShr hnotShr hrew hlook₂
    obtain ⟨hsz_k, _, himm_k, _⟩ := hpart.sizeof_and_canTakeImmBor
    obtain ⟨v_l, hlook_l, href₁⟩ := State.lookup_refinesAtHole_of_update hnotShr hloan hupd₀
      ⟨hsz_k, (fun h => by cases h), (fun h => by cases h), himm_k,
        by nofun, by nofun, (fun h => by cases h), by simp [Val.ty, hpart.ty_eq.1]; exact .refl _⟩
      (Or.inr ⟨_, _, rfl⟩) hlook₁
    exact ⟨v_l, hlook_l, (href₁.trans href₂).trans href₃⟩
  | @absClearValue S_l A v pre suf _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    have hcongr : (S_l.Ω.updateAbsVals A.absId (pre ++ suf)).lookup h = S_l.Ω.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absDeconstructPair S_l A v₀ v₁ pre suf _ _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    have hcongr : (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h = S_l.Ω.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absDeconstructSum S_l A w v τ pre suf _ _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    have hcongr : (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup h = S_l.Ω.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @anonValue S_l u v hv? _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absPerm S_l A vals' _ _ _ =>
    dsimp only [EnvState.permAbsVals, EnvState.Ω_stepTo] at hlook_r
    have hcongr : (S_l.Ω.updateAbsVals A.absId vals').lookup h = S_l.Ω.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @substLoan S_l ℓ_new ℓ_old _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    rw [State.lookup_substLoan_of_root_id hroot ℓ_new ℓ_old] at hlook_r
    cases hlook_l : S_l.Ω.lookup h with
    | none => simp [hlook_l] at hlook_r
    | some v_l =>
      simp only [hlook_l, Option.map_some, Option.some.injEq] at hlook_r
      subst hlook_r
      exact ⟨v_l, rfl, Val.RefinesAtHole.substLoan ℓ_new ℓ_old v_l⟩
  | botCongr hlook₀ hupd₀ hty _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨sizeof_eq_of_eqUpToRegions hty, id, id, id, by nofun, by nofun, id, hty⟩
      (Or.inl Val.isAtomic_bot) hlook_r
  | borrowCongr hv hlook₀ hupd₀ hty _ =>
    dsimp only [EnvState.Ω_stepTo] at hlook_r
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
        ⟨rfl, id, id, id, by nofun, by nofun, id, .ref 0 0 hty⟩
        (Or.inl (Val.isAtomic_borrowShr _)) hlook_r
    · exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
        ⟨rfl, id, id, id, by nofun, by nofun, id, .refMut 0 0 hty⟩
        (Or.inl (Val.isAtomic_borrowRes _)) hlook_r


theorem State.renameVarToUnnamed_eq_erase_set {Ω : State} {x : Var} {u : Unnamed} {v : Val}
    (hx : Ω (.var x) = some v) :
    Ω.renameVarToUnnamed x u = (Ω.erase (.var x)).set (.unnamed u) v := by
  apply State.ext
  · intro id'
    simp [State.renameVarToUnnamed_apply, hx]
  · rfl

theorem HLLCEnv.lookup?_erase_of_ne (ρ : HLLCEnv) {x y : Var} (hne : y ≠ x) :
    (ρ.erase x).lookup? y = ρ.lookup? y := by
  rw [HLLCEnv.lookup?_erase]
  split
  · rename_i h; exact (hne h).elim
  · rfl

theorem State.erase_set_var_set_unnamed (Ω : State) (x : Var) (τ : Ty) (u : Unnamed) (v : Val) :
    (((Ω.set (.var x) (.bot τ)).set (.unnamed u) v).erase (.var x)) =
      (Ω.erase (.var x)).set (.unnamed u) v := by
  apply State.ext
  · intro id'
    simp only [State.erase_apply, State.set_apply]
    by_cases h₁ : id' == .var x
    · have hx := eq_of_beq h₁; subst hx
      simp
    · by_cases h₂ : id' == .unnamed u
      · simp [h₁, h₂]
      · simp [h₁, h₂]
  · rfl

theorem StateRelEnv.stepTo_drop_envEquiv_renameVarToUnnamed {S : EnvState} {x : Var} {u : Unnamed}
    {v : Val} {τ : Ty} {hv? : Option HLLC.Val}
    (hS : S.WF) (hlook : S.lookup (.id (.var x)) = some v)
    (heval : EvalHoleOrVal S.Ω S.ρ (.id (.var x)) v hv?)
    (_hu : S.Ω (.unnamed u) = none)
    (_hu_ρ : S.ρ.lookup? (anonVar u) = none) :
    StateRelEnv
      (S.stepTo (((S.Ω.set (.var x) (.bot τ)).set (.unnamed u) v).erase (.var x))
        ((S.ρ.setOpt (anonVar u) hv?).erase (progVar x)))
      (S.renameVarToUnnamed x u) ∧
    StateRelEnv
      (S.renameVarToUnnamed x u)
      (S.stepTo (((S.Ω.set (.var x) (.bot τ)).set (.unnamed u) v).erase (.var x))
        ((S.ρ.setOpt (anonVar u) hv?).erase (progVar x))) := by
  have hlook_get : S.Ω (.var x) = some v := hlook
  have hΩ : (((S.Ω.set (.var x) (.bot τ)).set (.unnamed u) v).erase (.var x)) =
      S.Ω.renameVarToUnnamed x u := by
    rw [State.erase_set_var_set_unnamed, State.renameVarToUnnamed_eq_erase_set hlook_get]

  have hsym_eq (σ : SymId) :
      ((S.ρ.setOpt (anonVar u) hv?).erase (progVar x)).lookup? (symVar σ) =
        (S.ρ.mapKeys (swapVarToUnnamed x u)).lookup? (symVar σ) := by
    have hne_x : symVar σ ≠ progVar x := (progVar_ne_symVar x σ).symm
    have hne_u : symVar σ ≠ anonVar u := (anonVar_ne_symVar u σ).symm
    simp only [HLLCEnv.lookup?_erase_of_ne _ hne_x, HLLCEnv.lookup?_setOpt_of_ne _ hne_u]
    exact (HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_symVar x u σ) S.ρ).symm
  have habs_eq (A : RegionAbs) :
      ((S.ρ.setOpt (anonVar u) hv?).erase (progVar x)).lookup? (backVar A.absId) =
        (S.ρ.mapKeys (swapVarToUnnamed x u)).lookup? (backVar A.absId) := by
    have hne_x : backVar A.absId ≠ progVar x := (progVar_ne_backVar x A.absId).symm
    have hne_u : backVar A.absId ≠ anonVar u := (anonVar_ne_backVar u A.absId).symm
    simp only [HLLCEnv.lookup?_erase_of_ne _ hne_x, HLLCEnv.lookup?_setOpt_of_ne _ hne_u]
    exact (HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_backVar x u A.absId) S.ρ).symm
  have htmp_eq (idx : Nat) :
      ((S.ρ.setOpt (anonVar u) hv?).erase (progVar x)).lookup? (tmpVar idx) =
        (S.ρ.mapKeys (swapVarToUnnamed x u)).lookup? (tmpVar idx) := by
    have hne_x : tmpVar idx ≠ progVar x := (progVar_ne_tmpVar x idx).symm
    have hne_u : tmpVar idx ≠ anonVar u := (anonVar_ne_tmpVar u idx).symm
    simp only [HLLCEnv.lookup?_erase_of_ne _ hne_x, HLLCEnv.lookup?_setOpt_of_ne _ hne_u]
    exact (HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_tmpVar x u idx) S.ρ).symm

  have hlive_eq (id' : Ident) (w : Val)
      (hg : (S.Ω.renameVarToUnnamed x u) id' = some w) (hnb : w.isBot = Bool.false) :
      ∃ hv₀ hv₁,
        ((S.ρ.setOpt (anonVar u) hv?).erase (progVar x)).lookup? (identToHLLC id') = some hv₀ ∧
        (S.ρ.mapKeys (swapVarToUnnamed x u)).lookup? (identToHLLC id') = some hv₁ ∧
        ValLiveAgree w hv₀ hv₁ := by
    rw [State.renameVarToUnnamed_apply] at hg
    rw [hlook_get] at hg
    by_cases hu_id : id' == .unnamed u
    · simp only [hu_id, ↓reduceIte, Option.some.injEq] at hg; subst hg
      have heq_u : id' = .unnamed u := eq_of_beq hu_id; subst heq_u
      dsimp only [identToHLLC]
      obtain ⟨hv_p, rfl, hevp⟩ :=
        hS.evalHoleOrVal_not_insideAbs rfl hlook (fun _ _ => hnb) heval
      obtain ⟨hv₀, hl₀, hev₀⟩ := hS.val_coherent (.var x) v hlook_get hnb
      have hne_x : anonVar u ≠ progVar x := (progVar_ne_anonVar x u).symm
      have hl_step : ((S.ρ.setOpt (anonVar u) (some hv_p)).erase (progVar x)).lookup? (anonVar u) = some hv_p := by
        simp [HLLCEnv.lookup?_erase_of_ne _ hne_x, HLLCEnv.setOpt]
      have hl_ren : (S.ρ.mapKeys (swapVarToUnnamed x u)).lookup? (anonVar u) = some hv₀ := by
        have hsw : anonVar u = swapVarToUnnamed x u (progVar x) := (swapVarToUnnamed_progVar_self x u).symm
        rw [hsw, HLLCEnv.lookup?_mapKeys_apply (swapVarToUnnamed_inj x u)]
        exact hl₀
      exact ⟨hv_p, hv₀, hl_step, hl_ren, ValLiveAgree.of_evalValWithPrev_both hevp hev₀⟩
    · have hne_u : id' ≠ .unnamed u := fun h => hu_id (h ▸ beq_self_eq_true _)
      have hne_x : id' ≠ .var x := by
        intro heq; subst heq; simp only [hu_id, beq_self_eq_true, ↓reduceIte] at hg; cases hg
      simp only [hu_id, beq_false_of_ne hne_x, Bool.false_eq_true, ↓reduceIte] at hg
      obtain ⟨hv₀, hl₀, hev₀⟩ := hS.val_coherent id' w hg hnb
      have hne_zx : identToHLLC id' ≠ progVar x :=
        fun e => hne_x (identToHLLC_inj (id₁ := id') (id₂ := .var x) |>.mp e)
      have hne_zu : identToHLLC id' ≠ anonVar u :=
        fun e => hne_u (identToHLLC_inj (id₁ := id') (id₂ := .unnamed u) |>.mp e)
      have hl_step : ((S.ρ.setOpt (anonVar u) hv?).erase (progVar x)).lookup? (identToHLLC id') = some hv₀ := by
        simp only [HLLCEnv.lookup?_erase_of_ne _ hne_zx, HLLCEnv.lookup?_setOpt_of_ne _ hne_zu, hl₀]
      have hl_ren : (S.ρ.mapKeys (swapVarToUnnamed x u)).lookup? (identToHLLC id') = some hv₀ := by
        have hfix : swapVarToUnnamed x u (identToHLLC id') = identToHLLC id' := by
          simp [swapVarToUnnamed, beq_false_of_ne hne_zx, beq_false_of_ne hne_zu]
        rw [HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) hfix, hl₀]
      exact ⟨hv₀, hv₀, hl_step, hl_ren, ValLiveAgree.of_evalValWithPrev hev₀⟩
  have hsym_bound (σ : SymId) (hnot : ¬ (S.Ω.renameVarToUnnamed x u).FreshSym σ) :
      ∃ hv, S.ρ.lookup? (symVar σ) = some hv :=
    hS.sym_bound σ (mt State.FreshSym.renameVarToUnnamed hnot)
  have hr₁ : StateRelEnv
      { Ω := S.Ω.renameVarToUnnamed x u, ρ := (S.ρ.setOpt (anonVar u) hv?).erase (progVar x) }
      { Ω := S.Ω.renameVarToUnnamed x u, ρ := S.ρ.mapKeys (swapVarToUnnamed x u) } := by
    refine StateRelEnv.envEquiv (fun σ hnot => ?_) (fun A hA => ?_) (fun id' w hg hnb => ?_) (fun idx => ?_)
    · obtain ⟨hv, hlook_sym⟩ := hsym_bound σ hnot
      have hren : (S.ρ.mapKeys (swapVarToUnnamed x u)).lookup? (symVar σ) = some hv := by
        rw [HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_symVar x u σ), hlook_sym]
      have hstep : ((S.ρ.setOpt (anonVar u) hv?).erase (progVar x)).lookup? (symVar σ) = some hv := by
        rw [hsym_eq σ, hren]
      exact ⟨hv, hstep, hren⟩
    · obtain ⟨x₀, b₀, hcl⟩ := hS.abs_bound A hA
      have hren : (S.ρ.mapKeys (swapVarToUnnamed x u)).lookup? (backVar A.absId) = some (.lam x₀ b₀) := by
        rw [HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_backVar x u A.absId), hcl]
      have hstep : ((S.ρ.setOpt (anonVar u) hv?).erase (progVar x)).lookup? (backVar A.absId) = some (.lam x₀ b₀) := by
        rw [habs_eq A, hren]
      exact ⟨x₀, b₀, x₀, b₀, hstep, hren, .refl _⟩
    · exact hlive_eq id' w hg hnb
    · exact htmp_eq idx
  have hr₂ : StateRelEnv
      { Ω := S.Ω.renameVarToUnnamed x u, ρ := S.ρ.mapKeys (swapVarToUnnamed x u) }
      { Ω := S.Ω.renameVarToUnnamed x u, ρ := (S.ρ.setOpt (anonVar u) hv?).erase (progVar x) } := by
    refine StateRelEnv.envEquiv (fun σ hnot => ?_) (fun A hA => ?_) (fun id' w hg hnb => ?_) (fun idx => ?_)
    · obtain ⟨hv, hlook_sym⟩ := hsym_bound σ hnot
      have hren : (S.ρ.mapKeys (swapVarToUnnamed x u)).lookup? (symVar σ) = some hv := by
        rw [HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_symVar x u σ), hlook_sym]
      have hstep : ((S.ρ.setOpt (anonVar u) hv?).erase (progVar x)).lookup? (symVar σ) = some hv := by
        rw [hsym_eq σ, hren]
      exact ⟨hv, hren, hstep⟩
    · obtain ⟨x₀, b₀, hcl⟩ := hS.abs_bound A hA
      have hren : (S.ρ.mapKeys (swapVarToUnnamed x u)).lookup? (backVar A.absId) = some (.lam x₀ b₀) := by
        rw [HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_backVar x u A.absId), hcl]
      have hstep : ((S.ρ.setOpt (anonVar u) hv?).erase (progVar x)).lookup? (backVar A.absId) = some (.lam x₀ b₀) := by
        rw [habs_eq A, hren]
      exact ⟨x₀, b₀, x₀, b₀, hren, hstep, .refl _⟩
    · obtain ⟨hv₀, hv₁, h₁, h₂, hag⟩ := hlive_eq id' w hg hnb
      exact ⟨hv₁, hv₀, h₂, h₁, hag.symm⟩
    · exact (htmp_eq idx).symm
  constructor
  · show StateRelEnv (EnvState.stepTo S (((S.Ω.set (.var x) (.bot τ)).set (.unnamed u) v).erase (.var x)) _) _
    dsimp only [EnvState.stepTo, EnvState.renameVarToUnnamed]
    rw [hΩ]
    exact hr₁
  · show StateRelEnv (EnvState.renameVarToUnnamed x u S) (EnvState.stepTo S (((S.Ω.set (.var x) (.bot τ)).set (.unnamed u) v).erase (.var x)) _)
    dsimp only [EnvState.stepTo, EnvState.renameVarToUnnamed]
    rw [hΩ]
    exact hr₂


/-- `DropVarsEnv` preserves `StateRelEnv` in `.llbcPlus`. -/
theorem DropVarsEnv.preserves_rel {S_l S_r S'_r : EnvState} {xs : List (Var × Ty)}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hdrop : DropVarsEnv .llbcPlus S_r xs S'_r) :
    ∃ S'_l, DropVarsEnv .llbcPlus S_l xs S'_l ∧ StateRelEnv S'_l S'_r := by
  induction hdrop generalizing S_l with
  | nil _ =>
    exact ⟨S_l, .nil S_l, hrel⟩
  | @cons S₀_r S₂_r Ω₁_r x τ xs h v_p_r u_r hv_p_r? hres_r hlook_r hoverwrite_r hupd_r hfresh_r heval_r hrest_r hsize_p_r ih =>
    cases hres_r with
    | base hdom_r =>
      have hres_l : ResolvePlace S_l.Ω .mut (.var x τ) (.id (.var x)) :=
        .base ((hrel.inDom_iff x).mpr hdom_r)
      obtain ⟨v_p_l, hlook_l, href⟩ :=
        hrel.lookup_refinesAtHole (x := x) rfl rfl hlook_r
      have hnoOuter_r : v_p_r.hasOuterLoan = Bool.false := by
        simpa [Val.canOverwriteInAssign] using hoverwrite_r
      have hnoOuter_l : v_p_l.hasOuterLoan = Bool.false := href.2.1 hnoOuter_r
      have hoverwrite_l : v_p_l.canOverwriteInAssign = Bool.true := by
        simpa [Val.canOverwriteInAssign] using hnoOuter_l
      have hsize_p_l : v_p_l.sizeof = τ.sizeof := href.1.trans hsize_p_r
      simp only [State.update, Option.some.injEq] at hupd_r
      subst hupd_r
      obtain ⟨Ω₁_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot τ)
      obtain ⟨bound, hbound⟩ := hrel.exists_bound_renameVarToUnnamed hS_l x
      let u_l : Unnamed := max bound (max (max S_l.Ω.maxUnnamed S₀_r.Ω.maxUnnamed) (max S_l.ρ.maxKeyLen S₀_r.ρ.maxKeyLen)) + 1
      have hu_l_fresh : Ω₁_l (.unnamed u_l) = none := by
        simp only [State.update, Option.some.injEq] at hupd_l; subst hupd_l
        rw [State.set_ne _ _ (fun h => Ident.noConfusion h)]
        exact S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt (by omega)
      obtain ⟨hv_p_l?, heval_l⟩ := hS_l.exists_evalHoleOrVal (.id (.var x)) v_p_l
        (fun ℓ hc => Or.inl ⟨.var x, v_p_l, hlook_l, hc⟩)
      have hu_l_none : S₀_r.Ω (.unnamed u_l) = none :=
        S₀_r.Ω.unnamed_eq_none_of_maxUnnamed_lt (by omega)
      have hu_l_ρ : S₀_r.ρ.lookup? (anonVar u_l) = none :=
        HLLCEnv.lookup?_anonVar_eq_none_of_maxKeyLen_lt (by omega)
      have hu_l_none_l : S_l.Ω (.unnamed u_l) = none :=
        S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt (by omega)
      have hu_l_ρ_l : S_l.ρ.lookup? (anonVar u_l) = none :=
        HLLCEnv.lookup?_anonVar_eq_none_of_maxKeyLen_lt (by omega)
      have hrel_ul := hbound u_l (by omega)
      have hstep_l := (StateRelEnv.stepTo_drop_envEquiv_renameVarToUnnamed (τ := τ) hS_l hlook_l heval_l hu_l_none_l hu_l_ρ_l).1
      have hS₀_r : S₀_r.WF := hrel.preserves_wf hS_l
      have hstep_r_ul := (StateRelEnv.stepTo_drop_envEquiv_renameVarToUnnamed (τ := τ) hS₀_r hlook_r heval_r hu_l_none hu_l_ρ).2
      have hrel_step_ul : StateRelEnv
          (S_l.stepTo (((S_l.Ω.set (.var x) (.bot τ)).set (.unnamed u_l) v_p_l).erase (.var x))
            ((S_l.ρ.setOpt (anonVar u_l) hv_p_l?).erase (progVar x)))
          (S₀_r.stepTo (((S₀_r.Ω.set (.var x) (.bot τ)).set (.unnamed u_l) v_p_r).erase (.var x))
            ((S₀_r.ρ.setOpt (anonVar u_l) hv_p_r?).erase (progVar x))) :=
        hstep_l.trans (hrel_ul.trans hstep_r_ul)
      have hu_l_fresh_r : (S₀_r.Ω.set (.var x) (.bot τ)) (.unnamed u_l) = none := by
        rw [State.set_ne _ _ fun h => Ident.noConfusion h]; exact hu_l_none
      have hu_r_erase_r : (S₀_r.Ω.erase (.var x)) (.unnamed u_r) = none := by
        rw [State.erase_ne _ fun h => Ident.noConfusion h]
        have hne : Ident.unnamed u_r ≠ .var x := fun h => Ident.noConfusion h
        rw [← State.set_ne S₀_r.Ω (.bot τ) hne]
        exact hfresh_r
      have hu_l_erase_r : (S₀_r.Ω.erase (.var x)) (.unnamed u_l) = none := by
        rw [State.erase_ne _ fun h => Ident.noConfusion h]; exact hu_l_none
      let S_step_r_ul := S₀_r.stepTo (((S₀_r.Ω.set (.var x) (.bot τ)).set (.unnamed u_l) v_p_r).erase (.var x))
        ((S₀_r.ρ.setOpt (anonVar u_l) hv_p_r?).erase (progVar x))
      let S_step_r := S₀_r.stepTo (((S₀_r.Ω.set (.var x) (.bot τ)).set (.unnamed u_r) v_p_r).erase (.var x))
        ((S₀_r.ρ.setOpt (anonVar u_r) hv_p_r?).erase (progVar x))
      have hwf_r_ul : S_step_r_ul.WF :=
        (DropVarsEnv.cons (m := .llbcPlus) (.base hdom_r) hlook_r hoverwrite_r rfl hu_l_fresh_r heval_r (.nil _) hsize_p_r).preserves_wf hS₀_r
      have hwf_r_ur : S_step_r.WF :=
        (DropVarsEnv.cons (m := .llbcPlus) (.base hdom_r) hlook_r hoverwrite_r rfl hfresh_r heval_r (.nil _) hsize_p_r).preserves_wf hS₀_r
      have hlook_ρ_eq : ∀ z, z ≠ anonVar u_l → z ≠ anonVar u_r → S_step_r_ul.ρ.lookup? z = S_step_r.ρ.lookup? z := by
        intro z hne_l hne_r
        dsimp only [S_step_r_ul, S_step_r, EnvState.stepTo]
        by_cases hz : z = progVar x
        · subst hz; simp [HLLCEnv.lookup?_erase]
        · simp only [HLLCEnv.lookup?_erase_of_ne _ hz, HLLCEnv.lookup?_setOpt_of_ne _ hne_l, HLLCEnv.lookup?_setOpt_of_ne _ hne_r]
      have hΩ_ul : S_step_r_ul.Ω = (S₀_r.Ω.erase (.var x)).set (.unnamed u_l) v_p_r := by
        dsimp only [S_step_r_ul, EnvState.stepTo]
        rw [State.erase_set_var_set_unnamed]
      have hΩ_ur : S_step_r.Ω = (S₀_r.Ω.erase (.var x)).set (.unnamed u_r) v_p_r := by
        dsimp only [S_step_r, EnvState.stepTo]
        rw [State.erase_set_var_set_unnamed]
      have hrel_ul_ur : StateRelEnv S_step_r_ul S_step_r :=
        StateRelEnv.rename_unnamed_wf hΩ_ul hΩ_ur hu_l_erase_r hu_r_erase_r hnoOuter_r hwf_r_ul hwf_r_ur.val_coherent hlook_ρ_eq
      have hrel_step : StateRelEnv
          (S_l.stepTo ((Ω₁_l.set (.unnamed u_l) v_p_l).erase (.var x))
            ((S_l.ρ.setOpt (anonVar u_l) hv_p_l?).erase (progVar x)))
          S_step_r := by
        simp only [State.update, Option.some.injEq] at hupd_l; subst hupd_l
        exact hrel_step_ul.trans hrel_ul_ur
      have hwf_step_l : (S_l.stepTo ((Ω₁_l.set (.unnamed u_l) v_p_l).erase (.var x))
          ((S_l.ρ.setOpt (anonVar u_l) hv_p_l?).erase (progVar x))).WF :=
        (DropVarsEnv.cons (m := .llbcPlus) hres_l hlook_l hoverwrite_l hupd_l hu_l_fresh heval_l (.nil _) hsize_p_l).preserves_wf hS_l
      obtain ⟨S'_l, hdrop_l, hrel'⟩ := ih hwf_step_l hrel_step
      exact ⟨S'_l, .cons hres_l hlook_l hoverwrite_l hupd_l hu_l_fresh heval_l hdrop_l hsize_p_l, hrel'⟩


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

theorem Val.update_ty_eqUpToRegions {v v' u_old u_new : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u_old)
    (hupd : v.update vh u_new = some v')
    (hty : EqUpToRegions u_new.ty u_old.ty) :
    EqUpToRegions v'.ty v.ty := by
  induction vh generalizing u_old u_new v' with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hty
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair hty (.refl _))
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair (.refl _) hty)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.sum hty (.refl _))
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.sum (.refl _) hty)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.refMut 0 0 hty)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd hty

theorem State.reborrowMutBorrow_swapVarHole_of_strictPrefix {Ω Ω₁ : State} {x y : Var}
    {h_p h₀ : Hole} {ℓ₀ ℓ₁ : Loan} {v₀ v_x v_p : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hsize_xp : v_x.sizeof = v_p.sizeof)
    (hty_bor : h_p.insideBorrowedValue = Bool.true → EqUpToRegions v_x.ty v_p.ty)
    (hlook₀ : Ω.lookup h₀ = some (.borrowMut ℓ₀ v₀))
    (hupd₀ : Ω.update h₀ (.borrowMut ℓ₁ v₀) = some Ω₁)
    (hp₀ : h₀.IsPrefixOf h_p)
    (hne₀ : h₀ ≠ h_p) :
    ∃ v₀',
      v₀'.sizeof = v₀.sizeof ∧
      EqUpToRegions v₀'.ty v₀.ty ∧
      (Ω.swapVarHole x h_p).lookup h₀ = some (.borrowMut ℓ₀ v₀') ∧
      (Ω.swapVarHole x h_p).update h₀ (.borrowMut ℓ₁ v₀') = some (Ω₁.swapVarHole x h_p) := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · exact False.elim (hne₀ rfl)
  · rw [Hole.append_prepend] at hp hroot_p hty_bor ⊢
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
    have hty_v₀' : EqUpToRegions v₀'.ty v₀.ty :=
      Val.update_ty_eqUpToRegions hval_look hval_upd
        (hty_bor (Hole.insideBorrowedValue_step_borrowMut_append h₀ vh'))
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
    refine ⟨v₀', hsize_v₀', hty_v₀', ?_, ?_⟩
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

theorem State.containsLoanShr_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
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

theorem State.containsLoanShr_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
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

theorem State.not_containsLoanShr_swapVarHole {Ω : State} {ℓ : Loan}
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

theorem State.swapVarHole_cases_of_root_var {Ω : State} {x y : Var} {h_p : Hole}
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

theorem State.exists_env_swapVarHole_iff {Ω : State} {x y : Var} {h_p : Hole}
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

theorem State.containsBorrowShrRes_swapVarHole_iff {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) :
    (Ω.swapVarHole x h_p).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ :=
  or_congr_left (State.exists_env_swapVarHole_iff _ _ (Val.containsBorrowShrRes_iff_treeSum_pos ℓ) hne_xy hroot_p)

theorem State.containsLoanShr_swapVarHole_iff {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) :
    (Ω.swapVarHole x h_p).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ :=
  or_congr_left (State.exists_env_swapVarHole_iff _ _ (Val.containsLoanShr_iff_treeSum_pos ℓ) hne_xy hroot_p)

theorem State.containsLoanMut_swapVarHole_iff {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) :
    (Ω.swapVarHole x h_p).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ :=
  or_congr_left (State.exists_env_swapVarHole_iff _ _ (Val.containsLoanMut_iff_treeSum_pos ℓ) hne_xy hroot_p)

theorem State.containsBorrowMut_swapVarHole_iff {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) :
    (Ω.swapVarHole x h_p).containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ :=
  or_congr_left (State.exists_env_swapVarHole_iff
    (fun u => u.containsBorrowMut ℓ)
    (fBorMut ℓ)
    (fun u => by rw [Val.containsBorrowMut_iff_countBorrowMut_pos, Val.treeSum_borMut_eq])
    hne_xy hroot_p)

theorem State.AtMostOneBorrowMut.swapVarHole {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y))
    (h : Ω.AtMostOneBorrowMut ℓ) :
    (Ω.swapVarHole x h_p).AtMostOneBorrowMut ℓ := by
  have henv_iff := State.exists_env_swapVarHole_iff (Ω := Ω)
    (fun u => u.containsBorrowMut ℓ)
    (fBorMut ℓ)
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
        (fBorMut ℓ) hlook_p hupd_p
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

theorem State.ValidSubstLoan.swapVarHole {Ω : State} {x y : Var} {h_p : Hole} {ℓ : Loan}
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

theorem RewriteBorrowShr.swapVarHole {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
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
  | @step Ω_b Ω_c h_b τ _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_xb, hx_b, href_x⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var x)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hx₂
    obtain ⟨v_pb, hp_b, href_p⟩ := State.lookup_refinesAtHole_of_update hnotShr_p
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hp₂
    have hsize_b : v_xb.sizeof = v_pb.sizeof := (href_x.1.trans hsize₂).trans href_p.1.symm
    have hnotStrict : h_b.IsPrefixOf h_p → h_b = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook_b hp_b (Or.inl (Val.isAtomic_borrowShr ℓ₀))
    have hlook_b' : (Ω_b.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_b) = some (.borrowShr ℓ₀ τ) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict, hlook_b]
    have hupd_b' := State.update_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict hupd_b
    exact .step (ih hx_b hp_b hsize_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)

theorem RewriteBorrowShrRes.swapVarHole {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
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
  | @stepShr Ω_b Ω_c h_b τ _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_xb, hx_b, href_x⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var x)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hx₂
    obtain ⟨v_pb, hp_b, href_p⟩ := State.lookup_refinesAtHole_of_update hnotShr_p
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hp₂
    have hsize_b : v_xb.sizeof = v_pb.sizeof := (href_x.1.trans hsize₂).trans href_p.1.symm
    have hnotStrict : h_b.IsPrefixOf h_p → h_b = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook_b hp_b (Or.inl (Val.isAtomic_borrowShr ℓ₀))
    have hlook_b' : (Ω_b.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_b) = some (.borrowShr ℓ₀ τ) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict, hlook_b]
    have hupd_b' := State.update_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict hupd_b
    exact .stepShr (ih hx_b hp_b hsize_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
  | @stepRes Ω_b Ω_c h_b τ _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_xb, hx_b, href_x⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var x)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hx₂
    obtain ⟨v_pb, hp_b, href_p⟩ := State.lookup_refinesAtHole_of_update hnotShr_p
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hp₂
    have hsize_b : v_xb.sizeof = v_pb.sizeof := (href_x.1.trans hsize₂).trans href_p.1.symm
    have hnotStrict : h_b.IsPrefixOf h_p → h_b = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook_b hp_b (Or.inl (Val.isAtomic_borrowRes ℓ₀))
    have hlook_b' : (Ω_b.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_b) = some (.borrowRes ℓ₀ τ) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict, hlook_b]
    have hupd_b' := State.update_swapVarHole hne_xy hroot_p hx_b hp_b hnotStrict hupd_b
    exact .stepRes (ih hx_b hp_b hsize_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)

theorem RewriteBorrowShrList.swapVarHole {splits : List (Loan × Loan)} {Ω₂ Ω₃ : State}
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    {x y : Var} {h_p : Hole} {v_x₃ v_p₃ : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hx₃ : Ω₃ (.var x) = some v_x₃)
    (hp₃ : Ω₃.lookup h_p = some v_p₃)
    (hsize₃ : v_x₃.sizeof = v_p₃.sizeof) :
    RewriteBorrowShrList splits (Ω₂.swapVarHole x h_p) (Ω₃.swapVarHole x h_p) := by
  induction hrewSplits generalizing v_x₃ v_p₃ with
  | nil => exact .nil _
  | cons hstep hrest ih =>
    obtain ⟨v_x_b, hx_b, href_x⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList (h := .id (.var x))
      (by simp [Hole.insideSharedValue]) hrest (by simpa [State.lookup] using hx₃)
    obtain ⟨v_p_b, hp_b, href_p⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList (h := h_p)
      hnotShr_p hrest hp₃
    have hx_b' := hx_b
    simp only [State.lookup] at hx_b'
    have hsize_b : v_x_b.sizeof = v_p_b.sizeof := (href_x.1.trans hsize₃).trans href_p.1.symm
    have hstep' := hstep.swapVarHole hne_xy hroot_p hnotShr_p hx_b' hp_b hsize_b
    have hrest' := ih hx₃ hp₃ hsize₃
    exact .cons hstep' hrest'

theorem Hole.swapVar_ne_step_loanShr (x : Var) {h_p h₀ : Hole}
    (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hnotStepShr : ∀ h' : Hole, h₀ ≠ Hole.step h' .loanShr) :
    ∀ h' : Hole, Hole.swapVar x h_p h₀ ≠ Hole.step h' .loanShr := by
  intro h' heq
  cases h₀ with
  | id i =>
    simp only [Hole.swapVar] at heq
    split at heq
    · cases heq
    · split at heq
      · subst heq
        revert hnotShr_p
        dsimp [Hole.insideSharedValue, ValStep.isShared]
        intro h
        contradiction
      · cases heq
  | abs _ _ =>
    simp only [Hole.swapVar] at heq; cases heq
  | step h0' δ =>
    simp only [Hole.swapVar] at heq
    split at heq
    · cases heq
    · injection heq with _ hδ
      subst hδ
      exact hnotStepShr h0' rfl

theorem StateRelEnv.var_and_lookup_of_right {S_l S_r : EnvState} (hrel : StateRelEnv S_l S_r)
    {x y : Var} {h_p : Hole} {v_x_r v_p_r : Val}
    (hroot_p : h_p.root = .id (.var y))
    (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hx_r : S_r (.var x) = some v_x_r)
    (hp_r : S_r.lookup h_p = some v_p_r)
    (hsize_r : v_x_r.sizeof = v_p_r.sizeof) :
    ∃ v_x_l v_p_l,
      S_l (.var x) = some v_x_l ∧
      S_l.lookup h_p = some v_p_l ∧
      v_x_l.sizeof = v_p_l.sizeof ∧
      (v_x_r.canBeRval = Bool.true → v_x_l.canBeRval = Bool.true) ∧
      ((h_p.insideBorrowedValue = Bool.true → EqUpToRegions v_x_r.ty v_p_r.ty) →
        (h_p.insideBorrowedValue = Bool.true → EqUpToRegions v_x_l.ty v_p_l.ty)) := by
  obtain ⟨v_x_l, hx_l, href_x⟩ :=
    hrel.lookup_refinesAtHole (h := .id (.var x)) (x := x) rfl rfl hx_r
  obtain ⟨v_p_l, hp_l, href_p⟩ :=
    hrel.lookup_refinesAtHole hroot_p hnotShr_p hp_r
  exact ⟨v_x_l, v_p_l, hx_l, hp_l, (href_x.1.trans hsize_r).trans href_p.1.symm,
    href_x.2.2.2.2.2.2.1,
    fun h hb => (href_x.eqUpToRegions.trans (h hb)).trans href_p.eqUpToRegions.symm⟩

abbrev StateRel.var_and_lookup_of_right := @StateRelEnv.var_and_lookup_of_right

theorem State.var_eq_ignored_of_update {Ω₀ Ω₁ : State} {h₀ : Hole} {w : Val} {x : Var} {τ_d : Ty}
    (hupd : Ω₀.update h₀ w = some Ω₁)
    (hx₁ : Ω₁ (.var x) = some (.ignored τ_d))
    (hw : ∀ τ', w ≠ .ignored τ') :
    Ω₀ (.var x) = some (.ignored τ_d) := by
  induction h₀ generalizing w Ω₁ with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd; subst hupd
    by_cases hi : i = .var x
    · subst hi; rw [State.set_self] at hx₁; injection hx₁ with hEq; exact False.elim (hw τ_d hEq)
    · rwa [State.set_ne _ _ (Ne.symm hi)] at hx₁
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    injection hupd with hEq; subst hEq; exact hx₁
  | step h' δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd hx₁ (by nofun)

theorem RewriteBorrowShr.var_eq_ignored_of_right {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {x : Var} {τ_d : Ty}
    (hx₂ : Ω₂ (.var x) = some (.ignored τ_d)) : Ω₁ (.var x) = some (.ignored τ_d) := by
  induction hrew with
  | refl => exact hx₂
  | step _ _ hupd _ ih => exact ih (State.var_eq_ignored_of_update hupd hx₂ (by nofun))

theorem RewriteBorrowShrRes.var_eq_ignored_of_right {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {x : Var} {τ_d : Ty}
    (hx₂ : Ω₂ (.var x) = some (.ignored τ_d)) : Ω₁ (.var x) = some (.ignored τ_d) := by
  induction hrew with
  | refl => exact hx₂
  | stepShr _ _ hupd _ ih => exact ih (State.var_eq_ignored_of_update hupd hx₂ (by nofun))
  | stepRes _ _ hupd _ ih => exact ih (State.var_eq_ignored_of_update hupd hx₂ (by nofun))

theorem RewriteBorrowShrList.var_eq_ignored_of_right {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {x : Var} {τ_d : Ty}
    (hx₂ : Ω₂ (.var x) = some (.ignored τ_d)) : Ω₁ (.var x) = some (.ignored τ_d) := by
  induction hrew with
  | nil => exact hx₂
  | cons hstep _ ih => exact hstep.var_eq_ignored_of_right (ih hx₂)

theorem StateRelEnv.var_eq_ignored_of_right {S_l S_r : EnvState} (hrel : StateRelEnv S_l S_r)
    {x : Var} {τ_d : Ty} (hx_r : S_r (.var x) = some (.ignored τ_d)) :
    S_l (.var x) = some (.ignored τ_d) := by
  induction hrel with
  | refl => exact hx_r
  | envEquiv => exact hx_r
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hx_r)
  | toSymbolic _ _ _ hupd _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r; exact State.var_eq_ignored_of_update hupd hx_r (by nofun)
  | moveValue _ _ _ _ hupd _ _ _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r
    rw [State.set_ne _ _ (by nofun)] at hx_r; exact State.var_eq_ignored_of_update hupd hx_r (by nofun)
  | @toAbs S_l u₀ _ _ _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r
    have hne : Ident.var x ≠ .unnamed u₀ := fun heq => Ident.noConfusion heq
    exact (State.erase_ne S_l.Ω hne).symm.trans hx_r
  | mergeAbs _ _ _ _ _ | clearAbs _ _ _ | absEndDupSharedBorrow _ _ _ _
  | absClearValue _ _ _ _ | absDeconstructPair _ _ _ _ _ | absDeconstructSum _ _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r; exact hx_r
  | absPerm _ _ _ =>
    dsimp only [EnvState.permAbsVals, EnvState.Ω_stepTo] at hx_r; exact hx_r
  | freshMutLoan _ _ hupd _ _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r; rw [State.set_ne _ _ (by nofun)] at hx_r; exact State.var_eq_ignored_of_update hupd hx_r (by nofun)
  | freshSharedLoan _ _ hupd _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r; exact State.var_eq_ignored_of_update hupd hx_r (by nofun)
  | reborrowMutBorrow _ _ hupd _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r; rw [State.set_ne _ _ (by nofun)] at hx_r; exact State.var_eq_ignored_of_update hupd hx_r (by nofun)
  | freshSharedBorrow _ _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r; rwa [State.set_ne _ _ (by nofun)] at hx_r
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hlook₀ hpart _ _ hupd₀ _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
    dsimp only [EnvState.Ω_stepTo] at hx_r
    exact State.var_eq_ignored_of_update hupd₀ (hrew.var_eq_ignored_of_right (hrewSplits.var_eq_ignored_of_right hx_r)) (by nofun)
  | absEndSharedLoan hinAbs _ _ hupd _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r
    rwa [State.update_apply_ne_root hupd
      (fun h => by rw [Hole.insideAbs_eq_false_of_root_id h] at hinAbs; cases hinAbs)] at hx_r
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hloan hpart _ _ hupd₀ hrew _ _ _ _ _ _ _ hrewSplits =>
    dsimp only [EnvState.Ω_stepTo] at hx_r
    exact State.var_eq_ignored_of_update hupd₀ (hrew.var_eq_ignored_of_right (hrewSplits.var_eq_ignored_of_right hx_r)) (by nofun)
  | anonValue _ _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r
    rwa [State.set_ne _ _ (by nofun)] at hx_r
  | @substLoan S_l ℓ_new ℓ_old _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r
    simp only [State.substLoan_apply] at hx_r
    cases hl : S_l.Ω (.var x) with
    | none => simp [hl] at hx_r
    | some u =>
      simp only [hl, Option.map_some, Option.some.injEq] at hx_r
      cases u <;> simp [Val.substLoan] at hx_r <;> try (split at hx_r <;> cases hx_r)
      subst hx_r; exact hl
  | botCongr _ hupd _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r
    exact State.var_eq_ignored_of_update hupd hx_r (by nofun)
  | borrowCongr hv _ hupd _ _ =>
    dsimp only [EnvState.Ω_stepTo] at hx_r
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact State.var_eq_ignored_of_update hupd hx_r (by nofun)

abbrev StateRel.var_eq_ignored_of_right := @StateRelEnv.var_eq_ignored_of_right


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

theorem AssignSwapVarEnv.swapVarHole_eq {x : Var} {p : Place} {S_in S₃ : EnvState}
    (hswap : AssignSwapVarEnv x p S_in S₃) :
    ∃ (h : Hole), h.root = .id (.var p.rootVar) ∧
      h.insideSharedValue = Bool.false ∧
      S₃.Ω = S_in.Ω.swapVarHole x h := by
  cases hswap with
  | @mk v v_p S₁ h Ω₂ hv? hv_p? ρ₃ hfresh hres hlook hoverwrite hupd hev_v hev_vp href hsize_p hsize_v hty_bor =>
    have hk : (Cap.mut : Cap) ≠ .imm := by decide
    obtain ⟨hroot, _, hnotShr, _, _⟩ := ResolvePlace.root_and_flags_of_ne_imm hres hk
    have hne_root : h.root ≠ .id (.var x) := by
      intro heq
      rw [hroot] at heq
      injection heq with heq
      injection heq with heq
      subst heq
      obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook
      rw [hroot] at hv₀
      simp [Hole.ofRoot, State.lookup, hfresh] at hv₀
    have hx_in : (S₁.Ω.set (.var x) v) (.var x) = some v := State.set_self _ _ _
    have hp_in : (S₁.Ω.set (.var x) v).lookup h = some v_p := by
      rw [State.lookup_set_ne_root _ _ hne_root]
      exact hlook
    have hupd_in : (S₁.Ω.set (.var x) v).update h v = some (Ω₂.set (.var x) v) := by
      rw [State.update_set_ne_root _ _ _ hne_root, hupd]
      rfl
    have hswap_eq : (S₁.Ω.set (.var x) v).swapVarHole x h = (Ω₂.set (.var x) v).set (.var x) v_p :=
      State.swapVarHole_eq_of_update hroot hx_in hp_in hupd_in
    rw [State.set_set_self] at hswap_eq
    exact ⟨h, hroot, hnotShr, hswap_eq.symm⟩

theorem AssignSwapVarEnv.lookup?_symVar {x : Var} {p : Place} {S_in S₃ : EnvState}
    (hswap : AssignSwapVarEnv x p S_in S₃) (σ : SymId) :
    S₃.ρ.lookup? (symVar σ) = S_in.ρ.lookup? (symVar σ) := by
  cases hswap with
  | @mk v v_p S₁ h Ω₂ hv? hv_p? ρ₃ hfresh hres hlook hoverwrite hupd hev_v hev_vp href hsize_p hsize_v hty_bor =>
    dsimp only [EnvState.stepTo]
    have hne : progVar x ≠ symVar σ := progVar_ne_symVar x σ
    rw [href.lookup?_symVar σ, HLLCEnv.lookup?_setOpt_of_ne _ hne.symm]
    exact (HLLCEnv.lookup?_setOpt_of_ne _ hne.symm _).symm

theorem AssignSwapVarEnv.lookup?_backVar {x : Var} {p : Place} {S_in S₃ : EnvState}
    (hswap : AssignSwapVarEnv x p S_in S₃) (a : AbsId) :
    S₃.ρ.lookup? (backVar a) = S_in.ρ.lookup? (backVar a) := by
  cases hswap with
  | @mk v v_p S₁ h Ω₂ hv? hv_p? ρ₃ hfresh hres hlook hoverwrite hupd hev_v hev_vp href hsize_p hsize_v hty_bor =>
    dsimp only [EnvState.stepTo]
    have hne : progVar x ≠ backVar a := progVar_ne_backVar x a
    rw [href.lookup?_backVar a, HLLCEnv.lookup?_setOpt_of_ne _ hne.symm]
    exact (HLLCEnv.lookup?_setOpt_of_ne _ hne.symm _).symm

theorem RefreshIdentEnv.lookup?_ne {Ω_upd : State} {id : Ident} {ρ ρ' : HLLCEnv}
    (href : RefreshIdentEnv Ω_upd id ρ ρ') {z : Var} (hne : z ≠ identToHLLC id) :
    ρ'.lookup? z = ρ.lookup? z := by
  cases href with
  | active _ _ _ => exact HLLCEnv.lookup?_setOpt_of_ne ρ hne _
  | inactive _ => rfl

theorem AssignSwapVarEnv.lookup?_tmpVar {x : Var} {p : Place} {S_in S₃ : EnvState}
    (hswap : AssignSwapVarEnv x p S_in S₃) (idx : Nat) :
    S₃.ρ.lookup? (tmpVar idx) = S_in.ρ.lookup? (tmpVar idx) := by
  cases hswap with
  | @mk v v_p S₁ h Ω₂ hv? hv_p? ρ₃ hfresh hres hlook hoverwrite hupd hev_v hev_vp href hsize_p hsize_v hty_bor =>
    dsimp only [EnvState.stepTo]
    have hne : progVar x ≠ tmpVar idx := progVar_ne_tmpVar x idx
    have hne_root : tmpVar idx ≠ identToHLLC (.var p.rootVar) := (identToHLLC_ne_tmpVar (.var p.rootVar) idx).symm
    rw [href.lookup?_ne hne_root, HLLCEnv.lookup?_setOpt_of_ne _ hne.symm]
    exact (HLLCEnv.lookup?_setOpt_of_ne _ hne.symm _).symm

theorem AssignSwapVarEnv.destruct {x : Var} {p : Place} {S_in S₃ : EnvState}
    (hswap : AssignSwapVarEnv x p S_in S₃) :
    ∃ (v v_p : Val) (S₁ : EnvState) (h : Hole) (Ω₂ : State)
      (hv? hv_p? : Option HLLC.Val) (ρ₃ : HLLCEnv),
      S_in = S₁.stepTo (S₁.Ω.set (.var x) v) (S₁.ρ.setOpt (progVar x) hv?) ∧
      S₃ = S₁.stepTo (Ω₂.set (.var x) v_p) ρ₃ ∧
      S₁ (.var x) = none ∧
      ResolvePlace S₁.Ω .mut p h ∧
      S₁.lookup h = some v_p ∧
      v_p.canOverwriteInAssign = Bool.true ∧
      S₁.Ω.update h v = some Ω₂ ∧
      EvalVal S₁.Ω S₁.ρ v hv? ∧
      EvalHoleOrVal S₁.Ω S₁.ρ h v_p hv_p? ∧
      RefreshIdentEnv (Ω₂.set (.var x) v_p) (.var p.rootVar) (S₁.ρ.setOpt (progVar x) hv_p?) ρ₃ ∧
      v_p.sizeof = p.ty.sizeof ∧
      v.sizeof = p.ty.sizeof ∧
      (h.insideBorrowedValue = Bool.true → EqUpToRegions v.ty v_p.ty) := by
  cases hswap with
  | mk hfresh hres hlook hoverwrite hupd hev_v hev_vp href hsize_p hsize_v hty_bor =>
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, hfresh, hres, hlook, hoverwrite, hupd, hev_v, hev_vp, href, hsize_p, hsize_v, hty_bor⟩

private def syncVar (z : Var) (src dst : HLLCEnv) : HLLCEnv :=
  match src.lookup? z with
  | some v => dst.set z v
  | none => dst.erase z

private theorem lookup?_syncVar_self (z : Var) (src dst : HLLCEnv) :
    (syncVar z src dst).lookup? z = src.lookup? z := by
  unfold syncVar; cases h : src.lookup? z <;> simp

private theorem lookup?_syncVar_ne {z w : Var} (hne : w ≠ z) (src dst : HLLCEnv) :
    (syncVar z src dst).lookup? w = dst.lookup? w := by
  unfold syncVar; cases src.lookup? z <;> simp [hne]

private def AgreeNonXY (x y : Var) (ρ₁ ρ₂ : HLLCEnv) : Prop :=
  ∀ z : Var, z ≠ progVar x → z ≠ progVar y → ρ₁.lookup? z = ρ₂.lookup? z

private theorem AgreeNonXY.set_ne {x y : Var} {z : Var} {ρ₁ ρ₂ : HLLCEnv}
    (hx : z ≠ progVar x) (hy : z ≠ progVar y) {v : HLLC.Val} (h : AgreeNonXY x y ρ₁ ρ₂) :
    AgreeNonXY x y (ρ₁.set z v) (ρ₂.set z v) := fun w hwx hwy => by
  by_cases hwz : w = z
  · subst hwz; simp
  · simp [hwz, h w hwx hwy]

private theorem AgreeNonXY.setOpt_ne {x y : Var} {z : Var} {ρ₁ ρ₂ : HLLCEnv}
    (hx : z ≠ progVar x) (hy : z ≠ progVar y) {v? : Option HLLC.Val} (h : AgreeNonXY x y ρ₁ ρ₂) :
    AgreeNonXY x y (ρ₁.setOpt z v?) (ρ₂.setOpt z v?) := by
  cases v? with
  | none => exact h
  | some v => exact h.set_ne hx hy

private theorem AgreeNonXY.erase_ne {x y : Var} {z : Var} {ρ₁ ρ₂ : HLLCEnv}
    (hx : z ≠ progVar x) (hy : z ≠ progVar y) (h : AgreeNonXY x y ρ₁ ρ₂) :
    AgreeNonXY x y (ρ₁.erase z) (ρ₂.erase z) := fun w hwx hwy => by
  by_cases hwz : w = z
  · subst hwz; simp
  · simp [hwz, h w hwx hwy]

private theorem AgreeNonXY.substMany_eq {x y : Var} {ρ₁ ρ₂ : HLLCEnv} {e : HLLC.Expr}
    (hx : e.hasVar (progVar x) = Bool.false) (hy : e.hasVar (progVar y) = Bool.false)
    (h : AgreeNonXY x y ρ₁ ρ₂) :
    e.substMany ρ₁ = e.substMany ρ₂ :=
  e.substMany_congr fun z hz =>
    h z (fun he => by rw [he, hx] at hz; cases hz) (fun he => by rw [he, hy] at hz; cases hz)

private theorem AgreeNonXY.bindValSymsEnv {x y : Var} (w : Val) (hw : HLLC.Val) {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeNonXY x y ρ₁ ρ₂) :
    AgreeNonXY x y (bindValSymsEnv w hw ρ₁) (bindValSymsEnv w hw ρ₂) := by
  induction w generalizing hw ρ₁ ρ₂ with
  | sym σ _ => exact h.set_ne (progVar_ne_symVar x σ).symm (progVar_ne_symVar y σ).symm
  | pair _ _ ih₀ ih₁ => cases hw <;> exact ih₁ _ (ih₀ _ h)
  | left _ _ ih | right _ _ ih => cases hw <;> exact ih _ h
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hw h
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact h

private theorem State.swapVarHole_apply_ne_xy {Ω : State} {x y : Var} {h_p : Hole} {id' : Ident}
    (hroot_p : h_p.root = .id (.var y)) (hx : id' ≠ .var x) (hy : id' ≠ .var y) :
    (Ω.swapVarHole x h_p) id' = Ω id' := by
  rcases State.swapVarHole_cases_of_root_var (x := x) hroot_p with heq | ⟨_, _, _, _, _, _, _, _, _, _, hsw⟩
  · rw [heq]
  · rw [hsw, State.set_ne _ _ hx, State.set_ne _ _ hy]

private theorem Val.containsLoanShr_false_of_canBeRval {v : Val}
    (hv : v.canBeRval = Bool.true) (ℓ : Loan) : v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | borrowShr _ _ | borrowRes _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih hv
  | pair a b iha ihb =>
    simp only [Val.canBeRval, Bool.and_eq_true] at hv
    simp [Val.containsLoanShr, iha hv.1, ihb hv.2]
  | bot _ | loanMut _ _ | loanShr _ _ | ignored _ =>
    simp [Val.canBeRval] at hv

private theorem State.findSharedLoanVal?_swapVarHole_of_rval {Ω : State} {x y : Var} {h_p : Hole}
    {v_x v_p : Val} (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hx : Ω (.var x) = some v_x) (hp : Ω.lookup h_p = some v_p) (hrval : v_x.canBeRval = Bool.true)
    (ℓ : Loan) :
    (Ω.swapVarHole x h_p).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  let Ω_er := Ω.erase (.var x)
  have hne_root : h_p.root ≠ .id (.var x) := by
    rw [hroot_p]; intro h; exact hne_xy (Ident.var.inj (HoleRoot.id.inj h)).symm
  have hx_er : Ω_er (.var x) = none := State.erase_self Ω (.var x)
  have hΩ_eq : Ω_er.set (.var x) v_x = Ω := State.set_erase_self_of_some hx
  have hu_er : Ω_er.UniqueLoanShr := fun ℓ' => (hΩ_eq ▸ hu ℓ').of_set_none hx_er
  have hall_er : Ω_er.AllUniqueAbs := hall
  have hp_er : Ω_er.lookup h_p = some v_p := by rw [State.lookup_erase_ne_root Ω hne_root, hp]
  obtain ⟨Ω₂, hupd_er, _⟩ := State.update_lookup_self hp_er v_x
  have hx₂ : Ω₂ (.var x) = none := by rw [State.update_apply_ne_root hupd_er hne_root, hx_er]
  have hupd_in : (Ω_er.set (.var x) v_x).update h_p v_x = some (Ω₂.set (.var x) v_x) := by
    rw [State.update_set_ne_root Ω_er v_x v_x hne_root, hupd_er]; rfl
  rw [hΩ_eq] at hupd_in
  have hsw_eq : Ω.swapVarHole x h_p = Ω₂.set (.var x) v_p := by
    rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_in, State.set_set_self]
  have hno_vx := Val.containsLoanShr_false_of_canBeRval hrval ℓ
  have hf_Ω : Ω.findSharedLoanVal? ℓ = Ω_er.findSharedLoanVal? ℓ := by
    rw [← hΩ_eq]
    exact State.findSharedLoanVal?_eq_of_set_no_loanShr (hu_er ℓ)
      (fun _ hw => by rw [hx_er] at hw; cases hw) hno_vx
  rw [hsw_eq, hf_Ω]
  exact findSharedLoanVal?_hole_relocate hall_er hu_er hnotShr_p hp_er hupd_er hx₂
    (Val.countLoanShr_eq_zero_of_containsLoanShr_false hno_vx) (Nat.le_refl _) rfl

private theorem StateRelEnv.envEquiv_of_wf_both {Ω : State} {ρ₀ ρ₁ : HLLCEnv}
    (hS₀ : ({ Ω := Ω, ρ := ρ₀ } : EnvState).WF)
    (hS₁ : ({ Ω := Ω, ρ := ρ₁ } : EnvState).WF)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    (habs : ∀ A ∈ Ω.abs, ∃ x₀ b₀ x₁ b₁,
      ρ₀.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
      ρ₁.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧
      ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁)) :
    StateRelEnv { Ω := Ω, ρ := ρ₀ } { Ω := Ω, ρ := ρ₁ } := by
  have hshr : SharedLoansEvalPreserved { Ω := Ω, ρ := ρ₁ } { Ω := Ω, ρ := ρ₀ } :=
    SharedLoansEvalPreserved.of_findSharedLoanVal?_eq hsym (fun _ _ => rfl)
  refine StateRelEnv.envEquiv
    (fun σ hnot => let ⟨hv, h₀⟩ := hS₀.sym_bound σ hnot; ⟨hv, h₀, (hsym σ hnot).symm.trans h₀⟩)
    habs
    (fun id w hid hnb => ?_)
    (fun idx => (hS₀.no_tmp idx).trans (hS₁.no_tmp idx).symm)
  obtain ⟨hv₀, h₀, hev₀⟩ := hS₀.val_coherent id w hid hnb
  obtain ⟨hv₁, h₁, hev₁⟩ := hS₁.val_coherent id w hid hnb
  have hev₁' := hev₁.frame (S₁ := { Ω := Ω, ρ := ρ₁ }) (S₂ := { Ω := Ω, ρ := ρ₀ })
    (fun σ hc => hsym σ (fun hf => hf (.inl ⟨id, w, hid, hc⟩)))
    (fun ℓ hc => .inl ⟨id, w, hid, hc⟩) hshr
  exact ⟨hv₀, hv₁, h₀, h₁, ValLiveAgree.of_evalValWithPrev_both hev₀ hev₁'⟩

private theorem sync_to_right {Ω_r : State} {ρ_step ρ_r : HLLCEnv} {x y : Var} {h_p : Hole}
    {v_x_r v_p_r : Val}
    (hS_step : ({ Ω := Ω_r.swapVarHole x h_p, ρ := ρ_step } : EnvState).WF)
    (hS_r : ({ Ω := Ω_r, ρ := ρ_r } : EnvState).WF)
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hx_r : Ω_r (.var x) = some v_x_r) (hp_r : Ω_r.lookup h_p = some v_p_r)
    (hrval_r : v_x_r.canBeRval = Bool.true)
    (hsym_eq : ∀ σ, ¬ Ω_r.FreshSym σ → ρ_step.lookup? (symVar σ) = ρ_r.lookup? (symVar σ))
    (habs_eq : ∀ A ∈ Ω_r.abs, ∃ x₀ b₀ x₁ b₁,
      ρ_step.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
      ρ_r.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧
      ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁)) :
    ∃ ρ_out : HLLCEnv,
      StateRelEnv { Ω := Ω_r.swapVarHole x h_p, ρ := ρ_step }
        { Ω := Ω_r.swapVarHole x h_p, ρ := ρ_out } ∧
      AgreeNonXY x y ρ_r ρ_out := by
  let ρ_out := syncVar (progVar x) ρ_step (syncVar (progVar y) ρ_step ρ_r)
  have hf_eq := State.findSharedLoanVal?_swapVarHole_of_rval hS_r.wf_Ω.allUniqueAbs hS_r.uniqueLoanShr
    hne_xy hroot_p hnotShr_p hx_r hp_r hrval_r
  have hshr : SharedLoansEvalPreserved { Ω := Ω_r, ρ := ρ_r }
      { Ω := Ω_r.swapVarHole x h_p, ρ := ρ_step } :=
    SharedLoansEvalPreserved.of_findSharedLoanVal?_eq hsym_eq (fun ℓ _ => hf_eq ℓ)
  refine ⟨ρ_out, StateRelEnv.envEquiv (fun σ hnot => ?_) (fun A hA => ?_) (fun id' w hid hnb => ?_)
    (fun idx => ?_), fun z hzx hzy => ?_⟩
  · have hnot_r : ¬ Ω_r.FreshSym σ := fun hf => hnot (hf.swapVarHole x hroot_p)
    obtain ⟨hv, h₀⟩ := hS_step.sym_bound σ hnot
    have hout : ρ_out.lookup? (symVar σ) = ρ_r.lookup? (symVar σ) := by
      dsimp only [ρ_out]
      rw [lookup?_syncVar_ne (progVar_ne_symVar x σ).symm, lookup?_syncVar_ne (progVar_ne_symVar y σ).symm]
    exact ⟨hv, h₀, hout.trans ((hsym_eq σ hnot_r).symm.trans h₀)⟩
  · simp only [State.swapVarHole_abs] at hA
    obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hcl⟩ := habs_eq A hA
    have hout : ρ_out.lookup? (backVar A.absId) = ρ_r.lookup? (backVar A.absId) := by
      dsimp only [ρ_out]
      rw [lookup?_syncVar_ne (progVar_ne_backVar x A.absId).symm,
        lookup?_syncVar_ne (progVar_ne_backVar y A.absId).symm]
    exact ⟨x₀, b₀, x₁, b₁, h₀, hout.trans h₁, hcl⟩
  · by_cases hix : id' = .var x
    · subst hix
      obtain ⟨hv₀, h₀, hev₀⟩ := hS_step.val_coherent (.var x) w hid hnb
      exact ⟨hv₀, hv₀, h₀, (lookup?_syncVar_self (progVar x) ρ_step _).trans h₀,
        ValLiveAgree.of_evalValWithPrev hev₀⟩
    · by_cases hiy : id' = .var y
      · subst hiy
        obtain ⟨hv₀, h₀, hev₀⟩ := hS_step.val_coherent (.var y) w hid hnb
        have hne_py : progVar y ≠ progVar x := fun he => hne_xy (progVar_inj.mp he).symm
        have hout : ρ_out.lookup? (progVar y) = ρ_step.lookup? (progVar y) :=
          (lookup?_syncVar_ne hne_py ρ_step _).trans (lookup?_syncVar_self (progVar y) ρ_step ρ_r)
        exact ⟨hv₀, hv₀, h₀, hout.trans h₀, ValLiveAgree.of_evalValWithPrev hev₀⟩
      · have hid_r : Ω_r id' = some w := (State.swapVarHole_apply_ne_xy hroot_p hix hiy).symm.trans hid
        obtain ⟨hv₀, h₀, hev₀⟩ := hS_step.val_coherent id' w hid hnb
        obtain ⟨hv₁, h₁, hev₁⟩ := hS_r.val_coherent id' w hid_r hnb
        have hnx : identToHLLC id' ≠ progVar x := mt (identToHLLC_inj (id₂ := .var x)).mp hix
        have hny : identToHLLC id' ≠ progVar y := mt (identToHLLC_inj (id₂ := .var y)).mp hiy
        have hout : ρ_out.lookup? (identToHLLC id') = ρ_r.lookup? (identToHLLC id') := by
          dsimp only [ρ_out]
          rw [lookup?_syncVar_ne hnx, lookup?_syncVar_ne hny]
        have hev₁' := hev₁.frame (S₁ := { Ω := Ω_r, ρ := ρ_r })
          (S₂ := { Ω := Ω_r.swapVarHole x h_p, ρ := ρ_step })
          (fun σ hc => hsym_eq σ (fun hf => hf (.inl ⟨id', w, hid_r, hc⟩)))
          (fun ℓ hc => .inl ⟨id', w, hid_r, hc⟩) hshr
        exact ⟨hv₀, hv₁, h₀, hout.trans h₁, ValLiveAgree.of_evalValWithPrev_both hev₀ hev₁'⟩
  · dsimp only [ρ_out]
    rw [lookup?_syncVar_ne (progVar_ne_tmpVar x idx).symm,
      lookup?_syncVar_ne (progVar_ne_tmpVar y idx).symm]
    exact (hS_step.no_tmp idx).trans (hS_r.no_tmp idx).symm
  · dsimp only [ρ_out]
    rw [lookup?_syncVar_ne hzx, lookup?_syncVar_ne hzy]

private theorem isAnonClearable_no_sym_bor_sw {v : Val} (hc : v.isAnonClearable = Bool.true) :
    (∀ σ, v.containsSym σ = Bool.false) ∧ (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) := by
  induction v <;> simp_all [Val.isAnonClearable, Val.containsSym, Val.containsBorrowShrRes]

private theorem insideSharedValue_false_of_not_insideBorrowed_sw {h : Hole}
    (hb : h.insideBorrowedValue = Bool.false) : h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hb
    cases δ <;> simp [Hole.insideSharedValue, ValStep.isShared, ValStep.isBorrowed, ih hb.2] at hb ⊢

private theorem refreshHoleRootEnv_exists_of_relocate_sw {S_l : EnvState} {Ω₂ : State}
    (hS : S_l.WF) (hWF₂ : Ω₂.WF) (huniq₂ : Ω₂.UniqueLoanShr) (h : Hole) (ρ_in : HLLCEnv)
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = S_l.Ω.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ρ_in.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) :
    ∃ ρ', RefreshHoleRootEnv Ω₂ h ρ_in ρ' := by
  cases hr : h.rootIdent? with
  | none => exact ⟨ρ_in, .noneRoot hr⟩
  | some id_r =>
    obtain ⟨ρ', href⟩ := RefreshIdentEnv.exists Ω₂ id_r ρ_in (fun w hw _ =>
      EvalValWithPrev.exists ρ_in w _ (fun ℓ hc => by
        have hbor₂ := containsBorrowShrRes_of_lookup (h := .id id_r) hw hc
        obtain ⟨z, hf₂⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (huniq₂ ℓ)
          (hWF₂.borrowShrResHasLoan ℓ hbor₂)
        obtain ⟨hv_z, hev₁⟩ := hS.evalVal_of_findSharedLoanVal? ((hfind ℓ).symm.trans hf₂)
        exact ⟨z, some hv_z, hf₂, (hev₁.congr_findSharedLoanVal?_eq hfind).congr_sym_lookup hsym⟩))
    exact ⟨ρ', .someRoot hr href⟩

private theorem lookupLoanVarExpr_hasVar_false_sw {z : Var}
    (table : List ((Loan × HLLC.Ty) × Var)) (hnot : ∀ p ∈ table, p.2 ≠ z) (k : Loan × HLLC.Ty) :
    (lookupLoanVarExpr table k).hasVar z = Bool.false := by
  unfold lookupLoanVarExpr lookupLoanExpr
  induction table with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.map_cons, List.findSome?_cons]
    by_cases hq : q.1 == k
    · simp [hq, HLLC.Expr.hasVar, beq_false_of_ne (hnot q (.head _))]
    · simp only [hq]; exact ih fun p hp => hnot p (.tail _ hp)

private theorem mkTupleExpr_hasVar_false_sw {z : Var} :
    ∀ (es : List HLLC.Expr), (∀ e ∈ es, e.hasVar z = Bool.false) → (mkTupleExpr es).hasVar z = Bool.false
  | [], _ => rfl
  | [e], h => h e (.head _)
  | e :: e' :: es, h => by
    simp [mkTupleExpr, HLLC.Expr.hasVar, h e (.head _),
      mkTupleExpr_hasVar_false_sw (e' :: es) fun a ha => h a (.tail _ ha)]

private theorem letTuple_hasVar_false_sw {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx) :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat),
      e_tup.hasVar z = Bool.false → body.hasVar z = Bool.false →
      (letTuple xs e_tup body tmpBase).hasVar z = Bool.false
  | [], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | [y], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | y :: y' :: rest, e_tup, body, tmpBase, he, hb => by
    have ht : (tmpVar tmpBase == z) = Bool.false := beq_false_of_ne (hz_tmp tmpBase).symm
    simp [letTuple, HLLC.Expr.hasVar, he, ht,
      letTuple_hasVar_false_sw hz_tmp (y' :: rest) (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1)
        (by simp [HLLC.Expr.hasVar, ht]) hb]

private theorem zip_tmpVars_ne_sw {α : Type} {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx)
    (xs : List α) (f : Nat → Nat) (n : Nat) :
    ∀ p ∈ xs.zip ((List.range n).map (fun i => tmpVar (f i))), p.2 ≠ z := by
  intro p hp
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (List.of_mem_zip hp).2
  exact hi ▸ (hz_tmp (f i)).symm

private theorem projectExpr_hasVar_false_sw {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx)
    {e : HLLC.Expr} (he : e.hasVar z = Bool.false) (idx : Nat) :
    (projectSumLeftExpr e idx).hasVar z = Bool.false ∧
    (projectSumRightExpr e idx).hasVar z = Bool.false ∧
    (projectFstExpr e).hasVar z = Bool.false ∧
    (projectSndExpr e).hasVar z = Bool.false := by
  have ht : (tmpVar (idx + 1) == z) = Bool.false := beq_false_of_ne (hz_tmp (idx + 1)).symm
  have hml : (HLLC.Expr.matchSum e (tmpVar (idx + 1)) (.var (tmpVar (idx + 1))) (tmpVar (idx + 1)) .panic).hasVar z =
      Bool.false := by simp [HLLC.Expr.hasVar, he, ht]
  have hmr : (HLLC.Expr.matchSum e (tmpVar (idx + 1)) .panic (tmpVar (idx + 1)) (.var (tmpVar (idx + 1)))).hasVar z =
      Bool.false := by simp [HLLC.Expr.hasVar, he, ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases e with | val v => (cases v <;> first | rfl | exact hml) | inl _ => exact he | _ => exact hml
  · cases e with | val v => (cases v <;> first | rfl | exact hmr) | inr _ => exact he | _ => exact hmr
  · cases e with
    | val v => cases v <;> first | rfl | exact he
    | pair e₀ e₁ => simp only [HLLC.Expr.hasVar, Bool.or_eq_false_iff] at he; exact he.1
    | _ => exact he
  · cases e with
    | val v => cases v <;> first | rfl | exact he
    | pair e₀ e₁ => simp only [HLLC.Expr.hasVar, Bool.or_eq_false_iff] at he; exact he.2
    | _ => exact he

private theorem ToAbsSourceExpr.of_agreeNonXY {Ω₁ : State} (Ω₂ : State) {ρ₁ ρ₂ : HLLCEnv}
    {x y : Var} {u : Unnamed} {v : Val} {e_src : HLLC.Expr}
    (hag : AgreeNonXY x y ρ₁ ρ₂) (hsrc : ToAbsSourceExpr Ω₁ ρ₁ u v e_src) :
    ToAbsSourceExpr Ω₂ ρ₂ u v e_src ∧
    e_src.hasVar (progVar x) = Bool.false ∧ e_src.hasVar (progVar y) = Bool.false := by
  have hl := (hag (anonVar u) (progVar_ne_anonVar x u).symm (progVar_ne_anonVar y u).symm).symm
  cases hsrc with
  | bound hlook => exact ⟨.bound (hl.trans hlook), rfl, rfl⟩
  | unbound hbot hlook => exact ⟨.unbound hbot (hl.trans hlook), rfl, rfl⟩

private theorem ToAbsEnv.agreeNonXY {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ₁ ρ₂ ρ₁_out : HLLCEnv} {idx : Nat} {x y : Var}
    (hx : e_u.hasVar (progVar x) = Bool.false) (hy : e_u.hasVar (progVar y) = Bool.false)
    (hag : AgreeNonXY x y ρ₁ ρ₂) (htoAbs : ToAbsEnv e_u v As ρ₁ idx ρ₁_out) :
    ∃ ρ₂_out, ToAbsEnv e_u v As ρ₂ idx ρ₂_out ∧ AgreeNonXY x y ρ₁_out ρ₂_out := by
  induction htoAbs generalizing ρ₂ with
  | empty hplain => exact ⟨ρ₂, .empty hplain, hag⟩
  | plain absId regions hplain =>
    exact ⟨_, .plain absId regions hplain,
      hag.set_ne (progVar_ne_backVar x absId).symm (progVar_ne_backVar y absId).symm⟩
  | sharedBorrow absId regions ℓ τ =>
    exact ⟨_, .sharedBorrow absId regions ℓ τ,
      hag.set_ne (progVar_ne_backVar x absId).symm (progVar_ne_backVar y absId).symm⟩
  | mutLoan absId regions ℓ τ =>
    exact ⟨_, .mutLoan absId regions ℓ τ,
      hag.set_ne (progVar_ne_backVar x absId).symm (progVar_ne_backVar y absId).symm⟩
  | sharedLoan absId regions ℓ v₀ =>
    refine ⟨_, .sharedLoan absId regions ℓ v₀, ?_⟩
    unfold applyToAbsSharedLoanEnv
    rw [hag.substMany_eq hx hy]
    exact hag.set_ne (progVar_ne_backVar x absId).symm (progVar_ne_backVar y absId).symm
  | mutBorrow absId regions hnoBor hinner hnotMem hsize hty =>
    refine ⟨_, .mutBorrow absId regions hnoBor hinner hnotMem hsize hty, ?_⟩
    unfold applyToAbsMutBorrowEnv
    rw [hag.substMany_eq hx hy]
    exact hag.set_ne (progVar_ne_backVar x absId).symm (progVar_ne_backVar y absId).symm
  | @sumLeft e₀ _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ₂_out, hi, hag'⟩ := ih (projectExpr_hasVar_false_sw (progVar_ne_tmpVar x) hx idx₀).1
      (projectExpr_hasVar_false_sw (progVar_ne_tmpVar y) hy idx₀).1 hag
    exact ⟨ρ₂_out, .sumLeft hi, hag'⟩
  | @sumRight e₀ _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ₂_out, hi, hag'⟩ := ih (projectExpr_hasVar_false_sw (progVar_ne_tmpVar x) hx idx₀).2.1
      (projectExpr_hasVar_false_sw (progVar_ne_tmpVar y) hy idx₀).2.1 hag
    exact ⟨ρ₂_out, .sumRight hi, hag'⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨ρ₂_mid, hl', hag_mid⟩ := ihl (projectExpr_hasVar_false_sw (progVar_ne_tmpVar x) hx 0).2.2.1
      (projectExpr_hasVar_false_sw (progVar_ne_tmpVar y) hy 0).2.2.1 hag
    obtain ⟨ρ₂_out, hr', hag_out⟩ := ihr (projectExpr_hasVar_false_sw (progVar_ne_tmpVar x) hx 0).2.2.2
      (projectExpr_hasVar_false_sw (progVar_ne_tmpVar y) hy 0).2.2.2 hag_mid
    exact ⟨ρ₂_out, .pair hl' hr' hdisj, hag_out⟩

private theorem MergeAbsEnv.agreeNonXY {A₀ A₁ A : RegionAbs} {ρ₁ ρ₂ ρ₁_out : HLLCEnv} {x y : Var}
    (hag : AgreeNonXY x y ρ₁ ρ₂) (hmerge : MergeAbsEnv A₀ A₁ A ρ₁ ρ₁_out) :
    ∃ ρ₂_out, MergeAbsEnv A₀ A₁ A ρ₂ ρ₂_out ∧ AgreeNonXY x y ρ₁_out ρ₂_out := by
  cases hmerge with
  | mk hm =>
    refine ⟨_, .mk hm, ?_⟩
    unfold applyMergeAbsHLLC; dsimp only
    have hbody : ∀ {z : Var}, (∀ idx, z ≠ tmpVar idx) → (∀ a, z ≠ backVar a) →
        (let m := A.numLoansMut; let m₁ := A₁.numLoansMut
         let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
         let inVars := (List.range m).map (fun i => tmpVar (1 + i))
         let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
         let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
         let inTable := A.loansMutTyped.zip inVars
         let outTable₁ := A₁.borrowsMutTyped.zip outVars₁; let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
         let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr (A₁.loansMutTyped.map (lookupLoanVarExpr inTable)))
         let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))))
         let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
         letTuple inVars (.var (tmpVar 0))
           (letTuple outVars₁ call₁
             (letTuple outVars₀ call₀ (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))))
               (tmpScratch + inVars.length + outVars₁.length))
             (tmpScratch + inVars.length)) tmpScratch).hasVar z = Bool.false := by
      intro z hz_tmp hz_back; dsimp only
      have hin := zip_tmpVars_ne_sw hz_tmp A.loansMutTyped (1 + ·) A.numLoansMut
      have hout₁ := zip_tmpVars_ne_sw hz_tmp A₁.borrowsMutTyped (1 + A.numLoansMut + ·) A₁.numBorrowsMut
      have hout₀ := zip_tmpVars_ne_sw hz_tmp A₀.borrowsMutTyped (1 + A.numLoansMut + A₁.numBorrowsMut + ·) A₀.numBorrowsMut
      refine letTuple_hasVar_false_sw hz_tmp _ _ _ _ (by simp [HLLC.Expr.hasVar, beq_false_of_ne (hz_tmp 0).symm])
        (letTuple_hasVar_false_sw hz_tmp _ _ _ _ ?_ (letTuple_hasVar_false_sw hz_tmp _ _ _ _ ?_ ?_))
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₁.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false_sw _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; exact hk ▸ lookupLoanVarExpr_hasVar_false_sw _ hin k
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₀.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false_sw _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he
          exact hk ▸ lookupLoanVarExpr_hasVar_false_sw _ (fun p hp => (List.mem_append.mp hp).elim (hout₁ p) (hin p)) k
      · exact mkTupleExpr_hasVar_false_sw _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he
          exact hk ▸ lookupLoanVarExpr_hasVar_false_sw _ (fun p hp => (List.mem_append.mp hp).elim (hout₀ p) (hout₁ p)) k
    rw [hag.substMany_eq (hbody (progVar_ne_tmpVar x) (progVar_ne_backVar x))
      (hbody (progVar_ne_tmpVar y) (progVar_ne_backVar y))]
    exact ((hag.erase_ne (progVar_ne_backVar x A₀.absId).symm (progVar_ne_backVar y A₀.absId).symm).erase_ne
      (progVar_ne_backVar x A₁.absId).symm (progVar_ne_backVar y A₁.absId).symm).set_ne
      (progVar_ne_backVar x A.absId).symm (progVar_ne_backVar y A.absId).symm

private theorem applyAbsPermHLLC_agreeNonXY (A : RegionAbs) (vals' : List Val)
    {ρ₁ ρ₂ : HLLCEnv} {x y : Var} (hag : AgreeNonXY x y ρ₁ ρ₂) :
    AgreeNonXY x y (applyAbsPermHLLC A vals' ρ₁) (applyAbsPermHLLC A vals' ρ₂) := by
  unfold applyAbsPermHLLC; dsimp only
  have hbody : ∀ {z : Var}, (∀ idx, z ≠ tmpVar idx) → (∀ a, z ≠ backVar a) →
      (let A' : RegionAbs := { A with vals := vals' }
       let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
       let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
       let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
       let inTable' := A'.loansMutTyped.zip inVars'; let outTable := A.borrowsMutTyped.zip outVars
       let callA := HLLC.Expr.app (.var (backVar A.absId))
         (mkTupleExpr (A.loansMutTyped.map (lookupLoanVarExpr inTable')))
       let tmpScratch := 1 + m' + n + 1
       letTuple inVars' (.var (tmpVar 0))
         (letTuple outVars callA (mkTupleExpr (A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)))
           (tmpScratch + inVars'.length)) tmpScratch).hasVar z = Bool.false := by
    intro z hz_tmp hz_back; dsimp only
    have hin := zip_tmpVars_ne_sw hz_tmp ({ A with vals := vals' } : RegionAbs).loansMutTyped (1 + ·)
      ({ A with vals := vals' } : RegionAbs).loansMutTyped.length
    have hout := zip_tmpVars_ne_sw hz_tmp A.borrowsMutTyped
      (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + ·) A.borrowsMutTyped.length
    refine letTuple_hasVar_false_sw hz_tmp _ _ _ _ (by simp [HLLC.Expr.hasVar, beq_false_of_ne (hz_tmp 0).symm])
      (letTuple_hasVar_false_sw hz_tmp _ _ _ _ ?_ ?_)
    · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A.absId).symm, Bool.false_or]
      exact mkTupleExpr_hasVar_false_sw _ fun e he => by
        obtain ⟨k, _, hk⟩ := List.mem_map.mp he; exact hk ▸ lookupLoanVarExpr_hasVar_false_sw _ hin k
    · exact mkTupleExpr_hasVar_false_sw _ fun e he => by
        obtain ⟨k, _, hk⟩ := List.mem_map.mp he; exact hk ▸ lookupLoanVarExpr_hasVar_false_sw _ hout k
  rw [hag.substMany_eq (hbody (progVar_ne_tmpVar x) (progVar_ne_backVar x))
    (hbody (progVar_ne_tmpVar y) (progVar_ne_backVar y))]
  exact hag.set_ne (progVar_ne_backVar x A.absId).symm (progVar_ne_backVar y A.absId).symm

private theorem RefreshHoleRootEnv.lookup?_of_ne_ident {Ω : State} {h : Hole} {ρ ρ' : HLLCEnv} {z : Var}
    (href : RefreshHoleRootEnv Ω h ρ ρ') (hz : ∀ id, z ≠ identToHLLC id) :
    ρ'.lookup? z = ρ.lookup? z := by
  cases href with
  | noneRoot _ => rfl
  | someRoot _ href_id =>
    cases href_id with
    | active _ _ _ => exact HLLCEnv.lookup?_setOpt_of_ne ρ (hz _) _
    | inactive _ => rfl

private theorem initFreshMutLoanRootEnv_lookup?_of_ne_ident (h : Hole) (v : Val) (τ : Ty) (ρ : HLLCEnv)
    {z : Var} (hz : ∀ id, z ≠ identToHLLC id) :
    (initFreshMutLoanRootEnv h v τ ρ).lookup? z = ρ.lookup? z := by
  cases h with
  | id id_root =>
    simp only [initFreshMutLoanRootEnv]
    split
    · simp [hz id_root]
    · rfl
  | _ => rfl

private theorem sync_step_unchanged_sym_abs {S_l S_r : EnvState} {ρ_cur ρ_step : HLLCEnv}
    {x y : Var} {h_p : Hole} {v_x_r v_p_r : Val}
    (hS_a : S_l.WF) (hstep : StateRelEnv S_l S_r)
    (hS_cur : ({ Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur } : EnvState).WF)
    (hstep_sw : StateRelEnv { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur }
      { Ω := S_r.Ω.swapVarHole x h_p, ρ := ρ_step })
    (hag : AgreeNonXY x y S_l.ρ ρ_cur)
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hx_r : S_r (.var x) = some v_x_r) (hp_r : S_r.lookup h_p = some v_p_r)
    (hrval_r : v_x_r.canBeRval = Bool.true)
    (hsym_l : ∀ σ, S_r.ρ.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ))
    (hsym_sw : ∀ σ, ρ_step.lookup? (symVar σ) = ρ_cur.lookup? (symVar σ))
    (habs_l : ∀ a, S_r.ρ.lookup? (backVar a) = S_l.ρ.lookup? (backVar a))
    (habs_sw : ∀ a, ρ_step.lookup? (backVar a) = ρ_cur.lookup? (backVar a)) :
    ∃ ρ_out : HLLCEnv,
      StateRelEnv { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur }
        { Ω := S_r.Ω.swapVarHole x h_p, ρ := ρ_out } ∧
      AgreeNonXY x y S_r.ρ ρ_out := by
  have hS_r := hstep.preserves_wf hS_a
  obtain ⟨ρ_out, hr_sync, hag_out⟩ := sync_to_right (hstep_sw.preserves_wf hS_cur) hS_r
    hne_xy hroot_p hnotShr_p hx_r hp_r hrval_r
    (fun σ _ => (hsym_sw σ).trans ((hag _ (progVar_ne_symVar x σ).symm (progVar_ne_symVar y σ).symm).symm.trans (hsym_l σ).symm))
    (fun A hA => by
      obtain ⟨x₀, b₀, hb⟩ := hS_r.abs_bound A hA
      have h_eq := (habs_sw A.absId).trans ((hag _ (progVar_ne_backVar x A.absId).symm
        (progVar_ne_backVar y A.absId).symm).symm.trans (habs_l A.absId).symm)
      exact ⟨x₀, b₀, x₀, b₀, h_eq.trans hb, hb, .refl _⟩)
  exact ⟨ρ_out, hstep_sw.trans hr_sync, hag_out⟩

private theorem StateRelEnv.swapVarHole_gen_aux {S_a S_b : EnvState}
    (hS_a : S_a.WF) (hrel : StateRelEnv S_a S_b)
    {x y : Var} {h_p : Hole} {v_x_r v_p_r : Val} {ρ_cur : HLLCEnv}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hrval_r : v_x_r.canBeRval = Bool.true)
    (hx_r : S_b (.var x) = some v_x_r) (hp_r : S_b.lookup h_p = some v_p_r)
    (hsize_r : v_x_r.sizeof = v_p_r.sizeof)
    (hty_bor_r : h_p.insideBorrowedValue = Bool.true → EqUpToRegions v_x_r.ty v_p_r.ty)
    (hS_cur : ({ Ω := S_a.Ω.swapVarHole x h_p, ρ := ρ_cur } : EnvState).WF)
    (hag : AgreeNonXY x y S_a.ρ ρ_cur) :
    ∃ ρ_out : HLLCEnv,
      StateRelEnv { Ω := S_a.Ω.swapVarHole x h_p, ρ := ρ_cur }
        { Ω := S_b.Ω.swapVarHole x h_p, ρ := ρ_out } ∧
      AgreeNonXY x y S_b.ρ ρ_out := by
  induction hrel generalizing v_x_r v_p_r ρ_cur with
  | refl S => exact ⟨ρ_cur, .refl _, hag⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    have hS_b := (StateRelEnv.envEquiv hsym habs hlive htmp).preserves_wf hS_a
    exact sync_to_right hS_cur hS_b hne_xy hroot_p hnotShr_p hx_r hp_r hrval_r
      (fun σ hnot => by
        obtain ⟨hv, h₀, h₁⟩ := hsym σ hnot
        exact (hag _ (progVar_ne_symVar x σ).symm (progVar_ne_symVar y σ).symm).symm.trans (h₀.trans h₁.symm))
      (fun A hA => by
        obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hc⟩ := habs A hA
        exact ⟨x₀, b₀, x₁, b₁,
          (hag _ (progVar_ne_backVar x A.absId).symm (progVar_ne_backVar y A.absId).symm).symm.trans h₀, h₁, hc⟩)
  | @trans S₁ S₂ S₃ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨v_x_mid, v_p_mid, hx_mid, hp_mid, hsize_mid, hrval_mid, hty_mid⟩ :=
      h₂.var_and_lookup_of_right hroot_p hnotShr_p hx_r hp_r hsize_r
    obtain ⟨ρ_mid, hr₁, hag_mid⟩ :=
      ih₁ hS_a (hrval_mid hrval_r) hx_mid hp_mid hsize_mid (hty_mid hty_bor_r) hS_cur hag
    obtain ⟨ρ_out, hr₂, hag_out⟩ :=
      ih₂ (h₁.preserves_wf hS_a) hrval_r hx_r hp_r hsize_r hty_bor_r (hr₁.preserves_wf hS_cur) hag_mid
    exact ⟨ρ_out, hr₁.trans hr₂, hag_out⟩
  | @toSymbolic S_l Ω_r h₀ v σ τ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, hrval_l, _⟩ :=
      (StateRelEnv.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p (State.lookup_of_update hupd) hp_r (Or.inl (Val.isAtomic_sym σ τ))
    have hlook' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hlook
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    have hf_eq := State.findSharedLoanVal?_swapVarHole_of_rval hS_a.wf_Ω.allUniqueAbs hS_a.uniqueLoanShr
      hne_xy hroot_p hnotShr_p hx_l hp_l (hrval_l hrval_r)
    have heval' := (heval.congr_findSharedLoanVal?_eq hf_eq).congr_sym_lookup
      (fun σ' => (hag _ (progVar_ne_symVar x σ').symm (progVar_ne_symVar y σ').symm).symm)
    exact ⟨ρ_cur.set (symVar σ) hv,
      StateRelEnv.toSymbolic (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
        hlook' hplain (hfresh.swapVarHole x hroot_p) hupd' heval' hsize hty
        (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq),
      hag.set_ne (progVar_ne_symVar x σ).symm (progVar_ne_symVar y σ).symm⟩
  | @toAbs S_l u₀ v As e_src ρ₁_out hlook hsrc htoAbs hnodup hfresh =>
    have hlook' : (S_l.Ω.swapVarHole x h_p) (.unnamed u₀) = some v := by
      rw [State.swapVarHole_apply_unnamed x hroot_p S_l.Ω u₀]; exact hlook
    obtain ⟨hsrc', hx_e, hy_e⟩ := hsrc.of_agreeNonXY (S_l.Ω.swapVarHole x h_p) hag
    obtain ⟨ρ₂_out, htoAbs', hag_out⟩ :=
      htoAbs.agreeNonXY hx_e hy_e (hag.erase_ne (progVar_ne_anonVar x u₀).symm (progVar_ne_anonVar y u₀).symm)
    dsimp only [EnvState.stepTo]
    rw [State.swapVarHole_pushAbsList, State.swapVarHole_erase_unnamed x hroot_p]
    exact ⟨ρ₂_out, StateRelEnv.toAbs (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
      hlook' hsrc' htoAbs' hnodup (fun A hA => (hfresh A hA).swapVarHole x h_p), hag_out⟩
  | @mergeAbs S_l A₀ A₁ A ρ₁_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    obtain ⟨ρ₂_out, hmerge', hag_out⟩ := hmerge.agreeNonXY hag
    dsimp only [EnvState.stepTo]
    rw [State.swapVarHole_pushAbs, State.swapVarHole_removeAbs, State.swapVarHole_removeAbs]
    refine ⟨ρ₂_out, StateRelEnv.mergeAbs (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
      (by simpa [EnvState.findAbs?] using hA₀) (by simpa [EnvState.findAbs?] using hA₁)
      hne hmerge' huniq₀ huniq₁ ?_ ?_ ?_, hag_out⟩
    · rw [← State.swapVarHole_removeAbs, ← State.swapVarHole_removeAbs]; exact hfreshAbs.swapVarHole x h_p
    · intro ℓ h₁ h₂; rw [← State.swapVarHole_removeAbs, ← State.swapVarHole_removeAbs]
      exact State.not_containsLoanShr_swapVarHole (hnoDupShr ℓ h₁ h₂) x hroot_p
    · intro ℓ h₁ h₂; rw [← State.swapVarHole_removeAbs, ← State.swapVarHole_removeAbs]
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ h₁ h₂; exact ⟨hf.swapVarHole x hroot_p, hc⟩
  | @clearAbs S_l A hA hempty huniq =>
    dsimp only [EnvState.stepTo]; rw [State.swapVarHole_removeAbs]
    exact ⟨ρ_cur.erase (backVar A.absId),
      StateRelEnv.clearAbs (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
        (by simpa [EnvState.findAbs?] using hA) hempty huniq,
      hag.erase_ne (progVar_ne_backVar x A.absId).symm (progVar_ne_backVar y A.absId).symm⟩
  | @freshSharedLoan S_l Ω_r h₀ v ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _, _⟩ :=
      (StateRelEnv.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p (State.lookup_of_update hupd) hp_r (Or.inr ⟨ℓ, v, rfl⟩)
    have hlook' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hlook
    exact ⟨ρ_cur, StateRelEnv.freshSharedLoan (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
      hlook' (hfreshLoan.swapVarHole x hroot_p) (State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd)
      hnotLoanShr (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
      (Hole.swapVar_ne_step_loanShr x hnotShr_p hnotStepShr) hcan, hag⟩
  | @absEndSharedLoan S_l Ω_r h₀ ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _, _⟩ :=
      (StateRelEnv.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook hp_l (Or.inr ⟨ℓ, v, rfl⟩)
    have hlook' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some (.loanShr ℓ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hlook
    exact ⟨ρ_cur, StateRelEnv.absEndSharedLoan (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
      (by rw [Hole.insideAbs_swapVar x hroot_p, hinAbs]) hlook'
      (State.not_containsBorrowShrRes_swapVarHole hnoBor x hroot_p)
      (State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd)
      (hfreshLoan.swapVarHole x hroot_p) (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq), hag⟩
  | @absEndDupSharedBorrow S_l A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _, _⟩ :=
      (StateRelEnv.absEndDupSharedBorrow hA hvals hloan huniq).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hnotStrict : h_l.IsPrefixOf h_p → h_l = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook_l hp_l (Or.inr ⟨ℓ, v_l, rfl⟩)
    have hlook_l' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_l) = some (.loanShr ℓ v_l) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hlook_l
    dsimp only [EnvState.stepTo]; rw [State.swapVarHole_updateAbsVals]
    exact ⟨ρ_cur, StateRelEnv.absEndDupSharedBorrow (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
      (by simpa [EnvState.findAbs?] using hA) hvals ⟨_, v_l, hlook_l'⟩ huniq, hag⟩
  | @absClearValue S_l A v pre suf hA hplain hvals huniq =>
    dsimp only [EnvState.stepTo]; rw [State.swapVarHole_updateAbsVals]
    exact ⟨ρ_cur, StateRelEnv.absClearValue (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
      (by simpa [EnvState.findAbs?] using hA) hplain hvals huniq, hag⟩
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    dsimp only [EnvState.stepTo]; rw [State.swapVarHole_updateAbsVals]
    exact ⟨ρ_cur, StateRelEnv.absDeconstructPair (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
      (by simpa [EnvState.findAbs?] using hA) hvals hplain₀ hplain₁ huniq, hag⟩
  | @absDeconstructSum S_l A w v τ pre suf hA hw hvals hplain huniq =>
    dsimp only [EnvState.stepTo]; rw [State.swapVarHole_updateAbsVals]
    exact ⟨ρ_cur, StateRelEnv.absDeconstructSum (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
      (by simpa [EnvState.findAbs?] using hA) hw hvals hplain huniq, hag⟩
  | @absPerm S_l A vals' hA hperm huniq =>
    dsimp only [EnvState.permAbsVals, EnvState.stepTo]; rw [State.swapVarHole_updateAbsVals]
    exact ⟨applyAbsPermHLLC A vals' ρ_cur,
      StateRelEnv.absPerm (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
        (by simpa [EnvState.findAbs?] using hA) hperm huniq,
      applyAbsPermHLLC_agreeNonXY A vals' hag⟩
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    dsimp only [EnvState.stepTo]; rw [State.swapVarHole_substLoan x hroot_p]
    exact ⟨ρ_cur, StateRelEnv.substLoan (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
      (hfresh.swapVarHole x hroot_p) (hvalid.swapVarHole hne_xy hroot_p), hag⟩
  | @botCongr S_l Ω_r h₀ τ₁ τ₂ hlook hupd hty huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _, _⟩ :=
      (StateRelEnv.botCongr hlook hupd hty huniq).var_and_lookup_of_right hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook hp_l (Or.inl Val.isAtomic_bot)
    have hlook' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some (.bot τ₁) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hlook
    exact ⟨ρ_cur, StateRelEnv.botCongr (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
      hlook' (State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd)
      hty (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq), hag⟩
  | @borrowCongr S_l Ω_r h₀ ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _, _⟩ :=
      (StateRelEnv.borrowCongr hv hlook hupd hty huniq).var_and_lookup_of_right hroot_p hnotShr_p hx_r hp_r hsize_r
    have hatom₁ : v₁.IsAtomic := by
      rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Val.isAtomic_borrowShr ℓ; exact Val.isAtomic_borrowRes ℓ
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook hp_l (Or.inl hatom₁)
    have hlook' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v₁ := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hlook
    exact ⟨ρ_cur, StateRelEnv.borrowCongr (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
      hv hlook' (State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd)
      hty (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq), hag⟩
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, hrval_l, _⟩ :=
      (StateRelEnv.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hx₃ : Ω₃ (.var x) = some v_x_r := hx_r
    have hp₃ : Ω₃.lookup h_p = some v_p_r :=
      (State.lookup_congr_of_root_id (Ω₁ := Ω₃.pushAbs _) (Ω₂ := Ω₃) hroot_p rfl).symm.trans hp_r
    obtain ⟨v_x₂, hx₂, href_x₂⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList (h := .id (.var x))
      (by simp [Hole.insideSharedValue]) hrewSplits (by simpa [State.lookup] using hx₃)
    obtain ⟨v_p₂, hp₂, href_p₂⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList (h := h_p) hnotShr_p hrewSplits hp₃
    have hx₂' : Ω₂ (.var x) = some v_x₂ := by simpa [State.lookup] using hx₂
    have hsize₂ : v_x₂.sizeof = v_p₂.sizeof := (href_x₂.1.trans hsize_r).trans href_p₂.1.symm
    have hnotStrict : h_loan.IsPrefixOf h_p → h_loan = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook hp_l (Or.inr ⟨ℓ₀, v, rfl⟩)
    have hlook' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_loan) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hlook
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    obtain ⟨hv?', heval'⟩ := hS_cur.exists_evalHoleOrVal (Hole.swapVar x h_p h_loan) v
      (fun ℓ' hb => containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hb))
    obtain ⟨hv, hev_l⟩ := hS_a.evalVal_of_findSharedLoanVal?
      (State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr ℓ₀) hlook huniq)
    cases EvalHoleOrVal.of_evalVal_some hev_l heval
    have hf_eq := State.findSharedLoanVal?_swapVarHole_of_rval hS_a.wf_Ω.allUniqueAbs hS_a.uniqueLoanShr
      hne_xy hroot_p hnotShr_p hx_l hp_l (hrval_l hrval_r)
    cases EvalHoleOrVal.of_evalVal_some ((hev_l.congr_findSharedLoanVal?_eq hf_eq).congr_sym_lookup
      (fun σ => (hag _ (progVar_ne_symVar x σ).symm (progVar_ne_symVar y σ).symm).symm)) heval'
    dsimp only [EnvState.stepTo]; rw [State.swapVarHole_pushAbs]
    refine ⟨_, StateRelEnv.reborrowSharedLoan (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur }) (regions := regions)
      hlook' (hpart.mono_freshSym (fun _ hf => hf.swapVarHole x hroot_p))
      (hfreshLoan.swapVarHole x hroot_p) (hfreshAbs.swapVarHole x h_p) hupd'
      (State.not_containsLoanShr_swapVarHole hnoLoanShr x hroot_p)
      (hrew.swapVarHole hne_xy hroot_p hnotShr_p hx₂' hp₂ hsize₂) heval'
      ?_ hnodupInner ?_ (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
      (fun p hp => (hfreshSplits p hp).swapVarHole x hroot_p) hneSplits hnodupSplits
      (hrewSplits.swapVarHole hne_xy hroot_p hnotShr_p hx₃ hp₃ hsize_r),
      (hag.bindValSymsEnv v_fresh hv).set_ne (progVar_ne_backVar x absId).symm (progVar_ne_backVar y absId).symm⟩
    · rcases hnoMut with rfl | hfn
      · left; rfl
      · exact .inr fun hnoBor' => (hfn (mt (State.containsBorrowShrRes_swapVarHole_iff hne_xy hroot_p).mpr hnoBor')).swapVarHole x hroot_p
    · intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      rw [State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd_c] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨mt (State.containsLoanShr_swapVarHole_iff hne_xy hroot_p).mp h₁,
        mt (State.containsLoanMut_swapVarHole_iff hne_xy hroot_p).mp h₂,
        mt (State.containsBorrowMut_swapVarHole_iff hne_xy hroot_p).mp h₃⟩
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, hrval_l, _⟩ :=
      (StateRelEnv.reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew heval
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hx₃ : Ω_r (.var x) = some v_x_r := hx_r
    have hp₃ : Ω_r.lookup h_p = some v_p_r :=
      (State.lookup_congr_of_root_id (Ω₁ := Ω_r.pushAbs _) (Ω₂ := Ω_r) hroot_p rfl).symm.trans hp_r
    obtain ⟨v_x₂, hx₂, href_x₂⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList (h := .id (.var x))
      (by simp [Hole.insideSharedValue]) hrewSplits (by simpa [State.lookup] using hx₃)
    obtain ⟨v_p₂, hp₂, href_p₂⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList (h := h_p) hnotShr_p hrewSplits hp₃
    have hx₂' : Ω₂ (.var x) = some v_x₂ := by simpa [State.lookup] using hx₂
    have hsize₂ : v_x₂.sizeof = v_p₂.sizeof := (href_x₂.1.trans hsize_r).trans href_p₂.1.symm
    have hnotStrict : h_loan.IsPrefixOf h_p → h_loan = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hloan hp_l (Or.inr ⟨ℓ₀, v, rfl⟩)
    have hloan' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_loan) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hloan
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    obtain ⟨hv?', heval'⟩ := hS_cur.exists_evalHoleOrVal (Hole.swapVar x h_p h_loan) v
      (fun ℓ' hb => containsBorrowShrRes_of_lookup hloan' (by simpa [Val.containsBorrowShrRes] using hb))
    obtain ⟨hv, hev_l⟩ := hS_a.evalVal_of_findSharedLoanVal?
      (State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr ℓ₀) hloan huniq)
    cases EvalHoleOrVal.of_evalVal_some hev_l heval
    have hf_eq := State.findSharedLoanVal?_swapVarHole_of_rval hS_a.wf_Ω.allUniqueAbs hS_a.uniqueLoanShr
      hne_xy hroot_p hnotShr_p hx_l hp_l (hrval_l hrval_r)
    cases EvalHoleOrVal.of_evalVal_some ((hev_l.congr_findSharedLoanVal?_eq hf_eq).congr_sym_lookup
      (fun σ => (hag _ (progVar_ne_symVar x σ).symm (progVar_ne_symVar y σ).symm).symm)) heval'
    dsimp only [EnvState.stepTo]; rw [State.swapVarHole_pushAbs]
    refine ⟨_, StateRelEnv.reborrowSharedBorrow (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur }) (regions := regions)
      hloan' (hpart.mono_freshSym (fun _ hf => hf.swapVarHole x hroot_p))
      (hfreshLoan.swapVarHole x hroot_p) (hfreshAbs.swapVarHole x h_p) hupd'
      (hrew.swapVarHole hne_xy hroot_p hnotShr_p hx₂' hp₂ hsize₂) heval'
      hnodupInner ?_ (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq)
      (fun p hp => (hfreshSplits p hp).swapVarHole x hroot_p) hneSplits hnodupSplits
      (hrewSplits.swapVarHole hne_xy hroot_p hnotShr_p hx₃ hp₃ hsize_r),
      (hag.bindValSymsEnv v_fresh hv).set_ne (progVar_ne_backVar x absId).symm (progVar_ne_backVar y absId).symm⟩
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    rw [State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd_c] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨mt (State.containsLoanShr_swapVarHole_iff hne_xy hroot_p).mp h₁,
      mt (State.containsLoanMut_swapVarHole_iff hne_xy hroot_p).mp h₂,
      mt (State.containsBorrowMut_swapVarHole_iff hne_xy hroot_p).mp h₃⟩
  | @reborrowMutBorrow S_l Ω₁ h₀ ℓ₀ ℓ₁ v τ u₀ hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    have hstep := StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, hsize_l, _, hty_l_fn⟩ :=
      hstep.var_and_lookup_of_right hroot_p hnotShr_p hx_r hp_r hsize_r
    have hfresh' : (Ω₁.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω₁ u₀]; exact hfreshAnon
    have hex_sw : ∃ hv?', StateRelEnv { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur }
        { Ω := ((Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).swapVarHole x h_p),
          ρ := ρ_cur.setOpt (anonVar u₀) hv?' } := by
      rw [State.swapVarHole_set_unnamed x hroot_p Ω₁ u₀ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))]
      by_cases hstrict : h₀.IsPrefixOf h_p ∧ h₀ ≠ h_p
      · obtain ⟨v', hsize_v', hty_v', hlook', hupd'⟩ :=
          State.reborrowMutBorrow_swapVarHole_of_strictPrefix
            hne_xy hroot_p hx_l hp_l hsize_l (hty_l_fn hty_bor_r) hlook hupd hstrict.1 hstrict.2
        obtain ⟨hv?', heval'⟩ := hS_cur.exists_evalHoleOrVal _ v'
          (fun ℓ' hb => containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hb))
        exact ⟨hv?', StateRelEnv.reborrowMutBorrow (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
          hlook' (hfreshLoan.swapVarHole x hroot_p) hupd' hfresh' heval' (hsize_v'.trans hsize) huniq
          (eqUpToRegions_stateValTy_iff.mpr (hty_v'.trans (eqUpToRegions_stateValTy_iff.mp hty)))⟩
      · have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p := fun hp₀ =>
          Classical.byContradiction fun hne₀ => hstrict ⟨hp₀, hne₀⟩
        have hlook' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some (.borrowMut ℓ₀ v) := by
          rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hlook
        obtain ⟨hv?', heval'⟩ := hS_cur.exists_evalHoleOrVal _ v
          (fun ℓ' hb => containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hb))
        exact ⟨hv?', StateRelEnv.reborrowMutBorrow (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
          hlook' (hfreshLoan.swapVarHole x hroot_p)
          (State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd) hfresh' heval' hsize
          (Hole.uniqueAbsIn_swapVarHole x hroot_p huniq) (by simpa [stateValTy_eq] using hty)⟩
    obtain ⟨hv?', hstep_sw⟩ := hex_sw
    exact sync_step_unchanged_sym_abs hS_a hstep hS_cur hstep_sw hag hne_xy hroot_p hnotShr_p hx_r hp_r hrval_r
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u₀ σ).symm hv?)
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_symVar u₀ σ).symm hv?')
      (fun a => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u₀ a).symm hv?)
      (fun a => HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_backVar u₀ a).symm hv?')
  | @freshSharedBorrow S_l h₀ ℓ v u₀ τ hv? hlook hfreshAnon heval hty =>
    have hstep := StateRelEnv.freshSharedBorrow hlook hfreshAnon heval hty
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _, _⟩ :=
      hstep.var_and_lookup_of_right hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p hlook hp_l (Or.inr ⟨ℓ, v, rfl⟩)
    have hlook' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some (.loanShr ℓ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hlook
    have hfresh' : (S_l.Ω.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p S_l.Ω u₀]; exact hfreshAnon
    obtain ⟨hv?', heval'⟩ := hS_cur.exists_evalHoleOrVal _ v
      (fun ℓ' hb => containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hb))
    have hstep_sw : StateRelEnv { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur }
        { Ω := (S_l.Ω.set (.unnamed u₀) (.borrowShr ℓ τ)).swapVarHole x h_p,
          ρ := ρ_cur.setOpt (anonVar u₀) hv?' } := by
      rw [State.swapVarHole_set_unnamed x hroot_p S_l.Ω u₀ (.borrowShr ℓ τ)]
      exact StateRelEnv.freshSharedBorrow (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur }) hlook' hfresh' heval' hty
    exact sync_step_unchanged_sym_abs hS_a hstep hS_cur hstep_sw hag hne_xy hroot_p hnotShr_p hx_r hp_r hrval_r
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u₀ σ).symm hv?)
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_symVar u₀ σ).symm hv?')
      (fun a => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u₀ a).symm hv?)
      (fun a => HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_backVar u₀ a).symm hv?')
  | @anonValue S_l u₀ v hv? hfreshAnon hclear heval =>
    have hstep := StateRelEnv.anonValue hfreshAnon hclear heval
    have hfresh' : (S_l.Ω.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p S_l.Ω u₀]; exact hfreshAnon
    obtain ⟨hnosym, hnob⟩ := isAnonClearable_no_sym_bor_sw hclear
    obtain ⟨hv', hevd'⟩ := hS_cur.evalValDefault_some (v := v)
      (fun σ hs => by rw [hnosym σ] at hs; cases hs) (fun ℓ hb => by rw [hnob ℓ] at hb; cases hb)
    have hstep_sw : StateRelEnv { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur }
        { Ω := (S_l.Ω.set (.unnamed u₀) v).swapVarHole x h_p, ρ := ρ_cur.setOpt (anonVar u₀) (some hv') } := by
      rw [State.swapVarHole_set_unnamed x hroot_p S_l.Ω u₀ v]
      exact StateRelEnv.anonValue (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur }) hfresh' hclear hevd'
    exact sync_step_unchanged_sym_abs hS_a hstep hS_cur hstep_sw hag hne_xy hroot_p hnotShr_p hx_r hp_r hrval_r
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u₀ σ).symm hv?)
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_symVar u₀ σ).symm (some hv'))
      (fun a => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u₀ a).symm hv?)
      (fun a => HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_backVar u₀ a).symm (some hv'))
  | @moveValue S_l Ω₁ h₀ v u₀ τ hv? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    have hstep := StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _, _⟩ := hstep.var_and_lookup_of_right hroot_p hnotShr_p hx_r hp_r hsize_r
    have hp₁ : Ω₁.lookup h_p = some v_p_r := by
      have hne_pu : h_p.root ≠ .id (.unnamed u₀) := by rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h)
      rw [← State.lookup_set_ne_root Ω₁ v hne_pu]; exact hp_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p (State.lookup_of_update hupd) hp₁ (Or.inl Val.isAtomic_bot)
    have hcond₀ : h_p.insideBorrowedValue = Bool.false ∨ ¬ (Hole.id (.var x)).IsPrefixOf h₀ := by
      right; intro hx₀; obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hx₀
      have hx₁ : Ω₁.lookup (.id (.var x)) = some v_x_r := by
        simpa [State.lookup, State.set_ne Ω₁ v (fun h : Ident.var x = .unnamed u₀ => Ident.noConfusion h)] using hx_r
      have hbot₁ : Ω₁.lookup ((Hole.id (.var x)).append vh) = some (.bot τ) := State.lookup_of_update hupd
      rw [State.lookup_append hx₁ vh] at hbot₁
      have hbad := Val.canBeRval_of_lookup hrval_r hbot₁; simp [Val.canBeRval] at hbad
    have hlook' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hlook
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    have hfresh' : (Ω₁.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω₁ u₀]; exact hfresh
    have hnotBor' := Hole.insideBorrowedValue_swapVar_eq_false hnotInBor hcond₀
    have hnotAbs' : (Hole.swapVar x h_p h₀).insideAbs = Bool.false := by rw [Hole.insideAbs_swapVar x hroot_p, hnotInAbs]
    obtain ⟨hv?', heval'⟩ := hS_cur.exists_evalHoleOrVal _ v (fun ℓ hb => containsBorrowShrRes_of_lookup hlook' hb)
    obtain ⟨e_v, he_v⟩ := heval'.toHoleOrValToExprHLLC
    have hhllc := StateRelHLLC.moveValue (k_r := .val (.lit .unit)) hlook' hnoOuter hnotBor' hnotAbs'
      hupd' hfresh' he_v hsize hnotBot (by simpa [stateValTy_eq] using hty)
    obtain ⟨ρ_step, href'⟩ := refreshHoleRootEnv_exists_of_relocate_sw hS_cur
      (hhllc.preserves_wf hS_cur.wf_Ω) (hhllc.preserves_uniqueLoanShr hS_cur.wf_Ω.allUniqueAbs hS_cur.uniqueLoanShr)
      (Hole.swapVar x h_p h₀) (ρ_cur.setOpt (anonVar u₀) hv?')
      (fun ℓ => findSharedLoanVal?_hole_relocate hS_cur.wf_Ω.allUniqueAbs hS_cur.uniqueLoanShr
        (insideSharedValue_false_of_not_insideBorrowed_sw hnotBor') hlook' hupd' hfresh' rfl (Nat.le_refl _) rfl)
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_symVar u₀ σ).symm hv?')
    have hstep_sw : StateRelEnv { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur }
        { Ω := (Ω₁.set (.unnamed u₀) v).swapVarHole x h_p, ρ := ρ_step } := by
      rw [State.swapVarHole_set_unnamed x hroot_p Ω₁ u₀ v]
      exact StateRelEnv.moveValue (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
        hlook' hnoOuter hnotBor' hnotAbs' hupd' hfresh' heval' href' hsize hnotBot (by simpa [stateValTy_eq] using hty)
    exact sync_step_unchanged_sym_abs hS_a hstep hS_cur hstep_sw hag hne_xy hroot_p hnotShr_p hx_r hp_r hrval_r
      (fun σ => (href.lookup?_of_ne_ident (fun id => (identToHLLC_ne_symVar id σ).symm)).trans
        (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u₀ σ).symm hv?))
      (fun σ => (href'.lookup?_of_ne_ident (fun id => (identToHLLC_ne_symVar id σ).symm)).trans
        (HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_symVar u₀ σ).symm hv?'))
      (fun a => (href.lookup?_of_ne_ident (fun id => (identToHLLC_ne_backVar id a).symm)).trans
        (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u₀ a).symm hv?))
      (fun a => (href'.lookup?_of_ne_ident (fun id => (identToHLLC_ne_backVar id a).symm)).trans
        (HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_backVar u₀ a).symm hv?'))
  | @freshMutLoan S_l Ω₁ h₀ v ℓ τ u₀ hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    have hstep := StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _, _, _⟩ := hstep.var_and_lookup_of_right hroot_p hnotShr_p hx_r hp_r hsize_r
    have hp₁ : Ω₁.lookup h_p = some v_p_r := by
      have hne_pu : h_p.root ≠ .id (.unnamed u₀) := by rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h)
      rw [← State.lookup_set_ne_root Ω₁ (.borrowMut ℓ v) hne_pu]; exact hp_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p (State.lookup_of_update hupd) hp₁ (Or.inl (Val.isAtomic_loanMut ℓ))
    have hlook' : (S_l.Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict]; exact hlook
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    have hfresh' : (Ω₁.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω₁ u₀]; exact hfreshAnon
    have hnotShr' : (Hole.swapVar x h_p h₀).insideSharedValue = Bool.false := by
      rw [Hole.insideSharedValue_swapVar x hnotShr_p, hnotInShr]
    have hnotAbs' : (Hole.swapVar x h_p h₀).insideAbs = Bool.false := by rw [Hole.insideAbs_swapVar x hroot_p, hnotInAbs]
    obtain ⟨hv?', heval'⟩ := hS_cur.exists_evalHoleOrVal _ v (fun ℓ' hb => containsBorrowShrRes_of_lookup hlook' hb)
    obtain ⟨e_v, he_v⟩ := heval'.toHoleOrValToExprHLLC
    have hhllc := StateRelHLLC.freshMutLoan (k_r := .val (.lit .unit)) hlook'
      (hfreshLoan.swapVarHole x hroot_p) hupd' hfresh' he_v hsize hnotShr' hnotAbs' (by simpa [stateValTy_eq] using hty)
    obtain ⟨ρ_step, href'⟩ := refreshHoleRootEnv_exists_of_relocate_sw hS_cur
      (hhllc.preserves_wf hS_cur.wf_Ω) (hhllc.preserves_uniqueLoanShr hS_cur.wf_Ω.allUniqueAbs hS_cur.uniqueLoanShr)
      (Hole.swapVar x h_p h₀) (initFreshMutLoanRootEnv (Hole.swapVar x h_p h₀) v τ (ρ_cur.setOpt (anonVar u₀) hv?'))
      (fun ℓ' => findSharedLoanVal?_hole_relocate hS_cur.wf_Ω.allUniqueAbs hS_cur.uniqueLoanShr
        hnotShr' hlook' hupd' hfresh' rfl (Nat.le_refl _) rfl)
      (fun σ => (initFreshMutLoanRootEnv_lookup?_of_ne_ident _ _ _ _ (fun id => (identToHLLC_ne_symVar id σ).symm)).trans
        (HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_symVar u₀ σ).symm hv?'))
    have hstep_sw : StateRelEnv { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur }
        { Ω := (Ω₁.set (.unnamed u₀) (.borrowMut ℓ v)).swapVarHole x h_p, ρ := ρ_step } := by
      rw [State.swapVarHole_set_unnamed x hroot_p Ω₁ u₀ (.borrowMut ℓ v)]
      exact StateRelEnv.freshMutLoan (S_l := { Ω := S_l.Ω.swapVarHole x h_p, ρ := ρ_cur })
        hlook' (hfreshLoan.swapVarHole x hroot_p) hupd' hfresh' heval' href' hsize hnotShr' hnotAbs'
        (by simpa [stateValTy_eq] using hty)
    exact sync_step_unchanged_sym_abs hS_a hstep hS_cur hstep_sw hag hne_xy hroot_p hnotShr_p hx_r hp_r hrval_r
      (fun σ => (href.lookup?_of_ne_ident (fun id => (identToHLLC_ne_symVar id σ).symm)).trans
        ((initFreshMutLoanRootEnv_lookup?_of_ne_ident _ _ _ _ (fun id => (identToHLLC_ne_symVar id σ).symm)).trans
          (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u₀ σ).symm hv?)))
      (fun σ => (href'.lookup?_of_ne_ident (fun id => (identToHLLC_ne_symVar id σ).symm)).trans
        ((initFreshMutLoanRootEnv_lookup?_of_ne_ident _ _ _ _ (fun id => (identToHLLC_ne_symVar id σ).symm)).trans
          (HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_symVar u₀ σ).symm hv?')))
      (fun a => (href.lookup?_of_ne_ident (fun id => (identToHLLC_ne_backVar id a).symm)).trans
        ((initFreshMutLoanRootEnv_lookup?_of_ne_ident _ _ _ _ (fun id => (identToHLLC_ne_backVar id a).symm)).trans
          (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u₀ a).symm hv?)))
      (fun a => (href'.lookup?_of_ne_ident (fun id => (identToHLLC_ne_backVar id a).symm)).trans
        ((initFreshMutLoanRootEnv_lookup?_of_ne_ident _ _ _ _ (fun id => (identToHLLC_ne_backVar id a).symm)).trans
          (HLLCEnv.lookup?_setOpt_of_ne ρ_cur (anonVar_ne_backVar u₀ a).symm hv?')))

private theorem Val.noLoans_of_canBeRval {v : Val} (h : v.canBeRval = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false := by
  induction v with
  | lit _ | borrowShr _ _ | borrowRes _ _ | sym _ _ => exact ⟨rfl, rfl⟩
  | bot _ | loanMut _ _ | loanShr _ _ | ignored _ => simp [Val.canBeRval] at h
  | left u _ ih | right u _ ih | borrowMut _ u ih => exact ih h
  | pair a b iha ihb =>
    simp only [Val.canBeRval, Bool.and_eq_true] at h
    exact ⟨by simp [Val.containsLoanShr, (iha h.1).1, (ihb h.2).1],
      by simp [Val.containsLoanMut, (iha h.1).2, (ihb h.2).2]⟩

private theorem State.WF.of_perm_ident {Ω₁ Ω₂ : State} (f : Ident → Ident)
    (hinv : ∀ id, f (f id) = id) (habs : Ω₁.abs = Ω₂.abs)
    (hf : ∀ id, Ω₁ (f id) = Ω₂ id) (hwf : Ω₁.WF) : Ω₂.WF := by
  have hinj : ∀ {a b}, f a = f b → a = b := fun {a b} h => by rw [← hinv a, h, hinv b]
  have hany : ∀ g : Val → Nat, Ω₁.AnyValTree g ↔ Ω₂.AnyValTree g := fun g =>
    ⟨fun h => h.elim (fun ⟨id, v, hid, hp⟩ => .inl ⟨f id, v, by rwa [← hf, hinv], hp⟩)
       (fun ha => .inr (habs ▸ ha)),
     fun h => h.elim (fun ⟨id, v, hid, hp⟩ => .inl ⟨f id, v, (hf id).trans hid, hp⟩)
       (fun ha => .inr (habs.symm ▸ ha))⟩
  have hamo : ∀ cnt : Val → Nat, AtMostOneOf cnt Ω₁ → AtMostOneOf cnt Ω₂ := fun cnt h =>
    ⟨fun id v hg => h.1 (f id) v ((hf id).trans hg),
     fun id₁ id₂ v₁ v₂ hne hg₁ hg₂ hp₁ =>
       h.2.1 (f id₁) (f id₂) v₁ v₂ (mt hinj hne) ((hf id₁).trans hg₁) ((hf id₂).trans hg₂) hp₁,
     habs ▸ h.2.2.1,
     fun ⟨⟨id, v, hg, hp⟩, ha⟩ => h.2.2.2 ⟨⟨f id, v, (hf id).trans hg, hp⟩, habs.symm ▸ ha⟩⟩
  refine ⟨by unfold State.AllUniqueAbs; rw [← habs]; exact hwf.allUniqueAbs,
    fun ℓ hs => ?_, fun σ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ hb => ?_, fun ℓ hb => ?_,
    ⟨fun id v hg => hwf.noStackedLoanShr.1 (f id) v ((hf id).trans hg), habs ▸ hwf.noStackedLoanShr.2⟩,
    fun id v hg => hwf.envIsEnvVal (f id) v ((hf id).trans hg),
    fun ℓ => let ⟨τ_ref, hzl, hzb⟩ := hwf.sharedLoansTyped ℓ
      ⟨τ_ref, ⟨fun id v hg => hzl.1 (f id) v ((hf id).trans hg), habs ▸ hzl.2⟩,
       ⟨fun id v hg => hzb.1 (f id) v ((hf id).trans hg), habs ▸ hzb.2⟩⟩⟩
  · rw [State.containsLoanShr_iff_anyValTree, ← hany, ← State.containsLoanShr_iff_anyValTree] at hs
    obtain ⟨h₁, h₂⟩ := hwf.noMixedLoans ℓ hs
    exact ⟨fun hm => h₁ ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr ((hany _).mpr ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hm))),
      fun hm => h₂ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr ((hany _).mpr ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hm)))⟩
  · exact (atMostOneSym_iff).mpr (hamo _ ((atMostOneSym_iff).mp (hwf.uniqueSym σ)))
  · exact (atMostOneLoanMut_iff).mpr (hamo _ ((atMostOneLoanMut_iff).mp (hwf.uniqueLoanMut ℓ)))
  · exact (atMostOneBorrowMut_iff).mpr (hamo _ ((atMostOneBorrowMut_iff).mp (hwf.uniqueBorrowMut ℓ)))
  · exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr ((hany _).mp ((State.containsLoanShr_iff_anyValTree _ ℓ).mp
      (hwf.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr ((hany _).mpr ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hb))))))
  · exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr ((hany _).mp ((State.containsLoanMut_iff_anyValTree _ ℓ).mp
      (hwf.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr ((hany _).mpr ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hb))))))

private def swapIdentVarUnnamed (x : Var) (u : Unnamed) : Ident → Ident
  | .var x' => if x' == x then .unnamed u else .var x'
  | .unnamed u' => if u' == u then .var x else .unnamed u'

private theorem swapIdentVarUnnamed_inv (x : Var) (u : Unnamed) (id : Ident) :
    swapIdentVarUnnamed x u (swapIdentVarUnnamed x u id) = id := by
  cases id with
  | var x' =>
    by_cases h : x' = x
    · subst h; simp [swapIdentVarUnnamed]
    · simp [swapIdentVarUnnamed, beq_false_of_ne h]
  | unnamed u' =>
    by_cases h : u' = u
    · subst h; simp [swapIdentVarUnnamed]
    · simp [swapIdentVarUnnamed, beq_false_of_ne h]

private theorem State.WF.of_assign_swap {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {x : Var}
    (hwf : (Ω'.set (.var x) v).WF) (hlook : Ω'.lookup h = some v_p) (hupd : Ω'.update h v = some Ω'')
    (hfresh_x : Ω'' (.var x) = none)
    (hnotStepShr : v.outerLoanShr?.isNone = Bool.true ∨ ∀ h', h ≠ .step h' .loanShr)
    (hnotInAbs : h.insideAbs = Bool.false) (hnotInShr : h.insideSharedValue = Bool.false) :
    (Ω''.set (.var x) v_p).WF := by
  let u : Unnamed := max Ω'.maxUnnamed Ω''.maxUnnamed + 1
  have hu' : Ω' (.unnamed u) = none := Ω'.unnamed_eq_none_of_maxUnnamed_lt (by omega)
  have hu'' : Ω'' (.unnamed u) = none := Ω''.unnamed_eq_none_of_maxUnnamed_lt (by omega)
  have hx' : Ω' (.var x) = none := State.update_eq_none_of_eq_none hupd hfresh_x
  have hperm : ∀ {Ω : State}, Ω (.var x) = none → Ω (.unnamed u) = none → ∀ w id,
      (Ω.set (.var x) w) (swapIdentVarUnnamed x u id) = (Ω.set (.unnamed u) w) id := by
    intro Ω hx hu w id
    cases id with
    | var x' =>
      by_cases h : x' = x
      · subst h
        have hsw : swapIdentVarUnnamed x' u (.var x') = .unnamed u := by simp [swapIdentVarUnnamed]
        rw [hsw, State.set_ne _ _ (fun hc : Ident.unnamed u = .var x' => Ident.noConfusion hc),
            State.set_ne _ _ (fun hc : Ident.var x' = .unnamed u => Ident.noConfusion hc), hu, hx]
      · have hsw : swapIdentVarUnnamed x u (.var x') = .var x' := by simp [swapIdentVarUnnamed, beq_false_of_ne h]
        rw [hsw, State.set_ne _ _ (mt Ident.var.inj h),
            State.set_ne _ _ (fun hc : Ident.var x' = .unnamed u => Ident.noConfusion hc)]
    | unnamed u' =>
      by_cases h : u' = u
      · subst u'
        have hsw : swapIdentVarUnnamed x u (.unnamed u) = .var x := by simp [swapIdentVarUnnamed]
        rw [hsw, State.set_self, State.set_self]
      · have hsw : swapIdentVarUnnamed x u (.unnamed u') = .unnamed u' := by simp [swapIdentVarUnnamed, beq_false_of_ne h]
        rw [hsw, State.set_ne _ _ (fun hc : Ident.unnamed u' = .var x => Ident.noConfusion hc),
            State.set_ne _ _ (mt Ident.unnamed.inj h)]
  have hwf_u := State.WF.of_perm_ident (Ω₁ := Ω'.set (.var x) v) (Ω₂ := Ω'.set (.unnamed u) v)
    (swapIdentVarUnnamed x u) (swapIdentVarUnnamed_inv x u) rfl (hperm hx' hu' v) hwf
  have hwf_u'' := State.WF.of_assign_write hwf_u hlook hupd hu'' hnotStepShr hnotInAbs hnotInShr
  exact State.WF.of_perm_ident (Ω₁ := Ω''.set (.unnamed u) v_p) (Ω₂ := Ω''.set (.var x) v_p)
    (swapIdentVarUnnamed x u) (swapIdentVarUnnamed_inv x u) rfl
    (fun id => by rw [← hperm hfresh_x hu'' v_p, swapIdentVarUnnamed_inv]) hwf_u''

private theorem assign_swap_wf {x : Var} {p : Place} {S_in S₃ : EnvState}
    (hS_in : S_in.WF) (hswap : AssignSwapVarEnv x p S_in S₃)
    (hrval : ∀ v, S_in (.var x) = some v → v.canBeRval = Bool.true) : S₃.WF := by
  cases hswap with
  | @mk v v_p S₁ h Ω₂ hv? hv_p? ρ₃ hfresh hres hlook hoverwrite hupd hev_v hev_vp href hsize_p hsize_v hty_bor =>
    have hrval_v : v.canBeRval = Bool.true := hrval v (State.set_self _ _ _)
    have hv_shr := Val.containsLoanShr_false_of_canBeRval hrval_v
    have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
    have hnotShr := hres.insideSharedValue_false_of_ne_imm (by decide)
    have hroot := (hres.rootIdent?_of_ne_imm (by decide)).1
    have hne_root : h.root ≠ .id (.var x) := fun heq => by
      obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook
      rw [heq] at hv₀; simp [Hole.ofRoot, State.lookup, hfresh] at hv₀
    have hne_xr : Ident.var p.rootVar ≠ .var x := fun he => hne_root ((ResolvePlace.root_and_flags_of_ne_imm hres (by decide)).1.trans (congrArg HoleRoot.id he))
    have hfresh_Ω₂ : Ω₂ (.var x) = none := by rw [State.update_apply_ne_root hupd hne_root]; exact hfresh
    have hS_er := hS_in.erase (.var x) (fun w hw ℓ => by
      dsimp only [EnvState.stepTo] at hw; rw [State.set_self] at hw; cases hw; exact Val.noLoans_of_canBeRval hrval_v ℓ)
    have hΩ_er : (S₁.Ω.set (.var x) v).erase (.var x) = S₁.Ω := State.erase_set_of_none hfresh v
    have hS_er_eq : (S₁.stepTo (S₁.Ω.set (.var x) v) (S₁.ρ.setOpt (progVar x) hv?)).erase (.var x) =
        { Ω := S₁.Ω, ρ := S₁.ρ.setOpt (progVar x) hv? } := by
      simp [EnvState.erase, EnvState.stepTo, hΩ_er]
    rw [hS_er_eq] at hS_er
    have hall₁ : S₁.Ω.AllUniqueAbs := hS_in.wf_Ω.allUniqueAbs
    have hu₁ : S₁.Ω.UniqueLoanShr := hS_er.uniqueLoanShr
    have hz₁ : S₁.Ω.LoanShrClean := hS_er.loanShrClean
    have huniq := hall₁.uniqueAbsIn h
    have hv_cnt : ∀ ℓ, v.countLoanShr ℓ = 0 := fun ℓ => Val.countLoanShr_eq_zero_of_containsLoanShr_false (hv_shr ℓ)
    have hf_eq : ∀ ℓ, (Ω₂.set (.var x) v_p).findSharedLoanVal? ℓ = S₁.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => findSharedLoanVal?_hole_relocate hall₁ hu₁ hnotShr hlook hupd hfresh_Ω₂ (hv_cnt ℓ) (Nat.le_refl _) rfl
    refine ⟨(AssignSwapVarEnv.mk hfresh hres hlook hoverwrite hupd hev_v hev_vp href hsize_p hsize_v hty_bor).preserves_rhoWF hS_in.toRhoWF,
      State.WF.of_assign_swap hS_in.wf_Ω hlook hupd hfresh_Ω₂ (Or.inr (ResolvePlace.ne_step_loanShr_of_mut hres)) hnotAbs hnotShr,
      fun ℓ => (hu₁ ℓ).of_hole_move_to_set (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq (hv_cnt ℓ) hfresh_Ω₂ (Nat.le_refl _),
      (isZeroOf_badLoanShrClean_of_update_le hz₁ hlook hupd huniq (Or.inl hnotShr)
        (Val.badLoanShrClean_eq_zero_of_no_loanShr hv_shr ▸ Nat.zero_le _)).of_set_zero_general (.var x)
        (lookup_badLoanShrClean_zero hz₁ hlook huniq), ?_⟩
    have hρ_ne : ∀ z, z ≠ progVar x → (S₁.ρ.setOpt (progVar x) hv?).lookup? z = S₁.ρ.lookup? z :=
      fun z hz => HLLCEnv.lookup?_setOpt_of_ne _ hz _
    have hS₁ : S₁.WF := ⟨{
      sym_bound := fun σ hnot => by rw [← hρ_ne _ (progVar_ne_symVar x σ).symm]; exact hS_er.sym_bound σ hnot
      abs_bound := fun A hA => by rw [← hρ_ne _ (progVar_ne_backVar x A.absId).symm]; exact hS_er.abs_bound A hA
      no_tmp := fun idx => by rw [← hρ_ne _ (progVar_ne_tmpVar x idx).symm]; exact hS_er.no_tmp idx },
      hS_er.wf_Ω, hu₁, hz₁, fun id w hg hnb => by
        have hne : id ≠ .var x := fun he => by subst he; change S₁.Ω (.var x) = none at hfresh; rw [hfresh] at hg; cases hg
        have hne_id : identToHLLC id ≠ progVar x := fun he => hne (identToHLLC_inj.mp (he : identToHLLC id = identToHLLC (.var x)))
        obtain ⟨hv₀, hlk, hev⟩ := hS_er.val_coherent id w hg hnb
        exact ⟨hv₀, (hρ_ne _ hne_id).symm.trans hlk,
          hev.congr_sym_lookup (fun σ => (hρ_ne _ (progVar_ne_symVar x σ).symm).symm)⟩⟩
    obtain ⟨hv_v, hev_v_in⟩ := hS_in.evalVal_some (Val.hasNoBotLoanMutIgnored_of_canBeRval hrval_v)
      (fun σ hc => hS_in.sym_bound σ (fun hf => hf (.inl ⟨.var x, v, State.set_self _ _ _, hc⟩)))
      (fun ℓ hc => .inl ⟨.var x, v, State.set_self _ _ _, hc⟩)
    have hf_in : ∀ ℓ, S₁.Ω.findSharedLoanVal? ℓ = (S₁.Ω.set (.var x) v).findSharedLoanVal? ℓ :=
      fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (Ω := S₁.Ω) (id := .var x) (v := v)
        (hu₁ ℓ) (fun _ hw => by cases hfresh.symm.trans hw) (hv_shr ℓ)).symm
    have hev_v₀ : EvalVal S₁.Ω S₁.ρ v (some hv_v) :=
      (hev_v_in.congr_findSharedLoanVal?_eq hf_in).congr_sym_lookup (fun σ => (HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm hv?).symm)
    have hsym_pre : ∀ σ, (S₁.ρ.setOpt (progVar x) hv_p?).lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ) :=
      fun σ => HLLCEnv.lookup?_setOpt_of_ne S₁.ρ (progVar_ne_symVar x σ).symm hv_p?
    refine href.valCoherent (fun id w heq hg hnb => ?_) (fun w hg _ => ?_)
    · by_cases hx_id : id = .var x
      · subst hx_id; rw [State.set_self] at hg; cases hg
        obtain ⟨hv_p, rfl, hevp_vp⟩ := hS₁.evalHoleOrVal_not_insideAbs hnotAbs hlook (fun _ _ => hnb) hev_vp
        exact ⟨hv_p, by simp [HLLCEnv.setOpt, identToHLLC], (hevp_vp.congr_findSharedLoanVal?_eq hf_eq).congr_sym_lookup hsym_pre⟩
      · rw [State.set_ne _ _ hx_id] at hg
        have hr_ne : h.rootIdent? ≠ some id := fun hr => heq (Option.some.inj (hr.symm.trans hroot))
        obtain ⟨hv₀, hlook_ρ, hev⟩ := hS₁.val_coherent id w (State.update_apply_ne_rootIdent? hupd hr_ne ▸ hg) hnb
        exact ⟨hv₀, (HLLCEnv.lookup?_setOpt_of_ne S₁.ρ (mt identToHLLC_inj.mp hx_id) _).trans hlook_ρ,
          (hev.congr_findSharedLoanVal?_eq hf_eq).congr_sym_lookup hsym_pre⟩
    · rw [State.set_ne _ _ hne_xr] at hg
      exact evalValWithPrev_root_of_hole_update_evalVal_tgt hS₁.val_coherent hroot hlook hupd hg
        (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun σ _ => hsym_pre σ) fun ℓ _ => hf_eq ℓ)
        (fun σ _ => hsym_pre σ) (HLLCEnv.lookup?_setOpt_of_ne S₁.ρ (mt progVar_inj.mp (mt (congrArg Ident.var) hne_xr)) _)
        ((EvalValWithPrev.of_evalVal_some (hev_v₀.congr_findSharedLoanVal?_eq hf_eq) _).congr_sym_lookup hsym_pre)

private theorem AssignSwapVarEnv.preserves_rel_aux
    {S_in_l S₁_r : EnvState} {Ω₂_r : State} {ρ₁_l : HLLCEnv} {x : Var} {p : Place} {h : Hole}
    {v_r v_p_r : Val} {hv_l_in : HLLC.Val} {hv_r? : Option HLLC.Val}
    (hS_in_l : S_in_l.WF)
    (hρ_in_l : S_in_l.ρ = ρ₁_l.setOpt (progVar x) (some hv_l_in))
    (hrel : StateRelEnv S_in_l (S₁_r.stepTo (S₁_r.Ω.set (.var x) v_r) (S₁_r.ρ.setOpt (progVar x) hv_r?)))
    (hx_r : S₁_r (.var x) = none)
    (hres_r : ResolvePlace S₁_r.Ω .mut p h)
    (hlook_r : S₁_r.lookup h = some v_p_r)
    (hoverwrite_r : v_p_r.canOverwriteInAssign = Bool.true)
    (hupd_r : S₁_r.Ω.update h v_r = some Ω₂_r)
    (hsize_p_r : v_p_r.sizeof = p.ty.sizeof)
    (hsize_v_r : v_r.sizeof = p.ty.sizeof)
    (hty_bor_r : h.insideBorrowedValue = Bool.true → EqUpToRegions v_r.ty v_p_r.ty)
    (hrval_r : v_r.canBeRval = Bool.true) :
    ∃ v_l v_p_l Ω₂_l hv_p_l? ρ₃_l ρ_out,
      S_in_l (.var x) = some v_l ∧ v_l.canBeRval = Bool.true ∧
      ({ Ω := S_in_l.Ω.erase (.var x), ρ := ρ₁_l } : EnvState).WF ∧
      ResolvePlace (S_in_l.Ω.erase (.var x)) .mut p h ∧
      (S_in_l.Ω.erase (.var x)).lookup h = some v_p_l ∧
      v_p_l.canOverwriteInAssign = Bool.true ∧
      (S_in_l.Ω.erase (.var x)).update h v_l = some Ω₂_l ∧
      EvalHoleOrVal (S_in_l.Ω.erase (.var x)) ρ₁_l h v_p_l hv_p_l? ∧
      AssignSwapVarEnv x p S_in_l { Ω := Ω₂_l.set (.var x) v_p_l, ρ := ρ₃_l } ∧
      Ω₂_l (.var x) = none ∧ Ω₂_r (.var x) = none ∧
      v_p_l.sizeof = p.ty.sizeof ∧ v_l.sizeof = p.ty.sizeof ∧
      (h.insideBorrowedValue = Bool.true → EqUpToRegions v_l.ty v_p_l.ty) ∧
      v_p_r.hasOuterLoan = Bool.false ∧
      ({ Ω := Ω₂_l.set (.var x) v_p_l, ρ := ρ₃_l } : EnvState).WF ∧
      StateRelEnv { Ω := Ω₂_l.set (.var x) v_p_l, ρ := ρ₃_l }
        { Ω := Ω₂_r.set (.var x) v_p_r, ρ := ρ_out } ∧
      AgreeNonXY x p.rootVar (S₁_r.ρ.setOpt (progVar x) hv_r?) ρ_out := by
  have hk : (Cap.mut : Cap) ≠ .imm := by decide
  obtain ⟨hroot_p, hnotAbs_p, hnotShr_p, _, _⟩ := ResolvePlace.root_and_flags_of_ne_imm hres_r hk
  have hne_xp : x ≠ p.rootVar := fun heq => by
    subst heq; obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook_r
    rw [hroot_p] at hv₀; simp [Hole.ofRoot, State.lookup, hx_r] at hv₀
  have hne_id_xp : Ident.var x ≠ .var p.rootVar := fun hc => hne_xp (Ident.var.inj hc)
  have hne_root_xp : h.root ≠ .id (.var x) := by
    rw [hroot_p]; exact fun hc => hne_xp (Ident.var.inj (HoleRoot.id.inj hc)).symm
  have hx_in_r : (S₁_r.Ω.set (.var x) v_r) (.var x) = some v_r := State.set_self _ _ _
  have hp_in_r : (S₁_r.Ω.set (.var x) v_r).lookup h = some v_p_r := by
    rw [State.lookup_set_ne_root _ _ hne_root_xp]; exact hlook_r
  have hres_l : ResolvePlace (S_in_l.Ω.erase (.var x)) .mut p h :=
    (ResolvePlace.of_erase_ne_rootVar hne_id_xp hk).mpr
      (ResolvePlace.of_stateRelEnv_ne_imm hrel hk ((ResolvePlace.of_set_ne_rootVar hne_id_xp v_r hk).mpr hres_r))
  obtain ⟨v_l, hx_in_l, href_v⟩ := hrel.lookup_refinesAtHole (h := .id (.var x)) (x := x) rfl rfl hx_in_r
  change S_in_l.Ω (.var x) = some v_l at hx_in_l
  obtain ⟨v_p_l, hp_in_l, href_p⟩ := hrel.lookup_refinesAtHole hroot_p hnotShr_p hp_in_r
  have hrval_l : v_l.canBeRval = Bool.true := href_v.2.2.2.2.2.2.1 hrval_r
  have hnb_vl : v_l.isBot = Bool.false := by cases v_l <;> simp_all [Val.canBeRval, Val.isBot]
  let S₁_l : EnvState := { Ω := S_in_l.Ω.erase (.var x), ρ := ρ₁_l }
  have hlook_l : S₁_l.Ω.lookup h = some v_p_l := by
    dsimp only [S₁_l]; rw [State.lookup_erase_ne_root S_in_l.Ω hne_root_xp]; exact hp_in_l
  have hnoOuter_r : v_p_r.hasOuterLoan = Bool.false := by simpa [Val.canOverwriteInAssign] using hoverwrite_r
  have hoverwrite_l : v_p_l.canOverwriteInAssign = Bool.true := by
    simpa [Val.canOverwriteInAssign] using href_p.2.1 hnoOuter_r
  have hsize_p_l : v_p_l.sizeof = p.ty.sizeof := href_p.1.trans hsize_p_r
  have hsize_v_l : v_l.sizeof = p.ty.sizeof := href_v.1.trans hsize_v_r
  have hty_bor_l : h.insideBorrowedValue = Bool.true → EqUpToRegions v_l.ty v_p_l.ty :=
    fun hb => (href_v.eqUpToRegions.trans (hty_bor_r hb)).trans href_p.eqUpToRegions.symm
  obtain ⟨Ω₂_l, hupd_l, _⟩ := State.update_lookup_self hlook_l v_l
  have hx₂_l : Ω₂_l (.var x) = none := by
    rw [State.update_apply_ne_root hupd_l hne_root_xp]; exact State.erase_self S_in_l.Ω (.var x)
  have hx₂_r : Ω₂_r (.var x) = none := by rw [State.update_apply_ne_root hupd_r hne_root_xp]; exact hx_r
  have hS_er := hS_in_l.erase (.var x) (fun w hw ℓ => by
    cases hx_in_l.symm.trans hw; exact Val.noLoans_of_canBeRval hrval_l ℓ)
  have hρ_ne : ∀ z, z ≠ progVar x → S_in_l.ρ.lookup? z = ρ₁_l.lookup? z := fun z hz => by
    rw [hρ_in_l]; exact HLLCEnv.lookup?_setOpt_of_ne ρ₁_l hz _
  have hS₁_l : S₁_l.WF := ⟨{
    sym_bound := fun σ hnot => by rw [← hρ_ne _ (progVar_ne_symVar x σ).symm]; exact hS_er.sym_bound σ hnot
    abs_bound := fun A hA => by rw [← hρ_ne _ (progVar_ne_backVar x A.absId).symm]; exact hS_er.abs_bound A hA
    no_tmp := fun idx => by rw [← hρ_ne _ (progVar_ne_tmpVar x idx).symm]; exact hS_er.no_tmp idx },
    hS_er.wf_Ω, hS_er.uniqueLoanShr, hS_er.loanShrClean, fun id w hg hnb => by
      have hne : id ≠ .var x := fun he => by
        subst he; change (S_in_l.Ω.erase (.var x)) (.var x) = some w at hg; rw [State.erase_self] at hg; cases hg
      have hne_id : identToHLLC id ≠ progVar x :=
        fun he => hne (identToHLLC_inj.mp (he : identToHLLC id = identToHLLC (.var x)))
      obtain ⟨hv₀, hlk, hev⟩ := hS_er.val_coherent id w hg hnb
      exact ⟨hv₀, (hρ_ne _ hne_id).symm.trans hlk,
        hev.congr_sym_lookup (fun σ => (hρ_ne _ (progVar_ne_symVar x σ).symm).symm)⟩⟩
  obtain ⟨hv_v, hev_v_in⟩ := hS_in_l.evalVal_some (Val.hasNoBotLoanMutIgnored_of_canBeRval hrval_l)
    (fun σ hc => hS_in_l.sym_bound σ (fun hf => hf (.inl ⟨.var x, v_l, hx_in_l, hc⟩)))
    (fun ℓ hc => .inl ⟨.var x, v_l, hx_in_l, hc⟩)
  obtain ⟨hv_coh, hlk_x, hev_coh⟩ := hS_in_l.val_coherent (.var x) v_l hx_in_l hnb_vl
  have hlk_in : S_in_l.ρ.lookup? (progVar x) = some hv_l_in := by rw [hρ_in_l]; simp [HLLCEnv.setOpt]
  cases hlk_x.symm.trans hlk_in
  cases (EvalValWithPrev.of_evalVal_some hev_v_in (some hv_l_in)).det hev_coh
  have hf_er : ∀ ℓ, S₁_l.Ω.findSharedLoanVal? ℓ = S_in_l.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_erase_no_loanShr (hS_in_l.uniqueLoanShr ℓ) (fun z hz => by
      cases hx_in_l.symm.trans hz
      exact Val.containsLoanShr_false_of_canBeRval hrval_l ℓ)
  have hev_vl : EvalVal S₁_l.Ω S₁_l.ρ v_l (some hv_l_in) :=
    (hev_v_in.congr_findSharedLoanVal?_eq hf_er).congr_sym_lookup (fun σ => (hρ_ne _ (progVar_ne_symVar x σ).symm).symm)
  obtain ⟨hv_p_l?, hev_vp_l⟩ := hS₁_l.exists_evalHoleOrVal h v_p_l (fun ℓ hc => containsBorrowShrRes_of_lookup hlook_l hc)
  have heq_in_l : S_in_l = S₁_l.stepTo (S₁_l.Ω.set (.var x) v_l) (S₁_l.ρ.setOpt (progVar x) (some hv_l_in)) := by
    cases S_in_l with
    | mk Ω_in ρ_in =>
      cases hρ_in_l
      exact congrArg (fun Ω' => EnvState.mk Ω' _) (State.set_erase_self_of_some hx_in_l).symm
  have hWF_out_l : (Ω₂_l.set (.var x) v_p_l).WF :=
    State.WF.of_assign_swap ((State.set_erase_self_of_some hx_in_l).symm ▸ hS_in_l.wf_Ω) hlook_l hupd_l hx₂_l
      (Or.inr (ResolvePlace.ne_step_loanShr_of_mut hres_l)) hnotAbs_p hnotShr_p
  have hv_cnt_l : ∀ ℓ, v_l.countLoanShr ℓ = 0 :=
    fun ℓ => Val.countLoanShr_eq_zero_of_containsLoanShr_false (Val.containsLoanShr_false_of_canBeRval hrval_l ℓ)
  have hu_out_l : (Ω₂_l.set (.var x) v_p_l).UniqueLoanShr := fun ℓ =>
    (hS₁_l.uniqueLoanShr ℓ).of_hole_move_to_set (valHoleAdditive_countLoanShr ℓ) hlook_l hupd_l
      (hS₁_l.wf_Ω.allUniqueAbs.uniqueAbsIn h) (hv_cnt_l ℓ) hx₂_l (Nat.le_refl _)
  have hf_out_l : ∀ ℓ, (Ω₂_l.set (.var x) v_p_l).findSharedLoanVal? ℓ = S₁_l.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => findSharedLoanVal?_hole_relocate hS₁_l.wf_Ω.allUniqueAbs hS₁_l.uniqueLoanShr
      hnotShr_p hlook_l hupd_l hx₂_l (hv_cnt_l ℓ) (Nat.le_refl _) rfl
  obtain ⟨ρ₃_l, href_hole⟩ := refreshHoleRootEnv_exists_of_relocate_sw hS₁_l hWF_out_l hu_out_l
    (.id (.var p.rootVar)) (S₁_l.ρ.setOpt (progVar x) hv_p_l?) hf_out_l
    (fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm _)
  have href_l : RefreshIdentEnv (Ω₂_l.set (.var x) v_p_l) (.var p.rootVar) (S₁_l.ρ.setOpt (progVar x) hv_p_l?) ρ₃_l := by
    cases href_hole with | someRoot hr hr' => cases hr; exact hr' | noneRoot hr => cases hr
  have hswap_l : AssignSwapVarEnv x p S_in_l { Ω := Ω₂_l.set (.var x) v_p_l, ρ := ρ₃_l } :=
    heq_in_l ▸ AssignSwapVarEnv.mk (State.erase_self S_in_l.Ω (.var x)) hres_l hlook_l hoverwrite_l
      hupd_l hev_vl hev_vp_l href_l hsize_p_l hsize_v_l hty_bor_l
  have hS₃_l := assign_swap_wf hS_in_l hswap_l (fun w hw => by
    cases hx_in_l.symm.trans hw; exact hrval_l)
  have hupd_in_r : (S₁_r.Ω.set (.var x) v_r).update h v_r = some (Ω₂_r.set (.var x) v_r) := by
    rw [State.update_set_ne_root S₁_r.Ω v_r v_r hne_root_xp, hupd_r]; rfl
  have hswap_r_Ω : (S₁_r.Ω.set (.var x) v_r).swapVarHole x h = Ω₂_r.set (.var x) v_p_r := by
    rw [State.swapVarHole_eq_of_update hroot_p hx_in_r hp_in_r hupd_in_r, State.set_set_self]
  have hupd_in_l : S_in_l.Ω.update h v_l = some (Ω₂_l.set (.var x) v_l) := by
    conv => lhs; rw [(State.set_erase_self_of_some hx_in_l).symm]
    rw [State.update_set_ne_root S₁_l.Ω v_l v_l hne_root_xp, hupd_l]; rfl
  have hswap_l_Ω : S_in_l.Ω.swapVarHole x h = Ω₂_l.set (.var x) v_p_l := by
    rw [State.swapVarHole_eq_of_update hroot_p hx_in_l hp_in_l hupd_in_l, State.set_set_self]
  have hag_l : AgreeNonXY x p.rootVar S_in_l.ρ ρ₃_l := fun z hzx hzy =>
    (hρ_ne z hzx).trans ((HLLCEnv.lookup?_setOpt_of_ne ρ₁_l hzx hv_p_l?).symm.trans (href_l.lookup?_ne hzy).symm)
  obtain ⟨ρ_out, hrel_sw, hag_out⟩ := StateRelEnv.swapVarHole_gen_aux hS_in_l hrel hne_xp hroot_p hnotShr_p
    hrval_r hx_in_r hp_in_r (hsize_v_r.trans hsize_p_r.symm) hty_bor_r (hswap_l_Ω.symm ▸ hS₃_l) hag_l
  dsimp only [EnvState.stepTo] at hrel_sw
  rw [hswap_l_Ω, hswap_r_Ω] at hrel_sw
  exact ⟨v_l, v_p_l, Ω₂_l, hv_p_l?, ρ₃_l, ρ_out, hx_in_l, hrval_l, hS₁_l, hres_l, hlook_l,
    hoverwrite_l, hupd_l, hev_vp_l, hswap_l, hx₂_l, hx₂_r, hsize_p_l, hsize_v_l, hty_bor_l,
    hnoOuter_r, hS₃_l, hrel_sw, hag_out⟩

theorem AssignSwapVarEnv.preserves_rel {x : Var} {p : Place} {S_in_l S_in_r S₃_r : EnvState}
    (hS_in_l : S_in_l.WF)
    (hrel : StateRelEnv S_in_l S_in_r)
    (hswap : AssignSwapVarEnv x p S_in_r S₃_r)
    (hrval : ∀ v_r, S_in_r (.var x) = some v_r → v_r.canBeRval = Bool.true)
    (hform : ∃ (ρ₁_l : HLLCEnv) (hv_l : HLLC.Val), S_in_l.ρ = ρ₁_l.setOpt (progVar x) (some hv_l) := by exact ⟨_, _, rfl⟩) :
    ∃ S₃_l, AssignSwapVarEnv x p S_in_l S₃_l ∧ StateRelEnv S₃_l S₃_r := by
  cases hswap with
  | @mk v_r v_p_r S₁_r h Ω₂_r hv_r? hv_p_r? ρ₃_r hfresh_r hres_r hlook_r hoverwrite_r hupd_r hev_v_r hev_vp_r href_r hsize_p_r hsize_v_r hty_bor_r =>
    rcases hform with ⟨ρ₁_l, hv_l_in, hρ_in_l⟩
    have hrval_r : v_r.canBeRval = Bool.true := hrval v_r (State.set_self _ _ _)
    have hswap_r : AssignSwapVarEnv x p
        (S₁_r.stepTo (S₁_r.Ω.set (.var x) v_r) (S₁_r.ρ.setOpt (progVar x) hv_r?))
        (S₁_r.stepTo (Ω₂_r.set (.var x) v_p_r) ρ₃_r) :=
      .mk hfresh_r hres_r hlook_r hoverwrite_r hupd_r hev_v_r hev_vp_r href_r hsize_p_r hsize_v_r hty_bor_r
    obtain ⟨_, v_p_l, Ω₂_l, _, ρ₃_l, ρ_out, _, _, _, _, _, _, _, _, hswap_l, _, _, _, _, _, _, hS₃_l, hrel_sw, hag_out⟩ :=
      AssignSwapVarEnv.preserves_rel_aux hS_in_l hρ_in_l hrel hfresh_r hres_r hlook_r hoverwrite_r
        hupd_r hsize_p_r hsize_v_r hty_bor_r hrval_r
    have hS_out := hrel_sw.preserves_wf hS₃_l
    have hS₃_r := assign_swap_wf (hrel.preserves_wf hS_in_l) hswap_r hrval
    have hrel_eq := StateRelEnv.envEquiv_of_wf_both hS_out hS₃_r
      (fun σ _ => (hag_out _ (progVar_ne_symVar x σ).symm (progVar_ne_symVar p.rootVar σ).symm).symm.trans
        (hswap_r.lookup?_symVar σ).symm)
      (fun A hA => by
        obtain ⟨x₀, b₀, hb⟩ := hS₃_r.abs_bound A hA
        have heq_b : ρ_out.lookup? (backVar A.absId) = ρ₃_r.lookup? (backVar A.absId) :=
          (hag_out _ (progVar_ne_backVar x A.absId).symm (progVar_ne_backVar p.rootVar A.absId).symm).symm.trans
            (hswap_r.lookup?_backVar A.absId).symm
        exact ⟨x₀, b₀, x₀, b₀, heq_b.trans hb, hb, .refl _⟩)
    exact ⟨{ Ω := Ω₂_l.set (.var x) v_p_l, ρ := ρ₃_l }, hswap_l, hrel_sw.trans hrel_eq⟩

theorem EvalRvalEnv.set_wf_of_none {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hrv : EvalRvalEnv m S rv v S') (hS : S.WF) (id : Ident) (hid : S'.Ω id = none) :
    (S'.Ω.set id v).WF :=
  (EvalRval.preserves_wf hS.wf_Ω hrv.toEvalRval).2 id hid

private theorem evalVal_some_sym_bound {Ω : State} {ρ : HLLCEnv} {v : Val} {hv : HLLC.Val} {σ : SymId}
    (h : EvalVal Ω ρ v (some hv)) (hsym : v.containsSym σ = Bool.true) :
    ∃ w, ρ.lookup? (symVar σ) = some w := by
  generalize hout : (some hv : Option HLLC.Val) = out at h
  induction h generalizing hv with
  | lit _ | borrowShr _ _ _ _ | borrowRes _ _ _ _ => simp [Val.containsSym] at hsym
  | sym σ₀ _ =>
    simp only [Val.containsSym, beq_iff_eq] at hsym
    subst hsym; exact ⟨hv, hout.symm⟩
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases hv₀? with
    | none => simp [pairHLLCOpt] at hout
    | some a =>
      cases hv₁? with
      | none => simp [pairHLLCOpt] at hout
      | some b =>
        simp only [Val.containsSym, Bool.or_eq_true] at hsym
        rcases hsym with h₀ | h₁
        · exact ih₀ h₀ rfl
        · exact ih₁ h₁ rfl
  | @left _ _ hv? _ ih | @right _ _ hv? _ ih =>
    cases hv? with
    | none => simp at hout
    | some a => exact ih (by simpa [Val.containsSym] using hsym) rfl
  | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih (by simpa [Val.containsSym] using hsym) hout
  | bot _ | loanMut _ _ | ignored _ => cases hout

private theorem envState_set_var_wf {S₁ : EnvState} {x : Var} {v : Val} {hv : HLLC.Val}
    (hS₁ : S₁.WF) (hx : S₁ (.var x) = none) (hwf_set : (S₁.Ω.set (.var x) v).WF)
    (hv_shr : ∀ ℓ, v.containsLoanShr ℓ = Bool.false)
    (hev : EvalVal S₁.Ω S₁.ρ v (some hv)) :
    (S₁.stepTo (S₁.Ω.set (.var x) v) (S₁.ρ.setOpt (progVar x) (some hv))).WF := by
  have hf_eq : ∀ ℓ, (S₁.Ω.set (.var x) v).findSharedLoanVal? ℓ = S₁.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS₁.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx.symm.trans hw) (hv_shr ℓ)
  refine ⟨{
    sym_bound := fun σ hnot => by
      dsimp only [EnvState.stepTo] at hnot ⊢
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
      rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hv_s | hΩ_s
      · exact evalVal_some_sym_bound hev hv_s
      · exact hS₁.sym_bound σ (fun hf => hf hΩ_s)
    abs_bound := fun A hA => by
      dsimp only [EnvState.stepTo] at hA ⊢
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x A.absId).symm]
      exact hS₁.abs_bound A hA
    no_tmp := HLLCEnv.noTmpVars_setOpt hS₁.no_tmp (progVar_ne_tmpVar x) (some hv) },
    hwf_set,
    fun ℓ => (hS₁.uniqueLoanShr ℓ).of_set_zero_general _
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hv_shr ℓ)),
    hS₁.loanShrClean.of_set_zero_general _ (Val.badLoanShrClean_eq_zero_of_no_loanShr hv_shr),
    hS₁.val_coherent.set_ident (fun ℓ _ => hf_eq ℓ)
      (fun _ => ⟨hv, rfl, EvalValWithPrev.of_evalVal_some (hev.congr_findSharedLoanVal?_eq hf_eq) (some hv)⟩)⟩

private def swapIdent (id₁ id₂ id : Ident) : Ident :=
  if id == id₁ then id₂ else if id == id₂ then id₁ else id

private theorem swapIdent_inv (id₁ id₂ id : Ident) :
    swapIdent id₁ id₂ (swapIdent id₁ id₂ id) = id := by
  by_cases h₁ : id = id₁
  · subst h₁
    by_cases h₁₂ : id = id₂
    · subst h₁₂; simp [swapIdent]
    · simp [swapIdent, beq_false_of_ne (Ne.symm h₁₂)]
  · by_cases h₂ : id = id₂
    · subst h₂; simp [swapIdent, beq_false_of_ne h₁]
    · simp [swapIdent, beq_false_of_ne h₁, beq_false_of_ne h₂]

private theorem state_wf_set_of_set {Ω : State} {id₁ id₂ : Ident} {v : Val}
    (hid₁ : Ω id₁ = none) (hid₂ : Ω id₂ = none) (hwf : (Ω.set id₁ v).WF) :
    (Ω.set id₂ v).WF := by
  refine State.WF.of_perm_ident (Ω₁ := Ω.set id₁ v) (Ω₂ := Ω.set id₂ v)
    (swapIdent id₁ id₂) (swapIdent_inv id₁ id₂) rfl (fun id => ?_) hwf
  by_cases h₁ : id = id₁
  · subst h₁
    by_cases h₁₂ : id = id₂
    · subst h₁₂; simp [swapIdent]
    · have hsw : swapIdent id id₂ id = id₂ := by simp [swapIdent]
      rw [hsw, State.set_ne _ _ (Ne.symm h₁₂), State.set_ne _ _ h₁₂, hid₂, hid₁]
  · by_cases h₂ : id = id₂
    · subst h₂
      have hsw : swapIdent id₁ id id = id₁ := by simp [swapIdent, beq_false_of_ne h₁]
      rw [hsw, State.set_self, State.set_self]
    · have hsw : swapIdent id₁ id₂ id = id := by simp [swapIdent, beq_false_of_ne h₁, beq_false_of_ne h₂]
      rw [hsw, State.set_ne _ _ h₁, State.set_ne _ _ h₂]

private theorem envState_wf_of_erase_var {S_in : EnvState} {ρ₁ : HLLCEnv} {x : Var} {v : Val}
    (hS_in : S_in.WF) (hρ_ne : ∀ z, z ≠ progVar x → S_in.ρ.lookup? z = ρ₁.lookup? z)
    (hx : S_in.Ω (.var x) = some v) (hrval : v.canBeRval = Bool.true) :
    ({ Ω := S_in.Ω.erase (.var x), ρ := ρ₁ } : EnvState).WF := by
  have hS_er := hS_in.erase (.var x) (fun w hw ℓ => by
    cases hx.symm.trans hw; exact Val.noLoans_of_canBeRval hrval ℓ)
  refine ⟨{
    sym_bound := fun σ hnot => by rw [← hρ_ne _ (progVar_ne_symVar x σ).symm]; exact hS_er.sym_bound σ hnot
    abs_bound := fun A hA => by rw [← hρ_ne _ (progVar_ne_backVar x A.absId).symm]; exact hS_er.abs_bound A hA
    no_tmp := fun idx => by rw [← hρ_ne _ (progVar_ne_tmpVar x idx).symm]; exact hS_er.no_tmp idx },
    hS_er.wf_Ω, hS_er.uniqueLoanShr, hS_er.loanShrClean, fun id w hg hnb => ?_⟩
  have hne : id ≠ .var x := fun he => by
    subst he; change (S_in.Ω.erase (.var x)) (.var x) = some w at hg; rw [State.erase_self] at hg; cases hg
  have hne_id : identToHLLC id ≠ progVar x :=
    fun he => hne (identToHLLC_inj.mp (he : identToHLLC id = identToHLLC (.var x)))
  obtain ⟨hv₀, hlk, hev⟩ := hS_er.val_coherent id w hg hnb
  exact ⟨hv₀, (hρ_ne _ hne_id).symm.trans hlk,
    hev.congr_sym_lookup (fun σ => (hρ_ne _ (progVar_ne_symVar x σ).symm).symm)⟩

private theorem stateRelEnv_of_wf_agree_live {Ω : State} {ρ₀ ρ₁ : HLLCEnv}
    (hS₀ : ({ Ω := Ω, ρ := ρ₀ } : EnvState).WF)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    (habs : ∀ A ∈ Ω.abs, ρ₀.lookup? (backVar A.absId) = ρ₁.lookup? (backVar A.absId))
    (htmp : ∀ idx, ρ₀.lookup? (tmpVar idx) = ρ₁.lookup? (tmpVar idx))
    (hid : ∀ id w, Ω id = some w → w.isBot = Bool.false →
      ρ₀.lookup? (identToHLLC id) = ρ₁.lookup? (identToHLLC id) ∨
      ∃ hv₁, ρ₁.lookup? (identToHLLC id) = some hv₁ ∧
        EvalValWithPrev Ω ρ₁ w (some hv₁) (some hv₁)) :
    StateRelEnv { Ω := Ω, ρ := ρ₀ } { Ω := Ω, ρ := ρ₁ } ∧
    StateRelEnv { Ω := Ω, ρ := ρ₁ } { Ω := Ω, ρ := ρ₀ } := by
  have hfwd : StateRelEnv { Ω := Ω, ρ := ρ₀ } { Ω := Ω, ρ := ρ₁ } := by
    refine StateRelEnv.envEquiv
      (fun σ hnot => let ⟨hv, h⟩ := hS₀.sym_bound σ hnot; ⟨hv, h, (hsym σ hnot).symm.trans h⟩)
      (fun A hA =>
        let ⟨x₀, b₀, h⟩ := hS₀.abs_bound A hA
        ⟨x₀, b₀, x₀, b₀, h, (habs A hA).symm.trans h, .refl _⟩)
      (fun id w hg hnb => ?_)
      htmp
    obtain ⟨hv₀, h₀, hev₀⟩ := hS₀.val_coherent id w hg hnb
    rcases hid id w hg hnb with heq | ⟨hv₁, h₁, hev₁⟩
    · exact ⟨hv₀, hv₀, h₀, heq.symm.trans h₀, ValLiveAgree.of_evalValWithPrev hev₀⟩
    · have hev₁' : EvalValWithPrev Ω ρ₀ w (some hv₁) (some hv₁) :=
        hev₁.congr_find_and_sym (fun _ => rfl)
          (fun σ hc => hsym σ (fun hf => hf (.inl ⟨id, w, hg, hc⟩)))
          (fun ℓ u σ hf hc => hsym σ (fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc)))
      exact ⟨hv₀, hv₁, h₀, h₁, ValLiveAgree.of_evalValWithPrev_both hev₀ hev₁'⟩
  have hS₁ : ({ Ω := Ω, ρ := ρ₁ } : EnvState).WF := hfwd.preserves_wf hS₀
  refine ⟨hfwd, StateRelEnv.envEquiv_of_wf_both hS₁ hS₀ (fun σ hnot => (hsym σ hnot).symm) ?_⟩
  intro A hA
  obtain ⟨x₀, b₀, h⟩ := hS₀.abs_bound A hA
  exact ⟨x₀, b₀, x₀, b₀, (habs A hA).symm.trans h, h, .refl _⟩

private theorem assignWrite_var_to_unnamed
    {S₁_l S₁_r : EnvState} {Ω₂_l Ω₂_r : State} {ρ₃_l ρ_out ρ'_r : HLLCEnv}
    {x : Var} {p : Place} {h : Hole} {v_r v_p_l v_p_r : Val} {u_r : Unnamed}
    (hS₁_r : S₁_r.WF) (hne_xp : x ≠ p.rootVar) (hx_ρ_r : S₁_r.ρ.lookup? (progVar x) = none)
    (hrval_r : v_r.canBeRval = Bool.true)
    (hres_r : ResolvePlace S₁_r.Ω .mut p h) (hlook_r : S₁_r.Ω.lookup h = some v_p_r)
    (hupd_r : S₁_r.Ω.update h v_r = some Ω₂_r)
    (hx₂_l : Ω₂_l (.var x) = none) (hx₂_r : Ω₂_r (.var x) = none)
    (hfresh_r : Ω₂_r (.unnamed u_r) = none)
    (hwrite_r : ApplyAssignWriteEnv S₁_r.Ω Ω₂_r p h v_p_r u_r S₁_r.ρ ρ'_r)
    (hS₃_r : (S₁_r.stepTo (Ω₂_r.set (.unnamed u_r) v_p_r) ρ'_r).WF)
    (hS₃_sw_l : ({ Ω := Ω₂_l.set (.var x) v_p_l, ρ := ρ₃_l } : EnvState).WF)
    (hsym_sw_l : ∀ σ, ρ₃_l.lookup? (symVar σ) = S₁_l.ρ.lookup? (symVar σ))
    (habs_sw_l : ∀ a, ρ₃_l.lookup? (backVar a) = S₁_l.ρ.lookup? (backVar a))
    (hrel_sw : StateRelEnv { Ω := Ω₂_l.set (.var x) v_p_l, ρ := ρ₃_l } { Ω := Ω₂_r.set (.var x) v_p_r, ρ := ρ_out })
    (hsym_out : ∀ σ, ρ_out.lookup? (symVar σ) = S₁_r.ρ.lookup? (symVar σ))
    (habs_out : ∀ a, ρ_out.lookup? (backVar a) = S₁_r.ρ.lookup? (backVar a)) :
    ∃ (u_l : Unnamed) (ρ_u_l ρ_u_r : HLLCEnv),
      Ω₂_l (.unnamed u_l) = none ∧ Ω₂_r (.unnamed u_l) = none ∧
      (∀ σ, ρ_u_l.lookup? (symVar σ) = S₁_l.ρ.lookup? (symVar σ)) ∧
      (∀ a, ρ_u_l.lookup? (backVar a) = S₁_l.ρ.lookup? (backVar a)) ∧
      (∀ idx, ρ_u_l.lookup? (tmpVar idx) = none) ∧
      (∀ id w, (Ω₂_l.set (.unnamed u_l) v_p_l) id = some w → w.isBot = Bool.false →
        ∃ hv₁, ρ_u_l.lookup? (identToHLLC id) = some hv₁ ∧
          EvalValWithPrev (Ω₂_l.set (.var x) v_p_l) ρ₃_l w (some hv₁) (some hv₁)) ∧
      (∀ z, z ≠ anonVar u_l → z ≠ anonVar u_r → ρ_u_r.lookup? z = ρ'_r.lookup? z) ∧
      StateRelEnv { Ω := Ω₂_l.set (.unnamed u_l) v_p_l, ρ := ρ_u_l }
        { Ω := Ω₂_r.set (.unnamed u_l) v_p_r, ρ := ρ_u_r } := by
  let B_l : EnvState := { Ω := Ω₂_l, ρ := ρ₃_l.erase (progVar x) }
  let B_r : EnvState := { Ω := Ω₂_r, ρ := ρ'_r.erase (anonVar u_r) }
  let hv_l_opt : Option HLLC.Val := if v_p_l.isBot then none else ρ₃_l.lookup? (progVar x)
  let hv_r_opt : Option HLLC.Val := if v_p_r.isBot then none else ρ'_r.lookup? (anonVar u_r)
  have hx_Br : B_r.ρ.lookup? (progVar x) = none := by
    dsimp only [B_r]; rw [HLLCEnv.lookup?_erase]; simp only [progVar_ne_anonVar x u_r, ↓reduceIte]
    have hne_pr : progVar x ≠ identToHLLC (.var p.rootVar) := mt progVar_inj.mp hne_xp
    cases hwrite_r with
    | isBot _ href => exact (href.lookup?_ne hne_pr).trans hx_ρ_r
    | notBot _ _ href =>
      exact (href.lookup?_ne hne_pr).trans
        ((HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_anonVar x u_r) _).trans hx_ρ_r)
  let S_var_l := B_l.stepTo (B_l.Ω.set (.var x) v_p_l) (B_l.ρ.setOpt (progVar x) hv_l_opt)
  have hvar_l_ne : ∀ z, z ≠ progVar x → S_var_l.ρ.lookup? z = ρ₃_l.lookup? z := fun z hz => by
    dsimp only [S_var_l, B_l, EnvState.stepTo]; rw [HLLCEnv.lookup?_setOpt_of_ne _ hz]; simp [hz]
  have hrel_sw_var_l := stateRelEnv_of_wf_agree_live hS₃_sw_l
    (fun σ _ => (hvar_l_ne _ (progVar_ne_symVar x σ).symm).symm)
    (fun A _ => (hvar_l_ne _ (progVar_ne_backVar x A.absId).symm).symm)
    (fun idx => (hvar_l_ne _ (progVar_ne_tmpVar x idx).symm).symm)
    (fun id w hg hnb => .inl (by
      by_cases hx_id : id = .var x
      · subst hx_id; rw [State.set_self] at hg; cases hg
        obtain ⟨hv₀, hlk, _⟩ := hS₃_sw_l.val_coherent (.var x) v_p_l (State.set_self _ _ _) hnb
        change ρ₃_l.lookup? (progVar x) = some hv₀ at hlk
        dsimp only [S_var_l, B_l, hv_l_opt, EnvState.stepTo, identToHLLC]; simp [hnb, hlk, HLLCEnv.setOpt]
      · exact (hvar_l_ne _ (mt (identToHLLC_inj (id₂ := .var x)).mp hx_id)).symm))
  have hS_var_l : S_var_l.WF := hrel_sw_var_l.1.preserves_wf hS₃_sw_l
  let S_var_r := B_r.stepTo (B_r.Ω.set (.var x) v_p_r) (B_r.ρ.setOpt (progVar x) hv_r_opt)
  have hS_out := hrel_sw.preserves_wf hS₃_sw_l
  have hvar_r_ne : ∀ z, z ≠ progVar x → z ≠ anonVar u_r → S_var_r.ρ.lookup? z = ρ'_r.lookup? z :=
    fun z hzx hzu => by dsimp only [S_var_r, B_r, EnvState.stepTo]; rw [HLLCEnv.lookup?_setOpt_of_ne _ hzx]; simp [hzu]
  have hsym_var_r : ∀ σ, S_var_r.ρ.lookup? (symVar σ) = ρ'_r.lookup? (symVar σ) :=
    fun σ => hvar_r_ne _ (progVar_ne_symVar x σ).symm (anonVar_ne_symVar u_r σ).symm
  have hnotShr_p := hres_r.insideSharedValue_false_of_ne_imm (by decide)
  have hv_cnt_r : ∀ ℓ, v_r.countLoanShr ℓ = 0 := fun ℓ =>
    Val.countLoanShr_eq_zero_of_containsLoanShr_false (Val.containsLoanShr_false_of_canBeRval hrval_r ℓ)
  have hf_var_ur_r : ∀ ℓ, (Ω₂_r.set (.var x) v_p_r).findSharedLoanVal? ℓ =
      (Ω₂_r.set (.unnamed u_r) v_p_r).findSharedLoanVal? ℓ := fun ℓ =>
    (findSharedLoanVal?_hole_relocate hS₁_r.wf_Ω.allUniqueAbs hS₁_r.uniqueLoanShr hnotShr_p
      hlook_r hupd_r hx₂_r (hv_cnt_r ℓ) (Nat.le_refl _) rfl).trans
    (findSharedLoanVal?_hole_relocate hS₁_r.wf_Ω.allUniqueAbs hS₁_r.uniqueLoanShr hnotShr_p
      hlook_r hupd_r hfresh_r (hv_cnt_r ℓ) (Nat.le_refl _) rfl).symm
  have hrel_var_r := (stateRelEnv_of_wf_agree_live hS_out
    (fun σ _ => (hsym_out σ).trans ((hwrite_r.lookup?_symVar σ).symm.trans (hsym_var_r σ).symm))
    (fun A _ => (habs_out A.absId).trans ((hwrite_r.lookup?_backVar A.absId).symm.trans
      (hvar_r_ne _ (progVar_ne_backVar x A.absId).symm (anonVar_ne_backVar u_r A.absId).symm).symm))
    (fun idx => (hS_out.no_tmp idx).trans ((hS₃_r.no_tmp idx).symm.trans
      (hvar_r_ne _ (progVar_ne_tmpVar x idx).symm (anonVar_ne_tmpVar u_r idx).symm).symm))
    (fun id w hg hnb => .inr (by
      by_cases hx_id : id = .var x
      · subst hx_id; rw [State.set_self] at hg; cases hg
        obtain ⟨hv₁, hlk₁, hev₁⟩ := hS₃_r.val_coherent (.unnamed u_r) v_p_r (State.set_self _ _ _) hnb
        change ρ'_r.lookup? (anonVar u_r) = some hv₁ at hlk₁
        exact ⟨hv₁, by dsimp only [S_var_r, B_r, hv_r_opt, EnvState.stepTo, identToHLLC]; simp [hnb, hlk₁, HLLCEnv.setOpt],
          (hev₁.congr_findSharedLoanVal?_eq hf_var_ur_r).congr_sym_lookup hsym_var_r⟩
      · rw [State.set_ne _ _ hx_id] at hg
        have hu_id : id ≠ .unnamed u_r := fun he => by subst he; rw [hfresh_r] at hg; cases hg
        have hg_ur : (Ω₂_r.set (.unnamed u_r) v_p_r) id = some w := by rwa [State.set_ne _ _ hu_id]
        obtain ⟨hv₁, hlk₁, hev₁⟩ := hS₃_r.val_coherent id w hg_ur hnb
        exact ⟨hv₁, (hvar_r_ne _ (mt (identToHLLC_inj (id₂ := .var x)).mp hx_id)
          (mt (identToHLLC_inj (id₂ := .unnamed u_r)).mp hu_id)).trans hlk₁,
          (hev₁.congr_findSharedLoanVal?_eq hf_var_ur_r).congr_sym_lookup hsym_var_r⟩))).1
  obtain ⟨u_l, hu_l, hu_r, _, _, hrel_u⟩ := StateRelEnv.exists_unnamed_of_setOpt_var
    hx₂_l hx₂_r (by simp [B_l]) hx_Br hS_var_l (hrel_sw_var_l.2.trans (hrel_sw.trans hrel_var_r))
  have hul_ne : ∀ z, z ≠ anonVar u_l → z ≠ progVar x →
      (B_l.ρ.setOpt (anonVar u_l) hv_l_opt).lookup? z = ρ₃_l.lookup? z :=
    fun z hzu hzx => by dsimp only [B_l]; rw [HLLCEnv.lookup?_setOpt_of_ne _ hzu]; simp [hzx]
  refine ⟨u_l, B_l.ρ.setOpt (anonVar u_l) hv_l_opt, B_r.ρ.setOpt (anonVar u_l) hv_r_opt, hu_l, hu_r,
    fun σ => (hul_ne _ (anonVar_ne_symVar u_l σ).symm (progVar_ne_symVar x σ).symm).trans (hsym_sw_l σ),
    fun a => (hul_ne _ (anonVar_ne_backVar u_l a).symm (progVar_ne_backVar x a).symm).trans (habs_sw_l a),
    fun idx => (hul_ne _ (anonVar_ne_tmpVar u_l idx).symm (progVar_ne_tmpVar x idx).symm).trans (hS₃_sw_l.no_tmp idx),
    fun id w hg hnb => ?_,
    fun z hzul hzur => by dsimp only [B_r]; rw [HLLCEnv.lookup?_setOpt_of_ne _ hzul]; simp [hzur],
    hrel_u⟩
  by_cases hu_id : id = .unnamed u_l
  · subst hu_id; rw [State.set_self] at hg; cases hg
    obtain ⟨hv₁, hlk₁, hev₁⟩ := hS₃_sw_l.val_coherent (.var x) v_p_l (State.set_self _ _ _) hnb
    change ρ₃_l.lookup? (progVar x) = some hv₁ at hlk₁
    exact ⟨hv₁, by dsimp only [B_l, hv_l_opt, identToHLLC]; simp [hnb, hlk₁, HLLCEnv.setOpt], hev₁⟩
  · rw [State.set_ne _ _ hu_id] at hg
    have hx_id : id ≠ .var x := fun he => by subst he; rw [hx₂_l] at hg; cases hg
    have hg_sw : (Ω₂_l.set (.var x) v_p_l) id = some w := by rwa [State.set_ne _ _ hx_id]
    obtain ⟨hv₁, hlk₁, hev₁⟩ := hS₃_sw_l.val_coherent id w hg_sw hnb
    exact ⟨hv₁, (hul_ne _ (mt (identToHLLC_inj (id₂ := .unnamed u_l)).mp hu_id)
      (mt (identToHLLC_inj (id₂ := .var x)).mp hx_id)).trans hlk₁, hev₁⟩

private theorem assignWrite_of_setOpt_var_rel
    {S₁_l S₁_r : EnvState} {Ω₂_r : State} {x : Var} {p : Place} {h : Hole}
    {v_l v_r v_p_r : Val} {u_r : Unnamed} {ρ'_r : HLLCEnv} {hv_l hv_r : HLLC.Val}
    (hS₁_l : S₁_l.WF) (hx_l : S₁_l (.var x) = none) (hx_r : S₁_r (.var x) = none)
    (hx_ρ_r : S₁_r.ρ.lookup? (progVar x) = none)
    (hset_wf : ∀ id : Ident, S₁_l.Ω id = none → (S₁_l.Ω.set id v_l).WF)
    (hev_l : EvalVal S₁_l.Ω S₁_l.ρ v_l (some hv_l))
    (hev_r : EvalVal S₁_r.Ω S₁_r.ρ v_r (some hv_r))
    (hrel_in : StateRelEnv
      (S₁_l.stepTo (S₁_l.Ω.set (.var x) v_l) (S₁_l.ρ.setOpt (progVar x) (some hv_l)))
      (S₁_r.stepTo (S₁_r.Ω.set (.var x) v_r) (S₁_r.ρ.setOpt (progVar x) (some hv_r))))
    (hrval_r : v_r.canBeRval = Bool.true)
    (hres_r : ResolvePlace S₁_r.Ω .mut p h) (hlook_r : S₁_r.Ω.lookup h = some v_p_r)
    (hoverwrite_r : v_p_r.canOverwriteInAssign = Bool.true)
    (hupd_r : S₁_r.Ω.update h v_r = some Ω₂_r) (hfresh_r : Ω₂_r (.unnamed u_r) = none)
    (hwrite_r : ApplyAssignWriteEnv S₁_r.Ω Ω₂_r p h v_p_r u_r S₁_r.ρ ρ'_r)
    (hsize_p_r : v_p_r.sizeof = p.ty.sizeof) (hsize_v_r : v_r.sizeof = p.ty.sizeof)
    (hty_bor_r : h.insideBorrowedValue = Bool.true → EqUpToRegions v_r.ty v_p_r.ty) :
    ∃ S₃_l, AssignWriteEnv S₁_l p v_l S₃_l ∧
      StateRelEnv S₃_l (S₁_r.stepTo (Ω₂_r.set (.unnamed u_r) v_p_r) ρ'_r) := by
  obtain ⟨hroot_p, _, _, _, _⟩ := ResolvePlace.root_and_flags_of_ne_imm hres_r (by decide)
  have hne_xp : x ≠ p.rootVar := fun he => by
    subst he; obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook_r
    rw [hroot_p] at hv₀; simp [Hole.ofRoot, State.lookup, hx_r] at hv₀
  obtain ⟨v_l', hx_in_l', href_v⟩ := hrel_in.lookup_refinesAtHole (h := .id (.var x)) (x := x) rfl rfl (State.set_self _ _ _)
  change (S₁_l.Ω.set (.var x) v_l) (.var x) = some v_l' at hx_in_l'
  rw [State.set_self] at hx_in_l'; cases hx_in_l'
  have hrval_l : v_l.canBeRval = Bool.true := href_v.2.2.2.2.2.2.1 hrval_r
  have hv_shr_l := Val.containsLoanShr_false_of_canBeRval hrval_l
  have hv_shr_r := Val.containsLoanShr_false_of_canBeRval hrval_r
  have hS_in_l := envState_set_var_wf hS₁_l hx_l (hset_wf (.var x) hx_l) hv_shr_l hev_l
  have hS_in_r := hrel_in.preserves_wf hS_in_l
  have hS₁_r : S₁_r.WF := by
    have h := envState_wf_of_erase_var hS_in_r
      (fun z hz => HLLCEnv.lookup?_setOpt_of_ne S₁_r.ρ hz (some hv_r)) (State.set_self _ _ _) hrval_r
    simpa only [EnvState.stepTo, State.erase_set_of_none hx_r v_r] using h
  have hne_root_ur : h.root ≠ .id (.unnamed u_r) := by rw [hroot_p]; nofun
  have hu_r_init : S₁_r.Ω (.unnamed u_r) = none := by
    rw [← State.update_apply_ne_root hupd_r hne_root_ur]; exact hfresh_r
  have hS₃_r := assign_write_wf hS₁_r hres_r hlook_r hupd_r hfresh_r hwrite_r
    (state_wf_set_of_set hx_r hu_r_init hS_in_r.wf_Ω) hv_shr_r
    (fun σ hc => evalVal_some_sym_bound hev_r hc) ⟨hv_r, hev_r⟩
  obtain ⟨v_l_g, v_p_l, Ω₂_l, hv_p_l?, ρ₃_l, ρ_out, hx_g, _, _, hres_l, hlook_l, hoverwrite_l,
    hupd_l, hev_vp_l, hswap_l, hx₂_l, hx₂_r, hsize_p_l, hsize_v_l, hty_bor_l, hnoOuter_r,
    hS₃_sw_l, hrel_sw, hag_out⟩ :=
    AssignSwapVarEnv.preserves_rel_aux hS_in_l rfl hrel_in hx_r hres_r hlook_r hoverwrite_r
      hupd_r hsize_p_r hsize_v_r hty_bor_r hrval_r
  dsimp only [EnvState.stepTo] at hx_g hres_l hlook_l hupd_l hev_vp_l
  rw [State.set_self] at hx_g; cases hx_g
  rw [State.erase_set_of_none hx_l v_l] at hres_l hlook_l hupd_l hev_vp_l
  have hsym_sw_l : ∀ σ, ρ₃_l.lookup? (symVar σ) = S₁_l.ρ.lookup? (symVar σ) := fun σ =>
    (hswap_l.lookup?_symVar σ).trans (HLLCEnv.lookup?_setOpt_of_ne S₁_l.ρ (progVar_ne_symVar x σ).symm (some hv_l))
  have habs_sw_l : ∀ a, ρ₃_l.lookup? (backVar a) = S₁_l.ρ.lookup? (backVar a) := fun a =>
    (hswap_l.lookup?_backVar a).trans (HLLCEnv.lookup?_setOpt_of_ne S₁_l.ρ (progVar_ne_backVar x a).symm (some hv_l))
  have hsym_out : ∀ σ, ρ_out.lookup? (symVar σ) = S₁_r.ρ.lookup? (symVar σ) := fun σ =>
    (hag_out _ (progVar_ne_symVar x σ).symm (progVar_ne_symVar p.rootVar σ).symm).symm.trans
      (HLLCEnv.lookup?_setOpt_of_ne S₁_r.ρ (progVar_ne_symVar x σ).symm (some hv_r))
  have habs_out : ∀ a, ρ_out.lookup? (backVar a) = S₁_r.ρ.lookup? (backVar a) := fun a =>
    (hag_out _ (progVar_ne_backVar x a).symm (progVar_ne_backVar p.rootVar a).symm).symm.trans
      (HLLCEnv.lookup?_setOpt_of_ne S₁_r.ρ (progVar_ne_backVar x a).symm (some hv_r))
  obtain ⟨u_l, ρ_u_l, ρ_u_r, hu_l, hu_r, hsym_ul, habs_ul, htmp_ul, hid_ul, hlook_ur, hrel_u⟩ :=
    assignWrite_var_to_unnamed hS₁_r hne_xp hx_ρ_r hrval_r hres_r hlook_r hupd_r hx₂_l hx₂_r
      hfresh_r hwrite_r hS₃_r hS₃_sw_l hsym_sw_l habs_sw_l hrel_sw hsym_out habs_out
  have hnotShr_l := hres_l.insideSharedValue_false_of_ne_imm (by decide)
  have hnotAbs_l := hres_l.insideAbs_false_of_ne_imm (by decide)
  have hne_root_ul : h.root ≠ .id (.unnamed u_l) := by rw [hroot_p]; nofun
  have hu_l_init : S₁_l.Ω (.unnamed u_l) = none := by
    rw [← State.update_apply_ne_root hupd_l hne_root_ul]; exact hu_l
  have hwf_set_ul := hset_wf (.unnamed u_l) hu_l_init
  have hv_cnt_l : ∀ ℓ, v_l.countLoanShr ℓ = 0 :=
    fun ℓ => Val.countLoanShr_eq_zero_of_containsLoanShr_false (hv_shr_l ℓ)
  have hWF_ul := State.WF.of_assign_write hwf_set_ul hlook_l hupd_l hu_l
    (Or.inr (ResolvePlace.ne_step_loanShr_of_mut hres_l)) hnotAbs_l hnotShr_l
  have hu_ul : (Ω₂_l.set (.unnamed u_l) v_p_l).UniqueLoanShr := fun ℓ =>
    (hS₁_l.uniqueLoanShr ℓ).of_hole_move_to_set (valHoleAdditive_countLoanShr ℓ) hlook_l hupd_l
      (hS₁_l.wf_Ω.allUniqueAbs.uniqueAbsIn h) (hv_cnt_l ℓ) hu_l (Nat.le_refl _)
  have hf_ul : ∀ ℓ, (Ω₂_l.set (.unnamed u_l) v_p_l).findSharedLoanVal? ℓ = S₁_l.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => findSharedLoanVal?_hole_relocate hS₁_l.wf_Ω.allUniqueAbs hS₁_l.uniqueLoanShr
      hnotShr_l hlook_l hupd_l hu_l (hv_cnt_l ℓ) (Nat.le_refl _) rfl
  have hf_ul_sw : ∀ ℓ, (Ω₂_l.set (.unnamed u_l) v_p_l).findSharedLoanVal? ℓ =
      (Ω₂_l.set (.var x) v_p_l).findSharedLoanVal? ℓ := fun ℓ =>
    (hf_ul ℓ).trans (findSharedLoanVal?_hole_relocate hS₁_l.wf_Ω.allUniqueAbs hS₁_l.uniqueLoanShr
      hnotShr_l hlook_l hupd_l hx₂_l (hv_cnt_l ℓ) (Nat.le_refl _) rfl).symm
  have hex_write_l : ∃ ρ'_l, ApplyAssignWriteEnv S₁_l.Ω Ω₂_l p h v_p_l u_l S₁_l.ρ ρ'_l := by
    cases hbot : v_p_l.isBot with
    | true =>
      obtain ⟨ρ'_l, href_h⟩ := refreshHoleRootEnv_exists_of_relocate_sw hS₁_l hWF_ul hu_ul
        (.id (.var p.rootVar)) S₁_l.ρ hf_ul (fun _ => rfl)
      cases href_h with | someRoot hr hr' => cases hr; exact ⟨ρ'_l, .isBot hbot hr'⟩ | noneRoot hr => cases hr
    | false =>
      obtain ⟨ρ'_l, href_h⟩ := refreshHoleRootEnv_exists_of_relocate_sw hS₁_l hWF_ul hu_ul
        (.id (.var p.rootVar)) (S₁_l.ρ.setOpt (anonVar u_l) hv_p_l?) hf_ul
        (fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u_l σ).symm _)
      cases href_h with | someRoot hr hr' => cases hr; exact ⟨ρ'_l, .notBot hbot hev_vp_l hr'⟩ | noneRoot hr => cases hr
  obtain ⟨ρ'_l, hwrite_l⟩ := hex_write_l
  have hS₃_l := assign_write_wf hS₁_l hres_l hlook_l hupd_l hu_l hwrite_l hwf_set_ul hv_shr_l
    (fun σ hc => evalVal_some_sym_bound hev_l hc) ⟨hv_l, hev_l⟩
  have hrel_l_u := (stateRelEnv_of_wf_agree_live hS₃_l
    (fun σ _ => (hwrite_l.lookup?_symVar σ).trans (hsym_ul σ).symm)
    (fun A _ => (hwrite_l.lookup?_backVar A.absId).trans (habs_ul A.absId).symm)
    (fun idx => (hS₃_l.no_tmp idx).trans (htmp_ul idx).symm)
    (fun id w hg hnb => .inr (by
      obtain ⟨hv₁, hlk₁, hev₁⟩ := hid_ul id w hg hnb
      exact ⟨hv₁, hlk₁, (hev₁.congr_findSharedLoanVal?_eq hf_ul_sw).congr_sym_lookup
        (fun σ => (hsym_ul σ).trans (hsym_sw_l σ).symm)⟩))).1
  have hrel_u_r := StateRelEnv.rename_unnamed rfl rfl hu_r hfresh_r hnoOuter_r
    (hrel_u.preserves_wf (hrel_l_u.preserves_wf hS₃_l))
    (fun hnb => hS₃_r.val_coherent (.unnamed u_r) v_p_r (State.set_self _ _ _) hnb) hlook_ur
  exact ⟨S₁_l.stepTo (Ω₂_l.set (.unnamed u_l) v_p_l) ρ'_l,
    .mk hres_l hlook_l hoverwrite_l hupd_l hu_l hwrite_l hsize_p_l hsize_v_l hty_bor_l,
    hrel_l_u.trans (hrel_u.trans hrel_u_r)⟩

/-- **Lemma C.2 (`AssignWriteEnv.preserves_rel`, arXiv:2404.02680)**:
    If `ValStateRelEnv v_l S₁_l v_r S₁_r` and `AssignWriteEnv S₁_r p v_r S₃_r`
    with `v_r.canBeRval = Bool.true`,
    then there exists `S₃_l` such that `AssignWriteEnv S₁_l p v_l S₃_l` and `StateRelEnv S₃_l S₃_r`. -/
theorem AssignWriteEnv.preserves_rel {S₁_l S₁_r S₃_r : EnvState} {p : Place} {v_l v_r : Val}
    (hS₁_l : S₁_l.WF)
    (hval : ValStateRelEnv v_l S₁_l v_r S₁_r)
    (hwrite : AssignWriteEnv S₁_r p v_r S₃_r)
    (hrval : v_r.canBeRval = Bool.true := by decide)
    (hev_l : ∃ hv_l, EvalVal S₁_l.Ω S₁_l.ρ v_l (some hv_l) := by first | decide | assumption)
    (hev_r : ∃ hv_r, EvalVal S₁_r.Ω S₁_r.ρ v_r (some hv_r) := by first | decide | assumption)
    (hset_wf : ∀ id : Ident, S₁_l.Ω id = none → (S₁_l.Ω.set id v_l).WF := by
      intro id hid
      first | assumption | (apply EvalRvalEnv.set_wf_of_none (id := id) (hid := hid); assumption; assumption)) :
    ∃ S₃_l, AssignWriteEnv S₁_l p v_l S₃_l ∧ StateRelEnv S₃_l S₃_r := by
  cases hwrite with
  | mk hres_r hlook_r hoverwrite_r hupd_r hfresh_r hwrite_r hsize_p_r hsize_v_r hty_bor_r =>
    obtain ⟨x, _, hx_l, hx_r, _, hx_ρ_r⟩ := EnvState.exists_fresh_var_ne S₁_l S₁_r p.rootVar
    rcases hev_l with ⟨hv_l, hev_l⟩
    rcases hev_r with ⟨hv_r, hev_r⟩
    exact assignWrite_of_setOpt_var_rel hS₁_l hx_l hx_r hx_ρ_r hset_wf hev_l hev_r
      (hval x (some hv_l) (some hv_r) hx_l hx_r hev_l hev_r) hrval
      hres_r hlook_r hoverwrite_r hupd_r hfresh_r hwrite_r hsize_p_r hsize_v_r hty_bor_r

/-- `PopReturnEnv` preserves `StateRelEnv` in `.llbcPlus`. -/
theorem PopReturnEnv.preserves_rel {S₀_l S₀_r S'_r : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hS₀_l : S₀_l.WF)
    (hrel : StateRelEnv S₀_l S₀_r)
    (hpop : PopReturnEnv .llbcPlus S₀_r retVar retTy dest S'_r) :
    ∃ S'_l, PopReturnEnv .llbcPlus S₀_l retVar retTy dest S'_l ∧ StateRelEnv S'_l S'_r := by
  cases hpop with
  | mk hmove_r hres_r hlook_r hoverwrite_r hupd_r hfresh_r hwrite_r hsize_p_r hsize_v_r hty_bor_r =>
    cases hmove_r with
    | move hres_mv hlook_mv hcanMove_r hupd_mv hsize_mv =>
      cases hres_mv with
      | base _ =>
        change S₀_r.Ω (.var retVar) = some _ at hlook_mv
        simp only [State.update, Option.some.injEq] at hupd_mv; subst hupd_mv
        dsimp only [EnvState.stepTo] at hres_r hlook_r hupd_r hwrite_r
        rw [State.erase_set_self] at hres_r hlook_r hupd_r hwrite_r
        have hS₀_r := hrel.preserves_wf hS₀_l
        obtain ⟨v_ret_l, hlook_mv_l, href_ret⟩ :=
          hrel.lookup_refinesAtHole (h := .id (.var retVar)) (x := retVar) rfl rfl hlook_mv
        change S₀_l.Ω (.var retVar) = some v_ret_l at hlook_mv_l
        have hcanMove_l := href_ret.2.2.1 hcanMove_r
        have hrval_r := Val.canBeRval_of_canTakeMutBor hcanMove_r
        have hrval_l := Val.canBeRval_of_canTakeMutBor hcanMove_l
        have hnb_r := (Val.badInShared_and_clean_of_canTakeMutBor hcanMove_r).2.2
        have hnb_l := (Val.badInShared_and_clean_of_canTakeMutBor hcanMove_l).2.2
        let E_l : EnvState := { Ω := S₀_l.Ω.erase (.var retVar), ρ := S₀_l.ρ.erase (progVar retVar) }
        let E_r : EnvState := { Ω := S₀_r.Ω.erase (.var retVar), ρ := S₀_r.ρ.erase (progVar retVar) }
        have hE_l_wf : E_l.WF := envState_wf_of_erase_var hS₀_l
          (fun z hz => by simp [hz]) hlook_mv_l hrval_l
        obtain ⟨hv_l, hlk_l, hev_coh_l⟩ := hS₀_l.val_coherent (.var retVar) v_ret_l hlook_mv_l hnb_l
        obtain ⟨hv_r, hlk_r, hev_coh_r⟩ := hS₀_r.val_coherent (.var retVar) _ hlook_mv hnb_r
        obtain ⟨_, hev_l_in⟩ := hS₀_l.evalVal_some (Val.hasNoBotLoanMutIgnored_of_canBeRval hrval_l)
          (fun σ hc => hS₀_l.sym_bound σ (fun hf => hf (.inl ⟨.var retVar, v_ret_l, hlook_mv_l, hc⟩)))
          (fun ℓ hc => .inl ⟨.var retVar, v_ret_l, hlook_mv_l, hc⟩)
        obtain ⟨_, hev_r_in⟩ := hS₀_r.evalVal_some (Val.hasNoBotLoanMutIgnored_of_canBeRval hrval_r)
          (fun σ hc => hS₀_r.sym_bound σ (fun hf => hf (.inl ⟨.var retVar, _, hlook_mv, hc⟩)))
          (fun ℓ hc => .inl ⟨.var retVar, _, hlook_mv, hc⟩)
        cases (EvalValWithPrev.of_evalVal_some hev_l_in (some hv_l)).det hev_coh_l
        cases (EvalValWithPrev.of_evalVal_some hev_r_in (some hv_r)).det hev_coh_r
        have hf_er_l : ∀ ℓ, E_l.Ω.findSharedLoanVal? ℓ = S₀_l.Ω.findSharedLoanVal? ℓ := fun ℓ =>
          State.findSharedLoanVal?_eq_of_erase_no_loanShr (hS₀_l.uniqueLoanShr ℓ) (fun z hz => by
            cases hlook_mv_l.symm.trans hz; exact Val.containsLoanShr_false_of_canBeRval hrval_l ℓ)
        have hf_er_r : ∀ ℓ, E_r.Ω.findSharedLoanVal? ℓ = S₀_r.Ω.findSharedLoanVal? ℓ := fun ℓ =>
          State.findSharedLoanVal?_eq_of_erase_no_loanShr (hS₀_r.uniqueLoanShr ℓ) (fun z hz => by
            cases hlook_mv.symm.trans hz; exact Val.containsLoanShr_false_of_canBeRval hrval_r ℓ)
        have hev_l : EvalVal E_l.Ω E_l.ρ v_ret_l (some hv_l) :=
          (hev_l_in.congr_findSharedLoanVal?_eq hf_er_l).congr_sym_lookup
            (fun σ => by dsimp only [E_l]; simp [(progVar_ne_symVar retVar σ).symm])
        have hev_r : EvalVal E_r.Ω E_r.ρ _ (some hv_r) :=
          (hev_r_in.congr_findSharedLoanVal?_eq hf_er_r).congr_sym_lookup
            (fun σ => by dsimp only [E_r]; simp [(progVar_ne_symVar retVar σ).symm])
        have hlk_eq_l : ∀ z, S₀_l.ρ.lookup? z = (E_l.ρ.setOpt (progVar retVar) (some hv_l)).lookup? z := fun z => by
          by_cases hz : z = progVar retVar
          · subst hz; simpa [E_l, HLLCEnv.setOpt, identToHLLC] using hlk_l
          · dsimp only [E_l]; rw [HLLCEnv.lookup?_setOpt_of_ne _ hz]; simp [hz]
        have hlk_eq_r : ∀ z, S₀_r.ρ.lookup? z = (E_r.ρ.setOpt (progVar retVar) (some hv_r)).lookup? z := fun z => by
          by_cases hz : z = progVar retVar
          · subst hz; simpa [E_r, HLLCEnv.setOpt, identToHLLC] using hlk_r
          · dsimp only [E_r]; rw [HLLCEnv.lookup?_setOpt_of_ne _ hz]; simp [hz]
        have hrel_l_in : StateRelEnv (E_l.stepTo (E_l.Ω.set (.var retVar) v_ret_l) (E_l.ρ.setOpt (progVar retVar) (some hv_l))) S₀_l := by
          have h := (stateRelEnv_of_wf_agree_live hS₀_l (fun σ _ => hlk_eq_l _) (fun A _ => hlk_eq_l _)
            (fun idx => hlk_eq_l _) (fun id _ _ _ => .inl (hlk_eq_l _))).2
          simpa only [E_l, EnvState.stepTo, State.set_erase_self_of_some hlook_mv_l] using h
        have hrel_r_in := (fun {w} (hmv : S₀_r.Ω (.var retVar) = some w) =>
          show StateRelEnv S₀_r (E_r.stepTo (E_r.Ω.set (.var retVar) w) (E_r.ρ.setOpt (progVar retVar) (some hv_r))) by
            have h := (stateRelEnv_of_wf_agree_live hS₀_r (fun σ _ => hlk_eq_r _) (fun A _ => hlk_eq_r _)
              (fun idx => hlk_eq_r _) (fun id _ _ _ => .inl (hlk_eq_r _))).1
            simpa only [E_r, EnvState.stepTo, State.set_erase_self_of_some hmv] using h) hlook_mv
        have hset_wf : ∀ id : Ident, E_l.Ω id = none → (E_l.Ω.set id v_ret_l).WF := fun id hid =>
          state_wf_set_of_set (State.erase_self S₀_l.Ω (.var retVar)) hid
            ((State.set_erase_self_of_some hlook_mv_l).symm ▸ hS₀_l.wf_Ω)
        obtain ⟨_, hwrite_El, hrel_out⟩ := assignWrite_of_setOpt_var_rel hE_l_wf
          (State.erase_self _ _) (State.erase_self _ _) (by simp [E_r]) hset_wf hev_l hev_r
          (hrel_l_in.trans (hrel.trans hrel_r_in)) hrval_r hres_r hlook_r hoverwrite_r hupd_r
          hfresh_r hwrite_r hsize_p_r hsize_v_r hty_bor_r
        cases hwrite_El with
        | mk hres_l hlook_l hover_l hupd_l hfresh_l hwrite_l hsize_p_l hsize_v_l hty_bor_l =>
          have hmove_l : EvalOpEnv .llbcPlus S₀_l (.move (.var retVar retTy)) v_ret_l
              (S₀_l.stepTo (S₀_l.Ω.set (.var retVar) (.bot retTy)) S₀_l.ρ) :=
            .move (.base (by simp [State.inDom, hlook_mv_l])) hlook_mv_l hcanMove_l rfl (href_ret.1.trans hsize_mv)
          dsimp only [E_l] at hres_l hlook_l hupd_l hwrite_l
          rw [← State.erase_set_self S₀_l.Ω (.var retVar) (.bot retTy)] at hres_l hlook_l hupd_l hwrite_l
          exact ⟨_, .mk hmove_l hres_l hlook_l hover_l hupd_l hfresh_l hwrite_l hsize_p_l hsize_v_l hty_bor_l, hrel_out⟩

abbrev AssignWrite.preserves_rel := @AssignWriteEnv.preserves_rel
abbrev PopReturn.preserves_rel := @PopReturnEnv.preserves_rel

/-! ## Section 3: `ValStateRel` Combinators, `ReadPlace` / `CopyVal`, and `EvalOp` Preservation (Lemma C.1a) -/

/-- Replace every leaf of `v` with an anonymous-clearable value of the exact same `sizeof`. -/
def Val.toClearable : Val → Val
  | .lit _ | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ => .lit .unit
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
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp only [Val.isAnonClearable] at h
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at h
    simp only [Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2, Bool.and_self]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at h

theorem Val.evalVal_eq_evalClearable_of_some {Ω : State} {ρ : HLLCEnv} {v : Val} {hv : HLLC.Val}
    (hclear : v.isAnonClearable = Bool.true)
    (hev : EvalVal Ω ρ v (some hv)) :
    hv = v.evalClearable := by
  induction v generalizing hv with
  | lit l =>
    generalize ho : (some hv : Option HLLC.Val) = o at hev
    cases hev; cases ho; rfl
  | bot τ =>
    generalize ho : (some hv : Option HLLC.Val) = o at hev
    cases hev; cases ho
  | left v τ ih =>
    simp only [Val.isAnonClearable] at hclear
    generalize ho : (some hv : Option HLLC.Val) = o at hev
    cases hev with | left _ ha =>
    rename_i a?
    rcases a? with _ | a
    · cases ho
    · simp only [Option.map_some, Option.some.injEq] at ho
      subst ho
      simp [ih hclear ha, Val.evalClearable]
  | right v τ ih =>
    simp only [Val.isAnonClearable] at hclear
    generalize ho : (some hv : Option HLLC.Val) = o at hev
    cases hev with | right _ ha =>
    rename_i a?
    rcases a? with _ | a
    · cases ho
    · simp only [Option.map_some, Option.some.injEq] at ho
      subst ho
      simp [ih hclear ha, Val.evalClearable]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    generalize ho : (some hv : Option HLLC.Val) = o at hev
    cases hev with | pair ha hb =>
    rename_i a? b?
    rcases a? with _ | a <;> rcases b? with _ | b <;> cases ho
    simp [ih₀ hclear.1 ha, ih₁ hclear.2 hb, Val.evalClearable]
  | sym _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | loanMut _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hclear

theorem Val.exists_evalVal_of_isAnonClearable (Ω : State) (ρ : HLLCEnv) {v : Val}
    (hv : v.isAnonClearable = Bool.true) :
    ∃ hv?, EvalVal Ω ρ v hv? := by
  induction v with
  | lit l => exact ⟨_, .lit l⟩
  | bot τ => exact ⟨_, .bot τ⟩
  | left v τ ih =>
    obtain ⟨hv?, hev⟩ := ih hv
    exact ⟨_, .left τ hev⟩
  | right v τ ih =>
    obtain ⟨hv?, hev⟩ := ih hv
    exact ⟨_, .right τ hev⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hv
    obtain ⟨hv₀?, hev₀⟩ := ih₀ hv.1
    obtain ⟨hv₁?, hev₁⟩ := ih₁ hv.2
    exact ⟨_, .pair hev₀ hev₁⟩
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

/-- `ValStateRelEnv` holds for any plain `isAnonClearable` value across `StateRelEnv`. -/
theorem ValStateRelEnv.of_plain_isAnonClearable {S_l S_r : EnvState} {v : Val}
    (hS_l : S_l.WF) (hrel : StateRelEnv S_l S_r)
    (hplain : v.isPlainVal = Bool.true)
    (hv : v.isAnonClearable = Bool.true) :
    ValStateRelEnv v S_l v S_r := by
  intro x hv₀? hv₁? hx_l hx_r hev₀ hev₁
  have hev_std := Val.evalVal_of_plain_isAnonClearable S_l.Ω S_l.ρ hplain hv
  have h₀ := hev₀.det hev_std
  have h₁ := hev₁.det (Val.evalVal_of_plain_isAnonClearable S_r.Ω S_r.ρ hplain hv)
  subst h₀; subst h₁
  exact hrel.setOpt_var_of_isAnonClearable hS_l hx_l hv (fun _ => rfl)


theorem HLLCEnv.erase_set_of_none {ρ : HLLCEnv} {x : Var} {v : HLLC.Val}
    (h : ρ.lookup? x = none) :
    (ρ.set x v).erase x = ρ := by
  rw [HLLCEnv.erase_set_self, HLLCEnv.erase_of_lookup?_eq_none h]

/-- Erasing a freshly bound variable `x` holding a literal value `l` preserves `StateRelEnv`. -/
theorem StateRelEnv.of_set_var_lit {S_l S_r : EnvState} {x : Var} {l : Lit}
    (hS_l : S_l.WF)
    (hx_l : S_l (.var x) = none) (hx_r : S_r (.var x) = none)
    (hx_ρ_l : S_l.ρ.lookup? (progVar x) = none) (hx_ρ_r : S_r.ρ.lookup? (progVar x) = none)
    (hrel : StateRelEnv
      (S_l.stepTo (S_l.Ω.set (.var x) (.lit l)) (S_l.ρ.setOpt (progVar x) (some (.lit (evalLit l)))))
      (S_r.stepTo (S_r.Ω.set (.var x) (.lit l)) (S_r.ρ.setOpt (progVar x) (some (.lit (evalLit l)))))) :
    StateRelEnv S_l S_r := by
  have hwf_l : (S_l.stepTo (S_l.Ω.set (.var x) (.lit l)) (S_l.ρ.setOpt (progVar x) (some (.lit (evalLit l))))).WF :=
    hS_l.setOpt_var_of_isAnonClearable hx_l rfl (fun _ => ⟨_, rfl, .lit l _⟩)
  obtain ⟨u, hu_l, hu_r, hu_ρ_l, hu_ρ_r, hrel_u⟩ :=
    StateRelEnv.exists_unnamed_of_setOpt_var hx_l hx_r hx_ρ_l hx_ρ_r hwf_l hrel
  have h₁ : StateRelEnv S_l
      (S_l.stepTo (S_l.Ω.set (.unnamed u) (.lit l)) (S_l.ρ.setOpt (anonVar u) (some (.lit (evalLit l))))) :=
    StateRelEnv.anonValue hu_l rfl (.lit l)
  have h₂ : StateRelEnv
      (S_r.stepTo (S_r.Ω.set (.unnamed u) (.lit l)) (S_r.ρ.setOpt (anonVar u) (some (.lit (evalLit l)))))
      S_r := by
    have her := StateRelEnv.erase_unnamed_of_hasNoLoansOrBorrows
      (S := S_r.stepTo (S_r.Ω.set (.unnamed u) (.lit l)) (S_r.ρ.set (anonVar u) (.lit (evalLit l))))
      (State.set_self _ _ _) rfl (Or.inr ⟨.lit (evalLit l), by simp [EnvState.stepTo, HLLCEnv.lookup?_set]⟩)
    have heq : (S_r.stepTo (S_r.Ω.set (.unnamed u) (.lit l)) (S_r.ρ.set (anonVar u) (.lit (evalLit l)))).eraseWithHLLC (.unnamed u) = S_r := by
      rcases S_r with ⟨Ω_r, ρ_r⟩
      simp [EnvState.stepTo, EnvState.eraseWithHLLC, State.erase_set_of_none hu_r,
        HLLCEnv.erase_set_of_none hu_ρ_r, identToHLLC]
    rwa [heq] at her
  exact h₁.trans (hrel_u.trans h₂)

/-- Erasing a freshly bound variable `x` holding an `isAnonClearable` value `v` preserves `StateRelEnv`. -/
theorem StateRelEnv.of_set_var_isAnonClearable {S_l S_r : EnvState} {x : Var} {v : Val}
    (hS_l : S_l.WF)
    (hx_l : S_l (.var x) = none) (hx_r : S_r (.var x) = none)
    (hx_ρ_l : S_l.ρ.lookup? (progVar x) = none) (hx_ρ_r : S_r.ρ.lookup? (progVar x) = none)
    (hclear : v.isAnonClearable = Bool.true)
    (hrel : StateRelEnv
      (S_l.stepTo (S_l.Ω.set (.var x) v) (S_l.ρ.setOpt (progVar x) (some v.evalClearable)))
      (S_r.stepTo (S_r.Ω.set (.var x) v) (S_r.ρ.setOpt (progVar x) (some v.evalClearable)))) :
    StateRelEnv S_l S_r := by
  have hwf_l : (S_l.stepTo (S_l.Ω.set (.var x) v) (S_l.ρ.setOpt (progVar x) (some v.evalClearable))).WF :=
    hS_l.setOpt_var_of_isAnonClearable (hv? := some v.evalClearable) hx_l hclear
      (fun _ => ⟨v.evalClearable, rfl, Val.evalValWithPrev_evalClearable _ _ hclear⟩)
  obtain ⟨u, hu_l, hu_r, hu_ρ_l, hu_ρ_r, hrel_u⟩ :=
    StateRelEnv.exists_unnamed_of_setOpt_var hx_l hx_r hx_ρ_l hx_ρ_r hwf_l hrel
  have h₁ : StateRelEnv S_l
      (S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) (some v.evalClearable))) :=
    StateRelEnv.anonValue hu_l hclear (Val.evalValDefault_evalClearable _ _ hclear)
  have h₂ : StateRelEnv
      (S_r.stepTo (S_r.Ω.set (.unnamed u) v) (S_r.ρ.setOpt (anonVar u) (some v.evalClearable)))
      S_r := by
    have her := StateRelEnv.erase_unnamed_of_hasNoLoansOrBorrows
      (S := S_r.stepTo (S_r.Ω.set (.unnamed u) v) (S_r.ρ.set (anonVar u) v.evalClearable))
      (State.set_self _ _ _) (Val.hasNoLoansOrBorrows_of_isAnonClearable hclear)
      (Or.inr ⟨v.evalClearable, by simp [EnvState.stepTo, HLLCEnv.lookup?_set]⟩)
    have heq : (S_r.stepTo (S_r.Ω.set (.unnamed u) v) (S_r.ρ.set (anonVar u) v.evalClearable)).eraseWithHLLC (.unnamed u) = S_r := by
      rcases S_r with ⟨Ω_r, ρ_r⟩
      simp [EnvState.stepTo, EnvState.eraseWithHLLC, State.erase_set_of_none hu_r,
        HLLCEnv.erase_set_of_none hu_ρ_r, identToHLLC]
    rwa [heq] at her
  exact h₁.trans (hrel_u.trans h₂)

abbrev StateRel.of_set_var_isAnonClearable := @StateRelEnv.of_set_var_isAnonClearable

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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

abbrev ValStateRel.toSymbolic := @ValStateRelEnv.toSymbolic

/-- Extract `Val.RefinesAtHole v_l v_r` from `ValStateRelEnv v_l S_l v_r S_r`. -/
theorem ValStateRelEnv.refinesAtHole {v_l v_r : Val} {S_l S_r : EnvState}
    (hev_l : ∃ hv_l?, EvalVal S_l.Ω S_l.ρ v_l hv_l?)
    (hev_r : ∃ hv_r?, EvalVal S_r.Ω S_r.ρ v_r hv_r?)
    (hval : ValStateRelEnv v_l S_l v_r S_r) :
    Val.RefinesAtHole v_l v_r := by
  obtain ⟨x, _, hx_l, hx_r, _, _⟩ := EnvState.exists_fresh_var_ne S_l S_r ""
  rcases hev_l with ⟨hv_l?, hev_l⟩
  rcases hev_r with ⟨hv_r?, hev_r⟩
  have hrel := hval x hv_l? hv_r? hx_l hx_r hev_l hev_r
  have hlook_r : (S_r.stepTo (S_r.Ω.set (.var x) v_r) (S_r.ρ.setOpt (progVar x) hv_r?)).lookup (.id (.var x)) = some v_r := by
    simp [EnvState.lookup, State.lookup]
  obtain ⟨v_l', hlook_l', href⟩ := hrel.lookup_refinesAtHole (h := .id (.var x)) rfl rfl hlook_r
  have hlook_l : (S_l.stepTo (S_l.Ω.set (.var x) v_l) (S_l.ρ.setOpt (progVar x) hv_l?)).lookup (.id (.var x)) = some v_l := by
    simp [EnvState.lookup, State.lookup]
  rw [hlook_l] at hlook_l'
  cases hlook_l'
  exact href

theorem ValStateRelEnv.sizeof_eq {v_l v_r : Val} {S_l S_r : EnvState}
    (hev_l : ∃ hv_l?, EvalVal S_l.Ω S_l.ρ v_l hv_l?)
    (hev_r : ∃ hv_r?, EvalVal S_r.Ω S_r.ρ v_r hv_r?)
    (hval : ValStateRelEnv v_l S_l v_r S_r) :
    v_l.sizeof = v_r.sizeof :=
  (hval.refinesAtHole hev_l hev_r).1

abbrev ValStateRel.refinesAtHole := @ValStateRelEnv.refinesAtHole
abbrev ValStateRel.sizeof_eq := @ValStateRelEnv.sizeof_eq

/-- Inversion for literal values under `ValStateRelEnv`:
    if `ValStateRelEnv v_l S_l (.lit l) S_r`, then `v_l = .lit l` and `StateRelEnv S_l S_r`. -/
theorem ValStateRelEnv.lit_inv {v_l : Val} {l : Lit} {S_l S_r : EnvState}
    (hS_l : S_l.WF)
    (hev_l : ∃ hv_l?, EvalVal S_l.Ω S_l.ρ v_l hv_l?)
    (hval : ValStateRelEnv v_l S_l (.lit l) S_r) :
    v_l = .lit l ∧ StateRelEnv S_l S_r := by
  have hev_r : ∃ hv_r?, EvalVal S_r.Ω S_r.ρ (.lit l) hv_r? := ⟨_, .lit l⟩
  have href := hval.refinesAtHole hev_l hev_r
  have hvl : v_l = .lit l := href.2.2.2.2.1 l rfl
  subst hvl
  obtain ⟨x, _, hx_l, hx_r, hx_ρ_l, hx_ρ_r⟩ := EnvState.exists_fresh_var_ne S_l S_r ""
  have hrel := hval x (some (.lit (evalLit l))) (some (.lit (evalLit l))) hx_l hx_r (.lit l) (.lit l)
  exact ⟨rfl, StateRelEnv.of_set_var_lit hS_l hx_l hx_r hx_ρ_l hx_ρ_r hrel⟩

abbrev ValStateRel.lit_inv := @ValStateRelEnv.lit_inv

/-! ### `ValStateRelEnv.sumLeft`, `ValStateRelEnv.sumRight`, `EvalOpEnv.move_preserves_rel`, and `ValStateRelEnv.of_set_fresh_var` -/

private theorem lookup?_set_ne_ra {ρ : HLLCEnv} {x y : Var} {v : HLLC.Val} (hne : y ≠ x) :
    (ρ.set x v).lookup? y = ρ.lookup? y := by
  simp [HLLCEnv.lookup?_set, hne]

private theorem envEquiv_at_bot_right_ra {S : EnvState} {y : Var} {τ : Ty} {ρ₁ : HLLCEnv}
    (hS : S.WF) (hbot : S.Ω (.var y) = some (.bot τ))
    (hlook : ∀ z, z ≠ progVar y → ρ₁.lookup? z = S.ρ.lookup? z) :
    StateRelEnv S (S.stepTo S.Ω ρ₁) := by
  refine StateRelEnv.envEquiv
    (fun σ hnot => let ⟨hv, h⟩ := hS.sym_bound σ hnot
      ⟨hv, h, (hlook _ (progVar_ne_symVar y σ).symm).trans h⟩)
    (fun A hA => let ⟨x₀, b₀, h⟩ := hS.abs_bound A hA
      ⟨x₀, b₀, x₀, b₀, h, (hlook _ (progVar_ne_backVar y A.absId).symm).trans h, .refl _⟩)
    (fun id w hid hnb => ?_)
    (fun idx => (hlook _ (progVar_ne_tmpVar y idx).symm).symm)
  have hne : identToHLLC id ≠ progVar y := by
    intro heq
    have hid_eq : id = .var y := identToHLLC_inj.mp heq
    subst hid_eq; rw [hbot] at hid; cases hid; simp [Val.isBot] at hnb
  obtain ⟨hv₀, h, hev⟩ := hS.val_coherent id w hid hnb
  exact ⟨hv₀, hv₀, h, (hlook _ hne).trans h, ValLiveAgree.of_evalValWithPrev hev⟩

private theorem envEquiv_at_bot_left_ra {S : EnvState} {y : Var} {τ : Ty} {ρ₀ : HLLCEnv}
    (hS : S.WF) (hbot : S.Ω (.var y) = some (.bot τ))
    (hlook : ∀ z, z ≠ progVar y → ρ₀.lookup? z = S.ρ.lookup? z) :
    StateRelEnv (S.stepTo S.Ω ρ₀) S := by
  refine StateRelEnv.envEquiv
    (fun σ hnot => let ⟨hv, h⟩ := hS.sym_bound σ hnot
      ⟨hv, (hlook _ (progVar_ne_symVar y σ).symm).trans h, h⟩)
    (fun A hA => let ⟨x₀, b₀, h⟩ := hS.abs_bound A hA
      ⟨x₀, b₀, x₀, b₀, (hlook _ (progVar_ne_backVar y A.absId).symm).trans h, h, .refl _⟩)
    (fun id w hid hnb => ?_)
    (fun idx => hlook _ (progVar_ne_tmpVar y idx).symm)
  have hne : identToHLLC id ≠ progVar y := by
    intro heq
    have hid_eq : id = .var y := identToHLLC_inj.mp heq
    subst hid_eq; rw [hbot] at hid; cases hid; simp [Val.isBot] at hnb
  obtain ⟨hv₀, h, hev⟩ := hS.val_coherent id w hid hnb
  exact ⟨hv₀, hv₀, (hlook _ hne).trans h, h, ValLiveAgree.of_evalValWithPrev hev⟩

private theorem of_set_var_bot_ra {S_l S_r : EnvState} {x : Var} {τ : Ty}
    (hS_l : S_l.WF)
    (hx_l : S_l (.var x) = none) (hx_r : S_r (.var x) = none)
    (hx_ρ_l : S_l.ρ.lookup? (progVar x) = none) (hx_ρ_r : S_r.ρ.lookup? (progVar x) = none)
    (hrel : StateRelEnv (S_l.set (.var x) (.bot τ)) (S_r.set (.var x) (.bot τ))) :
    StateRelEnv S_l S_r := by
  have hwf_l : (S_l.set (.var x) (.bot τ)).WF := hS_l.set_var_bot hx_l τ
  have hwf_r : (S_r.set (.var x) (.bot τ)).WF := hrel.preserves_wf hwf_l
  have h₁ : StateRelEnv
      (S_l.stepTo (S_l.Ω.set (.var x) (.bot τ)) (S_l.ρ.setOpt (progVar x) (some (Val.bot τ).evalClearable)))
      (S_l.set (.var x) (.bot τ)) :=
    envEquiv_at_bot_left_ra hwf_l (State.set_self _ _ _)
      (fun _ hne => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ hne _)
  have h₂ : StateRelEnv
      (S_r.set (.var x) (.bot τ))
      (S_r.stepTo (S_r.Ω.set (.var x) (.bot τ)) (S_r.ρ.setOpt (progVar x) (some (Val.bot τ).evalClearable))) :=
    envEquiv_at_bot_right_ra hwf_r (State.set_self _ _ _)
      (fun _ hne => HLLCEnv.lookup?_setOpt_of_ne S_r.ρ hne _)
  exact StateRelEnv.of_set_var_isAnonClearable hS_l hx_l hx_r hx_ρ_l hx_ρ_r rfl
    (h₁.trans (hrel.trans h₂))

private theorem containsLoanShr_false_of_canTakeMutBor_ra {v : Val}
    (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.canTakeMutBor, Val.containsLoanShr]

private theorem isBot_false_of_canTakeMutBor_ra {v : Val}
    (h : v.canTakeMutBor = Bool.true) : v.isBot = Bool.false := by
  cases v <;> simp_all [Val.canTakeMutBor, Val.isBot]

private theorem congr_find_sym_all_ra {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {z : Val}
    {out : Option HLLC.Val} (heval : EvalVal Ω₁ ρ₁ z out)
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ z out :=
  heval.congr_find_and_sym hfind (fun σ _ => hsym σ) (fun _ _ σ _ _ => hsym σ)

private theorem state_wf_transfer_var_ra {B : EnvState} {x₀ y₀ : Var} {τ₀ : Ty}
    {v₀ : Val} {hv₀ : HLLC.Val}
    (hS_y₀ : (B.stepTo (B.Ω.set (.var y₀) v₀) (B.ρ.set (progVar y₀) hv₀)).WF)
    (hne : y₀ ≠ x₀) (hx₀ : B (.var x₀) = none) (hy₀ : B (.var y₀) = none)
    (hbor : v₀.canTakeMutBor = Bool.true) (hsz : v₀.sizeof = τ₀.sizeof) :
    (B.Ω.set (.var x₀) v₀).WF := by
  have hne_id : Ident.var y₀ ≠ .var x₀ := fun h => hne (Ident.var.inj h)
  have hmov : EvalOp .llbcPlus (B.Ω.set (.var y₀) v₀) (.move (.var y₀ τ₀)) v₀
      (B.Ω.set (.var y₀) (.bot τ₀)) :=
    .move (.base (by simp [State.inDom])) (State.set_self _ _ _) hbor
      (by simp [State.update, State.set_set_self]) hsz
  have hwf_yx : ((B.Ω.set (.var y₀) (.bot τ₀)).set (.var x₀) v₀).WF :=
    (hmov.preserves_wf hS_y₀.wf_Ω).2 (.var x₀) (by rw [State.set_ne _ _ hne_id.symm]; exact hx₀)
  have her := hwf_yx.erase (.var y₀) fun w hw _ => by
    rw [State.set_ne _ _ hne_id, State.set_self] at hw; cases hw; exact ⟨rfl, rfl⟩
  rwa [State.erase_set_comm _ v₀ hne_id.symm, State.erase_set_of_none hy₀] at her

private theorem wf_transfer_var_ra {B : EnvState} {x₀ y₀ : Var} {τ₀ : Ty}
    {v₀ : Val} {hv₀ : HLLC.Val}
    (hB : B.WF)
    (hS_y₀ : (B.stepTo (B.Ω.set (.var y₀) v₀) (B.ρ.set (progVar y₀) hv₀)).WF)
    (hne : y₀ ≠ x₀) (hx₀ : B (.var x₀) = none) (hy₀ : B (.var y₀) = none)
    (hbor : v₀.canTakeMutBor = Bool.true) (hsz : v₀.sizeof = τ₀.sizeof)
    (hev : EvalVal B.Ω B.ρ v₀ (some hv₀)) :
    (B.stepTo (B.Ω.set (.var x₀) v₀) (B.ρ.set (progVar x₀) hv₀)).WF := by
  have hwf_Ω := state_wf_transfer_var_ra hS_y₀ hne hx₀ hy₀ hbor hsz
  have hno_shr : ∀ ℓ, v₀.containsLoanShr ℓ = Bool.false :=
    containsLoanShr_false_of_canTakeMutBor_ra hbor
  have hf_eq : ∀ ℓ, (B.Ω.set (.var x₀) v₀).findSharedLoanVal? ℓ = B.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hB.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx₀.symm.trans hw) (hno_shr ℓ)
  have hbad_z : v₀.badLoanShrClean = 0 := Val.badLoanShrClean_eq_zero_of_no_loanShr hno_shr
  refine ⟨{ sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
            no_tmp := HLLCEnv.noTmpVars_set hB.toRhoWF.no_tmp (progVar_ne_tmpVar x₀) _ },
    hwf_Ω,
    fun ℓ => (hB.uniqueLoanShr ℓ).of_set_zero_general (.var x₀)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_shr ℓ)),
    hB.loanShrClean.of_set_zero_general (.var x₀) hbad_z,
    EnvState.ValCoherent.set_ident hB.val_coherent (fun ℓ _ => hf_eq ℓ) fun _ =>
      ⟨_, rfl, EvalValWithPrev.of_evalVal_some (hev.congr_findSharedLoanVal?_eq hf_eq) _⟩⟩
  · dsimp only [EnvState.stepTo] at hnot ⊢
    simp only [HLLCEnv.lookup?_set, (progVar_ne_symVar x₀ σ).symm, ↓reduceIte]
    rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hp_c | hB_c
    · have hb := hS_y₀.toRhoWF.sym_bound σ
        (fun hf => hf (.inl ⟨.var y₀, v₀, State.set_self _ _ _, hp_c⟩))
      dsimp only [EnvState.stepTo] at hb
      rwa [lookup?_set_ne_ra (progVar_ne_symVar y₀ σ).symm] at hb
    · exact hB.toRhoWF.sym_bound σ (fun hf => hf hB_c)
  · dsimp only [EnvState.stepTo] at hA ⊢
    simp only [HLLCEnv.lookup?_set, (progVar_ne_backVar x₀ A.absId).symm, ↓reduceIte]
    exact hB.toRhoWF.abs_bound A hA

private theorem wf_set_sumLeft_ra {B : EnvState} {x₀ y₀ : Var} {τ₀ τ₁ : Ty}
    {v₀ : Val} {hv₀ : HLLC.Val}
    (hB : B.WF)
    (hS_y₀ : (B.stepTo (B.Ω.set (.var y₀) v₀) (B.ρ.set (progVar y₀) hv₀)).WF)
    (hne : y₀ ≠ x₀) (hx₀ : B (.var x₀) = none) (hy₀ : B (.var y₀) = none)
    (hbor : v₀.canTakeMutBor = Bool.true) (hsz : v₀.sizeof = τ₀.sizeof)
    (hev : EvalVal B.Ω B.ρ v₀ (some hv₀)) :
    (B.stepTo (B.Ω.set (.var x₀) (.left v₀ τ₁)) (B.ρ.set (progVar x₀) (.inl hv₀))).WF := by
  have hwf_x_v := state_wf_transfer_var_ra hS_y₀ hne hx₀ hy₀ hbor hsz
  have hwf_Ω : (B.Ω.set (.var x₀) (.left v₀ τ₁)).WF :=
    hwf_x_v.of_set_eq_counts
      (fun _ => by simp [Val.treeSum])
      (fun _ => by simp [Val.treeSum])
      (fun _ => by simp [Val.treeSum])
      (fun _ => by simp [Val.treeSum])
      (fun _ => by simp [Val.countSym])
      (fun _ => by simp [Val.countLoanMut])
      (fun _ => by simp [Val.countBorrowMut])
      (by simp [Val.noStackedLoanShr])
      (by simp [Val.isEnvVal])
      (fun _ _ => by simp [Val.badLoanShrTy])
      (fun _ _ => by simp [Val.badBorrowShrResTy])
  have hno_shr : ∀ ℓ, (Val.left v₀ τ₁).containsLoanShr ℓ = Bool.false :=
    fun ℓ => containsLoanShr_false_of_canTakeMutBor_ra hbor ℓ
  have hf_eq : ∀ ℓ, (B.Ω.set (.var x₀) (.left v₀ τ₁)).findSharedLoanVal? ℓ = B.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hB.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx₀.symm.trans hw) (hno_shr ℓ)
  have hbad_z : (Val.left v₀ τ₁).badLoanShrClean = 0 := Val.badLoanShrClean_eq_zero_of_no_loanShr hno_shr
  refine ⟨{ sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
            no_tmp := HLLCEnv.noTmpVars_set hB.toRhoWF.no_tmp (progVar_ne_tmpVar x₀) _ },
    hwf_Ω,
    fun ℓ => (hB.uniqueLoanShr ℓ).of_set_zero_general (.var x₀)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_shr ℓ)),
    hB.loanShrClean.of_set_zero_general (.var x₀) hbad_z,
    EnvState.ValCoherent.set_ident hB.val_coherent (fun ℓ _ => hf_eq ℓ) fun _ =>
      ⟨_, rfl, .left τ₁ (EvalValWithPrev.of_evalVal_some (hev.congr_findSharedLoanVal?_eq hf_eq) _)⟩⟩
  · dsimp only [EnvState.stepTo] at hnot ⊢
    simp only [HLLCEnv.lookup?_set, (progVar_ne_symVar x₀ σ).symm, ↓reduceIte]
    rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hp_c | hB_c
    · have hb := hS_y₀.toRhoWF.sym_bound σ
        (fun hf => hf (.inl ⟨.var y₀, v₀, State.set_self _ _ _, hp_c⟩))
      dsimp only [EnvState.stepTo] at hb
      rwa [lookup?_set_ne_ra (progVar_ne_symVar y₀ σ).symm] at hb
    · exact hB.toRhoWF.sym_bound σ (fun hf => hf hB_c)
  · dsimp only [EnvState.stepTo] at hA ⊢
    simp only [HLLCEnv.lookup?_set, (progVar_ne_backVar x₀ A.absId).symm, ↓reduceIte]
    exact hB.toRhoWF.abs_bound A hA

private theorem wf_set_sumRight_ra {B : EnvState} {x₀ y₀ : Var} {τ₀ τ₁ : Ty}
    {v₀ : Val} {hv₀ : HLLC.Val}
    (hB : B.WF)
    (hS_y₀ : (B.stepTo (B.Ω.set (.var y₀) v₀) (B.ρ.set (progVar y₀) hv₀)).WF)
    (hne : y₀ ≠ x₀) (hx₀ : B (.var x₀) = none) (hy₀ : B (.var y₀) = none)
    (hbor : v₀.canTakeMutBor = Bool.true) (hsz : v₀.sizeof = τ₁.sizeof)
    (hev : EvalVal B.Ω B.ρ v₀ (some hv₀)) :
    (B.stepTo (B.Ω.set (.var x₀) (.right v₀ τ₀)) (B.ρ.set (progVar x₀) (.inr hv₀))).WF := by
  have hwf_x_v := state_wf_transfer_var_ra hS_y₀ hne hx₀ hy₀ hbor hsz
  have hwf_Ω : (B.Ω.set (.var x₀) (.right v₀ τ₀)).WF :=
    hwf_x_v.of_set_eq_counts
      (fun _ => by simp [Val.treeSum])
      (fun _ => by simp [Val.treeSum])
      (fun _ => by simp [Val.treeSum])
      (fun _ => by simp [Val.treeSum])
      (fun _ => by simp [Val.countSym])
      (fun _ => by simp [Val.countLoanMut])
      (fun _ => by simp [Val.countBorrowMut])
      (by simp [Val.noStackedLoanShr])
      (by simp [Val.isEnvVal])
      (fun _ _ => by simp [Val.badLoanShrTy])
      (fun _ _ => by simp [Val.badBorrowShrResTy])
  have hno_shr : ∀ ℓ, (Val.right v₀ τ₀).containsLoanShr ℓ = Bool.false :=
    fun ℓ => containsLoanShr_false_of_canTakeMutBor_ra hbor ℓ
  have hf_eq : ∀ ℓ, (B.Ω.set (.var x₀) (.right v₀ τ₀)).findSharedLoanVal? ℓ = B.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hB.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx₀.symm.trans hw) (hno_shr ℓ)
  have hbad_z : (Val.right v₀ τ₀).badLoanShrClean = 0 := Val.badLoanShrClean_eq_zero_of_no_loanShr hno_shr
  refine ⟨{ sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
            no_tmp := HLLCEnv.noTmpVars_set hB.toRhoWF.no_tmp (progVar_ne_tmpVar x₀) _ },
    hwf_Ω,
    fun ℓ => (hB.uniqueLoanShr ℓ).of_set_zero_general (.var x₀)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_shr ℓ)),
    hB.loanShrClean.of_set_zero_general (.var x₀) hbad_z,
    EnvState.ValCoherent.set_ident hB.val_coherent (fun ℓ _ => hf_eq ℓ) fun _ =>
      ⟨_, rfl, .right τ₀ (EvalValWithPrev.of_evalVal_some (hev.congr_findSharedLoanVal?_eq hf_eq) _)⟩⟩
  · dsimp only [EnvState.stepTo] at hnot ⊢
    simp only [HLLCEnv.lookup?_set, (progVar_ne_symVar x₀ σ).symm, ↓reduceIte]
    rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hp_c | hB_c
    · have hb := hS_y₀.toRhoWF.sym_bound σ
        (fun hf => hf (.inl ⟨.var y₀, v₀, State.set_self _ _ _, hp_c⟩))
      dsimp only [EnvState.stepTo] at hb
      rwa [lookup?_set_ne_ra (progVar_ne_symVar y₀ σ).symm] at hb
    · exact hB.toRhoWF.sym_bound σ (fun hf => hf hB_c)
  · dsimp only [EnvState.stepTo] at hA ⊢
    simp only [HLLCEnv.lookup?_set, (progVar_ne_backVar x₀ A.absId).symm, ↓reduceIte]
    exact hB.toRhoWF.abs_bound A hA

/-- If `StateRelEnv` holds after setting fresh variable `x₀`,
    then `ValStateRelEnv v_l S_l v_r S_r` holds for all fresh variables `x`. -/
theorem ValStateRelEnv.of_set_fresh_var {v_l v_r : Val} {S_l S_r : EnvState} {x₀ : Var}
    {hv_l hv_r : HLLC.Val}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hS_x₀_l : (S_l.stepTo (S_l.Ω.set (.var x₀) v_l) (S_l.ρ.set (progVar x₀) hv_l)).WF)
    (hx₀_l : S_l (.var x₀) = none) (hx₀_r : S_r (.var x₀) = none)
    (hx₀_ρ_l : S_l.ρ.lookup? (progVar x₀) = none) (hx₀_ρ_r : S_r.ρ.lookup? (progVar x₀) = none)
    (hv_r_bor : v_r.canTakeMutBor = Bool.true)
    (hev_l₀ : EvalVal S_l.Ω S_l.ρ v_l (some hv_l))
    (hev_r₀ : EvalVal S_r.Ω S_r.ρ v_r (some hv_r))
    (hrel : StateRelEnv
      (S_l.stepTo (S_l.Ω.set (.var x₀) v_l) (S_l.ρ.setOpt (progVar x₀) (some hv_l)))
      (S_r.stepTo (S_r.Ω.set (.var x₀) v_r) (S_r.ρ.setOpt (progVar x₀) (some hv_r)))) :
    ValStateRelEnv v_l S_l v_r S_r := by
  intro x hv_l?' hv_r?' hx_l hx_r hev_l' hev_r'
  cases hev_l'.det hev_l₀
  cases hev_r'.det hev_r₀
  by_cases heq_x : x = x₀
  · subst heq_x; exact hrel
  · have hne : x₀ ≠ x := Ne.symm heq_x
    have hne_id : Ident.var x₀ ≠ .var x := fun h => hne (Ident.var.inj h)
    have hne_p : progVar x₀ ≠ progVar x := fun h => hne (progVar_inj.mp h)
    let τ : Ty := v_r.ty
    obtain ⟨v_l_tmp, hlook_tmp, href_v⟩ :=
      hrel.lookup_refinesAtHole (h := .id (.var x₀)) rfl rfl
        (by dsimp [EnvState.lookup, EnvState.stepTo, State.lookup]; exact State.set_self _ _ _)
    dsimp [EnvState.lookup, EnvState.stepTo, State.lookup] at hlook_tmp
    rw [State.set_self] at hlook_tmp; injection hlook_tmp with heq_vl; subst heq_vl
    have hv_l_bor : v_l.canTakeMutBor = Bool.true := href_v.2.2.1 hv_r_bor
    have hv_r_rval : v_r.canBeRval = Bool.true := Val.canBeRval_of_canTakeMutBor hv_r_bor
    have hsz_r : v_r.sizeof = τ.sizeof := (Val.sizeof_ty v_r).symm
    have hsz_l : v_l.sizeof = τ.sizeof := href_v.1.trans hsz_r
    have hS_out_l := wf_transfer_var_ra hS_l hS_x₀_l hne hx_l hx₀_l hv_l_bor hsz_l hev_l₀
    have hx_x₀_l : (S_l.stepTo (S_l.Ω.set (.var x₀) v_l) (S_l.ρ.setOpt (progVar x₀) (some hv_l))) (.var x) = none := by
      dsimp [EnvState.stepTo]; rw [State.set_ne _ _ hne_id.symm]; exact hx_l
    have hrel_x₀x := hrel.set_var_bot hS_x₀_l hx_x₀_l τ
    have hS_x₀x_l := hS_x₀_l.set_var_bot hx_x₀_l τ
    let S₁_l := S_l.set (.var x) (.bot τ)
    let S₁_r := S_r.set (.var x) (.bot τ)
    let S_in_l := S₁_l.stepTo (S₁_l.Ω.set (.var x₀) v_l) (S₁_l.ρ.setOpt (progVar x₀) (some hv_l))
    let S_in_r := S₁_r.stepTo (S₁_r.Ω.set (.var x₀) v_r) (S₁_r.ρ.setOpt (progVar x₀) (some hv_r))
    have hS_eq_l : (S_l.stepTo (S_l.Ω.set (.var x₀) v_l) (S_l.ρ.setOpt (progVar x₀) (some hv_l))).set (.var x) (.bot τ) = S_in_l := by
      dsimp [S_in_l, S₁_l, EnvState.set, EnvState.stepTo]
      rw [State.set_comm_of_ne S_l.Ω hne_id v_l (.bot τ)]
    have hS_eq_r : (S_r.stepTo (S_r.Ω.set (.var x₀) v_r) (S_r.ρ.setOpt (progVar x₀) (some hv_r))).set (.var x) (.bot τ) = S_in_r := by
      dsimp [S_in_r, S₁_r, EnvState.set, EnvState.stepTo]
      rw [State.set_comm_of_ne S_r.Ω hne_id v_r (.bot τ)]
    have hS_in_l : S_in_l.WF := hS_eq_l ▸ hS_x₀x_l
    have hrel_in : StateRelEnv S_in_l S_in_r := hS_eq_l ▸ hS_eq_r ▸ hrel_x₀x
    let p₁ : Place := .var x τ
    let h₁ : Hole := .id (.var x)
    let Ω₂_l := S_l.Ω.set (.var x) v_l
    let Ω₂_r := S_r.Ω.set (.var x) v_r
    obtain ⟨hv_p_r?, hev_vp_r⟩ :=
      EvalHoleOrVal.exists (Ω := S₁_r.Ω) S₁_r.ρ h₁ (.bot τ) (fun _ hc => by cases hc)
    have hev_v_r : EvalVal S₁_r.Ω S₁_r.ρ v_r (some hv_r) :=
      congr_find_sym_all_ra hev_r₀
        (State.findSharedLoanVal?_set_of_isAnonClearable hS_r.uniqueLoanShr hx_r (v := .bot τ) rfl)
        (fun _ => rfl)
    have hf_r₁ : ∀ ℓ, Ω₂_r.findSharedLoanVal? ℓ = S_r.Ω.findSharedLoanVal? ℓ := fun ℓ =>
      State.findSharedLoanVal?_eq_of_set_no_loanShr (hS_r.uniqueLoanShr ℓ)
        (fun _ hw => by cases hx_r.symm.trans hw)
        (containsLoanShr_false_of_canTakeMutBor_ra hv_r_bor ℓ)
    have hu_r₁ : Ω₂_r.UniqueLoanShr := fun ℓ =>
      (hS_r.uniqueLoanShr ℓ).of_set_zero_general (.var x)
        (Val.countLoanShr_eq_zero_of_containsLoanShr_false
          (containsLoanShr_false_of_canTakeMutBor_ra hv_r_bor ℓ))
    have hf_r₂ : ∀ ℓ, (Ω₂_r.set (.var x₀) (.bot τ)).findSharedLoanVal? ℓ = S_r.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (hu_r₁ ℓ)
        (fun _ hw => by dsimp [Ω₂_r] at hw; rw [State.set_ne _ _ hne_id] at hw; cases hx₀_r.symm.trans hw)
        rfl).trans (hf_r₁ ℓ)
    have href_r : RefreshIdentEnv (Ω₂_r.set (.var x₀) (.bot τ)) (.var x)
        (S₁_r.ρ.setOpt (progVar x₀) hv_p_r?)
        ((S₁_r.ρ.setOpt (progVar x₀) hv_p_r?).setOpt (identToHLLC (.var x)) (some hv_r)) := by
      refine .active (by rw [State.set_ne _ _ hne_id.symm]; exact State.set_self _ _ _)
        (isBot_false_of_canTakeMutBor_ra hv_r_bor) ?_
      exact EvalValWithPrev.of_evalVal_some (congr_find_sym_all_ra hev_r₀ hf_r₂ fun σ =>
        HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x₀ σ).symm _) _
    have hswap_r : AssignSwapVarEnv x₀ p₁ S_in_r
        (S₁_r.stepTo (Ω₂_r.set (.var x₀) (.bot τ))
          ((S₁_r.ρ.setOpt (progVar x₀) hv_p_r?).setOpt (identToHLLC (.var x)) (some hv_r))) :=
      .mk (by dsimp [S₁_r, EnvState.set]; rw [State.set_ne _ _ hne_id]; exact hx₀_r)
        (.base (by simp [S₁_r, EnvState.set, State.inDom]))
        (by simp [S₁_r, EnvState.set, EnvState.lookup, State.lookup])
        rfl (by simp [S₁_r, Ω₂_r, EnvState.set, State.update, State.set_set_self])
        hev_v_r hev_vp_r href_r rfl hsz_r (fun h => by cases h)
    obtain ⟨S₃_l, hswap_l, hrel₃⟩ := AssignSwapVarEnv.preserves_rel hS_in_l hrel_in hswap_r
      (fun _ hw => by dsimp [S_in_r, EnvState.stepTo] at hw; rw [State.set_self] at hw; cases hw; exact hv_r_rval)
    obtain ⟨v_l', v_p_l', S₁_l', h_l, Ω₂_l', _, hv_p_l?', ρ₃_l,
      hS_in_eq, hS₃_eq, hfresh_l', hres_l, hlook_l, _, hupd_l, _, _, href_l, _, _, _⟩ := hswap_l.destruct
    have hΩ₁_l_eq : S₁_l'.Ω = S₁_l.Ω := by
      have her := congrArg (fun S : EnvState => S.Ω.erase (.var x₀)) hS_in_eq
      dsimp [S_in_l, EnvState.stepTo] at her
      have hx₀_S₁_l : S₁_l.Ω (.var x₀) = none := by
        dsimp [S₁_l, EnvState.set]; rw [State.set_ne _ _ hne_id]; exact hx₀_l
      rw [State.erase_set_of_none hx₀_S₁_l, State.erase_set_of_none hfresh_l'] at her
      exact her.symm
    have hv_l_eq : v_l' = v_l := by
      have hget := congrArg (fun S : EnvState => S.Ω (.var x₀)) hS_in_eq
      dsimp [S_in_l, EnvState.stepTo] at hget
      rw [State.set_self, State.set_self] at hget; exact (Option.some.inj hget).symm
    subst hv_l_eq
    have hρ₁_l_ne : ∀ z, z ≠ progVar x₀ → S₁_l'.ρ.lookup? z = S₁_l.ρ.lookup? z := fun z hz => by
      have hl := congrArg (fun S : EnvState => S.ρ.lookup? z) hS_in_eq
      dsimp only [S_in_l, EnvState.stepTo] at hl
      rw [HLLCEnv.lookup?_setOpt_of_ne _ hz, HLLCEnv.lookup?_setOpt_of_ne _ hz] at hl
      exact hl.symm
    have hh_l : h_l = h₁ := by
      rw [hΩ₁_l_eq] at hres_l; dsimp only [p₁] at hres_l
      cases hres_l; rfl
    subst hh_l
    change S₁_l'.Ω.lookup h₁ = some v_p_l' at hlook_l
    rw [hΩ₁_l_eq] at hlook_l hupd_l
    simp only [S₁_l, h₁, EnvState.set, State.lookup, State.set_self, Option.some.injEq] at hlook_l
    subst hlook_l
    simp only [S₁_l, h₁, EnvState.set, State.update, State.set_set_self, Option.some.injEq] at hupd_l
    have hΩ₂_l_eq : Ω₂_l' = Ω₂_l := hupd_l.symm; subst hΩ₂_l_eq
    have hf_l₁ : ∀ ℓ, Ω₂_l.findSharedLoanVal? ℓ = S_l.Ω.findSharedLoanVal? ℓ := fun ℓ =>
      State.findSharedLoanVal?_eq_of_set_no_loanShr (hS_l.uniqueLoanShr ℓ)
        (fun _ hw => by cases hx_l.symm.trans hw)
        (containsLoanShr_false_of_canTakeMutBor_ra hv_l_bor ℓ)
    have hu_l₁ : Ω₂_l.UniqueLoanShr := fun ℓ =>
      (hS_l.uniqueLoanShr ℓ).of_set_zero_general (.var x)
        (Val.countLoanShr_eq_zero_of_containsLoanShr_false
          (containsLoanShr_false_of_canTakeMutBor_ra hv_l_bor ℓ))
    have hf_l₂ : ∀ ℓ, (Ω₂_l.set (.var x₀) (.bot τ)).findSharedLoanVal? ℓ = S_l.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (hu_l₁ ℓ)
        (fun _ hw => by dsimp [Ω₂_l] at hw; rw [State.set_ne _ _ hne_id] at hw; cases hx₀_l.symm.trans hw)
        rfl).trans (hf_l₁ ℓ)
    have href_l_std : RefreshIdentEnv (Ω₂_l.set (.var x₀) (.bot τ)) (.var x)
        (S₁_l'.ρ.setOpt (progVar x₀) hv_p_l?')
        ((S₁_l'.ρ.setOpt (progVar x₀) hv_p_l?').setOpt (identToHLLC (.var x)) (some hv_l)) := by
      refine .active (by rw [State.set_ne _ _ hne_id.symm]; exact State.set_self _ _ _)
        (isBot_false_of_canTakeMutBor_ra hv_l_bor) ?_
      exact EvalValWithPrev.of_evalVal_some (congr_find_sym_all_ra hev_l₀ hf_l₂ fun σ => by
        rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x₀ σ).symm,
          hρ₁_l_ne _ (progVar_ne_symVar x₀ σ).symm]; rfl) _
    cases href_l.det href_l_std
    subst hS₃_eq
    let S_out_l := S_l.stepTo Ω₂_l (S_l.ρ.set (progVar x) hv_l)
    let S_out_r := S_r.stepTo Ω₂_r (S_r.ρ.set (progVar x) hv_r)
    have hx₀_out_l : S_out_l (.var x₀) = none := by
      dsimp [S_out_l, Ω₂_l, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hx₀_l
    have hx₀_out_r : S_out_r (.var x₀) = none := by
      dsimp [S_out_r, Ω₂_r, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hx₀_r
    have h_eq_l : StateRelEnv (S_out_l.set (.var x₀) (.bot τ))
        (S₁_l'.stepTo (Ω₂_l.set (.var x₀) (.bot τ))
          ((S₁_l'.ρ.setOpt (progVar x₀) hv_p_l?').setOpt (identToHLLC (.var x)) (some hv_l))) :=
      envEquiv_at_bot_right_ra (hS_out_l.set_var_bot hx₀_out_l τ) (State.set_self _ _ _)
        fun z hz => by
          change (((S₁_l'.ρ.setOpt (progVar x₀) hv_p_l?').set (progVar x) hv_l).lookup? z) =
            (S_l.ρ.set (progVar x) hv_l).lookup? z
          by_cases hzx : z = progVar x
          · subst hzx; simp
          · rw [lookup?_set_ne_ra hzx, lookup?_set_ne_ra hzx,
              HLLCEnv.lookup?_setOpt_of_ne _ hz, hρ₁_l_ne z hz]; rfl
    have hS₃_r_wf := (h_eq_l.trans hrel₃).preserves_wf (hS_out_l.set_var_bot hx₀_out_l τ)
    have h_eq_r : StateRelEnv
        (S₁_r.stepTo (Ω₂_r.set (.var x₀) (.bot τ))
          ((S₁_r.ρ.setOpt (progVar x₀) hv_p_r?).setOpt (identToHLLC (.var x)) (some hv_r)))
        (S_out_r.set (.var x₀) (.bot τ)) :=
      envEquiv_at_bot_right_ra hS₃_r_wf (State.set_self _ _ _)
        fun z hz => by
          change (S_r.ρ.set (progVar x) hv_r).lookup? z =
            (((S₁_r.ρ.setOpt (progVar x₀) hv_p_r?).set (progVar x) hv_r).lookup? z)
          by_cases hzx : z = progVar x
          · subst hzx; simp
          · rw [lookup?_set_ne_ra hzx, lookup?_set_ne_ra hzx,
              HLLCEnv.lookup?_setOpt_of_ne _ hz]; rfl
    exact of_set_var_bot_ra hS_out_l hx₀_out_l hx₀_out_r
      (by dsimp [S_out_l, EnvState.stepTo]; simp [hne_p, hx₀_ρ_l])
      (by dsimp [S_out_r, EnvState.stepTo]; simp [hne_p, hx₀_ρ_r])
      (h_eq_l.trans (hrel₃.trans h_eq_r))

abbrev ValStateRel.of_set_fresh_var := @ValStateRelEnv.of_set_fresh_var

/-- `ValStateRelEnv` is preserved under `Val.left · τ₁`. -/
theorem ValStateRelEnv.sumLeft {v_l v_r : Val} {S_l S_r : EnvState} (τ₁ : Ty)
    {hv_l hv_r : HLLC.Val}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hval : ValStateRelEnv v_l S_l v_r S_r)
    (hev_l : EvalVal S_l.Ω S_l.ρ v_l (some hv_l))
    (hev_r : EvalVal S_r.Ω S_r.ρ v_r (some hv_r))
    (hv_r_bor : v_r.canTakeMutBor = Bool.true)
    (hwf_set_l : ∀ y, S_l (.var y) = none →
      (S_l.stepTo (S_l.Ω.set (.var y) v_l) (S_l.ρ.set (progVar y) hv_l)).WF) :
    ValStateRelEnv (.left v_l τ₁) S_l (.left v_r τ₁) S_r := by
  intro x hv_sum_l? hv_sum_r? hx_l hx_r hev_sum_l hev_sum_r
  cases hev_sum_l.det (.left τ₁ hev_l)
  cases hev_sum_r.det (.left τ₁ hev_r)
  have href_v := hval.refinesAtHole ⟨_, hev_l⟩ ⟨_, hev_r⟩
  have hv_l_bor : v_l.canTakeMutBor = Bool.true := href_v.2.2.1 hv_r_bor
  have hv_r_rval : v_r.canBeRval = Bool.true := Val.canBeRval_of_canTakeMutBor hv_r_bor
  let τ₀ : Ty := v_r.ty
  have hsz_r : v_r.sizeof = τ₀.sizeof := (Val.sizeof_ty v_r).symm
  have hsz_l : v_l.sizeof = τ₀.sizeof := href_v.1.trans hsz_r
  obtain ⟨y₀, hne, hy₀_l, hy₀_r, hy₀_ρ_l, hy₀_ρ_r⟩ := EnvState.exists_fresh_var_ne S_l S_r x
  have hS_y₀_l := hwf_set_l y₀ hy₀_l
  have hrel_y₀ : StateRelEnv
      (S_l.stepTo (S_l.Ω.set (.var y₀) v_l) (S_l.ρ.set (progVar y₀) hv_l))
      (S_r.stepTo (S_r.Ω.set (.var y₀) v_r) (S_r.ρ.set (progVar y₀) hv_r)) :=
    hval y₀ (some hv_l) (some hv_r) hy₀_l hy₀_r hev_l hev_r
  have hS_out_l := wf_set_sumLeft_ra (τ₁ := τ₁) hS_l hS_y₀_l hne hx_l hy₀_l hv_l_bor hsz_l hev_l
  have hne_id : Ident.var y₀ ≠ .var x := fun h => hne (Ident.var.inj h)
  have hne_p : progVar y₀ ≠ progVar x := fun h => hne (progVar_inj.mp h)
  let w_init : Val := .left (.bot τ₀) τ₁
  have hx_y₀_l : (S_l.stepTo (S_l.Ω.set (.var y₀) v_l) (S_l.ρ.set (progVar y₀) hv_l)) (.var x) = none := by
    dsimp [EnvState.stepTo]; rw [State.set_ne _ _ hne_id.symm]; exact hx_l
  have hrel_yx := hrel_y₀.setOpt_var_of_isAnonClearable (x := x) (v := w_init)
    (hv? := some w_init.evalClearable) hS_y₀_l hx_y₀_l rfl (fun _ => rfl)
  have hS_yx_l := hS_y₀_l.setOpt_var_of_isAnonClearable (hv? := some w_init.evalClearable) hx_y₀_l rfl
    (fun _ => ⟨_, rfl, Val.evalValWithPrev_evalClearable _ _ rfl⟩)
  let S₁_l := S_l.stepTo (S_l.Ω.set (.var x) w_init) (S_l.ρ.set (progVar x) w_init.evalClearable)
  let S₁_r := S_r.stepTo (S_r.Ω.set (.var x) w_init) (S_r.ρ.set (progVar x) w_init.evalClearable)
  let S_in_l := S₁_l.stepTo (S₁_l.Ω.set (.var y₀) v_l) (S₁_l.ρ.setOpt (progVar y₀) (some hv_l))
  let S_in_r := S₁_r.stepTo (S₁_r.Ω.set (.var y₀) v_r) (S₁_r.ρ.setOpt (progVar y₀) (some hv_r))
  have hcomm_l : StateRelEnv
      ((S_l.stepTo (S_l.Ω.set (.var y₀) v_l) (S_l.ρ.set (progVar y₀) hv_l)).stepTo
        ((S_l.Ω.set (.var y₀) v_l).set (.var x) w_init)
        ((S_l.ρ.set (progVar y₀) hv_l).setOpt (progVar x) (some w_init.evalClearable))) S_in_l :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq hS_yx_l
      (State.set_comm_of_ne S_l.Ω hne_id v_l w_init)
      (fun z => by
        dsimp [S_in_l, S₁_l, EnvState.stepTo, HLLCEnv.setOpt]
        by_cases hz₁ : z = progVar x <;> by_cases hz₂ : z = progVar y₀ <;>
          simp_all [HLLCEnv.lookup?_set])
  have hcomm_r : StateRelEnv
      ((S_r.stepTo (S_r.Ω.set (.var y₀) v_r) (S_r.ρ.set (progVar y₀) hv_r)).stepTo
        ((S_r.Ω.set (.var y₀) v_r).set (.var x) w_init)
        ((S_r.ρ.set (progVar y₀) hv_r).setOpt (progVar x) (some w_init.evalClearable))) S_in_r :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq (hrel_yx.preserves_wf hS_yx_l)
      (State.set_comm_of_ne S_r.Ω hne_id v_r w_init)
      (fun z => by
        dsimp [S_in_r, S₁_r, EnvState.stepTo, HLLCEnv.setOpt]
        by_cases hz₁ : z = progVar x <;> by_cases hz₂ : z = progVar y₀ <;>
          simp_all [HLLCEnv.lookup?_set])
  have hS_in_l : S_in_l.WF := hcomm_l.preserves_wf hS_yx_l
  have hcomm_l_inv : StateRelEnv S_in_l
      ((S_l.stepTo (S_l.Ω.set (.var y₀) v_l) (S_l.ρ.set (progVar y₀) hv_l)).stepTo
        ((S_l.Ω.set (.var y₀) v_l).set (.var x) w_init)
        ((S_l.ρ.set (progVar y₀) hv_l).setOpt (progVar x) (some w_init.evalClearable))) :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq hS_in_l
      (State.set_comm_of_ne S_l.Ω hne_id v_l w_init).symm
      (fun z => by
        dsimp [S_in_l, S₁_l, EnvState.stepTo, HLLCEnv.setOpt]
        by_cases hz₁ : z = progVar x <;> by_cases hz₂ : z = progVar y₀ <;>
          simp_all [HLLCEnv.lookup?_set])
  have hrel_in : StateRelEnv S_in_l S_in_r := hcomm_l_inv.trans (hrel_yx.trans hcomm_r)
  let p₁ : Place := .proj (.var x (.sum τ₀ τ₁)) .left
  let h₁ : Hole := .step (.id (.var x)) .left
  let Ω₂_l := S_l.Ω.set (.var x) (.left v_l τ₁)
  let Ω₂_r := S_r.Ω.set (.var x) (.left v_r τ₁)
  obtain ⟨hv_p_r?, hev_vp_r⟩ :=
    EvalHoleOrVal.exists (Ω := S₁_r.Ω) S₁_r.ρ h₁ (.bot τ₀) (fun _ hc => by cases hc)
  have hev_v_r : EvalVal S₁_r.Ω S₁_r.ρ v_r (some hv_r) :=
    congr_find_sym_all_ra hev_r
      (State.findSharedLoanVal?_set_of_isAnonClearable hS_r.uniqueLoanShr hx_r (v := w_init) rfl)
      (fun σ => by dsimp [S₁_r, EnvState.stepTo]; simp [(progVar_ne_symVar x σ).symm])
  have hf_r₁ : ∀ ℓ, Ω₂_r.findSharedLoanVal? ℓ = S_r.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hS_r.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx_r.symm.trans hw)
      (containsLoanShr_false_of_canTakeMutBor_ra hv_r_bor ℓ)
  have hu_r₁ : Ω₂_r.UniqueLoanShr := fun ℓ =>
    (hS_r.uniqueLoanShr ℓ).of_set_zero_general (.var x)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false
        (containsLoanShr_false_of_canTakeMutBor_ra hv_r_bor ℓ))
  have hf_r₂ : ∀ ℓ, (Ω₂_r.set (.var y₀) (.bot τ₀)).findSharedLoanVal? ℓ = S_r.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (hu_r₁ ℓ)
      (fun _ hw => by dsimp [Ω₂_r] at hw; rw [State.set_ne _ _ hne_id] at hw; cases hy₀_r.symm.trans hw)
      rfl).trans (hf_r₁ ℓ)
  have href_r : RefreshIdentEnv (Ω₂_r.set (.var y₀) (.bot τ₀)) (.var x)
      (S₁_r.ρ.setOpt (progVar y₀) hv_p_r?)
      ((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).setOpt (identToHLLC (.var x)) (some (.inl hv_r))) := by
    refine .active (by rw [State.set_ne _ _ hne_id.symm]; exact State.set_self _ _ _) rfl ?_
    exact .left τ₁ (EvalValWithPrev.of_evalVal_some (congr_find_sym_all_ra hev_r hf_r₂ fun σ => by
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar y₀ σ).symm]
      dsimp [S₁_r, EnvState.stepTo]; simp [(progVar_ne_symVar x σ).symm]) _)
  have hswap_r : AssignSwapVarEnv y₀ p₁ S_in_r
      (S₁_r.stepTo (Ω₂_r.set (.var y₀) (.bot τ₀))
        ((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).setOpt (identToHLLC (.var x)) (some (.inl hv_r)))) :=
    .mk (by dsimp [S₁_r, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_r)
      (.projSumLeft (.sub (.base (by simp [S₁_r, EnvState.stepTo, State.inDom]))) (State.set_self _ _ _))
      (by simp [S₁_r, w_init, EnvState.lookup, State.lookup])
      rfl (by simp [S₁_r, Ω₂_r, w_init, State.update, State.lookup, State.set_set_self])
      hev_v_r hev_vp_r href_r (by simp [p₁, Place.ty, Ty.projTy, Val.sizeof])
      (by simpa [p₁, Place.ty, Ty.projTy] using hsz_r) (fun h => by cases h)
  obtain ⟨S₃_l, hswap_l, hrel₃⟩ := AssignSwapVarEnv.preserves_rel hS_in_l hrel_in hswap_r
    (fun _ hw => by dsimp [S_in_r, EnvState.stepTo] at hw; rw [State.set_self] at hw; cases hw; exact hv_r_rval)
  obtain ⟨v_l', v_p_l', S₁_l', h_l, Ω₂_l', _, hv_p_l?', ρ₃_l,
    hS_in_eq, hS₃_eq, hfresh_l', hres_l, hlook_l, _, hupd_l, _, _, href_l, _, _, _⟩ := hswap_l.destruct
  have hΩ₁_l_eq : S₁_l'.Ω = S₁_l.Ω := by
    have her := congrArg (fun S : EnvState => S.Ω.erase (.var y₀)) hS_in_eq
    dsimp [S_in_l, EnvState.stepTo] at her
    have hy₀_S₁_l : S₁_l.Ω (.var y₀) = none := by
      dsimp [S₁_l, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_l
    rw [State.erase_set_of_none hy₀_S₁_l, State.erase_set_of_none hfresh_l'] at her
    exact her.symm
  have hv_l_eq : v_l' = v_l := by
    have hget := congrArg (fun S : EnvState => S.Ω (.var y₀)) hS_in_eq
    dsimp [S_in_l, EnvState.stepTo] at hget
    rw [State.set_self, State.set_self] at hget; exact (Option.some.inj hget).symm
  subst hv_l_eq
  have hρ₁_l_ne : ∀ z, z ≠ progVar y₀ → S₁_l'.ρ.lookup? z = S₁_l.ρ.lookup? z := fun z hz => by
    have hl := congrArg (fun S : EnvState => S.ρ.lookup? z) hS_in_eq
    dsimp only [S_in_l, EnvState.stepTo] at hl
    rw [HLLCEnv.lookup?_setOpt_of_ne _ hz, HLLCEnv.lookup?_setOpt_of_ne _ hz] at hl
    exact hl.symm
  have hh_l : h_l = h₁ := by
    rw [hΩ₁_l_eq] at hres_l; dsimp only [p₁] at hres_l
    cases hres_l with
    | projSumLeft hp_l _ => cases hp_l with | sub hbase => cases hbase; rfl
  subst hh_l
  change S₁_l'.Ω.lookup h₁ = some v_p_l' at hlook_l
  rw [hΩ₁_l_eq] at hlook_l hupd_l
  simp only [S₁_l, h₁, w_init, EnvState.stepTo, State.lookup, State.set_self, Option.some.injEq] at hlook_l
  subst hlook_l
  simp only [S₁_l, h₁, w_init, EnvState.stepTo, State.update, State.lookup, State.set_self, State.set_set_self,
    Option.some.injEq] at hupd_l
  have hΩ₂_l_eq : Ω₂_l' = Ω₂_l := hupd_l.symm; subst hΩ₂_l_eq
  have hf_l₁ : ∀ ℓ, Ω₂_l.findSharedLoanVal? ℓ = S_l.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hS_l.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx_l.symm.trans hw)
      (containsLoanShr_false_of_canTakeMutBor_ra hv_l_bor ℓ)
  have hu_l₁ : Ω₂_l.UniqueLoanShr := fun ℓ =>
    (hS_l.uniqueLoanShr ℓ).of_set_zero_general (.var x)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false
        (containsLoanShr_false_of_canTakeMutBor_ra hv_l_bor ℓ))
  have hf_l₂ : ∀ ℓ, (Ω₂_l.set (.var y₀) (.bot τ₀)).findSharedLoanVal? ℓ = S_l.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (hu_l₁ ℓ)
      (fun _ hw => by dsimp [Ω₂_l] at hw; rw [State.set_ne _ _ hne_id] at hw; cases hy₀_l.symm.trans hw)
      rfl).trans (hf_l₁ ℓ)
  have href_l_std : RefreshIdentEnv (Ω₂_l.set (.var y₀) (.bot τ₀)) (.var x)
      (S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?')
      ((S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?').setOpt (identToHLLC (.var x)) (some (.inl hv_l))) := by
    refine .active (by rw [State.set_ne _ _ hne_id.symm]; exact State.set_self _ _ _) rfl ?_
    exact .left τ₁ (EvalValWithPrev.of_evalVal_some (congr_find_sym_all_ra hev_l hf_l₂ fun σ => by
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar y₀ σ).symm,
        hρ₁_l_ne _ (progVar_ne_symVar y₀ σ).symm]
      dsimp [S₁_l, EnvState.stepTo]; simp [(progVar_ne_symVar x σ).symm]) _)
  cases href_l.det href_l_std
  subst hS₃_eq
  let S_out_l := S_l.stepTo Ω₂_l (S_l.ρ.set (progVar x) (.inl hv_l))
  let S_out_r := S_r.stepTo Ω₂_r (S_r.ρ.set (progVar x) (.inl hv_r))
  have hy₀_out_l : S_out_l (.var y₀) = none := by
    dsimp [S_out_l, Ω₂_l, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_l
  have hy₀_out_r : S_out_r (.var y₀) = none := by
    dsimp [S_out_r, Ω₂_r, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_r
  have h_eq_l : StateRelEnv (S_out_l.set (.var y₀) (.bot τ₀))
      (S₁_l'.stepTo (Ω₂_l.set (.var y₀) (.bot τ₀))
        ((S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?').setOpt (identToHLLC (.var x)) (some (.inl hv_l)))) :=
    envEquiv_at_bot_right_ra (hS_out_l.set_var_bot hy₀_out_l τ₀) (State.set_self _ _ _)
      fun z hz => by
        change (((S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?').set (progVar x) (.inl hv_l)).lookup? z) =
          (S_l.ρ.set (progVar x) (.inl hv_l)).lookup? z
        by_cases hzx : z = progVar x
        · subst hzx; simp
        · rw [lookup?_set_ne_ra hzx, lookup?_set_ne_ra hzx,
            HLLCEnv.lookup?_setOpt_of_ne _ hz, hρ₁_l_ne z hz]
          dsimp [S₁_l, EnvState.stepTo]; exact lookup?_set_ne_ra hzx
  have hS₃_r_wf := (h_eq_l.trans hrel₃).preserves_wf (hS_out_l.set_var_bot hy₀_out_l τ₀)
  have h_eq_r : StateRelEnv
      (S₁_r.stepTo (Ω₂_r.set (.var y₀) (.bot τ₀))
        ((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).setOpt (identToHLLC (.var x)) (some (.inl hv_r))))
      (S_out_r.set (.var y₀) (.bot τ₀)) :=
    envEquiv_at_bot_right_ra hS₃_r_wf (State.set_self _ _ _)
      fun z hz => by
        change (S_r.ρ.set (progVar x) (.inl hv_r)).lookup? z =
          (((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).set (progVar x) (.inl hv_r)).lookup? z)
        by_cases hzx : z = progVar x
        · subst hzx; simp
        · rw [lookup?_set_ne_ra hzx, lookup?_set_ne_ra hzx,
            HLLCEnv.lookup?_setOpt_of_ne _ hz]
          dsimp [S₁_r, EnvState.stepTo]; exact (lookup?_set_ne_ra hzx).symm
  exact of_set_var_bot_ra hS_out_l hy₀_out_l hy₀_out_r
    (by dsimp [S_out_l, EnvState.stepTo]; simp [hne_p, hy₀_ρ_l])
    (by dsimp [S_out_r, EnvState.stepTo]; simp [hne_p, hy₀_ρ_r])
    (h_eq_l.trans (hrel₃.trans h_eq_r))

abbrev ValStateRel.sumLeft := @ValStateRelEnv.sumLeft

/-- `ValStateRelEnv` is preserved under `Val.right · τ₀`. -/
theorem ValStateRelEnv.sumRight {v_l v_r : Val} {S_l S_r : EnvState} (τ₀ : Ty)
    {hv_l hv_r : HLLC.Val}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hval : ValStateRelEnv v_l S_l v_r S_r)
    (hev_l : EvalVal S_l.Ω S_l.ρ v_l (some hv_l))
    (hev_r : EvalVal S_r.Ω S_r.ρ v_r (some hv_r))
    (hv_r_bor : v_r.canTakeMutBor = Bool.true)
    (hwf_set_l : ∀ y, S_l (.var y) = none →
      (S_l.stepTo (S_l.Ω.set (.var y) v_l) (S_l.ρ.set (progVar y) hv_l)).WF) :
    ValStateRelEnv (.right v_l τ₀) S_l (.right v_r τ₀) S_r := by
  intro x hv_sum_l? hv_sum_r? hx_l hx_r hev_sum_l hev_sum_r
  cases hev_sum_l.det (.right τ₀ hev_l)
  cases hev_sum_r.det (.right τ₀ hev_r)
  have href_v := hval.refinesAtHole ⟨_, hev_l⟩ ⟨_, hev_r⟩
  have hv_l_bor : v_l.canTakeMutBor = Bool.true := href_v.2.2.1 hv_r_bor
  have hv_r_rval : v_r.canBeRval = Bool.true := Val.canBeRval_of_canTakeMutBor hv_r_bor
  let τ₁ : Ty := v_r.ty
  have hsz_r : v_r.sizeof = τ₁.sizeof := (Val.sizeof_ty v_r).symm
  have hsz_l : v_l.sizeof = τ₁.sizeof := href_v.1.trans hsz_r
  obtain ⟨y₀, hne, hy₀_l, hy₀_r, hy₀_ρ_l, hy₀_ρ_r⟩ := EnvState.exists_fresh_var_ne S_l S_r x
  have hS_y₀_l := hwf_set_l y₀ hy₀_l
  have hrel_y₀ : StateRelEnv
      (S_l.stepTo (S_l.Ω.set (.var y₀) v_l) (S_l.ρ.set (progVar y₀) hv_l))
      (S_r.stepTo (S_r.Ω.set (.var y₀) v_r) (S_r.ρ.set (progVar y₀) hv_r)) :=
    hval y₀ (some hv_l) (some hv_r) hy₀_l hy₀_r hev_l hev_r
  have hS_out_l := wf_set_sumRight_ra (τ₀ := τ₀) hS_l hS_y₀_l hne hx_l hy₀_l hv_l_bor hsz_l hev_l
  have hne_id : Ident.var y₀ ≠ .var x := fun h => hne (Ident.var.inj h)
  have hne_p : progVar y₀ ≠ progVar x := fun h => hne (progVar_inj.mp h)
  let w_init : Val := .right (.bot τ₁) τ₀
  have hx_y₀_l : (S_l.stepTo (S_l.Ω.set (.var y₀) v_l) (S_l.ρ.set (progVar y₀) hv_l)) (.var x) = none := by
    dsimp [EnvState.stepTo]; rw [State.set_ne _ _ hne_id.symm]; exact hx_l
  have hrel_yx := hrel_y₀.setOpt_var_of_isAnonClearable (x := x) (v := w_init)
    (hv? := some w_init.evalClearable) hS_y₀_l hx_y₀_l rfl (fun _ => rfl)
  have hS_yx_l := hS_y₀_l.setOpt_var_of_isAnonClearable (hv? := some w_init.evalClearable) hx_y₀_l rfl
    (fun _ => ⟨_, rfl, Val.evalValWithPrev_evalClearable _ _ rfl⟩)
  let S₁_l := S_l.stepTo (S_l.Ω.set (.var x) w_init) (S_l.ρ.set (progVar x) w_init.evalClearable)
  let S₁_r := S_r.stepTo (S_r.Ω.set (.var x) w_init) (S_r.ρ.set (progVar x) w_init.evalClearable)
  let S_in_l := S₁_l.stepTo (S₁_l.Ω.set (.var y₀) v_l) (S₁_l.ρ.setOpt (progVar y₀) (some hv_l))
  let S_in_r := S₁_r.stepTo (S₁_r.Ω.set (.var y₀) v_r) (S₁_r.ρ.setOpt (progVar y₀) (some hv_r))
  have hcomm_l : StateRelEnv
      ((S_l.stepTo (S_l.Ω.set (.var y₀) v_l) (S_l.ρ.set (progVar y₀) hv_l)).stepTo
        ((S_l.Ω.set (.var y₀) v_l).set (.var x) w_init)
        ((S_l.ρ.set (progVar y₀) hv_l).setOpt (progVar x) (some w_init.evalClearable))) S_in_l :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq hS_yx_l
      (State.set_comm_of_ne S_l.Ω hne_id v_l w_init)
      (fun z => by
        dsimp [S_in_l, S₁_l, EnvState.stepTo, HLLCEnv.setOpt]
        by_cases hz₁ : z = progVar x <;> by_cases hz₂ : z = progVar y₀ <;>
          simp_all [HLLCEnv.lookup?_set])
  have hcomm_r : StateRelEnv
      ((S_r.stepTo (S_r.Ω.set (.var y₀) v_r) (S_r.ρ.set (progVar y₀) hv_r)).stepTo
        ((S_r.Ω.set (.var y₀) v_r).set (.var x) w_init)
        ((S_r.ρ.set (progVar y₀) hv_r).setOpt (progVar x) (some w_init.evalClearable))) S_in_r :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq (hrel_yx.preserves_wf hS_yx_l)
      (State.set_comm_of_ne S_r.Ω hne_id v_r w_init)
      (fun z => by
        dsimp [S_in_r, S₁_r, EnvState.stepTo, HLLCEnv.setOpt]
        by_cases hz₁ : z = progVar x <;> by_cases hz₂ : z = progVar y₀ <;>
          simp_all [HLLCEnv.lookup?_set])
  have hS_in_l : S_in_l.WF := hcomm_l.preserves_wf hS_yx_l
  have hcomm_l_inv : StateRelEnv S_in_l
      ((S_l.stepTo (S_l.Ω.set (.var y₀) v_l) (S_l.ρ.set (progVar y₀) hv_l)).stepTo
        ((S_l.Ω.set (.var y₀) v_l).set (.var x) w_init)
        ((S_l.ρ.set (progVar y₀) hv_l).setOpt (progVar x) (some w_init.evalClearable))) :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq hS_in_l
      (State.set_comm_of_ne S_l.Ω hne_id v_l w_init).symm
      (fun z => by
        dsimp [S_in_l, S₁_l, EnvState.stepTo, HLLCEnv.setOpt]
        by_cases hz₁ : z = progVar x <;> by_cases hz₂ : z = progVar y₀ <;>
          simp_all [HLLCEnv.lookup?_set])
  have hrel_in : StateRelEnv S_in_l S_in_r := hcomm_l_inv.trans (hrel_yx.trans hcomm_r)
  let p₁ : Place := .proj (.var x (.sum τ₀ τ₁)) .right
  let h₁ : Hole := .step (.id (.var x)) .right
  let Ω₂_l := S_l.Ω.set (.var x) (.right v_l τ₀)
  let Ω₂_r := S_r.Ω.set (.var x) (.right v_r τ₀)
  obtain ⟨hv_p_r?, hev_vp_r⟩ :=
    EvalHoleOrVal.exists (Ω := S₁_r.Ω) S₁_r.ρ h₁ (.bot τ₁) (fun _ hc => by cases hc)
  have hev_v_r : EvalVal S₁_r.Ω S₁_r.ρ v_r (some hv_r) :=
    congr_find_sym_all_ra hev_r
      (State.findSharedLoanVal?_set_of_isAnonClearable hS_r.uniqueLoanShr hx_r (v := w_init) rfl)
      (fun σ => by dsimp [S₁_r, EnvState.stepTo]; simp [(progVar_ne_symVar x σ).symm])
  have hf_r₁ : ∀ ℓ, Ω₂_r.findSharedLoanVal? ℓ = S_r.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hS_r.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx_r.symm.trans hw)
      (containsLoanShr_false_of_canTakeMutBor_ra hv_r_bor ℓ)
  have hu_r₁ : Ω₂_r.UniqueLoanShr := fun ℓ =>
    (hS_r.uniqueLoanShr ℓ).of_set_zero_general (.var x)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false
        (containsLoanShr_false_of_canTakeMutBor_ra hv_r_bor ℓ))
  have hf_r₂ : ∀ ℓ, (Ω₂_r.set (.var y₀) (.bot τ₁)).findSharedLoanVal? ℓ = S_r.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (hu_r₁ ℓ)
      (fun _ hw => by dsimp [Ω₂_r] at hw; rw [State.set_ne _ _ hne_id] at hw; cases hy₀_r.symm.trans hw)
      rfl).trans (hf_r₁ ℓ)
  have href_r : RefreshIdentEnv (Ω₂_r.set (.var y₀) (.bot τ₁)) (.var x)
      (S₁_r.ρ.setOpt (progVar y₀) hv_p_r?)
      ((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).setOpt (identToHLLC (.var x)) (some (.inr hv_r))) := by
    refine .active (by rw [State.set_ne _ _ hne_id.symm]; exact State.set_self _ _ _) rfl ?_
    exact .right τ₀ (EvalValWithPrev.of_evalVal_some (congr_find_sym_all_ra hev_r hf_r₂ fun σ => by
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar y₀ σ).symm]
      dsimp [S₁_r, EnvState.stepTo]; simp [(progVar_ne_symVar x σ).symm]) _)
  have hswap_r : AssignSwapVarEnv y₀ p₁ S_in_r
      (S₁_r.stepTo (Ω₂_r.set (.var y₀) (.bot τ₁))
        ((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).setOpt (identToHLLC (.var x)) (some (.inr hv_r)))) :=
    .mk (by dsimp [S₁_r, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_r)
      (.projSumRight (.sub (.base (by simp [S₁_r, EnvState.stepTo, State.inDom]))) (State.set_self _ _ _))
      (by simp [S₁_r, w_init, EnvState.lookup, State.lookup])
      rfl (by simp [S₁_r, Ω₂_r, w_init, State.update, State.lookup, State.set_set_self])
      hev_v_r hev_vp_r href_r (by simp [p₁, Place.ty, Ty.projTy, Val.sizeof])
      (by simpa [p₁, Place.ty, Ty.projTy] using hsz_r) (fun h => by cases h)
  obtain ⟨S₃_l, hswap_l, hrel₃⟩ := AssignSwapVarEnv.preserves_rel hS_in_l hrel_in hswap_r
    (fun _ hw => by dsimp [S_in_r, EnvState.stepTo] at hw; rw [State.set_self] at hw; cases hw; exact hv_r_rval)
  obtain ⟨v_l', v_p_l', S₁_l', h_l, Ω₂_l', _, hv_p_l?', ρ₃_l,
    hS_in_eq, hS₃_eq, hfresh_l', hres_l, hlook_l, _, hupd_l, _, _, href_l, _, _, _⟩ := hswap_l.destruct
  have hΩ₁_l_eq : S₁_l'.Ω = S₁_l.Ω := by
    have her := congrArg (fun S : EnvState => S.Ω.erase (.var y₀)) hS_in_eq
    dsimp [S_in_l, EnvState.stepTo] at her
    have hy₀_S₁_l : S₁_l.Ω (.var y₀) = none := by
      dsimp [S₁_l, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_l
    rw [State.erase_set_of_none hy₀_S₁_l, State.erase_set_of_none hfresh_l'] at her
    exact her.symm
  have hv_l_eq : v_l' = v_l := by
    have hget := congrArg (fun S : EnvState => S.Ω (.var y₀)) hS_in_eq
    dsimp [S_in_l, EnvState.stepTo] at hget
    rw [State.set_self, State.set_self] at hget; exact (Option.some.inj hget).symm
  subst hv_l_eq
  have hρ₁_l_ne : ∀ z, z ≠ progVar y₀ → S₁_l'.ρ.lookup? z = S₁_l.ρ.lookup? z := fun z hz => by
    have hl := congrArg (fun S : EnvState => S.ρ.lookup? z) hS_in_eq
    dsimp only [S_in_l, EnvState.stepTo] at hl
    rw [HLLCEnv.lookup?_setOpt_of_ne _ hz, HLLCEnv.lookup?_setOpt_of_ne _ hz] at hl
    exact hl.symm
  have hh_l : h_l = h₁ := by
    rw [hΩ₁_l_eq] at hres_l; dsimp only [p₁] at hres_l
    cases hres_l with
    | projSumRight hp_l _ => cases hp_l with | sub hbase => cases hbase; rfl
  subst hh_l
  change S₁_l'.Ω.lookup h₁ = some v_p_l' at hlook_l
  rw [hΩ₁_l_eq] at hlook_l hupd_l
  simp only [S₁_l, h₁, w_init, EnvState.stepTo, State.lookup, State.set_self, Option.some.injEq] at hlook_l
  subst hlook_l
  simp only [S₁_l, h₁, w_init, EnvState.stepTo, State.update, State.lookup, State.set_self, State.set_set_self,
    Option.some.injEq] at hupd_l
  have hΩ₂_l_eq : Ω₂_l' = Ω₂_l := hupd_l.symm; subst hΩ₂_l_eq
  have hf_l₁ : ∀ ℓ, Ω₂_l.findSharedLoanVal? ℓ = S_l.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hS_l.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx_l.symm.trans hw)
      (containsLoanShr_false_of_canTakeMutBor_ra hv_l_bor ℓ)
  have hu_l₁ : Ω₂_l.UniqueLoanShr := fun ℓ =>
    (hS_l.uniqueLoanShr ℓ).of_set_zero_general (.var x)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false
        (containsLoanShr_false_of_canTakeMutBor_ra hv_l_bor ℓ))
  have hf_l₂ : ∀ ℓ, (Ω₂_l.set (.var y₀) (.bot τ₁)).findSharedLoanVal? ℓ = S_l.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (hu_l₁ ℓ)
      (fun _ hw => by dsimp [Ω₂_l] at hw; rw [State.set_ne _ _ hne_id] at hw; cases hy₀_l.symm.trans hw)
      rfl).trans (hf_l₁ ℓ)
  have href_l_std : RefreshIdentEnv (Ω₂_l.set (.var y₀) (.bot τ₁)) (.var x)
      (S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?')
      ((S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?').setOpt (identToHLLC (.var x)) (some (.inr hv_l))) := by
    refine .active (by rw [State.set_ne _ _ hne_id.symm]; exact State.set_self _ _ _) rfl ?_
    exact .right τ₀ (EvalValWithPrev.of_evalVal_some (congr_find_sym_all_ra hev_l hf_l₂ fun σ => by
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar y₀ σ).symm,
        hρ₁_l_ne _ (progVar_ne_symVar y₀ σ).symm]
      dsimp [S₁_l, EnvState.stepTo]; simp [(progVar_ne_symVar x σ).symm]) _)
  cases href_l.det href_l_std
  subst hS₃_eq
  let S_out_l := S_l.stepTo Ω₂_l (S_l.ρ.set (progVar x) (.inr hv_l))
  let S_out_r := S_r.stepTo Ω₂_r (S_r.ρ.set (progVar x) (.inr hv_r))
  have hy₀_out_l : S_out_l (.var y₀) = none := by
    dsimp [S_out_l, Ω₂_l, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_l
  have hy₀_out_r : S_out_r (.var y₀) = none := by
    dsimp [S_out_r, Ω₂_r, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_r
  have h_eq_l : StateRelEnv (S_out_l.set (.var y₀) (.bot τ₁))
      (S₁_l'.stepTo (Ω₂_l.set (.var y₀) (.bot τ₁))
        ((S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?').setOpt (identToHLLC (.var x)) (some (.inr hv_l)))) :=
    envEquiv_at_bot_right_ra (hS_out_l.set_var_bot hy₀_out_l τ₁) (State.set_self _ _ _)
      fun z hz => by
        change (((S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?').set (progVar x) (.inr hv_l)).lookup? z) =
          (S_l.ρ.set (progVar x) (.inr hv_l)).lookup? z
        by_cases hzx : z = progVar x
        · subst hzx; simp
        · rw [lookup?_set_ne_ra hzx, lookup?_set_ne_ra hzx,
            HLLCEnv.lookup?_setOpt_of_ne _ hz, hρ₁_l_ne z hz]
          dsimp [S₁_l, EnvState.stepTo]; exact lookup?_set_ne_ra hzx
  have hS₃_r_wf := (h_eq_l.trans hrel₃).preserves_wf (hS_out_l.set_var_bot hy₀_out_l τ₁)
  have h_eq_r : StateRelEnv
      (S₁_r.stepTo (Ω₂_r.set (.var y₀) (.bot τ₁))
        ((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).setOpt (identToHLLC (.var x)) (some (.inr hv_r))))
      (S_out_r.set (.var y₀) (.bot τ₁)) :=
    envEquiv_at_bot_right_ra hS₃_r_wf (State.set_self _ _ _)
      fun z hz => by
        change (S_r.ρ.set (progVar x) (.inr hv_r)).lookup? z =
          (((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).set (progVar x) (.inr hv_r)).lookup? z)
        by_cases hzx : z = progVar x
        · subst hzx; simp
        · rw [lookup?_set_ne_ra hzx, lookup?_set_ne_ra hzx,
            HLLCEnv.lookup?_setOpt_of_ne _ hz]
          dsimp [S₁_r, EnvState.stepTo]; exact (lookup?_set_ne_ra hzx).symm
  exact of_set_var_bot_ra hS_out_l hy₀_out_l hy₀_out_r
    (by dsimp [S_out_l, EnvState.stepTo]; simp [hne_p, hy₀_ρ_l])
    (by dsimp [S_out_r, EnvState.stepTo]; simp [hne_p, hy₀_ρ_r])
    (h_eq_l.trans (hrel₃.trans h_eq_r))

abbrev ValStateRel.sumRight := @ValStateRelEnv.sumRight

private def AgreeExceptPV_mv (x : Var) (hv? : Option HLLC.Val) (ρ_orig ρ_mod : HLLCEnv) : Prop :=
  ∀ z, ρ_mod.lookup? z = (ρ_orig.setOpt (progVar x) hv?).lookup? z

private theorem AgreeExceptPV_mv.refl (x : Var) (hv? : Option HLLC.Val) (ρ : HLLCEnv) :
    AgreeExceptPV_mv x hv? ρ (ρ.setOpt (progVar x) hv?) :=
  fun _ => rfl

private theorem AgreeExceptPV_mv.lookup?_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV_mv x hv? ρ₁ ρ₂) {z : Var} (hz : z ≠ progVar x) :
    ρ₂.lookup? z = ρ₁.lookup? z :=
  (h z).trans (HLLCEnv.lookup?_setOpt_of_ne ρ₁ hz hv?)

private theorem AgreeExceptPV_mv.lookup?_symVar {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV_mv x hv? ρ₁ ρ₂) (σ : SymId) :
    ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ) :=
  h.lookup?_ne (progVar_ne_symVar x σ).symm

private theorem AgreeExceptPV_mv.lookup?_backVar {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV_mv x hv? ρ₁ ρ₂) (a : AbsId) :
    ρ₂.lookup? (backVar a) = ρ₁.lookup? (backVar a) :=
  h.lookup?_ne (progVar_ne_backVar x a).symm

private theorem AgreeExceptPV_mv.set_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV_mv x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) (w : HLLC.Val) :
    AgreeExceptPV_mv x hv? (ρ₁.set k w) (ρ₂.set k w) := by
  intro z; by_cases hz : z = k
  · subst hz
    simp only [HLLCEnv.lookup?_set, ↓reduceIte, HLLCEnv.lookup?_setOpt_of_ne _ hk hv?]
  · simp only [HLLCEnv.lookup?_set, hz, ↓reduceIte, h z]
    cases hv? <;> simp [HLLCEnv.setOpt, HLLCEnv.lookup?_set, hz]

private theorem AgreeExceptPV_mv.setOpt_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV_mv x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) (w? : Option HLLC.Val) :
    AgreeExceptPV_mv x hv? (ρ₁.setOpt k w?) (ρ₂.setOpt k w?) := by
  cases w? with | none => exact h | some w => exact h.set_ne hk w

private theorem AgreeExceptPV_mv.erase_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV_mv x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) :
    AgreeExceptPV_mv x hv? (ρ₁.erase k) (ρ₂.erase k) := by
  intro z; by_cases hz : z = k
  · subst hz
    simp only [HLLCEnv.lookup?_erase, ↓reduceIte, HLLCEnv.lookup?_setOpt_of_ne _ hk hv?]
  · simp only [HLLCEnv.lookup?_erase, hz, ↓reduceIte, h z]
    cases hv? <;> simp [HLLCEnv.setOpt, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, hz]

private theorem AgreeExceptPV_mv.substMany_eq {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV_mv x hv? ρ₁ ρ₂) {e : HLLC.Expr} (he : e.hasVar (progVar x) = Bool.false) :
    e.substMany ρ₂ = e.substMany ρ₁ :=
  e.substMany_congr fun z hz => h.lookup?_ne fun hzx => by rw [hzx, he] at hz; cases hz

private theorem EvalVal.congr_find_sym_mv {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (h : EvalVal Ω₁ ρ₁ v hv?)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ v hv? := by
  induction h with
  | lit l => exact .lit l
  | sym σ τ => rw [← hs σ]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfind _ ih => exact .borrowShr τ (hf _ _ hfind) ih
  | borrowRes τ hfind _ ih => exact .borrowRes τ (hf _ _ hfind) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem EvalValWithPrev.congr_find_sym_mv {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {prev? hv? : Option HLLC.Val} (h : EvalValWithPrev Ω₁ ρ₁ v prev? hv?)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalValWithPrev Ω₂ ρ₂ v prev? hv? := by
  induction h with
  | lit l p => exact .lit l p
  | sym σ τ p => rw [← hs σ]; exact .sym σ τ p
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ p hfind hev => exact .borrowShr τ p (hf _ _ hfind) (hev.congr_find_sym_mv hf hs)
  | borrowRes τ p hfind hev => exact .borrowRes τ p (hf _ _ hfind) (hev.congr_find_sym_mv hf hs)
  | bot τ p => exact .bot τ p
  | loanMut ℓ τ p => exact .loanMut ℓ τ p
  | ignored τ p => exact .ignored τ p

private theorem EvalValDefault.congr_find_sym_mv {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (h : EvalValDefault Ω₁ ρ₁ v hv?)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalValDefault Ω₂ ρ₂ v hv? := by
  induction h with
  | lit l => exact .lit l
  | sym σ τ => rw [← hs σ]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfind _ ih => exact .borrowShr τ (hf _ _ hfind) ih
  | borrowRes τ hfind _ ih => exact .borrowRes τ (hf _ _ hfind) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem evalHolePrev?_congr_root_mv {ρ₁ ρ₂ : HLLCEnv} :
    ∀ {h : Hole}, (∀ id, h.root = .id id → ρ₂.lookup? (identToHLLC id) = ρ₁.lookup? (identToHLLC id)) →
      evalHolePrev? ρ₂ h = evalHolePrev? ρ₁ h
  | .id id₀, hr => hr id₀ rfl
  | .abs _ _, _ => rfl
  | .step h' δ, hr => by
    have ih := evalHolePrev?_congr_root_mv (h := h') (fun id hid => hr id (by simpa [Hole.root] using hid))
    cases δ <;> simp [evalHolePrev?, ih]

private theorem evalHolePrev?_agreeExceptPV_mv {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptPV_mv x hv? ρ₁ ρ₂) {h : Hole} (hroot : h.root ≠ .id (.var x)) :
    evalHolePrev? ρ₂ h = evalHolePrev? ρ₁ h :=
  evalHolePrev?_congr_root_mv fun id hid => hag.lookup?_ne fun e =>
    hroot (by rw [hid, (identToHLLC_inj (id₁ := id) (id₂ := .var x)).mp e])

private theorem EvalHoleOrVal.transport_mv {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {h₁ h₂ : Hole} {v : Val}
    {hv? : Option HLLC.Val} (hev : EvalHoleOrVal Ω₁ ρ₁ h₁ v hv?)
    (hlook : Ω₂.lookup h₂ = Ω₁.lookup h₁)
    (hhole : holeToExprHLLC h₂ = holeToExprHLLC h₁)
    (hprev : evalHolePrev? ρ₂ h₂ = evalHolePrev? ρ₁ h₁)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalHoleOrVal Ω₂ ρ₂ h₂ v hv? := by
  have he_eq : holeToExprStateHLLC Ω₂ h₂ = holeToExprStateHLLC Ω₁ h₁ := by
    unfold holeToExprStateHLLC; rw [hlook, hhole]
  cases hev with
  | someHole hs₁ hev₁ =>
    exact .someHole (he_eq.trans hs₁) (hprev ▸ hev₁.congr_find_sym_mv hf hs)
  | noneHole hn₁ hev₁ =>
    exact .noneHole (he_eq.trans hn₁) (hev₁.congr_find_sym_mv hf hs)

private theorem bindValSymsEnv_agreeExceptPV_mv {x : Var} {hv? : Option HLLC.Val}
    (w : Val) (hw : HLLC.Val) {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptPV_mv x hv? ρ₁ ρ₂) :
    AgreeExceptPV_mv x hv? (bindValSymsEnv w hw ρ₁) (bindValSymsEnv w hw ρ₂) := by
  induction w generalizing hw ρ₁ ρ₂ with
  | sym σ _ => exact hag.set_ne (progVar_ne_symVar x σ).symm hw
  | pair v₀ v₁ ih₀ ih₁ => cases hw <;> exact ih₁ _ (ih₀ _ hag)
  | left v _ ih | right v _ ih => cases hw <;> exact ih _ hag
  | borrowMut _ v ih | loanShr _ v ih => exact ih hw hag
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hag

private theorem lookupLoanVarExpr_hasVar_false_mv {z : Var}
    (table : List ((Loan × HLLC.Ty) × Var)) (hnot : ∀ p ∈ table, p.2 ≠ z) (k : Loan × HLLC.Ty) :
    (lookupLoanVarExpr table k).hasVar z = Bool.false := by
  unfold lookupLoanVarExpr lookupLoanExpr
  induction table with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.map_cons, List.findSome?_cons]
    by_cases hq : q.1 == k
    · simp [hq, HLLC.Expr.hasVar, beq_false_of_ne (hnot q (.head _))]
    · simp only [hq]; exact ih fun p hp => hnot p (.tail _ hp)

private theorem mkTupleExpr_hasVar_false_mv {z : Var} :
    ∀ (es : List HLLC.Expr), (∀ e ∈ es, e.hasVar z = Bool.false) → (mkTupleExpr es).hasVar z = Bool.false
  | [], _ => rfl
  | [e], h => h e (.head _)
  | e :: e' :: es, h => by
    simp [mkTupleExpr, HLLC.Expr.hasVar, h e (.head _),
      mkTupleExpr_hasVar_false_mv (e' :: es) fun a ha => h a (.tail _ ha)]

private theorem letTuple_hasVar_false_mv {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx) :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat),
      e_tup.hasVar z = Bool.false → body.hasVar z = Bool.false →
      (letTuple xs e_tup body tmpBase).hasVar z = Bool.false
  | [], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | [y], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | y :: y' :: rest, e_tup, body, tmpBase, he, hb => by
    have ht : (tmpVar tmpBase == z) = Bool.false := beq_false_of_ne (hz_tmp tmpBase).symm
    simp [letTuple, HLLC.Expr.hasVar, he, ht,
      letTuple_hasVar_false_mv hz_tmp (y' :: rest) (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1)
        (by simp [HLLC.Expr.hasVar, ht]) hb]

private theorem zip_tmpVars_ne_mv {α : Type} {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx)
    (xs : List α) (f : Nat → Nat) (n : Nat) :
    ∀ p ∈ xs.zip ((List.range n).map (fun i => tmpVar (f i))), p.2 ≠ z := by
  intro p hp
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (List.of_mem_zip hp).2
  rw [← hi]; exact (hz_tmp (f i)).symm

private theorem projectExpr_hasVar_false_mv {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx)
    {e : HLLC.Expr} (he : e.hasVar z = Bool.false) (idx : Nat) :
    (projectSumLeftExpr e idx).hasVar z = Bool.false ∧
    (projectSumRightExpr e idx).hasVar z = Bool.false ∧
    (projectFstExpr e).hasVar z = Bool.false ∧
    (projectSndExpr e).hasVar z = Bool.false := by
  have ht : (tmpVar (idx + 1) == z) = Bool.false := beq_false_of_ne (hz_tmp (idx + 1)).symm
  have hml : (HLLC.Expr.matchSum e (tmpVar (idx + 1)) (.var (tmpVar (idx + 1))) (tmpVar (idx + 1)) .panic).hasVar z =
      Bool.false := by simp [HLLC.Expr.hasVar, he, ht]
  have hmr : (HLLC.Expr.matchSum e (tmpVar (idx + 1)) .panic (tmpVar (idx + 1)) (.var (tmpVar (idx + 1)))).hasVar z =
      Bool.false := by simp [HLLC.Expr.hasVar, he, ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases e with
    | val v => cases v <;> first | rfl | exact hml
    | inl _ => exact he
    | _ => exact hml
  · cases e with
    | val v => cases v <;> first | rfl | exact hmr
    | inr _ => exact he
    | _ => exact hmr
  · cases e with
    | val v => cases v <;> first | rfl | exact he
    | pair e₀ e₁ => simp only [HLLC.Expr.hasVar, Bool.or_eq_false_iff] at he; exact he.1
    | _ => exact he
  · cases e with
    | val v => cases v <;> first | rfl | exact he
    | pair e₀ e₁ => simp only [HLLC.Expr.hasVar, Bool.or_eq_false_iff] at he; exact he.2
    | _ => exact he

private theorem mergeAbsBody_hasVar_false_mv (A₀ A₁ A : RegionAbs) {z : Var}
    (hz_tmp : ∀ idx, z ≠ tmpVar idx) (hz_back : ∀ a, z ≠ backVar a) :
    let m := A.numLoansMut; let m₁ := A₁.numLoansMut
    let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
    let inVars := (List.range m).map (fun i => tmpVar (1 + i))
    let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
    let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
    let inTable := A.loansMutTyped.zip inVars
    let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
    let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
    let argsFor₁ := A₁.loansMutTyped.map (lookupLoanVarExpr inTable)
    let argsFor₀ := A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))
    let mergedOutExprs := A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))
    let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁)
    let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀)
    let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
    (letTuple inVars (.var (tmpVar 0))
      (letTuple outVars₁ call₁
        (letTuple outVars₀ call₀ (mkTupleExpr mergedOutExprs)
          (tmpScratch + inVars.length + outVars₁.length))
        (tmpScratch + inVars.length)) tmpScratch).hasVar z = Bool.false := by
  dsimp only
  have hin := zip_tmpVars_ne_mv hz_tmp A.loansMutTyped (1 + ·) A.numLoansMut
  have hout₁ := zip_tmpVars_ne_mv hz_tmp A₁.borrowsMutTyped (1 + A.numLoansMut + ·) A₁.numBorrowsMut
  have hout₀ := zip_tmpVars_ne_mv hz_tmp A₀.borrowsMutTyped (1 + A.numLoansMut + A₁.numBorrowsMut + ·) A₀.numBorrowsMut
  apply letTuple_hasVar_false_mv hz_tmp
  · simp [HLLC.Expr.hasVar, beq_false_of_ne (hz_tmp 0).symm]
  · apply letTuple_hasVar_false_mv hz_tmp
    · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₁.absId).symm, Bool.false_or]
      exact mkTupleExpr_hasVar_false_mv _ fun e he => by
        obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]; exact lookupLoanVarExpr_hasVar_false_mv _ hin k
    · apply letTuple_hasVar_false_mv hz_tmp
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₀.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false_mv _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false_mv _ (fun p hp => (List.mem_append.mp hp).elim (hout₁ p) (hin p)) k
      · exact mkTupleExpr_hasVar_false_mv _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false_mv _ (fun p hp => (List.mem_append.mp hp).elim (hout₀ p) (hout₁ p)) k

private theorem ToAbsEnv.agreeExceptPV_mv {e_u : HLLC.Expr} {w : Val} {As : List RegionAbs}
    {ρ₁ ρ_out₁ ρ₂ : HLLCEnv} {idx : Nat} {x : Var} {hv? : Option HLLC.Val}
    (he : e_u.hasVar (progVar x) = Bool.false) (hag : AgreeExceptPV_mv x hv? ρ₁ ρ₂)
    (hto : ToAbsEnv e_u w As ρ₁ idx ρ_out₁) :
    ∃ ρ_out₂, ToAbsEnv e_u w As ρ₂ idx ρ_out₂ ∧ AgreeExceptPV_mv x hv? ρ_out₁ ρ_out₂ := by
  induction hto generalizing ρ₂ with
  | empty hp => exact ⟨ρ₂, .empty hp, hag⟩
  | plain a r hp => exact ⟨_, .plain a r hp, hag.set_ne (progVar_ne_backVar x a).symm _⟩
  | sharedBorrow a r ℓ τ => exact ⟨_, .sharedBorrow a r ℓ τ, hag.set_ne (progVar_ne_backVar x a).symm _⟩
  | mutLoan a r ℓ τ => exact ⟨_, .mutLoan a r ℓ τ, hag.set_ne (progVar_ne_backVar x a).symm _⟩
  | sharedLoan a r ℓ v₀ =>
    refine ⟨_, .sharedLoan a r ℓ v₀, ?_⟩
    unfold applyToAbsSharedLoanEnv
    rw [hag.substMany_eq he]; exact hag.set_ne (progVar_ne_backVar x a).symm _
  | mutBorrow a r hnb hin hnm hs ht =>
    refine ⟨_, .mutBorrow a r hnb hin hnm hs ht, ?_⟩
    unfold applyToAbsMutBorrowEnv
    rw [hag.substMany_eq he]; exact hag.set_ne (progVar_ne_backVar x a).symm _
  | @sumLeft _ _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ', h', ha'⟩ := ih (projectExpr_hasVar_false_mv (progVar_ne_tmpVar x) he idx₀).1 hag
    exact ⟨ρ', .sumLeft h', ha'⟩
  | @sumRight _ _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ', h', ha'⟩ := ih (projectExpr_hasVar_false_mv (progVar_ne_tmpVar x) he idx₀).2.1 hag
    exact ⟨ρ', .sumRight h', ha'⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨ρ_m, hl, hal⟩ := ihl (projectExpr_hasVar_false_mv (progVar_ne_tmpVar x) he 0).2.2.1 hag
    obtain ⟨ρ_o, hr, har⟩ := ihr (projectExpr_hasVar_false_mv (progVar_ne_tmpVar x) he 0).2.2.2 hal
    exact ⟨ρ_o, .pair hl hr hdisj, har⟩

private theorem MergeAbsEnv.agreeExceptPV_mv {A₀ A₁ A : RegionAbs} {ρ₁ ρ_out₁ ρ₂ : HLLCEnv}
    {x : Var} {hv? : Option HLLC.Val} (hag : AgreeExceptPV_mv x hv? ρ₁ ρ₂)
    (hm : MergeAbsEnv A₀ A₁ A ρ₁ ρ_out₁) :
    ∃ ρ_out₂, MergeAbsEnv A₀ A₁ A ρ₂ ρ_out₂ ∧ AgreeExceptPV_mv x hv? ρ_out₁ ρ_out₂ := by
  cases hm with
  | mk hmg =>
    refine ⟨_, .mk hmg, ?_⟩
    unfold applyMergeAbsHLLC; dsimp only
    rw [hag.substMany_eq (mergeAbsBody_hasVar_false_mv A₀ A₁ A (progVar_ne_tmpVar x) (progVar_ne_backVar x))]
    exact ((hag.erase_ne (progVar_ne_backVar x _).symm).erase_ne (progVar_ne_backVar x _).symm).set_ne
      (progVar_ne_backVar x _).symm _

private theorem applyAbsPermHLLC_agreeExceptPV_mv (A : RegionAbs) (vals' : List Val)
    {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptPV_mv x hv? ρ₁ ρ₂) :
    AgreeExceptPV_mv x hv? (applyAbsPermHLLC A vals' ρ₁) (applyAbsPermHLLC A vals' ρ₂) := by
  unfold applyAbsPermHLLC; dsimp only
  have hb :
      (let A' : RegionAbs := { A with vals := vals' }
       let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
       let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
       let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
       let inTable' := A'.loansMutTyped.zip inVars'; let outTable := A.borrowsMutTyped.zip outVars
       let callA := HLLC.Expr.app (.var (backVar A.absId))
         (mkTupleExpr (A.loansMutTyped.map (lookupLoanVarExpr inTable')))
       let tmpScratch := 1 + m' + n + 1
       letTuple inVars' (.var (tmpVar 0))
         (letTuple outVars callA (mkTupleExpr (A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)))
           (tmpScratch + inVars'.length)) tmpScratch).hasVar (progVar x) = Bool.false := by
    dsimp only
    have hin := zip_tmpVars_ne_mv (progVar_ne_tmpVar x) ({ A with vals := vals' } : RegionAbs).loansMutTyped (1 + ·)
      ({ A with vals := vals' } : RegionAbs).loansMutTyped.length
    have hout := zip_tmpVars_ne_mv (progVar_ne_tmpVar x) A.borrowsMutTyped
      (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + ·) A.borrowsMutTyped.length
    apply letTuple_hasVar_false_mv (progVar_ne_tmpVar x)
    · simp [HLLC.Expr.hasVar, beq_false_of_ne (progVar_ne_tmpVar x 0).symm]
    · apply letTuple_hasVar_false_mv (progVar_ne_tmpVar x)
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (progVar_ne_backVar x A.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false_mv _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]; exact lookupLoanVarExpr_hasVar_false_mv _ hin k
      · exact mkTupleExpr_hasVar_false_mv _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]; exact lookupLoanVarExpr_hasVar_false_mv _ hout k
  rw [hag.substMany_eq hb]
  exact hag.set_ne (progVar_ne_backVar x A.absId).symm _

private theorem ValLiveAgree.of_evalValWithPrev₂_mv {Ω : State} {ρ₀ ρ₁ : HLLCEnv} {w : Val} {hv₀ hv₁ : HLLC.Val}
    (h₀ : EvalValWithPrev Ω ρ₀ w (some hv₀) (some hv₀))
    (h₁ : EvalValWithPrev Ω ρ₁ w (some hv₁) (some hv₁))
    (hwin : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω.FreshSym σ)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    ValLiveAgree w hv₀ hv₁ := by
  induction w generalizing hv₀ hv₁ with
  | lit l =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀; cases h₁; cases e₀; cases e₁; exact .lit l _
  | sym σ τ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀; cases h₁; rw [hsym σ (hwin σ (by simp [Val.containsSym])), ← e₁] at e₀; cases e₀; exact .sym σ τ _
  | pair v₀ v₁ ih₀ ih₁ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with | @pair _ _ _ a₀? b₀? g₀₀ g₀₁ => cases h₁ with | @pair _ _ _ a₁? b₁? g₁₀ g₁₁ =>
      cases a₀? <;> cases b₀? <;> simp [pairHLLCOpt] at e₀
      cases a₁? <;> cases b₁? <;> simp [pairHLLCOpt] at e₁
      subst e₀; subst e₁
      exact .pair (ih₀ g₀₀ g₁₀ fun σ h => hwin σ (by simp [Val.containsSym, h]))
        (ih₁ g₀₁ g₁₁ fun σ h => hwin σ (by simp [Val.containsSym, h]))
  | left v τ ih =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with | @left _ _ _ a₀? g₀ => cases h₁ with | @left _ _ _ a₁? g₁ =>
      cases a₀? <;> simp at e₀; cases a₁? <;> simp at e₁; subst e₀; subst e₁
      exact .left τ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | right v τ ih =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with | @right _ _ _ a₀? g₀ => cases h₁ with | @right _ _ _ a₁? g₁ =>
      cases a₀? <;> simp at e₀; cases a₁? <;> simp at e₁; subst e₀; subst e₁
      exact .right τ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | borrowMut ℓ v ih =>
    cases h₀ with | borrowMut _ g₀ => cases h₁ with | borrowMut _ g₁ =>
      exact .borrowMut ℓ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | loanShr ℓ v ih =>
    cases h₀ with | loanShr _ g₀ => cases h₁ with | loanShr _ g₁ =>
      exact .loanShr ℓ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | borrowShr ℓ τ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with | borrowShr _ _ hf₀ ev₀ => cases h₁ with | borrowShr _ _ hf₁ ev₁ =>
      rw [hf₀] at hf₁; cases hf₁
      have ev₀' := ev₀.congr_sym (fun _ h hf => hf (EnvState.containsSym_of_findSharedLoanVal? hf₀ h)) hsym
      rw [← e₀, ← e₁] at *; cases ev₀'.det ev₁; exact .borrowShr ℓ τ _
  | borrowRes ℓ τ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with | borrowRes _ _ hf₀ ev₀ => cases h₁ with | borrowRes _ _ hf₁ ev₁ =>
      rw [hf₀] at hf₁; cases hf₁
      have ev₀' := ev₀.congr_sym (fun _ h hf => hf (EnvState.containsSym_of_findSharedLoanVal? hf₀ h)) hsym
      rw [← e₀, ← e₁] at *; cases ev₀'.det ev₁; exact .borrowRes ℓ τ _
  | bot τ => exact .bot τ hv₀ hv₁
  | loanMut ℓ τ => exact .loanMut ℓ τ hv₀ hv₁
  | ignored τ => exact .ignored τ hv₀ hv₁

private theorem StateRelEnv.of_wf_sym_abs_mv {S₀ S₁ : EnvState}
    (hΩ : S₀.Ω = S₁.Ω) (hwf₀ : S₀.WF) (hwf₁ : S₁.WF)
    (hsym : ∀ σ, ¬ S₀.Ω.FreshSym σ → S₀.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (habs : ∀ A ∈ S₀.Ω.abs, ∀ f₀ f₁,
      S₀.ρ.lookup? (backVar A.absId) = some f₀ →
      S₁.ρ.lookup? (backVar A.absId) = some f₁ →
      ClosureEquiv f₀ f₁) :
    StateRelEnv S₀ S₁ := by
  rcases S₀ with ⟨Ω, ρ₀⟩; rcases S₁ with ⟨Ω₁, ρ₁⟩
  dsimp only at hΩ; subst hΩ
  refine .envEquiv (fun σ hnot => ?_) (fun A hA => ?_) (fun id w hlook hnb => ?_) (fun idx => ?_)
  · obtain ⟨hv, h₀⟩ := hwf₀.sym_bound σ hnot
    exact ⟨hv, h₀, (hsym σ hnot).symm.trans h₀⟩
  · obtain ⟨x₀, b₀, h₀⟩ := hwf₀.abs_bound A hA
    obtain ⟨x₁, b₁, h₁⟩ := hwf₁.abs_bound A hA
    exact ⟨x₀, b₀, x₁, b₁, h₀, h₁, habs A hA _ _ h₀ h₁⟩
  · obtain ⟨hv₀, hl₀, hev₀⟩ := hwf₀.val_coherent id w hlook hnb
    obtain ⟨hv₁, hl₁, hev₁⟩ := hwf₁.val_coherent id w hlook hnb
    exact ⟨hv₀, hv₁, hl₀, hl₁, ValLiveAgree.of_evalValWithPrev₂_mv hev₀ hev₁
      (fun _ hc hf => hf (.inl ⟨id, w, hlook, hc⟩)) hsym⟩
  · exact (hwf₀.no_tmp idx).trans (hwf₁.no_tmp idx).symm

private def AgreeSymBack_mv (ρ_tgt ρ_res : HLLCEnv) : Prop :=
  (∀ σ, ρ_res.lookup? (symVar σ) = ρ_tgt.lookup? (symVar σ)) ∧
  (∀ a, ρ_res.lookup? (backVar a) = ρ_tgt.lookup? (backVar a))

private theorem AgreeExceptPV_mv.toAgreeSymBack_mv {x : Var} {hv? hv'? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV_mv x hv? ρ₁ ρ₂) :
    AgreeSymBack_mv (ρ₁.setOpt (progVar x) hv'?) ρ₂ :=
  ⟨fun σ => (h.lookup?_symVar σ).trans (HLLCEnv.lookup?_setOpt_of_ne ρ₁ (progVar_ne_symVar x σ).symm hv'?).symm,
   fun a => (h.lookup?_backVar a).trans (HLLCEnv.lookup?_setOpt_of_ne ρ₁ (progVar_ne_backVar x a).symm hv'?).symm⟩

private theorem StateRelEnv.close_sym_back_mv {S : EnvState} {Ω_b : State} {ρ_res ρ_tgt : HLLCEnv}
    (hrel : StateRelEnv S { Ω := Ω_b, ρ := ρ_res })
    (hwf_S : S.WF)
    (hwf_target : EnvState.WF { Ω := Ω_b, ρ := ρ_tgt })
    (hag : AgreeSymBack_mv ρ_tgt ρ_res) :
    StateRelEnv S { Ω := Ω_b, ρ := ρ_tgt } :=
  hrel.trans (StateRelEnv.of_wf_sym_abs_mv rfl (hrel.preserves_wf hwf_S) hwf_target
    (fun σ _ => hag.1 σ)
    (fun B _ f₀ f₁ hf₀ hf₁ => by
      dsimp only at hf₀ hf₁; rw [hag.2 B.absId, hf₁] at hf₀
      injection hf₀ with e; subst e; exact .refl _))

private theorem EvalVal.exists_any_ρ_mv {Ω₁ Ω₂ : State} {ρ₁ : HLLCEnv} {w : Val} {hv₁? : Option HLLC.Val}
    (hev : EvalVal Ω₁ ρ₁ w hv₁?)
    (hw_bor : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → Ω₂.containsBorrowShrRes ℓ)
    (hfind : ∀ ℓ, Ω₂.containsBorrowShrRes ℓ → Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (ρ₂ : HLLCEnv) :
    ∃ hv₂?, EvalVal Ω₂ ρ₂ w hv₂? := by
  induction hev with
  | lit l => exact ⟨_, .lit l⟩
  | sym σ τ => exact ⟨_, .sym σ τ⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨_, g₀⟩ := ih₀ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h])
    obtain ⟨_, g₁⟩ := ih₁ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h])
    exact ⟨_, .pair g₀ g₁⟩
  | left τ _ ih | right τ _ ih | borrowMut τ _ ih | loanShr τ _ ih =>
    obtain ⟨_, g⟩ := ih fun ℓ' h => hw_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h)
    first | exact ⟨_, .left τ g⟩ | exact ⟨_, .right τ g⟩ | exact ⟨_, .borrowMut τ g⟩ | exact ⟨_, .loanShr τ g⟩
  | @borrowShr ℓ τ _ _ hf _ ih =>
    have hf₂ := (hfind ℓ (hw_bor ℓ (by simp [Val.containsBorrowShrRes]))).trans hf
    obtain ⟨_, g⟩ := ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h
    exact ⟨_, .borrowShr τ hf₂ g⟩
  | @borrowRes ℓ τ _ _ hf _ ih =>
    have hf₂ := (hfind ℓ (hw_bor ℓ (by simp [Val.containsBorrowShrRes]))).trans hf
    obtain ⟨_, g⟩ := ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h
    exact ⟨_, .borrowRes τ hf₂ g⟩
  | bot τ => exact ⟨_, .bot τ⟩
  | loanMut ℓ τ => exact .intro _ (.loanMut ℓ τ)
  | ignored τ => exact .intro _ (.ignored τ)

private theorem RefreshHoleRootEnv.exists_of_wf_find_mv {S : EnvState} {Ω₂ : State}
    (hS : S.WF) (hWF₂ : Ω₂.WF) (huniq₂ : Ω₂.UniqueLoanShr) (h : Hole) (ρ_in : HLLCEnv)
    (hfind : ∀ ℓ, Ω₂.containsBorrowShrRes ℓ → Ω₂.findSharedLoanVal? ℓ = S.Ω.findSharedLoanVal? ℓ) :
    ∃ ρ', RefreshHoleRootEnv Ω₂ h ρ_in ρ' := by
  cases hr : h.rootIdent? with
  | none => exact ⟨ρ_in, .noneRoot hr⟩
  | some id_r =>
    obtain ⟨ρ', href⟩ := RefreshIdentEnv.exists Ω₂ id_r ρ_in fun w hw _ =>
      EvalValWithPrev.exists ρ_in w _ fun ℓ hc => by
        have hb₂ : Ω₂.containsBorrowShrRes ℓ := .inl ⟨id_r, w, hw, hc⟩
        obtain ⟨z, hf₂⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (huniq₂ ℓ)
          (hWF₂.borrowShrResHasLoan ℓ hb₂)
        obtain ⟨_, hev₁⟩ := hS.evalVal_of_findSharedLoanVal? ((hfind ℓ hb₂).symm.trans hf₂)
        obtain ⟨hv₂?, hev₂⟩ := hev₁.exists_any_ρ_mv
          (fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h) hfind ρ_in
        exact ⟨z, hv₂?, hf₂, hev₂⟩
    exact ⟨ρ', .someRoot hr href⟩

private theorem EvalHoleOrVal.exists_of_wf_mv {S : EnvState} (hS : S.WF) (h : Hole) {v : Val}
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S.Ω.containsBorrowShrRes ℓ) :
    ∃ hv?, EvalHoleOrVal S.Ω S.ρ h v hv? := by
  refine EvalHoleOrVal.exists S.ρ h v fun ℓ hc => ?_
  obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hS.uniqueLoanShr ℓ)
    (hS.wf_Ω.borrowShrResHasLoan ℓ (hbor ℓ hc))
  obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? hf
  exact ⟨w, some hv, some hv, hf, hev, EvalValDefault.of_evalVal_some hev⟩

private theorem AgreeSymBack_mv.refl (ρ : HLLCEnv) : AgreeSymBack_mv ρ ρ := ⟨fun _ => rfl, fun _ => rfl⟩

private theorem AgreeSymBack_mv.setOpt_ident {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack_mv ρ₁ ρ₂) (id : Ident)
    (hv₁? hv₂? : Option HLLC.Val) :
    AgreeSymBack_mv (ρ₁.setOpt (identToHLLC id) hv₁?) (ρ₂.setOpt (identToHLLC id) hv₂?) :=
  ⟨fun σ => by
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_symVar id σ).symm,
      HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_symVar id σ).symm]; exact h.1 σ,
   fun a => by
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_backVar id a).symm,
      HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_backVar id a).symm]; exact h.2 a⟩

private theorem AgreeSymBack_mv.setOpt_anonVar {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack_mv ρ₁ ρ₂) (u : Unnamed)
    (hv₁? hv₂? : Option HLLC.Val) :
    AgreeSymBack_mv (ρ₁.setOpt (anonVar u) hv₁?) (ρ₂.setOpt (anonVar u) hv₂?) :=
  h.setOpt_ident (.unnamed u) hv₁? hv₂?

private theorem AgreeSymBack_mv.setOpt_progVar_left {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack_mv ρ₁ ρ₂) (x : Var)
    (hv? : Option HLLC.Val) :
    AgreeSymBack_mv (ρ₁.setOpt (progVar x) hv?) ρ₂ :=
  ⟨fun σ => (h.1 σ).trans (HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm hv?).symm,
   fun a => (h.2 a).trans (HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm hv?).symm⟩

private theorem AgreeSymBack_mv.setOpt_progVar_right {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack_mv ρ₁ ρ₂) (x : Var)
    (hv? : Option HLLC.Val) :
    AgreeSymBack_mv ρ₁ (ρ₂.setOpt (progVar x) hv?) :=
  ⟨fun σ => (HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm hv?).trans (h.1 σ),
   fun a => (HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm hv?).trans (h.2 a)⟩

private theorem AgreeSymBack_mv.refresh_holeRoot {Ω₁ Ω₂ : State} {h₁ h₂ : Hole} {ρ₁ ρ'₁ ρ₂ ρ'₂ : HLLCEnv}
    (h : AgreeSymBack_mv ρ₁ ρ₂)
    (href₁ : RefreshHoleRootEnv Ω₁ h₁ ρ₁ ρ'₁) (href₂ : RefreshHoleRootEnv Ω₂ h₂ ρ₂ ρ'₂) :
    AgreeSymBack_mv ρ'₁ ρ'₂ :=
  ⟨fun σ => by rw [href₁.lookup?_symVar, href₂.lookup?_symVar]; exact h.1 σ,
   fun a => by rw [href₁.lookup?_backVar, href₂.lookup?_backVar]; exact h.2 a⟩

private theorem AgreeSymBack_mv.init_freshMutLoanRoot {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack_mv ρ₁ ρ₂)
    (h₀ : Hole) (w : Val) (τ : Ty) :
    AgreeSymBack_mv (initFreshMutLoanRootEnv h₀ w τ ρ₁) (initFreshMutLoanRootEnv h₀ w τ ρ₂) := by
  cases h₀ with
  | id id₀ =>
    simp only [initFreshMutLoanRootEnv]
    cases w.isBot
    · exact h
    · exact h.setOpt_ident id₀ (some _) (some _)
  | abs _ _ | step _ _ => exact h

private theorem Val.canTakeMutBor_of_lookup_mv {v w : Val} {vh : ValHole}
    (hv : v.canTakeMutBor = Bool.true) (hlook : v.lookup vh = some w) :
    w.canTakeMutBor = Bool.true := by
  induction vh generalizing w with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
  | step vh' δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      have hu := ih hmatch
      simp_all [Val.canTakeMutBor]

private theorem Hole.disjoint_of_canTakeMutBor_mv {Ω : State} {h₀ h : Hole} {w d : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook₀ : Ω.lookup h₀ = some w)
    (hlook_h : Ω.lookup h = some d)
    (hvalid : d.canTakeMutBor = Bool.true)
    (hw : (w.IsAtomic ∧ w.canTakeMutBor = Bool.false) ∨ ∃ ℓ u, w = .loanShr ℓ u) :
    h₀.Disjoint h := by
  have hw_false : w.canTakeMutBor = Bool.false := by
    rcases hw with ⟨_, hf⟩ | ⟨_, _, rfl⟩
    · exact hf
    · rfl
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook₀ vh] at hlook_h
    rcases hw with ⟨hatom, _⟩ | ⟨ℓ, u, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic hatom hlook_h
      rw [hvalid] at hw_false; cases hw_false
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlook_h; subst hlook_h; simp [Val.canTakeMutBor] at hvalid
      · rw [Val.lookup_prepend] at hlook_h
        cases δ₀ <;> simp [Val.lookup] at hlook_h
        rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotShr; contradiction
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook_h vh] at hlook₀
    rw [Val.canTakeMutBor_of_lookup_mv hvalid hlook₀] at hw_false; cases hw_false

private theorem Hole.disjoint_of_not_isPrefixOf_of_isAtomic_mv {Ω : State} {h₀ h : Hole} {w d : Val}
    (hlook₀ : Ω.lookup h₀ = some w) (hatom : w.IsAtomic)
    (hlook_h : Ω.lookup h = some d) (hnot : ¬ h.IsPrefixOf h₀) :
    h₀.Disjoint h := by
  refine ⟨fun hp => ?_, hnot⟩
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rw [State.lookup_append hlook₀ vh] at hlook_h
  obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom hlook_h
  exact hnot (Hole.isPrefixOf_iff_append.mpr ⟨.here, by simp [Hole.append]⟩)

private theorem swap_set_bot_eq_mv {Ω Ω' : State} {x : Var} {h : Hole} {id_p : Ident} {v : Val} {τ : Ty}
    (hroot : h.root = .id id_p) (hne_hx : h.root ≠ .id (.var x))
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h (.bot τ) = some Ω') :
    (Ω.set (.var x) (.bot τ)).swapVarHole x h = Ω'.set (.var x) v := by
  have hl_s : (Ω.set (.var x) (.bot τ)).lookup h = some v := by
    rw [State.lookup_set_ne_root _ _ hne_hx, hlook]
  have hupd_s : (Ω.set (.var x) (.bot τ)).update h (.bot τ) = some (Ω'.set (.var x) (.bot τ)) := by
    rw [State.update_set_ne_root _ _ _ hne_hx, hupd]; rfl
  rw [State.swapVarHole_eq_of_update hroot (State.set_self _ _ _) hl_s hupd_s, State.set_set_self]

private theorem FreshSym.set_bot_mv {Ω : State} {σ : SymId} (hfresh : Ω.FreshSym σ) (x : Var) (τ : Ty) :
    (Ω.set (.var x) (.bot τ)).FreshSym σ := fun hc => hfresh <| by
  rcases hc with ⟨id', u, hi, hu⟩ | hA
  · by_cases hy : id' = .var x
    · subst hy; rw [State.set_self] at hi; injection hi with e; subst e; cases hu
    · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', u, hi, hu⟩
  · exact .inr hA

private theorem FreshLoan.set_bot_mv {Ω : State} {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ) (x : Var) (τ : Ty) :
    (Ω.set (.var x) (.bot τ)).FreshLoan ℓ := fun hc => hfresh <| by
  rcases hc with ⟨id', u, hi, hu⟩ | hA
  · by_cases hy : id' = .var x
    · subst hy; rw [State.set_self] at hi; injection hi with e; subst e; cases hu
    · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', u, hi, hu⟩
  · exact .inr hA

private theorem containsLoanShr_set_bot_iff_mv {Ω : State} {x : Var} {τ : Ty} {ℓ : Loan}
    (hx : Ω (.var x) = none) :
    (Ω.set (.var x) (.bot τ)).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
  constructor
  · rintro (⟨id', u, hi, hu⟩ | hA)
    · by_cases hy : id' = .var x
      · subst hy; rw [State.set_self] at hi; injection hi with e; subst e; cases hu
      · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', u, hi, hu⟩
    · exact .inr hA
  · rintro (⟨id', u, hi, hu⟩ | hA)
    · have hy : id' ≠ .var x := fun e => by subst e; rw [hx] at hi; cases hi
      exact .inl ⟨id', u, by rw [State.set_ne _ _ hy, hi], hu⟩
    · exact .inr hA

private theorem containsLoanMut_set_bot_iff_mv {Ω : State} {x : Var} {τ : Ty} {ℓ : Loan}
    (hx : Ω (.var x) = none) :
    (Ω.set (.var x) (.bot τ)).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := by
  constructor
  · rintro (⟨id', u, hi, hu⟩ | hA)
    · by_cases hy : id' = .var x
      · subst hy; rw [State.set_self] at hi; injection hi with e; subst e; cases hu
      · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', u, hi, hu⟩
    · exact .inr hA
  · rintro (⟨id', u, hi, hu⟩ | hA)
    · have hy : id' ≠ .var x := fun e => by subst e; rw [hx] at hi; cases hi
      exact .inl ⟨id', u, by rw [State.set_ne _ _ hy, hi], hu⟩
    · exact .inr hA

private theorem containsBorrowMut_set_bot_iff_mv {Ω : State} {x : Var} {τ : Ty} {ℓ : Loan}
    (hx : Ω (.var x) = none) :
    (Ω.set (.var x) (.bot τ)).containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ := by
  constructor
  · rintro (⟨id', u, hi, hu⟩ | hA)
    · by_cases hy : id' = .var x
      · subst hy; rw [State.set_self] at hi; injection hi with e; subst e; cases hu
      · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', u, hi, hu⟩
    · exact .inr hA
  · rintro (⟨id', u, hi, hu⟩ | hA)
    · have hy : id' ≠ .var x := fun e => by subst e; rw [hx] at hi; cases hi
      exact .inl ⟨id', u, by rw [State.set_ne _ _ hy, hi], hu⟩
    · exact .inr hA

private theorem containsBorrowShrRes_set_bot_iff_mv {Ω : State} {x : Var} {τ : Ty} {ℓ : Loan}
    (hx : Ω (.var x) = none) :
    (Ω.set (.var x) (.bot τ)).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  constructor
  · rintro (⟨id', u, hi, hu⟩ | hA)
    · by_cases hy : id' = .var x
      · subst hy; rw [State.set_self] at hi; injection hi with e; subst e; cases hu
      · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', u, hi, hu⟩
    · exact .inr hA
  · rintro (⟨id', u, hi, hu⟩ | hA)
    · have hy : id' ≠ .var x := fun e => by subst e; rw [hx] at hi; cases hi
      exact .inl ⟨id', u, by rw [State.set_ne _ _ hy, hi], hu⟩
    · exact .inr hA

private theorem move_set_wf_mv {S : EnvState} {Ω' : State} {p : Place} {h : Hole} {v : Val}
    {x : Var} {hv? : Option HLLC.Val}
    (hS : S.WF) (hres : ResolvePlace S.Ω .mov p h) (hlook : S.lookup h = some v)
    (hvalid : v.canMove = Bool.true)
    (hupd : S.Ω.update h (.bot p.ty) = some Ω') (hsize : v.sizeof = p.ty.sizeof)
    (hx : Ω' (.var x) = none)
    (hev : EvalVal Ω' S.ρ v hv?) :
    (∃ hv, hv? = some hv) ∧
    ({ Ω := Ω'.set (.var x) v, ρ := S.ρ.setOpt (progVar x) hv? } : EnvState).WF := by
  have hrv := EvalRvalEnv.op (EvalOpEnv.move (m := .llbcPlus) hres hlook hvalid hupd hsize)
  have hS₁ : (S.stepTo Ω' S.ρ).WF := hrv.preserves_wf hS
  obtain ⟨_, hv₀, hev₀⟩ := hrv.evalVal_some hS
  have hhv : hv? = some hv₀ := EvalVal.det hev hev₀
  subst hhv
  refine ⟨⟨hv₀, rfl⟩, ?_⟩
  have hno_shr := hrv.toEvalRval.no_loanShr_and_clean
  have hf_eq : ∀ ℓ', (Ω'.set (.var x) v).findSharedLoanVal? ℓ' = Ω'.findSharedLoanVal? ℓ' :=
    fun ℓ' => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS₁.uniqueLoanShr ℓ')
      (fun _ hw => by cases hx.symm.trans hw) (hno_shr.1 ℓ')
  refine ⟨{ sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
            no_tmp := HLLCEnv.noTmpVars_setOpt hS₁.toRhoWF.no_tmp (progVar_ne_tmpVar x) (some hv₀) },
    (EvalRval.preserves_wf hS.wf_Ω hrv.toEvalRval).2 (.var x) hx,
    fun ℓ' => (hS₁.uniqueLoanShr ℓ').of_set_zero_general (.var x)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_shr.1 ℓ')),
    hS₁.loanShrClean.of_set_zero_general (.var x) hno_shr.2.1,
    EnvState.ValCoherent.set_ident hS₁.val_coherent (fun ℓ' _ => hf_eq ℓ') fun _ =>
      ⟨hv₀, rfl, EvalValWithPrev.of_evalVal_some (hev₀.congr_findSharedLoanVal?_eq hf_eq) (some hv₀)⟩⟩
  · dsimp only at hnot ⊢
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
    rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hv_c | hΩ₁
    · exact (hrv.preserves_rhoWF_and_sym_bound hS.toRhoWF).2 σ hv_c
    · exact hS₁.toRhoWF.sym_bound σ fun hf => hf hΩ₁
  · dsimp only at hA ⊢
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x A.absId).symm]
    exact hS₁.toRhoWF.abs_bound A hA

private theorem move_inside_comm_mv {Ω_a Ω_b Ω'_a Ω'_b : State} {h h₀ : Hole}
    {u_a u_b w_old w_new : Val} {τ : Ty} {x : Var}
    (hlook_a : Ω_a.lookup h = some u_a) (hupd_a : Ω_a.update h (.bot τ) = some Ω'_a)
    (hlook_b : Ω_b.lookup h = some u_b) (hupd_b : Ω_b.update h (.bot τ) = some Ω'_b)
    (hlook₀ : Ω_a.lookup h₀ = some w_old) (hupd₀ : Ω_a.update h₀ w_new = some Ω_b)
    (hp : h.IsPrefixOf h₀) :
    ∃ vh,
      h₀ = h.append vh ∧
      u_a.lookup vh = some w_old ∧
      u_a.update vh w_new = some u_b ∧
      Ω'_b = Ω'_a ∧
      (Ω'_a.set (.var x) u_a).lookup ((Hole.id (.var x)).append vh) = some w_old ∧
      (Ω'_a.set (.var x) u_a).update ((Hole.id (.var x)).append vh) w_new =
        some (Ω'_b.set (.var x) u_b) ∧
      ((Hole.id (.var x)).append vh).insideAbs = Bool.false := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  have hu_look : u_a.lookup vh = some w_old := by rw [← State.lookup_append hlook_a vh, hlook₀]
  obtain ⟨u_a', hu_upd, _⟩ := Val.update_lookup_self u_a vh hu_look w_new
  have hupd_ab : Ω_a.update h u_a' = some Ω_b := by rw [← State.update_append hlook_a vh hu_upd, hupd₀]
  have hu_eq : u_a' = u_b := by
    have hl := State.lookup_of_update hupd_ab
    rw [hlook_b] at hl; injection hl.symm
  subst hu_eq
  have hΩ_eq : Ω'_a = Ω'_b := by
    have hi := ((State.update_idem hupd_ab (.bot τ)).trans hupd_a).symm.trans hupd_b
    injection hi
  rcases hΩ_eq with rfl
  have hstep : (Ω'_a.set (.var x) u_a).lookup (.id (.var x)) = some u_a := by simp [State.lookup]
  refine ⟨vh, rfl, hu_look, hu_upd, rfl,
    by rw [State.lookup_append hstep vh, hu_look],
    by rw [State.update_append hstep vh hu_upd]; simp [State.update, State.set_set_self],
    Hole.insideAbs_eq_false_of_root_id (i := .var x) (by rw [Hole.root_append]; rfl)⟩

private theorem move_disjoint_comm_mv {Ω_a Ω_b Ω'_a Ω'_b : State} {h h₀ : Hole}
    {u_a u_b w_old w_new : Val} {τ : Ty} {x : Var}
    (hx_a : Ω_a (.var x) = none)
    (hlook_a : Ω_a.lookup h = some u_a) (hupd_a : Ω_a.update h (.bot τ) = some Ω'_a)
    (hlook_b : Ω_b.lookup h = some u_b) (hupd_b : Ω_b.update h (.bot τ) = some Ω'_b)
    (hlook₀ : Ω_a.lookup h₀ = some w_old) (hupd₀ : Ω_a.update h₀ w_new = some Ω_b)
    (hdisj : h₀.Disjoint h) :
    u_a = u_b ∧
    h₀.root ≠ .id (.var x) ∧
    Ω'_a.update h₀ w_new = some Ω'_b ∧
    (Ω'_a.set (.var x) u_a).lookup h₀ = some w_old ∧
    (Ω'_a.set (.var x) u_a).update h₀ w_new = some (Ω'_b.set (.var x) u_b) := by
  have hne_x0 : h₀.root ≠ .id (.var x) := State.root_ne_id_of_lookup_of_eq_none hlook₀ hx_a
  have hu_eq : u_a = u_b := by
    have hl := State.lookup_of_update_disjoint hdisj hupd₀
    rw [hlook_b, hlook_a] at hl; injection hl.symm
  subst hu_eq
  obtain ⟨Ω_m, hupd_m, hupd_h'⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd₀
  rw [hupd_b] at hupd_h'; injection hupd_h' with heq; subst heq
  exact ⟨rfl, hne_x0, hupd_m,
    by rw [State.lookup_set_ne_root _ _ hne_x0, State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook₀],
    by rw [State.update_set_ne_root _ _ _ hne_x0, hupd_m]; rfl⟩

private theorem finish_move_step_mv
    {S_a S_b : EnvState} {Ω'_a Ω'_b : State} {p : Place} {h : Hole} {v_a v_b : Val}
    (hstep_rel : StateRelEnv S_a S_b)
    (hS_a : S_a.WF)
    (hres_b : ResolvePlace S_b.Ω .mov p h)
    (hlook_a : S_a.lookup h = some v_a) (hlook_b : S_b.lookup h = some v_b)
    (hvalid_a : v_a.canMove = Bool.true) (hvalid_b : v_b.canMove = Bool.true)
    (hupd_a : S_a.Ω.update h (.bot p.ty) = some Ω'_a) (hupd_b : S_b.Ω.update h (.bot p.ty) = some Ω'_b)
    (hsz_a : v_a.sizeof = p.ty.sizeof) (hsz_b : v_b.sizeof = p.ty.sizeof)
    (hmain :
      S_b.WF →
      h.root = .id (.var p.rootVar) → h.insideAbs = Bool.false →
      h.insideSharedValue = Bool.false → h.insideBorrowedValue = Bool.false →
      ∀ (x : Var) (hv_a? hv_b? : Option HLLC.Val),
        S_a.Ω (.var x) = none → S_b.Ω (.var x) = none →
        h.root ≠ .id (.var x) → x ≠ p.rootVar →
        ({ Ω := Ω'_a.set (.var x) v_a, ρ := S_a.ρ.setOpt (progVar x) hv_a? } : EnvState).WF →
        ({ Ω := Ω'_b.set (.var x) v_b, ρ := S_b.ρ.setOpt (progVar x) hv_b? } : EnvState).WF →
        (S_a.Ω.set (.var x) (.bot p.ty)).swapVarHole x h = Ω'_a.set (.var x) v_a →
        (S_b.Ω.set (.var x) (.bot p.ty)).swapVarHole x h = Ω'_b.set (.var x) v_b →
        (∀ ℓ', (Ω'_a.set (.var x) v_a).findSharedLoanVal? ℓ' = S_a.Ω.findSharedLoanVal? ℓ') →
      ∃ ρ_res,
        StateRelEnv { Ω := Ω'_a.set (.var x) v_a, ρ := S_a.ρ.setOpt (progVar x) hv_a? }
          { Ω := Ω'_b.set (.var x) v_b, ρ := ρ_res } ∧
        AgreeSymBack_mv (S_b.ρ.setOpt (progVar x) hv_b?) ρ_res) :
    ValStateRelEnv v_a (S_a.stepTo Ω'_a S_a.ρ) v_b (S_b.stepTo Ω'_b S_b.ρ) := by
  have hk : (Cap.mov : Cap) ≠ .imm := by decide
  have hS_b : S_b.WF := hstep_rel.preserves_wf hS_a
  have hres_a : ResolvePlace S_a.Ω .mov p h := hres_b.of_stateRelEnv_ne_imm hstep_rel hk
  obtain ⟨hroot, hnotAbs, hnotShr, hnotBor_fn, _⟩ := hres_b.root_and_flags_of_ne_imm hk
  have hnotBor : h.insideBorrowedValue = Bool.false := hnotBor_fn rfl
  intro x hv_a? hv_b? hx₁ hx₂ hev₁ hev₂
  have hL_wf := (move_set_wf_mv hS_a hres_a hlook_a hvalid_a hupd_a hsz_a hx₁ hev₁).2
  have hR_wf := (move_set_wf_mv hS_b hres_b hlook_b hvalid_b hupd_b hsz_b hx₂ hev₂).2
  have hx_a : S_a.Ω (.var x) = none := (State.update_eq_none_iff hlook_a hupd_a (.var x)).mp hx₁
  have hx_b : S_b.Ω (.var x) = none := (State.update_eq_none_iff hlook_b hupd_b (.var x)).mp hx₂
  have hne_hx : h.root ≠ .id (.var x) := State.root_ne_id_of_lookup_of_eq_none hlook_a hx_a
  have hne_xp : x ≠ p.rootVar := fun heq => hne_hx (by rw [hroot, heq])
  have hswap_a := swap_set_bot_eq_mv hroot hne_hx hlook_a hupd_a
  have hswap_b := swap_set_bot_eq_mv hroot hne_hx hlook_b hupd_b
  have hf_L : ∀ ℓ', (Ω'_a.set (.var x) v_a).findSharedLoanVal? ℓ' = S_a.Ω.findSharedLoanVal? ℓ' :=
    fun ℓ' => findSharedLoanVal?_hole_relocate hS_a.wf_Ω.allUniqueAbs hS_a.uniqueLoanShr hnotShr
      hlook_a hupd_a hx₁ rfl (Nat.le_refl _) rfl
  obtain ⟨ρ_res, hrel_L, hag_res⟩ :=
    hmain hS_b hroot hnotAbs hnotShr hnotBor x hv_a? hv_b? hx_a hx_b hne_hx hne_xp hL_wf hR_wf hswap_a hswap_b hf_L
  exact hrel_L.close_sym_back_mv hL_wf hR_wf hag_res

private theorem RewriteBorrowShr.eq_none_mv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {id : Ident} (h₂ : Ω₂ id = none) : Ω₁ id = none := by
  induction hrew with
  | refl => exact h₂
  | step _ hlook hupd _ ih => exact ih ((State.update_eq_none_iff hlook hupd id).mp h₂)

private theorem RewriteBorrowShrList.eq_none_mv {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {id : Ident} (h₂ : Ω₂ id = none) : Ω₁ id = none := by
  induction hrew with
  | nil => exact h₂
  | cons hs _ ih => exact hs.eq_none_mv (ih h₂)

private theorem RewriteBorrowShr.set_of_eq_none_mv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {id : Ident} (hx₂ : Ω₂ id = none) (w : Val) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₁.set id w) (Ω₂.set id w) := by
  induction hrew with
  | refl => exact .refl _
  | @step Ω_b Ω_c h_b τ_b _ hlook_b hupd_b huniq ih =>
    have hx_b : Ω_b id = none := (State.update_eq_none_iff hlook_b hupd_b id).mp hx₂
    have hne : h_b.root ≠ .id id := State.root_ne_id_of_lookup_of_eq_none hlook_b hx_b
    exact .step (ih hx_b) (by rw [State.lookup_set_ne_root _ _ hne, hlook_b])
      (by rw [State.update_set_ne_root _ _ _ hne, hupd_b]; rfl) huniq

private theorem RewriteBorrowShrRes.set_of_eq_none_mv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {id : Ident} (hx₂ : Ω₂ id = none) (w : Val) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₁.set id w) (Ω₂.set id w) := by
  induction hrew with
  | refl => exact .refl _
  | @stepShr Ω_b Ω_c h_b τ_b _ hlook_b hupd_b huniq ih =>
    have hx_b : Ω_b id = none := (State.update_eq_none_iff hlook_b hupd_b id).mp hx₂
    have hne : h_b.root ≠ .id id := State.root_ne_id_of_lookup_of_eq_none hlook_b hx_b
    exact .stepShr (ih hx_b) (by rw [State.lookup_set_ne_root _ _ hne, hlook_b])
      (by rw [State.update_set_ne_root _ _ _ hne, hupd_b]; rfl) huniq
  | @stepRes Ω_b Ω_c h_b τ_b _ hlook_b hupd_b huniq ih =>
    have hx_b : Ω_b id = none := (State.update_eq_none_iff hlook_b hupd_b id).mp hx₂
    have hne : h_b.root ≠ .id id := State.root_ne_id_of_lookup_of_eq_none hlook_b hx_b
    exact .stepRes (ih hx_b) (by rw [State.lookup_set_ne_root _ _ hne, hlook_b])
      (by rw [State.update_set_ne_root _ _ _ hne, hupd_b]; rfl) huniq

private theorem RewriteBorrowShrList.set_of_eq_none_mv {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {id : Ident} (hx₂ : Ω₂ id = none) (w : Val) :
    RewriteBorrowShrList splits (Ω₁.set id w) (Ω₂.set id w) := by
  induction hrew with
  | nil => exact .nil _
  | cons hs hr ih => exact .cons (hs.set_of_eq_none_mv (hr.eq_none_mv hx₂) w) (ih hx₂)

private theorem RewriteBorrowShr.comm_move_mv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ Ω'_1 Ω'_2 : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    {x y : Var} {h : Hole} {u₁ u₂ : Val} {τ : Ty}
    (hne_xy : x ≠ y) (hroot : h.root = .id (.var y)) (hnotShr : h.insideSharedValue = Bool.false)
    (hx₂ : Ω₂ (.var x) = none)
    (hd₁ : Ω₁.lookup h = some u₁) (hupd₁ : Ω₁.update h (.bot τ) = some Ω'_1)
    (hd₂ : Ω₂.lookup h = some u₂) (hupd₂ : Ω₂.update h (.bot τ) = some Ω'_2)
    (hsz₂ : u₂.sizeof = τ.sizeof) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω'_1.set (.var x) u₁) (Ω'_2.set (.var x) u₂) := by
  have hne_hx : h.root ≠ .id (.var x) := by rw [hroot]; exact fun e => hne_xy.symm (Ident.var.inj (HoleRoot.id.inj e))
  rw [← swap_set_bot_eq_mv hroot hne_hx hd₁ hupd₁, ← swap_set_bot_eq_mv hroot hne_hx hd₂ hupd₂]
  exact (hrew.set_of_eq_none_mv hx₂ (.bot τ)).swapVarHole hne_xy hroot hnotShr (State.set_self _ _ _)
    (by rw [State.lookup_set_ne_root _ _ hne_hx, hd₂]) hsz₂.symm

private theorem RewriteBorrowShrRes.comm_move_mv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ Ω'_1 Ω'_2 : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    {x y : Var} {h : Hole} {u₁ u₂ : Val} {τ : Ty}
    (hne_xy : x ≠ y) (hroot : h.root = .id (.var y)) (hnotShr : h.insideSharedValue = Bool.false)
    (hx₂ : Ω₂ (.var x) = none)
    (hd₁ : Ω₁.lookup h = some u₁) (hupd₁ : Ω₁.update h (.bot τ) = some Ω'_1)
    (hd₂ : Ω₂.lookup h = some u₂) (hupd₂ : Ω₂.update h (.bot τ) = some Ω'_2)
    (hsz₂ : u₂.sizeof = τ.sizeof) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω'_1.set (.var x) u₁) (Ω'_2.set (.var x) u₂) := by
  have hne_hx : h.root ≠ .id (.var x) := by rw [hroot]; exact fun e => hne_xy.symm (Ident.var.inj (HoleRoot.id.inj e))
  rw [← swap_set_bot_eq_mv hroot hne_hx hd₁ hupd₁, ← swap_set_bot_eq_mv hroot hne_hx hd₂ hupd₂]
  exact (hrew.set_of_eq_none_mv hx₂ (.bot τ)).swapVarHole hne_xy hroot hnotShr (State.set_self _ _ _)
    (by rw [State.lookup_set_ne_root _ _ hne_hx, hd₂]) hsz₂.symm

private theorem RewriteBorrowShrList.comm_move_mv {splits : List (Loan × Loan)} {Ω₁ Ω₂ Ω'_1 Ω'_2 : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    {x y : Var} {h : Hole} {u₁ u₂ : Val} {τ : Ty}
    (hne_xy : x ≠ y) (hroot : h.root = .id (.var y)) (hnotShr : h.insideSharedValue = Bool.false)
    (hx₂ : Ω₂ (.var x) = none)
    (hd₁ : Ω₁.lookup h = some u₁) (hupd₁ : Ω₁.update h (.bot τ) = some Ω'_1)
    (hd₂ : Ω₂.lookup h = some u₂) (hupd₂ : Ω₂.update h (.bot τ) = some Ω'_2)
    (hsz₂ : u₂.sizeof = τ.sizeof) :
    RewriteBorrowShrList splits (Ω'_1.set (.var x) u₁) (Ω'_2.set (.var x) u₂) := by
  have hne_hx : h.root ≠ .id (.var x) := by rw [hroot]; exact fun e => hne_xy.symm (Ident.var.inj (HoleRoot.id.inj e))
  rw [← swap_set_bot_eq_mv hroot hne_hx hd₁ hupd₁, ← swap_set_bot_eq_mv hroot hne_hx hd₂ hupd₂]
  exact (hrew.set_of_eq_none_mv hx₂ (.bot τ)).swapVarHole hne_xy hroot hnotShr (State.set_self _ _ _)
    (by rw [State.lookup_set_ne_root _ _ hne_hx, hd₂]) hsz₂.symm

private theorem reborrowShared_uniqInner_mv
    {Ω_a Ω'_a : State} {x x_p : Var} {h h_loan : Hole} {v_l u : Val} {ℓ₀ : Loan} {τ : Ty}
    (hne_xp : x ≠ x_p) (hroot : h.root = .id (.var x_p)) (hnotAbs : h.insideAbs = Bool.false)
    (hx_a : Ω_a (.var x) = none) (hlook_l : Ω_a.lookup h = some v_l)
    (hupd_a : Ω_a.update h (.bot τ) = some Ω'_a)
    (hlook : Ω_a.lookup h_loan = some (.loanShr ℓ₀ u)) (hdisj : h_loan.Disjoint h)
    (huniqInner : ∀ Ω_c, Ω_a.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ u.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∀ Ω_c', (Ω'_a.set (.var x) v_l).update h_loan (.lit .unit) = some Ω_c' →
      ∀ ℓ' ∈ u.allLoansShr, ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
  intro Ω_c' hupd_c' ℓ' hmem'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  have hx_c : Ω_c (.var x) = none := (State.update_eq_none_iff hlook hupd_c (.var x)).mpr hx_a
  have hd_c : Ω_c.lookup h = some v_l := by rw [State.lookup_of_update_disjoint hdisj hupd_c, hlook_l]
  obtain ⟨Ω'_c, hupd'_c, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd_c (.bot τ)
  obtain ⟨_, _, _, _, hupd_mc⟩ := move_disjoint_comm_mv hx_a hlook_l hupd_a hd_c hupd'_c hlook hupd_c hdisj
  rw [hupd_mc] at hupd_c'; injection hupd_c' with heq; subst heq
  rw [← swap_set_bot_eq_mv hroot (State.root_ne_id_of_lookup_of_eq_none hd_c hx_c) hd_c hupd'_c]
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨mt (State.containsLoanShr_swapVarHole_iff hne_xp hroot).mp (mt (containsLoanShr_set_bot_iff_mv hx_c).mp h₁),
    mt (State.containsLoanMut_swapVarHole_iff hne_xp hroot).mp (mt (containsLoanMut_set_bot_iff_mv hx_c).mp h₂),
    mt (State.containsBorrowMut_swapVarHole_iff hne_xp hroot).mp (mt (containsBorrowMut_set_bot_iff_mv hx_c).mp h₃)⟩

private theorem move_preserves_holds_mv
    {S_l S_r : EnvState} {Ω'_l Ω'_r : State} {p : Place} {h : Hole} {v_l v_r : Val}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (_hres_l : ResolvePlace S_l.Ω .mov p h)
    (hres_r : ResolvePlace S_r.Ω .mov p h)
    (hlook_l : S_l.lookup h = some v_l)
    (hlook_r : S_r.lookup h = some v_r)
    (_hvalid_l : v_l.canMove = Bool.true)
    (hvalid_r : v_r.canMove = Bool.true)
    (hupd_l : S_l.Ω.update h (.bot p.ty) = some Ω'_l)
    (hupd_r : S_r.Ω.update h (.bot p.ty) = some Ω'_r)
    (_hsz_l : v_l.sizeof = p.ty.sizeof)
    (hsz_r : v_r.sizeof = p.ty.sizeof) :
    ValStateRelEnv v_l (S_l.stepTo Ω'_l S_l.ρ) v_r (S_r.stepTo Ω'_r S_r.ρ) := by
  induction hrel generalizing v_l v_r Ω'_l Ω'_r with
  | refl =>
    have heq_v : v_l = v_r := by simp only [hlook_l] at hlook_r; injection hlook_r
    have heq_Ω : Ω'_l = Ω'_r := by rw [hupd_l] at hupd_r; injection hupd_r
    subst heq_v heq_Ω; exact ValStateRelEnv.refl _ _
  | @trans S_a S_mid S_b h₁ h₂ ih₁ ih₂ =>
    have hk : (Cap.mov : Cap) ≠ .imm := by decide
    have hres_mid : ResolvePlace S_mid.Ω .mov p h := hres_r.of_stateRelEnv_ne_imm h₂ hk
    obtain ⟨hroot, hnotAbs, hnotShr, _, _⟩ := hres_r.root_and_flags_of_ne_imm hk
    obtain ⟨v_mid, hlook_mid, href_mid⟩ := h₂.lookup_refinesAtHole hroot hnotShr hlook_r
    have hvalid_mid : v_mid.canMove = Bool.true := href_mid.2.2.1 hvalid_r
    have hsz_mid : v_mid.sizeof = p.ty.sizeof := href_mid.1.trans hsz_r
    obtain ⟨Ω'_mid, hupd_mid, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook_mid (.bot p.ty)
    have hwf_mid := h₁.preserves_wf hS_l
    have hval₂ := ih₂ hwf_mid hres_mid hres_r hlook_mid hlook_r hvalid_mid hvalid_r hupd_mid hupd_r hsz_mid hsz_r
    have hval₁ := ih₁ hS_l _hres_l hres_mid hlook_l hlook_mid _hvalid_l hvalid_mid hupd_l hupd_mid _hsz_l hsz_mid
    obtain ⟨_, hv_mid, hev_v_mid_some⟩ :=
      (EvalRvalEnv.op (EvalOpEnv.move (m := .llbcPlus) hres_mid hlook_mid hvalid_mid hupd_mid hsz_mid)).evalVal_some hwf_mid
    exact hval₁.trans hval₂ ⟨some hv_mid, hev_v_mid_some⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    have heq_v : v_l = v_r := by injection hlook_l.symm.trans hlook_r
    have heq_Ω : Ω'_l = Ω'_r := by injection hupd_l.symm.trans hupd_r
    subst heq_v heq_Ω
    refine finish_move_step_mv (.envEquiv hsym habs hlive htmp) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot hnotAbs _ _ x hv_a? hv_b? _ _ _ _ hL_wf hR_wf hswap_a _ _ => ?_
    refine ⟨ρ₁.setOpt (progVar x) hv_b?, StateRelEnv.of_wf_sym_abs_mv rfl hL_wf hR_wf (fun σ hnot => ?_) (fun A hA f₀ f₁ hf₀ hf₁ => ?_), .refl _⟩
    · dsimp only
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
      have hnot_Ω : ¬ Ω.FreshSym σ := fun hfr => hnot (by rw [← hswap_a]; exact (FreshSym.set_bot_mv hfr x p.ty).swapVarHole x hroot)
      obtain ⟨hv, g₀, g₁⟩ := hsym σ hnot_Ω; exact g₀.trans g₁.symm
    · dsimp only at hA hf₀ hf₁
      rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd_l] at hA
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x A.absId).symm] at hf₀ hf₁
      obtain ⟨_, _, _, _, g₀, g₁, hce⟩ := habs A hA
      rw [hf₀] at g₀; rw [hf₁] at g₁; injection g₀ with e₀; injection g₁ with e₁; subst e₀ e₁; exact hce
  | @toAbs S_a u₀ u As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    refine finish_move_step_mv (.toAbs hlook hsrc htoAbs hnodup hfresh) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot _ _ _ x hv_a? _ _ _ _ _ _ _ hswap_a hswap_b _ => ?_
    have hag₀ := AgreeExceptPV_mv.refl x hv_a? S_a.ρ
    have hsrc' : ToAbsSourceExpr ((S_a.Ω.set (.var x) (.bot p.ty)).swapVarHole x h) (S_a.ρ.setOpt (progVar x) hv_a?) u₀ u e_src := by
      cases hsrc with
      | bound hb => exact .bound ((hag₀.lookup?_ne (progVar_ne_anonVar x u₀).symm).trans hb)
      | unbound hbot hb => exact .unbound hbot ((hag₀.lookup?_ne (progVar_ne_anonVar x u₀).symm).trans hb)
    have he_x : e_src.hasVar (progVar x) = Bool.false := by cases hsrc <;> rfl
    obtain ⟨ρ_out₂, hto₂, hag_out⟩ := htoAbs.agreeExceptPV_mv he_x (hag₀.erase_ne (progVar_ne_anonVar x u₀).symm)
    have hlook' : ((S_a.Ω.set (.var x) (.bot p.ty)).swapVarHole x h) (.unnamed u₀) = some u := by
      rw [State.swapVarHole_apply_unnamed x hroot, State.set_ne _ _ (fun e => Ident.noConfusion e)]; exact hlook
    have hR_eq : (((S_a.Ω.erase (.unnamed u₀)).pushAbsList As).set (.var x) (.bot p.ty)) =
        (((S_a.Ω.set (.var x) (.bot p.ty)).erase (.unnamed u₀)).pushAbsList As) := by
      apply State.ext
      · intro id'; simp only [State.set_apply, State.pushAbsList_apply, State.erase_apply]
        by_cases hy : id' == .var x
        · have hnu : (id' == .unnamed u₀) = Bool.false := beq_false_of_ne fun e => by rw [eq_of_beq hy] at e; cases e
          simp [hy, hnu]
        · simp [hy]
      · rfl
    refine ⟨ρ_out₂, ?_, hag_out.toAgreeSymBack_mv⟩
    rw [← hswap_a, ← hswap_b]; dsimp only [EnvState.stepTo]
    rw [hR_eq, State.swapVarHole_pushAbsList, State.swapVarHole_erase_unnamed x hroot]
    exact .toAbs hlook' hsrc' hto₂ hnodup (fun A hA => hfresh A hA)
  | @mergeAbs S_a A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    refine finish_move_step_mv (.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot _ _ _ x hv_a? _ hx_a _ _ hne_xp _ _ hswap_a hswap_b _ => ?_
    obtain ⟨ρ_out₂, hmerge₂, hag_out⟩ := hmerge.agreeExceptPV_mv (AgreeExceptPV_mv.refl x hv_a? S_a.ρ)
    refine ⟨ρ_out₂, ?_, hag_out.toAgreeSymBack_mv⟩
    rw [← hswap_a, ← hswap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((((S_a.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).set (.var x) (.bot p.ty)) =
        ((((S_a.Ω.set (.var x) (.bot p.ty)).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := rfl
    rw [hR_eq, State.swapVarHole_pushAbs, State.swapVarHole_removeAbs, State.swapVarHole_removeAbs]
    refine .mergeAbs hA₀ hA₁ hne hmerge₂ huniq₀ huniq₁ hfreshAbs (fun ℓ' h₁ h₂ => ?_) (fun ℓ' h₁ h₂ => ?_)
    · rw [← State.swapVarHole_removeAbs, ← State.swapVarHole_removeAbs]
      exact mt (State.containsLoanShr_swapVarHole_iff hne_xp hroot).mp
        (mt (containsLoanShr_set_bot_iff_mv (Ω := (S_a.Ω.removeAbs A₀.absId).removeAbs A₁.absId) hx_a).mp
          (hnoDupShr ℓ' h₁ h₂))
    · obtain ⟨hf, hc⟩ := hnoDupMut ℓ' h₁ h₂
      rw [← State.swapVarHole_removeAbs, ← State.swapVarHole_removeAbs]
      exact ⟨(FreshLoan.set_bot_mv hf x p.ty).swapVarHole x hroot, hc⟩
  | @clearAbs S_a A hA hempty huniq =>
    refine finish_move_step_mv (.clearAbs hA hempty huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hswap_a hswap_b _ => ?_
    refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).erase (backVar A.absId), ?_,
      ((AgreeExceptPV_mv.refl x hv_a? S_a.ρ).erase_ne (progVar_ne_backVar x A.absId).symm).toAgreeSymBack_mv⟩
    rw [← hswap_a, ← hswap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((S_a.Ω.removeAbs A.absId).set (.var x) (.bot p.ty)) = ((S_a.Ω.set (.var x) (.bot p.ty)).removeAbs A.absId) := rfl
    rw [hR_eq, State.swapVarHole_removeAbs]; exact .clearAbs hA hempty huniq
  | @absClearValue S_a A u pre suf hA hplain hvals huniq =>
    refine finish_move_step_mv (.absClearValue hA hplain hvals huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hswap_a hswap_b _ => ?_
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV_mv.refl x hv_a? S_a.ρ).toAgreeSymBack_mv⟩
    rw [← hswap_a, ← hswap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((S_a.Ω.updateAbsVals A.absId (pre ++ suf)).set (.var x) (.bot p.ty)) =
        ((S_a.Ω.set (.var x) (.bot p.ty)).updateAbsVals A.absId (pre ++ suf)) := rfl
    rw [hR_eq, State.swapVarHole_updateAbsVals]; exact .absClearValue hA hplain hvals huniq
  | @absDeconstructPair S_a A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    refine finish_move_step_mv (.absDeconstructPair hA hvals hplain₀ hplain₁ huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hswap_a hswap_b _ => ?_
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV_mv.refl x hv_a? S_a.ρ).toAgreeSymBack_mv⟩
    rw [← hswap_a, ← hswap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((S_a.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).set (.var x) (.bot p.ty)) =
        ((S_a.Ω.set (.var x) (.bot p.ty)).updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) := rfl
    rw [hR_eq, State.swapVarHole_updateAbsVals]; exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum S_a A w u τ₀ pre suf hA hw hvals hplain huniq =>
    refine finish_move_step_mv (.absDeconstructSum hA hw hvals hplain huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hswap_a hswap_b _ => ?_
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV_mv.refl x hv_a? S_a.ρ).toAgreeSymBack_mv⟩
    rw [← hswap_a, ← hswap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((S_a.Ω.updateAbsVals A.absId (pre ++ [u] ++ suf)).set (.var x) (.bot p.ty)) =
        ((S_a.Ω.set (.var x) (.bot p.ty)).updateAbsVals A.absId (pre ++ [u] ++ suf)) := rfl
    rw [hR_eq, State.swapVarHole_updateAbsVals]; exact .absDeconstructSum hA hw hvals hplain huniq
  | @absPerm S_a A vals' hA hperm huniq =>
    refine finish_move_step_mv (.absPerm hA hperm huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hswap_a hswap_b _ => ?_
    refine ⟨applyAbsPermHLLC A vals' (S_a.ρ.setOpt (progVar x) hv_a?), ?_,
      (applyAbsPermHLLC_agreeExceptPV_mv A vals' (AgreeExceptPV_mv.refl x hv_a? S_a.ρ)).toAgreeSymBack_mv⟩
    rw [← hswap_a, ← hswap_b]; dsimp only [EnvState.permAbsVals, EnvState.stepTo]
    have hR_eq : ((S_a.Ω.updateAbsVals A.absId vals').set (.var x) (.bot p.ty)) =
        ((S_a.Ω.set (.var x) (.bot p.ty)).updateAbsVals A.absId vals') := rfl
    rw [hR_eq, State.swapVarHole_updateAbsVals]; exact .absPerm hA hperm huniq
  | @anonValue S_a u₀ u hv? hfreshAnon hclear heval =>
    refine finish_move_step_mv (.anonValue hfreshAnon hclear heval) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot _ _ _ x hv_a? _ _ _ _ _ _ _ _ _ hf_L => ?_
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro e; exact Ident.noConfusion (HoleRoot.id.inj e)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook_l hlook_r hupd_r
    have hv_eq : v_l = v_r := by rw [State.lookup_set_ne_root _ _ hne_hu, hlook_l] at hlook_r; injection hlook_r
    subst hv_eq
    have hΩ''_eq : Ω'_r = Ω'_l.set (.unnamed u₀) u := by
      rw [State.update_set_ne_root _ _ _ hne_hu, hupd_l] at hupd_r; injection hupd_r.symm
    subst hΩ''_eq
    have hag₀ := AgreeExceptPV_mv.refl x hv_a? S_a.ρ
    have hfresh' : (Ω'_l.set (.var x) v_l) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (fun e => Ident.noConfusion e), State.update_apply_ne_root hupd_l hne_hu]; exact hfreshAnon
    have heval' := heval.congr_find_sym_mv (fun ℓ' _ hf => (hf_L ℓ').trans hf) hag₀.lookup?_symVar
    refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hv?, ?_,
      (hag₀.setOpt_ne (progVar_ne_anonVar x u₀).symm hv?).toAgreeSymBack_mv⟩
    rw [State.set_set_comm Ω'_l u v_l (fun e => Ident.noConfusion e)]
    exact .anonValue hfresh' hclear heval'
  | @absEndDupSharedBorrow S_a A ℓ₀ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    refine finish_move_step_mv (.absEndDupSharedBorrow hA hvals hloan huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ _ _ hnotShr _ x hv_a? _ hx_a _ _ _ _ _ hswap_a hswap_b _ => ?_
    obtain ⟨h_l, w_l, hlook_loan⟩ := hloan
    have hdisj := Hole.disjoint_of_canTakeMutBor_mv hnotShr hlook_loan hlook_l _hvalid_l (.inr ⟨ℓ₀, w_l, rfl⟩)
    have hne_xl : h_l.root ≠ .id (.var x) := State.root_ne_id_of_lookup_of_eq_none hlook_loan hx_a
    have hlook_l' : ((S_a.Ω.set (.var x) (.bot p.ty)).swapVarHole x h).lookup h_l = some (.loanShr ℓ₀ w_l) := by
      rw [hswap_a, State.lookup_set_ne_root _ _ hne_xl,
        State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_l]; exact hlook_loan
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV_mv.refl x hv_a? S_a.ρ).toAgreeSymBack_mv⟩
    rw [← hswap_a, ← hswap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((S_a.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)).set (.var x) (.bot p.ty)) =
        ((S_a.Ω.set (.var x) (.bot p.ty)).updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) := rfl
    rw [hR_eq, State.swapVarHole_updateAbsVals]
    exact .absEndDupSharedBorrow hA hvals ⟨h_l, w_l, hlook_l'⟩ huniq
  | @absEndSharedLoan S_a Ω_r h₀ ℓ₀ u hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    refine finish_move_step_mv (.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot _ hnotShr _ x hv_a? _ hx_a _ _ hne_xp _ _ hswap_a hswap_b _ => ?_
    have hdisj := Hole.disjoint_of_canTakeMutBor_mv hnotShr hlook hlook_l _hvalid_l (.inr ⟨ℓ₀, u, rfl⟩)
    obtain ⟨hv_eq, _, _, hlook', hupd'⟩ :=
      move_disjoint_comm_mv hx_a hlook_l hupd_l hlook_r hupd_r hlook hupd hdisj
    subst hv_eq
    have hnoBor' : ¬ (Ω'_l.set (.var x) v_l).containsBorrowShrRes ℓ₀ := by
      rw [← hswap_a]
      exact mt (State.containsBorrowShrRes_swapVarHole_iff hne_xp hroot).mp
        (mt (containsBorrowShrRes_set_bot_iff_mv hx_a).mp hnoBor)
    have hfresh' : (Ω'_r.set (.var x) v_l).FreshLoan ℓ₀ := by
      rw [← hswap_b]; exact (FreshLoan.set_bot_mv hfreshLoan x p.ty).swapVarHole x hroot
    have huniq' : h₀.UniqueAbsIn (Ω'_l.set (.var x) v_l) := by rw [← hswap_a]; exact huniq
    exact ⟨S_a.ρ.setOpt (progVar x) hv_a?, .absEndSharedLoan hinAbs hlook' hnoBor' hupd' hfresh' huniq',
      (AgreeExceptPV_mv.refl x hv_a? S_a.ρ).toAgreeSymBack_mv⟩
  | @botCongr S_a Ω_r h₀ τ₁ τ₂ hlook hupd hty huniq =>
    refine finish_move_step_mv (.botCongr hlook hupd hty huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ _ _ hnotShr _ x hv_a? _ hx_a _ _ _ _ _ hswap_a _ _ => ?_
    have hdisj := Hole.disjoint_of_canTakeMutBor_mv hnotShr hlook hlook_l _hvalid_l (.inl ⟨Val.isAtomic_bot, rfl⟩)
    obtain ⟨hv_eq, _, _, hlook', hupd'⟩ :=
      move_disjoint_comm_mv hx_a hlook_l hupd_l hlook_r hupd_r hlook hupd hdisj
    subst hv_eq
    have huniq' : h₀.UniqueAbsIn (Ω'_l.set (.var x) v_l) := by rw [← hswap_a]; exact huniq
    exact ⟨S_a.ρ.setOpt (progVar x) hv_a?, .botCongr hlook' hupd' hty huniq',
      (AgreeExceptPV_mv.refl x hv_a? S_a.ρ).toAgreeSymBack_mv⟩
  | @freshSharedLoan S_a Ω_r h₀ u ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    refine finish_move_step_mv (.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan) hS_l hres_r
      hlook_l hlook_r _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot _ hnotShr _ x hv_a? _ hx_a _ _ _ _ _ hswap_a _ _ => ?_
    have hdisj := Hole.disjoint_of_canTakeMutBor_mv hnotShr (State.lookup_of_update hupd) hlook_r hvalid_r (.inr ⟨ℓ₀, u, rfl⟩)
    obtain ⟨hv_eq, _, _, hlook', hupd'⟩ :=
      move_disjoint_comm_mv hx_a hlook_l hupd_l hlook_r hupd_r hlook hupd hdisj
    subst hv_eq
    have hfresh' : (Ω'_l.set (.var x) v_l).FreshLoan ℓ₀ := by
      rw [← hswap_a]; exact (FreshLoan.set_bot_mv hfreshLoan x p.ty).swapVarHole x hroot
    have huniq' : h₀.UniqueAbsIn (Ω'_l.set (.var x) v_l) := by rw [← hswap_a]; exact huniq
    exact ⟨S_a.ρ.setOpt (progVar x) hv_a?, .freshSharedLoan hlook' hfresh' hupd' hnotLoanShr huniq' hnotStepShr hcan,
      (AgreeExceptPV_mv.refl x hv_a? S_a.ρ).toAgreeSymBack_mv⟩
  | @freshSharedBorrow S_a h₀ ℓ₀ u u₀ τ₀ hv? hlook hfreshAnon heval hty =>
    refine finish_move_step_mv (.freshSharedBorrow hlook hfreshAnon heval hty) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot _ hnotShr _ x hv_a? hv_b? hx_a _ _ _ hL_wf _ _ _ _ => ?_
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro e; exact Ident.noConfusion (HoleRoot.id.inj e)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook_l hlook_r hupd_r
    have hv_eq : v_l = v_r := by rw [State.lookup_set_ne_root _ _ hne_hu, hlook_l] at hlook_r; injection hlook_r
    subst hv_eq
    have hΩ''_eq : Ω'_r = Ω'_l.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀) := by
      rw [State.update_set_ne_root _ _ _ hne_hu, hupd_l] at hupd_r; injection hupd_r.symm
    subst hΩ''_eq
    have hdisj := Hole.disjoint_of_canTakeMutBor_mv hnotShr hlook hlook_l _hvalid_l (.inr ⟨ℓ₀, u, rfl⟩)
    have hne_x0 := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hlook' : (Ω'_l.set (.var x) v_l).lookup h₀ = some (.loanShr ℓ₀ u) := by
      rw [State.lookup_set_ne_root _ _ hne_x0,
        State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_l]; exact hlook
    have hfresh' : (Ω'_l.set (.var x) v_l) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (fun e => Ident.noConfusion e), State.update_apply_ne_root hupd_l hne_hu]; exact hfreshAnon
    obtain ⟨hw?, hev'⟩ := EvalHoleOrVal.exists_of_wf_mv (v := u) hL_wf h₀
      (fun _ hb => containsBorrowShrRes_of_lookup hlook' hb)
    refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hw?, ?_,
      (((AgreeSymBack_mv.refl S_a.ρ).setOpt_progVar_right x hv_a?).setOpt_anonVar u₀ hv? hw?).setOpt_progVar_left x hv_b?⟩
    rw [State.set_set_comm Ω'_l (.borrowShr ℓ₀ τ₀) v_l (fun e => Ident.noConfusion e)]
    exact .freshSharedBorrow hlook' hfresh' hev' hty
  | @substLoan S_a ℓ_new ℓ_old hfresh hvalid =>
    refine finish_move_step_mv (.substLoan hfresh hvalid) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot _ _ _ x hv_a? _ hx_a _ _ hne_xp _ _ hswap_a hswap_b _ => ?_
    have hset_sub : (S_a.Ω.substLoan ℓ_new ℓ_old).set (.var x) (.bot p.ty) =
        (S_a.Ω.set (.var x) (.bot p.ty)).substLoan ℓ_new ℓ_old := by
      apply State.ext
      · intro id'; simp only [State.set_apply, State.substLoan_apply]
        by_cases hi : id' == .var x <;> simp [hi, Val.substLoan]
      · rfl
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV_mv.refl x hv_a? S_a.ρ).toAgreeSymBack_mv⟩
    rw [← hswap_a, ← hswap_b]; dsimp only [EnvState.stepTo]
    rw [hset_sub, State.swapVarHole_substLoan x hroot]
    exact .substLoan
      ((FreshLoan.set_bot_mv hfresh x p.ty).swapVarHole x hroot)
      ((State.ValidSubstLoan.set_of_isAnonClearable hx_a rfl hvalid).swapVarHole hne_xp hroot)
  | @moveValue S_a Ω₁ h₀ u u₀ τ₀ hv? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon heval href hsize hnotBot hty =>
    refine finish_move_step_mv (.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon heval href hsize hnotBot hty)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot hnotAbs hnotShr _ x hv_a? hv_b? hx_a _ _ _ hL_wf hR_wf _ _ _ => ?_
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro e; exact Ident.noConfusion (HoleRoot.id.inj e)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook_l hlook_r hupd_r hR_wf
    have hd₁ : Ω₁.lookup h = some v_r := by rw [← State.lookup_set_ne_root _ u hne_hu, hlook_r]
    obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₁ (.bot p.ty)
    have hΩ''_eq : Ω'_r = Ω'_1.set (.unnamed u₀) u := by
      rw [State.update_set_ne_root _ _ _ hne_hu, hupd'_1] at hupd_r; injection hupd_r.symm
    subst hΩ''_eq
    have hdisj := Hole.disjoint_of_canTakeMutBor_mv hnotShr (State.lookup_of_update hupd) hd₁ hvalid_r
      (.inl ⟨Val.isAtomic_bot, rfl⟩)
    obtain ⟨hv_eq, _, _, hlook', hupd'⟩ := move_disjoint_comm_mv hx_a hlook_l hupd_l hd₁ hupd'_1 hlook hupd hdisj
    subst hv_eq
    have hfresh' : (Ω'_1.set (.var x) v_l) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (fun e => Ident.noConfusion e), State.update_apply_ne_root hupd'_1 hne_hu]; exact hfreshAnon
    obtain ⟨hw?, hev'⟩ := EvalHoleOrVal.exists_of_wf_mv (v := u) hL_wf h₀
      (fun _ hb => containsBorrowShrRes_of_lookup hlook' hb)
    have hset_comm := State.set_set_comm Ω'_1 (id₁ := .unnamed u₀) (id₂ := .var x) u v_l
      (fun e => Ident.noConfusion e)
    rw [hset_comm] at hR_wf ⊢
    obtain ⟨ρ_res, href'⟩ := RefreshHoleRootEnv.exists_of_wf_find_mv hR_wf hR_wf.wf_Ω hR_wf.uniqueLoanShr h₀
      ((S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hw?) (fun _ _ => rfl)
    exact ⟨ρ_res, .moveValue hlook' hnoOuter hnotInBor hnotInAbs hupd' hfresh' hev' href' hsize hnotBot
        (by simpa [stateValTy_eq] using hty),
      ((((AgreeSymBack_mv.refl S_a.ρ).setOpt_progVar_right x hv_a?).setOpt_anonVar u₀ hv? hw?).refresh_holeRoot
        href href').setOpt_progVar_left x hv_b?⟩
  | @freshMutLoan S_a Ω₁ h₀ u ℓ₀ τ₀ u₀ hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    refine finish_move_step_mv (.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot hnotAbs hnotShr _ x hv_a? hv_b? hx_a _ _ _ hL_wf hR_wf hswap_a _ _ => ?_
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro e; exact Ident.noConfusion (HoleRoot.id.inj e)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook_l hlook_r hupd_r hR_wf
    have hd₁ : Ω₁.lookup h = some v_r := by rw [← State.lookup_set_ne_root _ (.borrowMut ℓ₀ u) hne_hu, hlook_r]
    obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₁ (.bot p.ty)
    have hΩ''_eq : Ω'_r = Ω'_1.set (.unnamed u₀) (.borrowMut ℓ₀ u) := by
      rw [State.update_set_ne_root _ _ _ hne_hu, hupd'_1] at hupd_r; injection hupd_r.symm
    subst hΩ''_eq
    have hdisj := Hole.disjoint_of_canTakeMutBor_mv hnotShr (State.lookup_of_update hupd) hd₁ hvalid_r
      (.inl ⟨Val.isAtomic_loanMut ℓ₀, rfl⟩)
    obtain ⟨hv_eq, _, _, hlook', hupd'⟩ := move_disjoint_comm_mv hx_a hlook_l hupd_l hd₁ hupd'_1 hlook hupd hdisj
    subst hv_eq
    have hfreshLoan' : (Ω'_l.set (.var x) v_l).FreshLoan ℓ₀ := by
      rw [← hswap_a]; exact (FreshLoan.set_bot_mv hfreshLoan x p.ty).swapVarHole x hroot
    have hfreshAnon' : (Ω'_1.set (.var x) v_l) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (fun e => Ident.noConfusion e), State.update_apply_ne_root hupd'_1 hne_hu]; exact hfreshAnon
    obtain ⟨hw?, hev'⟩ := EvalHoleOrVal.exists_of_wf_mv (v := u) hL_wf h₀
      (fun _ hb => containsBorrowShrRes_of_lookup hlook' hb)
    have hset_comm := State.set_set_comm Ω'_1 (id₁ := .unnamed u₀) (id₂ := .var x) (.borrowMut ℓ₀ u) v_l
      (fun e => Ident.noConfusion e)
    rw [hset_comm] at hR_wf ⊢
    obtain ⟨ρ_res, href'⟩ := RefreshHoleRootEnv.exists_of_wf_find_mv hR_wf hR_wf.wf_Ω hR_wf.uniqueLoanShr h₀
      (initFreshMutLoanRootEnv h₀ u τ₀ ((S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hw?)) (fun _ _ => rfl)
    exact ⟨ρ_res, .freshMutLoan hlook' hfreshLoan' hupd' hfreshAnon' hev' href' hsize hnotInShr hnotInAbs
        (by simpa [stateValTy_eq] using hty),
      (((((AgreeSymBack_mv.refl S_a.ρ).setOpt_progVar_right x hv_a?).setOpt_anonVar u₀ hv? hw?).init_freshMutLoanRoot
        h₀ u τ₀).refresh_holeRoot href href').setOpt_progVar_left x hv_b?⟩
  | @toSymbolic S_a Ω_r h₀ u σ τ₀ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    refine finish_move_step_mv (.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot _ _ _ x hv_a? _ hx_a _ _ _ _ _ hswap_a _ hf_L => ?_
    have hag₀ := AgreeExceptPV_mv.refl x hv_a? S_a.ρ
    have heval' := heval.congr_find_sym_mv (fun ℓ' _ hf => (hf_L ℓ').trans hf) hag₀.lookup?_symVar
    have hfresh' : (Ω'_l.set (.var x) v_l).FreshSym σ := by
      rw [← hswap_a]; exact (FreshSym.set_bot_mv hfresh x p.ty).swapVarHole x hroot
    refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).set (symVar σ) hv, ?_,
      (hag₀.set_ne (progVar_ne_symVar x σ).symm hv).toAgreeSymBack_mv⟩
    by_cases hp : h.IsPrefixOf h₀
    · obtain ⟨_, _, _, _, _, hlook', hupd', hna'⟩ :=
        move_inside_comm_mv hlook_l hupd_l hlook_r hupd_r hlook hupd hp
      exact .toSymbolic hlook' hplain hfresh' hupd' heval' hsize hty (Hole.uniqueAbsIn_of_insideAbs_false hna')
    · have hdisj := Hole.disjoint_of_not_isPrefixOf_of_isAtomic_mv (State.lookup_of_update hupd)
        (fun δ => by cases δ <;> rfl) hlook_r hp
      obtain ⟨_, _, _, hlook', hupd'⟩ := move_disjoint_comm_mv hx_a hlook_l hupd_l hlook_r hupd_r hlook hupd hdisj
      have huniq' : h₀.UniqueAbsIn (Ω'_l.set (.var x) v_l) := by rw [← hswap_a]; exact huniq
      exact .toSymbolic hlook' hplain hfresh' hupd' heval' hsize hty huniq'
  | @borrowCongr S_a Ω_r h₀ ℓ₀ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    refine finish_move_step_mv (.borrowCongr hv hlook hupd hty huniq)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ _ _ _ _ x hv_a? _ hx_a _ _ _ _ _ hswap_a _ _ => ?_
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV_mv.refl x hv_a? S_a.ρ).toAgreeSymBack_mv⟩
    by_cases hp : h.IsPrefixOf h₀
    · obtain ⟨_, _, _, _, _, hlook', hupd', hna'⟩ :=
        move_inside_comm_mv hlook_l hupd_l hlook_r hupd_r hlook hupd hp
      exact .borrowCongr hv hlook' hupd' hty (Hole.uniqueAbsIn_of_insideAbs_false hna')
    · have hatom : v₁.IsAtomic := by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact fun δ => by cases δ <;> rfl
      have hdisj := Hole.disjoint_of_not_isPrefixOf_of_isAtomic_mv hlook hatom hlook_l hp
      obtain ⟨_, _, _, hlook', hupd'⟩ := move_disjoint_comm_mv hx_a hlook_l hupd_l hlook_r hupd_r hlook hupd hdisj
      have huniq' : h₀.UniqueAbsIn (Ω'_l.set (.var x) v_l) := by rw [← hswap_a]; exact huniq
      exact .borrowCongr hv hlook' hupd' hty huniq'
  | @reborrowMutBorrow S_a Ω₁ h₀ ℓ₀ ℓ₁ u τ₀ u₀ hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    refine finish_move_step_mv (.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot hnotAbs _ hnotBor x hv_a? hv_b? hx_a _ _ _ hL_wf _ hswap_a _ _ => ?_
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro e; exact Ident.noConfusion (HoleRoot.id.inj e)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook hlook_l hlook_r hupd_r
    have hd₁ : Ω₁.lookup h = some v_r := by
      rw [← State.lookup_set_ne_root _ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ₀)) hne_hu, hlook_r]
    obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₁ (.bot p.ty)
    have hΩ''_eq : Ω'_r = Ω'_1.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ₀)) := by
      rw [State.update_set_ne_root _ _ _ hne_hu, hupd'_1] at hupd_r; injection hupd_r.symm
    subst hΩ''_eq
    have hfreshLoan' : (Ω'_l.set (.var x) v_l).FreshLoan ℓ₁ := by
      rw [← hswap_a]; exact (FreshLoan.set_bot_mv hfreshLoan x p.ty).swapVarHole x hroot
    have hfreshAnon' : (Ω'_1.set (.var x) v_r) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (fun e => Ident.noConfusion e), State.update_apply_ne_root hupd'_1 hne_hu]; exact hfreshAnon
    have hset_comm := State.set_set_comm Ω'_1 (id₁ := .unnamed u₀) (id₂ := .var x)
      (.borrowMut ℓ₀ (.loanMut ℓ₁ τ₀)) v_r (fun e => Ident.noConfusion e)
    have huniq₀ : h₀.UniqueAbsIn (Ω'_l.set (.var x) v_l) := by rw [← hswap_a]; exact huniq
    by_cases hp : h.IsPrefixOf h₀
    · obtain ⟨vh, _, _, _, _, hlook', hupd', hna'⟩ :=
        move_inside_comm_mv hlook_l hupd_l hd₁ hupd'_1 hlook hupd hp
      obtain ⟨hw?, hev'⟩ := EvalHoleOrVal.exists_of_wf_mv (v := u) hL_wf
        ((Hole.id (.var x)).append vh) (fun _ hb => containsBorrowShrRes_of_lookup hlook' hb)
      refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hw?, ?_,
        (((AgreeSymBack_mv.refl S_a.ρ).setOpt_progVar_right x hv_a?).setOpt_anonVar u₀ hv? hw?).setOpt_progVar_left x hv_b?⟩
      rw [hset_comm]
      exact .reborrowMutBorrow hlook' hfreshLoan' hupd' hfreshAnon' hev' hsize
        (Hole.uniqueAbsIn_of_insideAbs_false hna') (by simpa [stateValTy_eq] using hty)
    · by_cases hp₀ : h₀.IsPrefixOf h
      · obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp₀
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · rw [Hole.append_here] at h_eq; subst h_eq
          exact False.elim (hp (Hole.isPrefixOf_iff_append.mpr ⟨.here, by simp [Hole.append]⟩))
        · rw [Hole.append_prepend] at h_eq
          have hδ : δ = .borrowMut := by
            by_cases ht : δ = .borrowMut; · exact ht
            · have hn : S_a.Ω.lookup (h₀.step δ) = none := by cases δ <;> simp_all [State.lookup]
              rw [h_eq, State.lookup_append_none hn vh'] at hlook_l; cases hlook_l
          subst hδ; rw [h_eq, Hole.insideBorrowedValue_step_borrowMut_append] at hnotBor; cases hnotBor
      · obtain ⟨hv_eq, _, _, hlook', hupd'⟩ :=
          move_disjoint_comm_mv hx_a hlook_l hupd_l hd₁ hupd'_1 hlook hupd ⟨hp₀, hp⟩
        subst hv_eq
        obtain ⟨hw?, hev'⟩ := EvalHoleOrVal.exists_of_wf_mv (v := u) hL_wf h₀
          (fun _ hb => containsBorrowShrRes_of_lookup hlook' hb)
        refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hw?, ?_,
          (((AgreeSymBack_mv.refl S_a.ρ).setOpt_progVar_right x hv_a?).setOpt_anonVar u₀ hv? hw?).setOpt_progVar_left x hv_b?⟩
        rw [hset_comm]
        exact .reborrowMutBorrow hlook' hfreshLoan' hupd' hfreshAnon' hev' hsize huniq₀
          (by simpa [stateValTy_eq] using hty)
  | @reborrowSharedLoan S_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ u v_keep v_fresh splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    refine finish_move_step_mv
      (.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot hnotAbs hnotShr _ x hv_a? _ hx_a hx_b hne_hx hne_xp _ _ hswap_a hswap_b hf_L => ?_
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook hlook_l hlook_r hx_b hswap_b
    have hx₃ : Ω₃ (.var x) = none := hx_b
    have hd₃ : Ω₃.lookup h = some v_r :=
      (State.lookup_congr_of_root_id (Ω₁ := Ω₃) (Ω₂ := Ω₃.pushAbs _) hroot rfl).trans hlook_r
    obtain ⟨Ω'_3, hupd'_3, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₃ (.bot p.ty)
    have hR_eq : Ω'_r.set (.var x) v_r = (Ω'_3.set (.var x) v_r).pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] } := by
      rw [← hswap_b, ← swap_set_bot_eq_mv hroot hne_hx hd₃ hupd'_3]; rfl
    have hx₂ : Ω₂ (.var x) = none := hrewSplits.eq_none_mv hx₃
    obtain ⟨u₂, hd₂, href₂⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList hnotShr hrewSplits hd₃
    have hsz₂ : u₂.sizeof = p.ty.sizeof := href₂.1.trans hsz_r
    obtain ⟨Ω'_2, hupd'_2, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₂ (.bot p.ty)
    have hdisj := Hole.disjoint_of_canTakeMutBor_mv hnotShr hlook hlook_l _hvalid_l (.inr ⟨ℓ₀, u, rfl⟩)
    have hd₁ : Ω₁.lookup h = some v_l := by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l]
    obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₁ (.bot p.ty)
    obtain ⟨_, hne_x0, _, hlook', hupd'⟩ := move_disjoint_comm_mv hx_a hlook_l hupd_l hd₁ hupd'_1 hlook hupd hdisj
    have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_a
    have hnoLoanShr' : ¬ (Ω'_1.set (.var x) v_l).containsLoanShr ℓ₀ := by
      rw [← swap_set_bot_eq_mv hroot hne_hx hd₁ hupd'_1]
      exact mt (State.containsLoanShr_swapVarHole_iff hne_xp hroot).mp (mt (containsLoanShr_set_bot_iff_mv hx₁).mp hnoLoanShr)
    have hag₀ := AgreeExceptPV_mv.refl x hv_a? S_a.ρ
    have heval' := heval.transport_mv (hlook'.trans hlook.symm) rfl (evalHolePrev?_agreeExceptPV_mv hag₀ hne_x0)
      (fun ℓ' _ hf => (hf_L ℓ').trans hf) hag₀.lookup?_symVar
    have hnoMut' : Ω'_1.set (.var x) v_l = Ω'_2.set (.var x) u₂ ∨
        (¬ (Ω'_2.set (.var x) u₂).containsBorrowShrRes ℓ₀ → (Ω'_2.set (.var x) u₂).FreshLoan ℓ₀) := by
      rcases hnoMut with rfl | hfn
      · rw [hd₁] at hd₂; injection hd₂ with e; subst e
        rw [hupd'_1] at hupd'_2; injection hupd'_2 with e; subst e; left; rfl
      · right; rw [← swap_set_bot_eq_mv hroot hne_hx hd₂ hupd'_2]; intro hnoBor'
        have hf₂ := hfn fun hc => hnoBor'
          ((State.containsBorrowShrRes_swapVarHole_iff hne_xp hroot).mpr ((containsBorrowShrRes_set_bot_iff_mv hx₂).mpr hc))
        exact (FreshLoan.set_bot_mv hf₂ x p.ty).swapVarHole x hroot
    refine ⟨(bindValSymsOptEnv v_fresh hv? (S_a.ρ.setOpt (progVar x) hv_a?)).set
        (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))), ?_,
      ((bindValSymsEnv_agreeExceptPV_mv v_fresh _ hag₀).set_ne (progVar_ne_backVar x absId).symm _).toAgreeSymBack_mv⟩
    rw [hR_eq]
    exact .reborrowSharedLoan hlook'
      (hpart.mono_freshSym fun _ hf => by rw [← hswap_a]; exact (FreshSym.set_bot_mv hf x p.ty).swapVarHole x hroot)
      (by rw [← hswap_a]; exact (FreshLoan.set_bot_mv hfreshLoan x p.ty).swapVarHole x hroot)
      (by rw [← hswap_a]; exact hfreshAbs)
      hupd' hnoLoanShr' (hrew.comm_move_mv hne_xp hroot hnotShr hx₂ hd₁ hupd'_1 hd₂ hupd'_2 hsz₂) heval' hnoMut' hnodupInner
      (reborrowShared_uniqInner_mv hne_xp hroot hnotAbs hx_a hlook_l hupd_l hlook hdisj huniqInner)
      (by rw [← hswap_a]; exact huniq)
      (fun q hq => by rw [← hswap_a]; exact (FreshLoan.set_bot_mv (hfreshSplits q hq) x p.ty).swapVarHole x hroot)
      hneSplits hnodupSplits (hrewSplits.comm_move_mv hne_xp hroot hnotShr hx₃ hd₂ hupd'_2 hd₃ hupd'_3 hsz_r)
  | @reborrowSharedBorrow S_a Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ u v_keep v_fresh splits absId regions hv?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    refine finish_move_step_mv
      (.reborrowSharedBorrow (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd hrew heval
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hupd_l hupd_r _hsz_l hsz_r
      fun _ hroot hnotAbs hnotShr _ x hv_a? _ hx_a hx_b hne_hx hne_xp _ _ hswap_a hswap_b hf_L => ?_
    dsimp only [EnvState.lookup, EnvState.stepTo] at hloan hlook_l hlook_r hx_b hswap_b
    have hx_r : Ω_r (.var x) = none := hx_b
    have hd_r : Ω_r.lookup h = some v_r :=
      (State.lookup_congr_of_root_id (Ω₁ := Ω_r) (Ω₂ := Ω_r.pushAbs _) hroot rfl).trans hlook_r
    obtain ⟨Ω'_r3, hupd'_r3, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd_r (.bot p.ty)
    have hR_eq : Ω'_r.set (.var x) v_r = (Ω'_r3.set (.var x) v_r).pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] } := by
      rw [← hswap_b, ← swap_set_bot_eq_mv hroot hne_hx hd_r hupd'_r3]; rfl
    have hx₂ : Ω₂ (.var x) = none := hrewSplits.eq_none_mv hx_r
    obtain ⟨u₂, hd₂, href₂⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList hnotShr hrewSplits hd_r
    have hsz₂ : u₂.sizeof = p.ty.sizeof := href₂.1.trans hsz_r
    obtain ⟨Ω'_2, hupd'_2, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₂ (.bot p.ty)
    have hdisj := Hole.disjoint_of_canTakeMutBor_mv hnotShr hloan hlook_l _hvalid_l (.inr ⟨ℓ₀, u, rfl⟩)
    have hd₁ : Ω₁.lookup h = some v_l := by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l]
    obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₁ (.bot p.ty)
    obtain ⟨_, hne_x0, _, hloan', hupd'⟩ := move_disjoint_comm_mv hx_a hlook_l hupd_l hd₁ hupd'_1 hloan hupd hdisj
    have hag₀ := AgreeExceptPV_mv.refl x hv_a? S_a.ρ
    have heval' := heval.transport_mv (hloan'.trans hloan.symm) rfl (evalHolePrev?_agreeExceptPV_mv hag₀ hne_x0)
      (fun ℓ' _ hf => (hf_L ℓ').trans hf) hag₀.lookup?_symVar
    refine ⟨(bindValSymsOptEnv v_fresh hv? (S_a.ρ.setOpt (progVar x) hv_a?)).set
        (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))), ?_,
      ((bindValSymsEnv_agreeExceptPV_mv v_fresh _ hag₀).set_ne (progVar_ne_backVar x absId).symm _).toAgreeSymBack_mv⟩
    rw [hR_eq]
    exact .reborrowSharedBorrow hloan'
      (hpart.mono_freshSym fun _ hf => by rw [← hswap_a]; exact (FreshSym.set_bot_mv hf x p.ty).swapVarHole x hroot)
      (by rw [← hswap_a]; exact (FreshLoan.set_bot_mv hfreshLoan x p.ty).swapVarHole x hroot)
      (by rw [← hswap_a]; exact hfreshAbs)
      hupd' (hrew.comm_move_mv hne_xp hroot hnotShr hx₂ hd₁ hupd'_1 hd₂ hupd'_2 hsz₂) heval' hnodupInner
      (reborrowShared_uniqInner_mv hne_xp hroot hnotAbs hx_a hlook_l hupd_l hloan hdisj huniqInner)
      (by rw [← hswap_a]; exact huniq)
      (fun q hq => by rw [← hswap_a]; exact (FreshLoan.set_bot_mv (hfreshSplits q hq) x p.ty).swapVarHole x hroot)
      hneSplits hnodupSplits (hrewSplits.comm_move_mv hne_xp hroot hnotShr hx_r hd₂ hupd'_2 hd_r hupd'_r3 hsz_r)

/-- `EvalOpEnv.move` preserves `StateRelEnv` and produces `ValStateRelEnv`-related output value and state. -/
theorem EvalOpEnv.move_preserves_rel {S_l S_r : EnvState} {Ω'_r : State} {p : Place} {h : Hole} {v_r : Val}
    (hS_l : S_l.WF) (hrel : StateRelEnv S_l S_r)
    (hres_r : ResolvePlace S_r.Ω .mov p h) (hlook_r : S_r.lookup h = some v_r)
    (hvalid_r : v_r.canMove = Bool.true) (hupd_r : S_r.Ω.update h (.bot p.ty) = some Ω'_r)
    (hsize_r : v_r.sizeof = p.ty.sizeof) :
    ∃ v_l S'_l, EvalOpEnv .llbcPlus S_l (.move p) v_l S'_l ∧
      ValStateRelEnv v_l S'_l v_r (S_r.stepTo Ω'_r S_r.ρ) := by
  have hk : (Cap.mov : Cap) ≠ .imm := by decide
  have hres_l : ResolvePlace S_l.Ω .mov p h := hres_r.of_stateRelEnv_ne_imm hrel hk
  obtain ⟨hroot, hnotAbs, hnotShr, _, _⟩ := hres_r.root_and_flags_of_ne_imm hk
  obtain ⟨v_l, hlook_l, href_l⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
  have hvalid_l : v_l.canMove = Bool.true := href_l.2.2.1 hvalid_r
  have hsize_l : v_l.sizeof = p.ty.sizeof := href_l.1.trans hsize_r
  obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook_l (.bot p.ty)
  exact ⟨v_l, S_l.stepTo Ω'_l S_l.ρ, .move hres_l hlook_l hvalid_l hupd_l hsize_l,
    move_preserves_holds_mv hS_l hrel hres_l hres_r hlook_l hlook_r hvalid_l hvalid_r hupd_l hupd_r hsize_l hsize_r⟩

abbrev EvalOp.move_preserves_rel := @EvalOpEnv.move_preserves_rel

end LeanDev.LLBCSharp
