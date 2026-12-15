import LeanDev.LLBCSharp.IrisWP.StateRelSoundNested

/-!
# Stage 1b `mergeAbsWaits` & `joinNestedMutBor` State-Level Soundness (`StateRelSoundJoinNested`)

Companion module to `StateRelSoundNested` proving state-level soundness over `OwnStateNested`:
1. Countable `Qnn` / `NFrac` / `ShrList` snapshot encoding via `LLBC.Val` + `GhostMap`
   (mask-polymorphic `|==>` agreement for `joinNestedMutBor` without extra functors in `GF`).
2. `stateRel_mergeAbsWaits_sound`: state-level wrapper over `OwnAbsEntryNested.mergeAbsWaits`
   and `OwnAbsListNested.remapWaitingBacksCore` matching `StateRelITree.mergeAbsWaits`
   (`synthesizeMergeAbsWaitsITree`), returning `∃ ctx', ...`.
3. `stateRel_joinNestedMutBor_sound`: state-level soundness for `StateRelITree.joinNestedMutBor`
   (`synthesizeJoinNestedMutBorITree` under `v₀.canMove = Bool.true`), returning `∃ ctx', ...`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

section JoinNestedHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ## Section 1: Countable `ShrList` Snapshot & `GhostMap` Sync Helpers -/

/-- Injectively encode a non-negative rational `q : Qnn` as an `LLBC.Val` pair of integer literals. -/
def encodeQnn (q : Qnn) : LLBC.Val :=
  .pair (.lit (.int q.val.num)) (.lit (.int (Int.ofNat q.val.den)))

theorem encodeQnn_inj {q₁ q₂ : Qnn} (h : encodeQnn q₁ = encodeQnn q₂) : q₁ = q₂ := by
  dsimp only [encodeQnn] at h
  injection h with hnum hden
  injection hnum with hnum'; injection hnum' with hn
  injection hden with hden'; injection hden' with hd
  apply Subtype.ext
  exact Rat.ext hn (Int.ofNat.inj hd)

/-- Snapshot of all `Qnn` weights of `F : NFrac` queried by `shrValCellsN` / `valActive` along `v`. -/
def nfracSnapshot (F : NFrac) : LLBC.Val → LLBC.Val
  | .pair v₀ v₁ => .pair (nfracSnapshot (F.step .fst) v₀) (nfracSnapshot (F.step .snd) v₁)
  | .left v _ => .pair (encodeQnn F.here) (nfracSnapshot (F.step .left) v)
  | .right v _ => .pair (encodeQnn F.here) (nfracSnapshot (F.step .right) v)
  | .borrowMut _ v => .pair (encodeQnn F.here) (nfracSnapshot (F.step .borrowMut) v)
  | .loc _ v => .pair (encodeQnn F.here) (nfracSnapshot (F.step .loc) v)
  | _ => encodeQnn F.here

theorem valActive_eq_of_nfracSnapshot_eq {F₁ F₂ : NFrac} :
    ∀ {v : LLBC.Val}, nfracSnapshot F₁ v = nfracSnapshot F₂ v → valActive F₁ v = valActive F₂ v
  | .lit _, h | .rawPtr _ _, h | .bot _, h | .borrowShr _, h | .borrowRes _, h
  | .loanMut _ _, h | .loanShr _ _, h | .ptr _, h
  | .unsafeCell _ _ _, h | .adt _ _ _ _, h | .unsafeCellShr _ _ _, h | .adtShr _ _ _, h => by
    dsimp only [nfracSnapshot] at h
    have hq := encodeQnn_inj h
    simp [valActive, hq]
  | .pair v₀ v₁, h => by
    dsimp only [nfracSnapshot] at h
    injection h with h₀ h₁
    dsimp only [valActive]
    rw [valActive_eq_of_nfracSnapshot_eq h₀, valActive_eq_of_nfracSnapshot_eq h₁]
  | .left v _, h => by
    dsimp only [nfracSnapshot] at h
    injection h with hq h₀
    dsimp only [valActive]
    rw [encodeQnn_inj hq, valActive_eq_of_nfracSnapshot_eq h₀]
  | .right v _, h => by
    dsimp only [nfracSnapshot] at h
    injection h with hq h₀
    dsimp only [valActive]
    rw [encodeQnn_inj hq, valActive_eq_of_nfracSnapshot_eq h₀]
  | .borrowMut _ v, h => by
    dsimp only [nfracSnapshot] at h
    injection h with hq h₀
    dsimp only [valActive]
    rw [encodeQnn_inj hq, valActive_eq_of_nfracSnapshot_eq h₀]
  | .loc _ v, h => by
    dsimp only [nfracSnapshot] at h
    injection h with hq h₀
    dsimp only [valActive]
    rw [encodeQnn_inj hq, valActive_eq_of_nfracSnapshot_eq h₀]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrValCellsN_eq_of_nfracSnapshot_eq {γt : LLBC.ThreadId} {F₁ F₂ : NFrac} :
    ∀ {v : LLBC.Val} {a : PL.Addr},
      nfracSnapshot F₁ v = nfracSnapshot F₂ v →
      shrValCellsN (GF := GF) γt F₁ a v = shrValCellsN γt F₂ a v
  | .lit _, a, h | .rawPtr _ _, a, h | .bot _, a, h | .loanMut _ _, a, h | .loanShr _ _, a, h => by
    dsimp only [nfracSnapshot] at h
    dsimp only [shrValCellsN]
    rw [encodeQnn_inj h]
  | .unsafeCellShr _ _ _, a, h | .adtShr _ _ _, a, h
  | .borrowShr _, a, h | .borrowRes _, a, h
  | .unsafeCell _ _ _, a, h | .adt _ _ _ _, a, h | .ptr _, a, h => by
    dsimp only [nfracSnapshot] at h
    have hq := encodeQnn_inj h
    dsimp only [shrValCellsN]
    rw [hq]
  | .pair v₀ v₁, a, h => by
    dsimp only [nfracSnapshot] at h
    injection h with h₀ h₁
    dsimp only [shrValCellsN]
    rw [shrValCellsN_eq_of_nfracSnapshot_eq h₀, shrValCellsN_eq_of_nfracSnapshot_eq h₁]
  | .left v _, a, h => by
    dsimp only [nfracSnapshot] at h
    injection h with hq h₀
    dsimp only [shrValCellsN]
    rw [encodeQnn_inj hq, shrValCellsN_eq_of_nfracSnapshot_eq h₀]
  | .right v _, a, h => by
    dsimp only [nfracSnapshot] at h
    injection h with hq h₀
    dsimp only [shrValCellsN]
    rw [encodeQnn_inj hq, shrValCellsN_eq_of_nfracSnapshot_eq h₀]
  | .borrowMut _ v, a, h => by
    have hact := valActive_eq_of_nfracSnapshot_eq h
    dsimp only [nfracSnapshot] at h
    injection h with hq h₀
    dsimp only [shrValCellsN]
    simp only [hact, encodeQnn_inj hq, shrValCellsN_eq_of_nfracSnapshot_eq h₀]
  | .loc _ v, a, h => by
    have hact := valActive_eq_of_nfracSnapshot_eq h
    dsimp only [shrValCellsN]
    rw [hact]

/-- Encode `ShrList` as a finite `LLBC.Val` capturing `(ℓ_pl, nfracSnapshot q.val u_pl, u_pl)`. -/
def encodeShrList : ShrList → LLBC.Val
  | [] => .lit .unit
  | (ℓ, q, u) :: rest =>
      .pair (.pair (.lit (.int (Int.ofNat ℓ))) (.pair (nfracSnapshot q.val u) u)) (encodeShrList rest)

/-- Snapshot-equivalence of two `ShrList`s induced by `encodeShrList` equality. -/
def ShrListSnapEq : ShrList → ShrList → Prop :=
  List.Forall₂ fun x y =>
    x.1 = y.1 ∧ x.2.2 = y.2.2 ∧ nfracSnapshot x.2.1.val x.2.2 = nfracSnapshot y.2.1.val y.2.2

theorem shrListSnapEq_of_encodeShrList_eq :
    ∀ {xs ys : ShrList}, encodeShrList xs = encodeShrList ys → ShrListSnapEq xs ys
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (ℓ₁, q₁, u₁) :: xs, (ℓ₂, q₂, u₂) :: ys, h => by
    dsimp only [encodeShrList] at h
    injection h with hhd htl
    injection hhd with hℓ hu
    injection hℓ with hℓ'; injection hℓ' with hℓ''
    injection hu with hsnap hu'
    exact .cons ⟨Int.ofNat.inj hℓ'', hu', hsnap⟩ (shrListSnapEq_of_encodeShrList_eq htl)

private abbrev ShrSnapPair :=
  { p : (LLBC.Loan × PosFrac × LLBC.Val) × (LLBC.Loan × PosFrac × LLBC.Val) //
    p.1.1 = p.2.1 ∧ p.1.2.2 = p.2.2.2 ∧
      nfracSnapshot p.1.2.1.val p.1.2.2 = nfracSnapshot p.2.2.1.val p.2.2.2 }

private def zipShrSnapEq : ∀ (xs ys : ShrList), ShrListSnapEq xs ys → List ShrSnapPair
  | [], [], _ => []
  | _ :: xs, _ :: ys, h =>
    have hh := List.forall₂_cons.mp h
    ⟨(_, _), hh.1⟩ :: zipShrSnapEq xs ys hh.2
  | [], _ :: _, h | _ :: _, [], h => False.elim (by cases h)

private theorem zipShrSnapEq_map_fst : ∀ {xs ys : ShrList} (h : ShrListSnapEq xs ys),
    (zipShrSnapEq xs ys h).map (fun a => a.1.1) = xs
  | [], [], _ => rfl
  | _ :: _, _ :: _, h =>
    congrArg (_ :: ·) (zipShrSnapEq_map_fst (List.forall₂_cons.mp h).2)
  | [], _ :: _, h | _ :: _, [], h => False.elim (by cases h)

private theorem zipShrSnapEq_map_snd : ∀ {xs ys : ShrList} (h : ShrListSnapEq xs ys),
    (zipShrSnapEq xs ys h).map (fun a => a.1.2) = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h =>
    congrArg (_ :: ·) (zipShrSnapEq_map_snd (List.forall₂_cons.mp h).2)
  | [], _ :: _, h | _ :: _, [], h => False.elim (by cases h)

private theorem shrListSnapEq_of_map : ∀ (zs : List ShrSnapPair),
    ShrListSnapEq (zs.map (fun a => a.1.1)) (zs.map (fun a => a.1.2))
  | [] => .nil
  | z :: zs => .cons z.2 (shrListSnapEq_of_map zs)

private theorem splitShrFor_congr_shrListSnapEq {shr₁ shr₂ : ShrList}
    (h : ShrListSnapEq shr₁ shr₂) (τ : LLBCSharp.Ty) (v : LLBC.Val) :
    match splitShrFor τ v shr₁, splitShrFor τ v shr₂ with
    | none, none => True
    | some (s₁, r₁), some (s₂, r₂) => ShrListSnapEq s₁ s₂ ∧ ShrListSnapEq r₁ r₂
    | _, _ => False := by
  let ps := zipShrSnapEq shr₁ shr₂ h
  have hf : ps.map (fun a => a.1.1) = shr₁ := zipShrSnapEq_map_fst h
  have hs : ps.map (fun a => a.1.2) = shr₂ := zipShrSnapEq_map_snd h
  rw [← hf, ← hs]
  dsimp only [splitShrFor]
  rw [splitShrListFor_map (fun a => a.1.1.2.2) (fun x => x.2.2) (fun a => a.1.1) (fun _ => rfl) τ v ps,
      splitShrListFor_map (fun a => a.1.1.2.2) (fun x => x.2.2) (fun a => a.1.2) (fun a => a.2.2.1.symm) τ v ps]
  cases splitShrListFor (fun a => a.1.1.2.2) τ v ps with
  | none => trivial
  | some p => exact ⟨shrListSnapEq_of_map p.1, shrListSnapEq_of_map p.2⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjResShrCore_congr_shrListSnapEq {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar} :
    ∀ {allowAdt : Bool} {τ : LLBCSharp.Ty} {shr₁ shr₂ : ShrList} {v : LLBC.Val},
      ShrListSnapEq shr₁ shr₂ →
      ProjResShrCore (GF := GF) allowAdt γt R shr₁ τ v = ProjResShrCore allowAdt γt R shr₂ τ v
  | allowAdt, τ, shr₁, shr₂, v, h => by
    match τ, v with
    | .ref ρ τ', v =>
      simp only [ProjResShrCore_ref]
      split
      · cases h with
        | nil => cases v <;> rfl
        | @cons x y xs ys hhd htl =>
          rcases x with ⟨ℓ₁, q₁, u₁⟩
          rcases y with ⟨ℓ₂, q₂, u₂⟩
          rcases hhd with ⟨h1, h2, hsnap⟩
          dsimp only at h1 h2 hsnap
          subst h1 h2
          cases v with
          | borrowShr ℓ' =>
            dsimp only [symRawShrTok, shrLoanTokFrac, PosFrac.toShrFrac]
            simp only [shrValCellsN_eq_of_nfracSnapshot_eq hsnap]
            rw [ProjResShrCore_congr_shrListSnapEq (allowAdt := Bool.false) htl]
          | _ => rfl
      · cases h with
        | nil => cases v <;> simp
        | @cons x y xs ys hhd htl =>
          rcases x with ⟨ℓ₁, q₁, u₁⟩
          rcases y with ⟨ℓ₂, q₂, u₂⟩
          rcases hhd with ⟨h1, h2, hsnap⟩
          dsimp only at h1 h2 hsnap
          subst h1 h2
          cases htl with
          | nil =>
            cases v with
            | borrowShr ℓ' =>
              dsimp only [symRawShrTok, shrLoanTokFrac, PosFrac.toShrFrac]
              simp only [shrValCellsN_eq_of_nfracSnapshot_eq hsnap]
            | _ => simp
          | cons _ _ => simp
    | .pair τ₀ τ₁, .pair v₀ v₁ =>
      simp only [ProjResShrCore_pair]
      have hsp := splitShrFor_congr_shrListSnapEq h τ₀ v₀
      cases h1 : splitShrFor τ₀ v₀ shr₁ with
      | none =>
        cases h2 : splitShrFor τ₀ v₀ shr₂ with
        | none => rfl
        | some _ => simp [h1, h2] at hsp
      | some p₁ =>
        cases h2 : splitShrFor τ₀ v₀ shr₂ with
        | none => simp [h1, h2] at hsp
        | some p₂ =>
          simp only [h1, h2] at hsp
          rcases p₁ with ⟨s₁, r₁⟩
          rcases p₂ with ⟨s₂, r₂⟩
          dsimp only at h1 hsp ⊢
          have hlen₁ := splitShrListFor_eq_some_append (fun x : LLBC.Loan × PosFrac × LLBC.Val => x.2.2) h1
          have hl₁ : s₁.length ≤ shr₁.length := by rw [← hlen₁.1]; simp
          have hl₂ : r₁.length ≤ shr₁.length := hlen₁.2
          have hih₁ : ProjResShrCore (GF := GF) allowAdt γt R s₁ τ₀ v₀ =
              ProjResShrCore allowAdt γt R s₂ τ₀ v₀ := by
            rcases Nat.lt_or_eq_of_le hl₁ with hlt₁ | heq₁
            · exact ProjResShrCore_congr_shrListSnapEq hsp.1
            · exact ProjResShrCore_congr_shrListSnapEq hsp.1
          have hih₂ : ProjResShrCore (GF := GF) allowAdt γt R r₁ τ₁ v₁ =
              ProjResShrCore allowAdt γt R r₂ τ₁ v₁ := by
            rcases Nat.lt_or_eq_of_le hl₂ with hlt₂ | heq₂
            · exact ProjResShrCore_congr_shrListSnapEq hsp.2
            · exact ProjResShrCore_congr_shrListSnapEq hsp.2
          rw [hih₁, hih₂]
    | .pair _ _, .lit _ | .pair _ _, .rawPtr _ _ | .pair _ _, .bot _
    | .pair _ _, .left _ _ | .pair _ _, .right _ _ | .pair _ _, .ptr _
    | .pair _ _, .borrowShr _ | .pair _ _, .borrowRes _ | .pair _ _, .loanMut _ _
    | .pair _ _, .loanShr _ _ | .pair _ _, .borrowMut _ _ | .pair _ _, .loc _ _
    | .pair _ _, .unsafeCell _ _ _ | .pair _ _, .adt _ _ _ _
    | .pair _ _, .unsafeCellShr _ _ _ | .pair _ _, .adtShr _ _ _ =>
      rw [ProjResShrCore, ProjResShrCore] <;> (intros; contradiction)
    | .sum τ₀ _, .left v₀ _ =>
      simp only [ProjResShrCore_sum_left]
      exact ProjResShrCore_congr_shrListSnapEq h
    | .sum _ τ₁, .right v₁ _ =>
      simp only [ProjResShrCore_sum_right]
      exact ProjResShrCore_congr_shrListSnapEq h
    | .sum _ _, .lit _ | .sum _ _, .rawPtr _ _ | .sum _ _, .bot _
    | .sum _ _, .pair _ _ | .sum _ _, .ptr _
    | .sum _ _, .borrowShr _ | .sum _ _, .borrowRes _ | .sum _ _, .loanMut _ _
    | .sum _ _, .loanShr _ _ | .sum _ _, .borrowMut _ _ | .sum _ _, .loc _ _
    | .sum _ _, .unsafeCell _ _ _ | .sum _ _, .adt _ _ _ _
    | .sum _ _, .unsafeCellShr _ _ _ | .sum _ _, .adtShr _ _ _ =>
      rw [ProjResShrCore, ProjResShrCore] <;> (intros; contradiction)
    | .refMut ρ τ_in, v =>
      simp only [ProjResShrCore_refMut]
      split
      · cases v with
        | borrowMut _ v_in => exact ProjResShrCore_congr_shrListSnapEq (allowAdt := Bool.false) h
        | _ => rfl
      · rfl
    | .adt _, _ => simp only [ProjResShrCore_adt]
    | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ =>
      simp
termination_by _ τ shr₁ _ _ _ => (shr₁.length, sizeOf τ)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by simp [sizeOf]; omega)
    | (simp only [*]; exact Prod.Lex.right _ (by simp [sizeOf]; omega))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjResShr_congr_shrListSnapEq {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ : LLBCSharp.Ty} {shr₁ shr₂ : ShrList} {v : LLBC.Val}
    (h : ShrListSnapEq shr₁ shr₂) :
    ProjResShr (GF := GF) γt R shr₁ τ v = ProjResShr γt R shr₂ τ v :=
  ProjResShrCore_congr_shrListSnapEq (allowAdt := Bool.true) h

/-! ## Section 2: `stateRel_mergeAbsWaits_sound` -/

private theorem MergeAbs.containsBorrowShrRes_cancel_imp_loanShr {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (h1 : A₁.containsBorrowShrRes ℓ = Bool.true)
    (hA : A.containsBorrowShrRes ℓ = Bool.false) :
    A₀.containsLoanShr ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_false_iff] at hA
    dsimp only [LLBCSharp.RegionAbs.containsBorrowShrRes] at h1
    rw [hA.2] at h1; cases h1
  | @mutCancel A₀' A₁' A' ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have h1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
      simpa only [LLBCSharp.RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons,
        List.any_nil, LLBCSharp.Val.containsBorrowShrRes, Bool.or_false] using h1
    have h0' := ih h1' hA
    simpa only [LLBCSharp.RegionAbs.containsLoanShr, hvals₀, List.any_append, List.any_cons,
      List.any_nil, LLBCSharp.Val.containsLoanShr, Bool.or_false] using h0'
  | @sharedCancel A₀' A₁' A' ℓ_c τ v pre₁ suf₁ hloan hvals₁ _ ih =>
    by_cases heq : ℓ = ℓ_c
    · subst heq
      simp only [LLBCSharp.RegionAbs.containsLoanShr, List.any_eq_true]
      exact ⟨.loanShr ℓ v, hloan, by simp [LLBCSharp.Val.containsLoanShr]⟩
    · have h1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
        simpa only [LLBCSharp.RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons,
          List.any_nil, LLBCSharp.Val.containsBorrowShrRes, Bool.or_false,
          beq_false_of_ne heq, Bool.false_or] using h1
      exact ih h1' hA
  | projCancel _ _ _ _ _ ih => exact ih h1 hA

private theorem MergeAbs.containsTopBorrowShrRes_cancel_imp_loanShr {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (h1 : A₁.containsTopBorrowShrRes ℓ = Bool.true)
    (hA : A.containsTopBorrowShrRes ℓ = Bool.false) :
    A₀.containsLoanShr ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    simp only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, List.any_append, Bool.or_eq_false_iff] at hA
    dsimp only [LLBCSharp.RegionAbs.containsTopBorrowShrRes] at h1
    rw [hA.2] at h1; cases h1
  | @mutCancel A₀' A₁' A' ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have h1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).containsTopBorrowShrRes ℓ = Bool.true := by
      simpa only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, hvals₁, List.any_append, List.any_cons,
        List.any_nil, LLBCSharp.Val.containsTopBorrowShrRes, Bool.or_false] using h1
    have h0' := ih h1' hA
    simpa only [LLBCSharp.RegionAbs.containsLoanShr, hvals₀, List.any_append, List.any_cons,
      List.any_nil, LLBCSharp.Val.containsLoanShr, Bool.or_false] using h0'
  | @sharedCancel A₀' A₁' A' ℓ_c τ v pre₁ suf₁ hloan hvals₁ _ ih =>
    by_cases heq : ℓ = ℓ_c
    · subst heq
      simp only [LLBCSharp.RegionAbs.containsLoanShr, List.any_eq_true]
      exact ⟨.loanShr ℓ v, hloan, by simp [LLBCSharp.Val.containsLoanShr]⟩
    · have h1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).containsTopBorrowShrRes ℓ = Bool.true := by
        simpa only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, hvals₁, List.any_append, List.any_cons,
          List.any_nil, LLBCSharp.Val.containsTopBorrowShrRes, Bool.or_false,
          beq_false_of_ne (Ne.symm heq), Bool.false_or] using h1
      exact ih h1' hA
  | projCancel _ _ _ _ _ ih => exact ih h1 hA

private theorem MergeAbs.vals_symBs_perm' {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) :
    (A.vals.flatMap valAllSymBs).Perm (A₀.vals.flatMap valAllSymBs ++ A₁.vals.flatMap valAllSymBs) := by
  induction hm with
  | union _ _ _ => simp [List.flatMap_append]
  | @mutCancel A₀' A₁' A' ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    simpa only [hvals₀, hvals₁, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      valAllSymBs, List.append_nil] using ih
  | @sharedCancel A₀' A₁' A' ℓ τ v pre₁ suf₁ _ hvals₁ _ ih =>
    simpa only [hvals₁, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      valAllSymBs, List.append_nil] using ih
  | projCancel _ _ _ _ _ ih => exact ih

private theorem val_containsBorrowMut_pos {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (h : v.containsBorrowMut ℓ = Bool.true) : 1 ≤ v.countBorrowMut ℓ := by
  induction v with
  | borrowMut ℓ' u ih =>
    simp only [LLBCSharp.Val.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at h
    simp only [LLBCSharp.Val.countBorrowMut]
    rcases h with rfl | hu
    · simp
    · have := ih hu; omega
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [LLBCSharp.Val.containsBorrowMut] at h
  | left v _ ih | right v _ ih | loanShr _ v ih =>
    simp only [LLBCSharp.Val.containsBorrowMut] at h
    simpa [LLBCSharp.Val.countBorrowMut] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.containsBorrowMut, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · have := ih₀ h0; simp [LLBCSharp.Val.countBorrowMut]; omega
    · have := ih₁ h1; simp [LLBCSharp.Val.countBorrowMut]; omega

private theorem mem_le_sum {α : Type _} {f : α → Nat} {xs : List α} {v : α}
    (hv : v ∈ xs) : f v ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | hx
    · simp
    · simp; exact Nat.le_trans (ih hx) (Nat.le_add_left _ _)

private theorem val_mem_le_sum {f : LLBCSharp.Val → Nat} {xs : List LLBCSharp.Val} {v : LLBCSharp.Val}
    (hv : v ∈ xs) : f v ≤ (xs.map f).sum :=
  mem_le_sum hv

private theorem regionAbs_containsBorrowMut_pos {B : LLBCSharp.RegionAbs} {ℓ : LLBCSharp.Loan}
    (h : B.containsBorrowMut ℓ = Bool.true) : 1 ≤ B.countBorrowMut ℓ := by
  obtain ⟨v, hv, hc⟩ := List.any_eq_true.mp h
  exact Nat.le_trans (val_containsBorrowMut_pos hc)
    (val_mem_le_sum (f := LLBCSharp.Val.countBorrowMut ℓ) hv)

private theorem MergeAbs.containsBorrowMut_false_of_cancel {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan} :
    A₀.containsBorrowMut ℓ = Bool.false →
    A₁.countBorrowMut ℓ ≤ 1 →
    A₀.containsLoanMut ℓ = Bool.true →
    A.containsLoanMut ℓ = Bool.false →
    A.containsBorrowMut ℓ = Bool.false := by
  induction hm with
  | union A₀' A₁' _ _ =>
    intro _ _ hlm0 hlmA
    rw [Bool.eq_false_iff] at hlmA; exfalso; apply hlmA
    simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_append, Bool.or_eq_true]
    exact .inl hlm0
  | @mutCancel A₀' A₁' A' ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    intro hbm0 hcnt1 hlm0 hlmA
    have hbm0' : ({ A₀' with vals := pre₀ ++ suf₀ } : RegionAbs).containsBorrowMut ℓ = Bool.false := by
      simpa only [LLBCSharp.RegionAbs.containsBorrowMut, hvals₀, List.any_append, List.any_cons,
        List.any_nil, LLBCSharp.Val.containsBorrowMut, Bool.or_false] using hbm0
    by_cases heq : ℓ = ℓ_c
    · subst heq
      have hbm1_eq : A₁'.countBorrowMut ℓ =
          1 + ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).countBorrowMut ℓ := by
        simp [LLBCSharp.RegionAbs.countBorrowMut, hvals₁, LLBCSharp.Val.countBorrowMut]
        omega
      have hbm1_0 : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).countBorrowMut ℓ = 0 := by omega
      have hbm1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowMut ℓ = Bool.false := by
        rw [Bool.eq_false_iff]; intro hbm
        have := regionAbs_containsBorrowMut_pos hbm; omega
      rw [Bool.eq_false_iff]; intro hbmA
      obtain ⟨w, hw, hbw⟩ := List.any_eq_true.mp hbmA
      rcases LLBCSharp.MergeAbs.vals_subset ‹_› hw with h0 | h1
      · rw [Bool.eq_false_iff] at hbm0'
        exact hbm0' (List.any_eq_true.mpr ⟨w, h0, hbw⟩)
      · rw [Bool.eq_false_iff] at hbm1'
        exact hbm1' (List.any_eq_true.mpr ⟨w, h1, hbw⟩)
    · have hcnt1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).countBorrowMut ℓ ≤ 1 := by
        have hle : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).countBorrowMut ℓ ≤ A₁'.countBorrowMut ℓ := by
          simp only [LLBCSharp.RegionAbs.countBorrowMut, hvals₁, List.map_append, List.map_cons,
            List.sum_append, List.sum_cons]
          omega
        exact Nat.le_trans hle hcnt1
      have hlm0' : ({ A₀' with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ = Bool.true := by
        simpa only [LLBCSharp.RegionAbs.containsLoanMut, hvals₀, List.any_append, List.any_cons,
          List.any_nil, LLBCSharp.Val.containsLoanMut, beq_false_of_ne heq, Bool.or_false,
          Bool.false_or] using hlm0
      exact ih hbm0' hcnt1' hlm0' hlmA
  | @sharedCancel A₀' A₁' A' ℓ_c τ v pre₁ suf₁ _ hvals₁ _ ih =>
    intro hbm0 hcnt1 hlm0 hlmA
    have hcnt1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).countBorrowMut ℓ ≤ 1 := by
      have hle : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).countBorrowMut ℓ ≤ A₁'.countBorrowMut ℓ := by
        simp only [LLBCSharp.RegionAbs.countBorrowMut, hvals₁, List.map_append, List.map_cons,
          List.sum_append, List.sum_cons]
        omega
      exact Nat.le_trans hle hcnt1
    exact ih hbm0 hcnt1' hlm0 hlmA
  | projCancel _ _ _ _ _ ih => exact ih

private theorem val_containsLoanShr_pos {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (h : v.containsLoanShr ℓ = Bool.true) : 1 ≤ v.countLoanShr ℓ := by
  induction v with
  | loanShr ℓ' u ih =>
    simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at h
    simp only [LLBCSharp.Val.countLoanShr]
    rcases h with rfl | hu
    · simp
    · have := ih hu; omega
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [LLBCSharp.Val.containsLoanShr] at h
  | left v _ ih | right v _ ih | borrowMut _ v ih =>
    simp only [LLBCSharp.Val.containsLoanShr] at h
    simpa [LLBCSharp.Val.countLoanShr] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · have := ih₀ h0; simp [LLBCSharp.Val.countLoanShr]; omega
    · have := ih₁ h1; simp [LLBCSharp.Val.countLoanShr]; omega

private theorem val_mem_le_listSumCnt (f : LLBCSharp.Val → Nat) (xs : List LLBCSharp.Val)
    {v : LLBCSharp.Val} (hv : v ∈ xs) : f v ≤ LLBCSharp.listSumCnt f xs := by
  induction xs with
  | nil => cases hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | hx
    · simp [LLBCSharp.listSumCnt]
    · simp [LLBCSharp.listSumCnt]; exact Nat.le_trans (ih hx) (Nat.le_add_left _ _)

private theorem abs_mem_le_absSumCnt (f : LLBCSharp.Val → Nat) (xs : List LLBCSharp.RegionAbs)
    {B : LLBCSharp.RegionAbs} (hB : B ∈ xs) :
    LLBCSharp.listSumCnt f B.vals ≤ LLBCSharp.absSumCnt f xs := by
  induction xs with
  | nil => cases hB
  | cons x xs ih =>
    rcases List.mem_cons.mp hB with rfl | hx
    · simp [LLBCSharp.absSumCnt]
    · simp [LLBCSharp.absSumCnt]; exact Nat.le_trans (ih hx) (Nat.le_add_left _ _)

private theorem regionAbs_listSumCnt_loanShr_pos {B : LLBCSharp.RegionAbs} {ℓ : LLBCSharp.Loan}
    (h : B.containsLoanShr ℓ = Bool.true) : 1 ≤ LLBCSharp.listSumCnt (LLBCSharp.Val.countLoanShr ℓ) B.vals := by
  obtain ⟨v, hv, hc⟩ := List.any_eq_true.mp h
  exact Nat.le_trans (val_containsLoanShr_pos hc) (val_mem_le_listSumCnt _ B.vals hv)

private theorem abs_containsLoanShr_pos {Ω : LLBCSharp.State} {B : LLBCSharp.RegionAbs} {ℓ : LLBCSharp.Loan}
    (hB : B ∈ Ω.abs) (hc : B.containsLoanShr ℓ = Bool.true) :
    1 ≤ LLBCSharp.absSumCnt (LLBCSharp.Val.countLoanShr ℓ) Ω.abs :=
  Nat.le_trans (regionAbs_listSumCnt_loanShr_pos hc) (abs_mem_le_absSumCnt _ Ω.abs hB)

private theorem extraOutsEval_perm {ctx : NestedResCtx GF} {prodId : AbsId}
    {xs ys : List (AbsId × (List DataVal → IProp GF))}
    {vs : List DataVal} (hp : xs.Perm ys) :
    extraOutsEval (GF := GF) ctx prodId xs vs ⊣⊢ extraOutsEval ctx prodId ys vs := by
  induction hp with
  | nil => exact .rfl
  | cons x _ ih =>
    dsimp only [extraOutsEval, List.foldr_cons]
    exact BI.sep_congr_right ih
  | swap x y l =>
    dsimp only [extraOutsEval, List.foldr_cons]
    exact BI.sep_left_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem extraInsEval_perm {ctx : NestedResCtx GF} {consId : AbsId}
    {xs ys : List (AbsId × (List DataVal → IProp GF))}
    {tbl : List ((LLBCSharp.SlotKey × DataTy) × DataVal)} (hp : xs.Perm ys) :
    extraInsEval (GF := GF) ctx consId xs tbl ⊣⊢ extraInsEval ctx consId ys tbl := by
  induction hp with
  | nil => exact .rfl
  | cons x _ ih =>
    dsimp only [extraInsEval, List.foldr_cons]
    exact BI.sep_congr_right ih
  | swap x y l =>
    dsimp only [extraInsEval, List.foldr_cons]
    exact BI.sep_left_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem extraShrEval_perm {xs ys : List (AbsId × IProp GF)} (hp : xs.Perm ys) :
    extraShrEval (GF := GF) xs ⊣⊢ extraShrEval ys := by
  induction hp with
  | nil => exact .rfl
  | cons x _ ih =>
    dsimp only [extraShrEval, List.foldr_cons]
    exact BI.sep_congr_right ih
  | swap x y l =>
    dsimp only [extraShrEval, List.foldr_cons]
    exact BI.sep_left_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem ownAbsEntryNested_perm_extra {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts₀ extraOuts₁ extraIn₀ extraIn₁ : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts₀ extraShrOuts₁ extraShrIn₀ extraShrIn₁ : List (AbsId × IProp GF)}
    (hp_out : extraOuts₀.Perm extraOuts₁) (hp_in : extraIn₀.Perm extraIn₁)
    (hp_sout : extraShrEval (GF := GF) extraShrOuts₀ ⊢ extraShrEval extraShrOuts₁)
    (hp_sin : extraShrEval (GF := GF) extraShrIn₁ ⊢ extraShrEval extraShrIn₀)
    (hnil_sout : extraShrOuts₀ = [] → extraShrOuts₁ = [])
    (hnil_sin : extraShrIn₀ = [] → extraShrIn₁ = []) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts₀ extraIn₀ extraShrOuts₀ extraShrIn₀ ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
        extraOuts₁ extraIn₁ extraShrOuts₁ extraShrIn₁ := by
  dsimp only [OwnAbsEntryNested]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  · iintro ⟨#Hag, %v_back, %hb, %hq, %hf, %hwf, %heo, %hei, %heso, %hesi⟩
    isplitl []; · iexact Hag
    iexists v_back
    ipureintro
    exact ⟨hb, hq, hf, hwf, (heo ▸ hp_out).nil_eq.symm, (hei ▸ hp_in).nil_eq.symm,
      hnil_sout heso, hnil_sin hesi⟩
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hb, %hq, %hdisj_tbl, %hin_w⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hb, hq, hdisj_tbl, fun p hp => hin_w p (hp_in.symm.subset hp)⟩
  iframe Hraw Hpsh Hpmut Hres
  irevert Hinter
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn
    ihave HexShrIn0 := hp_sin $$ HexShrIn
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn0 with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out Hpso Hpend_so Hch_so
    iapply hp_sout; iexact HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hp
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi
    ihave HexIn0 := (extraInsEval_perm hp_in.symm).mp $$ HexIn
    ihave HexShrIn0 := hp_sin $$ HexShrIn
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hp
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn0 HexShrIn0 Hshr Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr, Hshr_out, Hpso, Hextra, HextraShr⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hbm Hpout Hpend_out HresLoan Hrem HremShr Hshr_out Hpso
    isplitl [Hextra]
    · iapply (extraOutsEval_perm hp_out).mp; iexact Hextra
    · iapply hp_sout; iexact HextraShr

private def remapMergeEdge (a_new a₀ a₁ : AbsId) (e : HandoffEdge GF) : HandoffEdge GF :=
  { prodId := if e.prodId == a₀ || e.prodId == a₁ then a_new else e.prodId
    consId := if e.consId == a₀ || e.consId == a₁ then a_new else e.consId
    pred := e.pred
    shrPred := e.shrPred }

private theorem edgesExtraOuts_remapMergeEdge_other (a_new a₀ a₁ cid : AbsId)
    (hneA : cid ≠ a_new) (hne0 : cid ≠ a₀) (hne1 : cid ≠ a₁) (edges : List (HandoffEdge GF)) :
    edgesExtraOuts (edges.map (remapMergeEdge a_new a₀ a₁)) cid =
      (edgesExtraOuts edges cid).map (remapMergeExtraOut a_new a₀ a₁) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons]
    dsimp only [edgesExtraOuts] at ih ⊢
    rw [List.filter_cons, List.filter_cons]
    by_cases hp0 : e.prodId = a₀
    · have hp0b : (e.prodId == a₀) = Bool.true := beq_iff_eq.mpr hp0
      have hne_c : (a_new == cid) = Bool.false := beq_false_of_ne hneA.symm
      have hne_e : (e.prodId == cid) = Bool.false := beq_false_of_ne (hp0 ▸ hne0.symm)
      simp only [remapMergeEdge, hp0b, Bool.true_or, ↓reduceIte, hne_c, hne_e]
      exact ih
    · by_cases hp1 : e.prodId = a₁
      · have hp0b : (e.prodId == a₀) = Bool.false := beq_false_of_ne hp0
        have hp1b : (e.prodId == a₁) = Bool.true := beq_iff_eq.mpr hp1
        have hne_c : (a_new == cid) = Bool.false := beq_false_of_ne hneA.symm
        have hne_e : (e.prodId == cid) = Bool.false := beq_false_of_ne (hp1 ▸ hne1.symm)
        simp only [remapMergeEdge, hp0b, hp1b, Bool.false_or, ↓reduceIte, hne_c, hne_e]
        exact ih
      · have hp0b : (e.prodId == a₀) = Bool.false := beq_false_of_ne hp0
        have hp1b : (e.prodId == a₁) = Bool.false := beq_false_of_ne hp1
        simp only [remapMergeEdge, hp0b, hp1b, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        by_cases hec : (e.prodId == cid) = Bool.true
        · simp only [hec, ↓reduceIte, List.map_cons]
          refine List.cons_eq_cons.mpr ⟨?_, ih⟩
          dsimp only [remapMergeExtraOut]
          split <;> rfl
        · have hecf : (e.prodId == cid) = Bool.false := Bool.eq_false_iff.mpr hec
          simp only [hecf, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem edgesExtraIns_remapMergeEdge_other (a_new a₀ a₁ cid : AbsId)
    (hneA : cid ≠ a_new) (hne0 : cid ≠ a₀) (hne1 : cid ≠ a₁) (edges : List (HandoffEdge GF)) :
    edgesExtraIns (edges.map (remapMergeEdge a_new a₀ a₁)) cid =
      (edgesExtraIns edges cid).map (remapMergeExtraIn a_new a₀ a₁) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons]
    dsimp only [edgesExtraIns] at ih ⊢
    rw [List.filter_cons, List.filter_cons]
    by_cases hc0 : e.consId = a₀
    · have hc0b : (e.consId == a₀) = Bool.true := beq_iff_eq.mpr hc0
      have hne_c : (a_new == cid) = Bool.false := beq_false_of_ne hneA.symm
      have hne_e : (e.consId == cid) = Bool.false := beq_false_of_ne (hc0 ▸ hne0.symm)
      simp only [remapMergeEdge, hc0b, Bool.true_or, ↓reduceIte, hne_c, hne_e]
      exact ih
    · by_cases hc1 : e.consId = a₁
      · have hc0b : (e.consId == a₀) = Bool.false := beq_false_of_ne hc0
        have hc1b : (e.consId == a₁) = Bool.true := beq_iff_eq.mpr hc1
        have hne_c : (a_new == cid) = Bool.false := beq_false_of_ne hneA.symm
        have hne_e : (e.consId == cid) = Bool.false := beq_false_of_ne (hc1 ▸ hne1.symm)
        simp only [remapMergeEdge, hc0b, hc1b, Bool.false_or, ↓reduceIte, hne_c, hne_e]
        exact ih
      · have hc0b : (e.consId == a₀) = Bool.false := beq_false_of_ne hc0
        have hc1b : (e.consId == a₁) = Bool.false := beq_false_of_ne hc1
        simp only [remapMergeEdge, hc0b, hc1b, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        by_cases hec : (e.consId == cid) = Bool.true
        · simp only [hec, ↓reduceIte, List.map_cons]
          refine List.cons_eq_cons.mpr ⟨?_, ih⟩
          dsimp only [remapMergeExtraIn]
          split <;> rfl
        · have hecf : (e.consId == cid) = Bool.false := Bool.eq_false_iff.mpr hec
          simp only [hecf, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem edgesExtraShrOuts_remapMergeEdge_other (a_new a₀ a₁ cid : AbsId)
    (hneA : cid ≠ a_new) (hne0 : cid ≠ a₀) (hne1 : cid ≠ a₁) (edges : List (HandoffEdge GF)) :
    edgesExtraShrOuts (edges.map (remapMergeEdge a_new a₀ a₁)) cid =
      (edgesExtraShrOuts edges cid).map (fun p =>
        (if p.1 == a₀ || p.1 == a₁ then a_new else p.1, p.2)) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons]
    dsimp only [edgesExtraShrOuts] at ih ⊢
    rw [List.filter_cons, List.filter_cons]
    by_cases hp0 : e.prodId = a₀
    · have hp0b : (e.prodId == a₀) = Bool.true := beq_iff_eq.mpr hp0
      have hne_c : (a_new == cid) = Bool.false := beq_false_of_ne hneA.symm
      have hne_e : (e.prodId == cid) = Bool.false := beq_false_of_ne (hp0 ▸ hne0.symm)
      simp only [remapMergeEdge, hp0b, Bool.true_or, ↓reduceIte, hne_c, hne_e]
      exact ih
    · by_cases hp1 : e.prodId = a₁
      · have hp0b : (e.prodId == a₀) = Bool.false := beq_false_of_ne hp0
        have hp1b : (e.prodId == a₁) = Bool.true := beq_iff_eq.mpr hp1
        have hne_c : (a_new == cid) = Bool.false := beq_false_of_ne hneA.symm
        have hne_e : (e.prodId == cid) = Bool.false := beq_false_of_ne (hp1 ▸ hne1.symm)
        simp only [remapMergeEdge, hp0b, hp1b, Bool.false_or, ↓reduceIte, hne_c, hne_e]
        exact ih
      · have hp0b : (e.prodId == a₀) = Bool.false := beq_false_of_ne hp0
        have hp1b : (e.prodId == a₁) = Bool.false := beq_false_of_ne hp1
        simp only [remapMergeEdge, hp0b, hp1b, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        by_cases hec : (e.prodId == cid) = Bool.true
        · simp only [hec, ↓reduceIte, List.map_cons]; exact congrArg (_ :: ·) ih
        · have hecf : (e.prodId == cid) = Bool.false := Bool.eq_false_iff.mpr hec
          simp only [hecf, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem edgesExtraShrIns_remapMergeEdge_other (a_new a₀ a₁ cid : AbsId)
    (hneA : cid ≠ a_new) (hne0 : cid ≠ a₀) (hne1 : cid ≠ a₁) (edges : List (HandoffEdge GF)) :
    edgesExtraShrIns (edges.map (remapMergeEdge a_new a₀ a₁)) cid =
      (edgesExtraShrIns edges cid).map (fun p =>
        (if p.1 == a₀ || p.1 == a₁ then a_new else p.1, p.2)) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons]
    dsimp only [edgesExtraShrIns] at ih ⊢
    rw [List.filter_cons, List.filter_cons]
    by_cases hc0 : e.consId = a₀
    · have hc0b : (e.consId == a₀) = Bool.true := beq_iff_eq.mpr hc0
      have hne_c : (a_new == cid) = Bool.false := beq_false_of_ne hneA.symm
      have hne_e : (e.consId == cid) = Bool.false := beq_false_of_ne (hc0 ▸ hne0.symm)
      simp only [remapMergeEdge, hc0b, Bool.true_or, ↓reduceIte, hne_c, hne_e]
      exact ih
    · by_cases hc1 : e.consId = a₁
      · have hc0b : (e.consId == a₀) = Bool.false := beq_false_of_ne hc0
        have hc1b : (e.consId == a₁) = Bool.true := beq_iff_eq.mpr hc1
        have hne_c : (a_new == cid) = Bool.false := beq_false_of_ne hneA.symm
        have hne_e : (e.consId == cid) = Bool.false := beq_false_of_ne (hc1 ▸ hne1.symm)
        simp only [remapMergeEdge, hc0b, hc1b, Bool.false_or, ↓reduceIte, hne_c, hne_e]
        exact ih
      · have hc0b : (e.consId == a₀) = Bool.false := beq_false_of_ne hc0
        have hc1b : (e.consId == a₁) = Bool.false := beq_false_of_ne hc1
        simp only [remapMergeEdge, hc0b, hc1b, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        by_cases hec : (e.consId == cid) = Bool.true
        · simp only [hec, ↓reduceIte, List.map_cons]; exact congrArg (_ :: ·) ih
        · have hecf : (e.consId == cid) = Bool.false := Bool.eq_false_iff.mpr hec
          simp only [hecf, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem edgesExtraOuts_remapMergeEdge_new (a_new a₀ a₁ : AbsId)
    (hne01 : a₀ ≠ a₁)
    {edges : List (HandoffEdge GF)}
    (hneA : ∀ e ∈ edges, (e.prodId ≠ a₀ → e.prodId ≠ a₁ → e.prodId ≠ a_new) ∧
      (e.consId ≠ a₀ → e.consId ≠ a₁ → e.consId ≠ a_new))
    (hnoEdge01 : ∀ e ∈ edges, (e.prodId = a₀ ∨ e.prodId = a₁) → e.consId ≠ a₀ ∧ e.consId ≠ a₁) :
    (edgesExtraOuts (edges.map (remapMergeEdge a_new a₀ a₁)) a_new).Perm
      (edgesExtraOuts edges a₀ ++ edgesExtraOuts edges a₁) := by
  induction edges with
  | nil => simp [edgesExtraOuts]
  | cons e es ih =>
    have hna' := hneA e List.mem_cons_self
    have ih' := ih (fun x hx => hneA x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnoEdge01 x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons]
    dsimp only [edgesExtraOuts] at ih' ⊢
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases h0 : e.prodId = a₀
    · have hc01 := hnoEdge01 e List.mem_cons_self (.inl h0)
      have h0b : (e.prodId == a₀) = Bool.true := beq_iff_eq.mpr h0
      have h1b : (e.prodId == a₁) = Bool.false := beq_false_of_ne (h0 ▸ hne01)
      have hp_new : ((remapMergeEdge a_new a₀ a₁ e).prodId == a_new) = Bool.true := by
        simp [remapMergeEdge, h0b]
      have hc_new : (remapMergeEdge a_new a₀ a₁ e).consId = e.consId := by
        simp [remapMergeEdge, beq_false_of_ne hc01.1, beq_false_of_ne hc01.2]
      rw [hp_new, h0b, h1b]
      simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.cons_append, hc_new]
      exact List.Perm.cons _ ih'
    · by_cases h1 : e.prodId = a₁
      · have hc01 := hnoEdge01 e List.mem_cons_self (.inr h1)
        have h0b : (e.prodId == a₀) = Bool.false := beq_false_of_ne h0
        have h1b : (e.prodId == a₁) = Bool.true := beq_iff_eq.mpr h1
        have hp_new : ((remapMergeEdge a_new a₀ a₁ e).prodId == a_new) = Bool.true := by
          simp [remapMergeEdge, h1b]
        have hc_new : (remapMergeEdge a_new a₀ a₁ e).consId = e.consId := by
          simp [remapMergeEdge, beq_false_of_ne hc01.1, beq_false_of_ne hc01.2]
        rw [hp_new, h0b, h1b]
        simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, hc_new]
        exact (List.Perm.cons _ ih').trans List.perm_middle.symm
      · have h0b : (e.prodId == a₀) = Bool.false := beq_false_of_ne h0
        have h1b : (e.prodId == a₁) = Bool.false := beq_false_of_ne h1
        have hp_new : ((remapMergeEdge a_new a₀ a₁ e).prodId == a_new) = Bool.false := by
          simp [remapMergeEdge, h0b, h1b, beq_false_of_ne (hna'.1 h0 h1)]
        rw [hp_new, h0b, h1b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih'

private theorem edgesExtraIns_remapMergeEdge_new (a_new a₀ a₁ : AbsId)
    (hne01 : a₀ ≠ a₁)
    {edges : List (HandoffEdge GF)}
    (hneA : ∀ e ∈ edges, (e.prodId ≠ a₀ → e.prodId ≠ a₁ → e.prodId ≠ a_new) ∧
      (e.consId ≠ a₀ → e.consId ≠ a₁ → e.consId ≠ a_new))
    (hnoEdge01 : ∀ e ∈ edges, (e.consId = a₀ ∨ e.consId = a₁) → e.prodId ≠ a₀ ∧ e.prodId ≠ a₁) :
    (edgesExtraIns (edges.map (remapMergeEdge a_new a₀ a₁)) a_new).Perm
      (edgesExtraIns edges a₀ ++ edgesExtraIns edges a₁) := by
  induction edges with
  | nil => simp [edgesExtraIns]
  | cons e es ih =>
    have hna' := hneA e List.mem_cons_self
    have ih' := ih (fun x hx => hneA x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnoEdge01 x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons]
    dsimp only [edgesExtraIns] at ih' ⊢
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases h0 : e.consId = a₀
    · have hp01 := hnoEdge01 e List.mem_cons_self (.inl h0)
      have h0b : (e.consId == a₀) = Bool.true := beq_iff_eq.mpr h0
      have h1b : (e.consId == a₁) = Bool.false := beq_false_of_ne (h0 ▸ hne01)
      have hc_new : ((remapMergeEdge a_new a₀ a₁ e).consId == a_new) = Bool.true := by
        simp [remapMergeEdge, h0b]
      have hp_new : (remapMergeEdge a_new a₀ a₁ e).prodId = e.prodId := by
        simp [remapMergeEdge, beq_false_of_ne hp01.1, beq_false_of_ne hp01.2]
      rw [hc_new, h0b, h1b]
      simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.cons_append, hp_new]
      exact List.Perm.cons _ ih'
    · by_cases h1 : e.consId = a₁
      · have hp01 := hnoEdge01 e List.mem_cons_self (.inr h1)
        have h0b : (e.consId == a₀) = Bool.false := beq_false_of_ne h0
        have h1b : (e.consId == a₁) = Bool.true := beq_iff_eq.mpr h1
        have hc_new : ((remapMergeEdge a_new a₀ a₁ e).consId == a_new) = Bool.true := by
          simp [remapMergeEdge, h1b]
        have hp_new : (remapMergeEdge a_new a₀ a₁ e).prodId = e.prodId := by
          simp [remapMergeEdge, beq_false_of_ne hp01.1, beq_false_of_ne hp01.2]
        rw [hc_new, h0b, h1b]
        simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, hp_new]
        exact (List.Perm.cons _ ih').trans List.perm_middle.symm
      · have h0b : (e.consId == a₀) = Bool.false := beq_false_of_ne h0
        have h1b : (e.consId == a₁) = Bool.false := beq_false_of_ne h1
        have hc_new : ((remapMergeEdge a_new a₀ a₁ e).consId == a_new) = Bool.false := by
          simp [remapMergeEdge, h0b, h1b, beq_false_of_ne (hna'.2 h0 h1)]
        rw [hc_new, h0b, h1b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih'

private theorem edgesExtraShrOuts_remapMergeEdge_new (a_new a₀ a₁ : AbsId)
    (hne01 : a₀ ≠ a₁)
    {edges : List (HandoffEdge GF)}
    (hneA : ∀ e ∈ edges, (e.prodId ≠ a₀ → e.prodId ≠ a₁ → e.prodId ≠ a_new) ∧
      (e.consId ≠ a₀ → e.consId ≠ a₁ → e.consId ≠ a_new))
    (hnoEdge01 : ∀ e ∈ edges, (e.prodId = a₀ ∨ e.prodId = a₁) → e.consId ≠ a₀ ∧ e.consId ≠ a₁) :
    (edgesExtraShrOuts (edges.map (remapMergeEdge a_new a₀ a₁)) a_new).Perm
      (edgesExtraShrOuts edges a₀ ++ edgesExtraShrOuts edges a₁) := by
  induction edges with
  | nil => simp [edgesExtraShrOuts]
  | cons e es ih =>
    have hna' := hneA e List.mem_cons_self
    have ih' := ih (fun x hx => hneA x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnoEdge01 x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons]
    dsimp only [edgesExtraShrOuts] at ih' ⊢
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases h0 : e.prodId = a₀
    · have hc01 := hnoEdge01 e List.mem_cons_self (.inl h0)
      have h0b : (e.prodId == a₀) = Bool.true := beq_iff_eq.mpr h0
      have h1b : (e.prodId == a₁) = Bool.false := beq_false_of_ne (h0 ▸ hne01)
      have hp_new : ((remapMergeEdge a_new a₀ a₁ e).prodId == a_new) = Bool.true := by
        simp [remapMergeEdge, h0b]
      have hc_new : (remapMergeEdge a_new a₀ a₁ e).consId = e.consId := by
        simp [remapMergeEdge, beq_false_of_ne hc01.1, beq_false_of_ne hc01.2]
      rw [hp_new, h0b, h1b]
      simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.cons_append, hc_new]
      exact List.Perm.cons _ ih'
    · by_cases h1 : e.prodId = a₁
      · have hc01 := hnoEdge01 e List.mem_cons_self (.inr h1)
        have h0b : (e.prodId == a₀) = Bool.false := beq_false_of_ne h0
        have h1b : (e.prodId == a₁) = Bool.true := beq_iff_eq.mpr h1
        have hp_new : ((remapMergeEdge a_new a₀ a₁ e).prodId == a_new) = Bool.true := by
          simp [remapMergeEdge, h1b]
        have hc_new : (remapMergeEdge a_new a₀ a₁ e).consId = e.consId := by
          simp [remapMergeEdge, beq_false_of_ne hc01.1, beq_false_of_ne hc01.2]
        rw [hp_new, h0b, h1b]
        simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, hc_new]
        exact (List.Perm.cons _ ih').trans List.perm_middle.symm
      · have h0b : (e.prodId == a₀) = Bool.false := beq_false_of_ne h0
        have h1b : (e.prodId == a₁) = Bool.false := beq_false_of_ne h1
        have hp_new : ((remapMergeEdge a_new a₀ a₁ e).prodId == a_new) = Bool.false := by
          simp [remapMergeEdge, h0b, h1b, beq_false_of_ne (hna'.1 h0 h1)]
        rw [hp_new, h0b, h1b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih'

private theorem edgesExtraShrIns_remapMergeEdge_new (a_new a₀ a₁ : AbsId)
    (hne01 : a₀ ≠ a₁)
    {edges : List (HandoffEdge GF)}
    (hneA : ∀ e ∈ edges, (e.prodId ≠ a₀ → e.prodId ≠ a₁ → e.prodId ≠ a_new) ∧
      (e.consId ≠ a₀ → e.consId ≠ a₁ → e.consId ≠ a_new))
    (hnoEdge01 : ∀ e ∈ edges, (e.consId = a₀ ∨ e.consId = a₁) → e.prodId ≠ a₀ ∧ e.prodId ≠ a₁) :
    (edgesExtraShrIns (edges.map (remapMergeEdge a_new a₀ a₁)) a_new).Perm
      (edgesExtraShrIns edges a₀ ++ edgesExtraShrIns edges a₁) := by
  induction edges with
  | nil => simp [edgesExtraShrIns]
  | cons e es ih =>
    have hna' := hneA e List.mem_cons_self
    have ih' := ih (fun x hx => hneA x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnoEdge01 x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons]
    dsimp only [edgesExtraShrIns] at ih' ⊢
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases h0 : e.consId = a₀
    · have hp01 := hnoEdge01 e List.mem_cons_self (.inl h0)
      have h0b : (e.consId == a₀) = Bool.true := beq_iff_eq.mpr h0
      have h1b : (e.consId == a₁) = Bool.false := beq_false_of_ne (h0 ▸ hne01)
      have hc_new : ((remapMergeEdge a_new a₀ a₁ e).consId == a_new) = Bool.true := by
        simp [remapMergeEdge, h0b]
      have hp_new : (remapMergeEdge a_new a₀ a₁ e).prodId = e.prodId := by
        simp [remapMergeEdge, beq_false_of_ne hp01.1, beq_false_of_ne hp01.2]
      rw [hc_new, h0b, h1b]
      simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.cons_append, hp_new]
      exact List.Perm.cons _ ih'
    · by_cases h1 : e.consId = a₁
      · have hp01 := hnoEdge01 e List.mem_cons_self (.inr h1)
        have h0b : (e.consId == a₀) = Bool.false := beq_false_of_ne h0
        have h1b : (e.consId == a₁) = Bool.true := beq_iff_eq.mpr h1
        have hc_new : ((remapMergeEdge a_new a₀ a₁ e).consId == a_new) = Bool.true := by
          simp [remapMergeEdge, h1b]
        have hp_new : (remapMergeEdge a_new a₀ a₁ e).prodId = e.prodId := by
          simp [remapMergeEdge, beq_false_of_ne hp01.1, beq_false_of_ne hp01.2]
        rw [hc_new, h0b, h1b]
        simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, hp_new]
        exact (List.Perm.cons _ ih').trans List.perm_middle.symm
      · have h0b : (e.consId == a₀) = Bool.false := beq_false_of_ne h0
        have h1b : (e.consId == a₁) = Bool.false := beq_false_of_ne h1
        have hc_new : ((remapMergeEdge a_new a₀ a₁ e).consId == a_new) = Bool.false := by
          simp [remapMergeEdge, h0b, h1b, beq_false_of_ne (hna'.2 h0 h1)]
        rw [hc_new, h0b, h1b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih'

private theorem ownAbsEntryNested_extract_getBack {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ∗
      ⌜(ρ.getBack A.absId).isSome = Bool.true⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  dsimp only [OwnAbsEntryNested]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld, ⟨%hback, _⟩, _⟩
    ipureintro; simp [hback]
  · iintro ⟨_, %v_back, %hback, _⟩
    ipureintro; simp [hback]

private theorem MergeAbs.containsBorrowShrRes_left_or_right_of_no_loanShr {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (hnls₀ : A₀.containsLoanShr ℓ = Bool.false) :
    A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.true := by
  intro h1
  cases hA : A.containsBorrowShrRes ℓ
  · have := MergeAbs.containsBorrowShrRes_cancel_imp_loanShr hm h1 hA
    rw [hnls₀] at this; cases this
  · rfl

private theorem MergeAbs.containsBorrowMut_left_or_right {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (hnlm₀ : A₀.containsLoanMut ℓ = Bool.false) :
    (A₀.containsBorrowMut ℓ = Bool.true ∨ A₁.containsBorrowMut ℓ = Bool.true) →
    A.containsBorrowMut ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    intro h
    simp only [LLBCSharp.RegionAbs.containsBorrowMut, List.any_append, Bool.or_eq_true]
    exact h
  | @mutCancel A₀' A₁' A' ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    intro h
    have hne : ℓ ≠ ℓ_c := fun heq => by
      subst heq; rw [Bool.eq_false_iff] at hnlm₀; apply hnlm₀
      simp [LLBCSharp.RegionAbs.containsLoanMut, hvals₀, LLBCSharp.Val.containsLoanMut]
    have hnlm₀' : ({ A₀' with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ = Bool.false := by
      rw [Bool.eq_false_iff]; intro h'; rw [Bool.eq_false_iff] at hnlm₀; apply hnlm₀
      simp only [LLBCSharp.RegionAbs.containsLoanMut, hvals₀, List.any_append, List.any_cons,
        List.any_nil, LLBCSharp.Val.containsLoanMut, Bool.or_false] at h' ⊢
      simp only [Bool.or_eq_true] at h'
      rcases h' with hp | hs
      · simp [hp]
      · simp [hs]
    apply ih hnlm₀'
    rcases h with h0 | h1
    · left; simpa only [LLBCSharp.RegionAbs.containsBorrowMut, hvals₀, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.Val.containsBorrowMut, Bool.or_false] using h0
    · right; simpa only [LLBCSharp.RegionAbs.containsBorrowMut, hvals₁, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.Val.containsBorrowMut, beq_false_of_ne hne,
        Bool.or_false, Bool.false_or] using h1
  | @sharedCancel A₀' A₁' A' ℓ_c τ v pre₁ suf₁ _ hvals₁ _ ih =>
    intro h; apply ih hnlm₀
    rcases h with h0 | h1
    · exact .inl h0
    · right; simpa only [LLBCSharp.RegionAbs.containsBorrowMut, hvals₁, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.Val.containsBorrowMut, Bool.or_false] using h1
  | projCancel _ _ _ _ _ ih => exact ih hnlm₀

private theorem absIds_rewriteWaitsOnAll (Ω : LLBCSharp.State) (a_new a_old : AbsId) :
    (Ω.rewriteWaitsOnAll a_new a_old).abs.map LLBCSharp.RegionAbs.absId =
      Ω.abs.map LLBCSharp.RegionAbs.absId := by
  simp only [LLBCSharp.State.rewriteWaitsOnAll, List.map_map]
  rfl

private theorem remapWaitingBacksCore_getBack_eq_of_fresh {E : LeanDev.ITree.Effect}
    (a_new a₀ a₁ : AbsId) (edgeTys : AbsId → AbsId → List DataTy) (id : AbsId) :
    ∀ (absList : List RegionAbs) (ρ : SemEnv E),
      (∀ B ∈ absList, B.absId ≠ a₀ → B.absId ≠ a₁ → B.absId ≠ id) →
      (remapWaitingBacksCore a_new a₀ a₁ edgeTys absList ρ).getBack id = ρ.getBack id
  | [], _, _ => rfl
  | C :: rest, ρ, hfresh => by
    dsimp only [remapWaitingBacksCore]
    rw [remapWaitingBacksCore_getBack_eq_of_fresh a_new a₀ a₁ edgeTys id rest _
      (fun B hB => hfresh B (List.mem_cons_of_mem _ hB))]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      have hne : C.absId ≠ id := hfresh C List.mem_cons_self hcond.1.1 hcond.1.2
      cases hgb : ρ.getBack C.absId with
      | none => rfl
      | some _ => simp [SemEnv.getBack_setBack, hne.symm]
    · rfl

private theorem findAbs?_eq_some_of_mem_nodup' {Ω : State}
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) {B : RegionAbs} (hB : B ∈ Ω.abs) :
    Ω.findAbs? B.absId = some B := by
  dsimp only [LLBCSharp.State.findAbs?]
  have go : ∀ (xs : List RegionAbs),
      (xs.map RegionAbs.absId).Nodup → B ∈ xs →
      xs.find? (fun A => A.absId == B.absId) = some B := by
    intro xs hndx hBx
    induction xs with
    | nil => cases hBx
    | cons C rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hndx hBx
      rcases hBx with rfl | hB'
      · simp [List.find?]
      · have hne : C.absId ≠ B.absId := fun h => hndx.1 (h ▸ List.mem_map_of_mem hB')
        simp [List.find?, beq_false_of_ne hne, ih hndx.2 hB']
  exact go Ω.abs hnd hB

private theorem allInSlotData_congr_waits {et₀ et₁ : AbsId → AbsId → List DataTy} {B : RegionAbs}
    (h : ∀ w ∈ B.waitsOn, et₀ w B.absId = et₁ w B.absId) :
    B.allInSlotData et₀ = B.allInSlotData et₁ := by
  simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData, List.flatMap]
  congr 2; exact List.map_congr_left fun w hw => by rw [h w hw]

private theorem edgeChildTysOf_eq_of_mem {Ω : State} {et : AbsId → AbsId → List DataTy}
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (het : ∀ B ∈ Ω.abs, ∀ cid, et B.absId cid = B.edgeOutTysFor cid)
    {B : RegionAbs} (hB : B ∈ Ω.abs) (cid : AbsId) :
    Ω.edgeChildTysOf B.absId cid = et B.absId cid := by
  dsimp only [LLBCSharp.State.edgeChildTysOf]
  rw [findAbs?_eq_some_of_mem_nodup' hnd hB, het B hB cid]

private theorem remapWaitingBacks_congr_core {E : LeanDev.ITree.Effect}
    {Ω_l : State} {a_new a₀ a₁ : AbsId} {et_ctx : AbsId → AbsId → List DataTy}
    (hne : a₀ ≠ a₁)
    (hnd : (Ω_l.abs.map RegionAbs.absId).Nodup)
    (hwf_wo : Ω_l.WaitsOnWF)
    (het : ∀ B ∈ Ω_l.abs, ∀ cid, et_ctx B.absId cid = B.edgeOutTysFor cid)
    (hfresh : ∀ B ∈ Ω_l.abs, B.absId ≠ a₀ → B.absId ≠ a₁ → B.absId ≠ a_new)
    (hnotA : ∀ B ∈ Ω_l.abs, ∀ w ∈ B.waitsOn, w ≠ a₀ → w ≠ a₁ → w ≠ a_new)
    {A₀ A₁ : RegionAbs} (hmem₀ : A₀ ∈ Ω_l.abs) (hmem₁ : A₁ ∈ Ω_l.abs)
    (hA₀_id : A₀.absId = a₀) (hA₁_id : A₁.absId = a₁) :
    ∀ (xs : List RegionAbs) (ρ : SemEnv E),
      (∀ C ∈ xs, C ∈ Ω_l.abs) →
      LLBCSharp.remapWaitingBacks a_new a₀ a₁ Ω_l.edgeChildTysOf xs ρ =
        remapWaitingBacksCore a_new a₀ a₁ et_ctx xs ρ := by
  have het0 : ∀ cid, Ω_l.edgeChildTysOf a₀ cid = et_ctx a₀ cid := fun cid =>
    hA₀_id ▸ edgeChildTysOf_eq_of_mem hnd het hmem₀ cid
  have het1 : ∀ cid, Ω_l.edgeChildTysOf a₁ cid = et_ctx a₁ cid := fun cid =>
    hA₁_id ▸ edgeChildTysOf_eq_of_mem hnd het hmem₁ cid
  intro xs
  induction xs with
  | nil => intro _ _; rfl
  | cons C rest ih =>
    intro ρ hxs
    have hC := hxs C List.mem_cons_self
    dsimp only [LLBCSharp.remapWaitingBacks, remapWaitingBacksCore]
    have hρ_eq :
        (if (C.absId != a₀ && C.absId != a₁ && (C.waitsOn.contains a₀ || C.waitsOn.contains a₁)) = true then
          match ρ.getBack C.absId with
          | some backC => ρ.setBack C.absId (remapMergedChildOutBack a_new a₀ a₁
              (C.allInSlotData Ω_l.edgeChildTysOf)
              (((C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).allInSlotData
                (fun pid cid =>
                  if pid == a_new then Ω_l.edgeChildTysOf a₀ cid ++ Ω_l.edgeChildTysOf a₁ cid
                  else if cid == a_new then Ω_l.edgeChildTysOf pid a₀ ++ Ω_l.edgeChildTysOf pid a₁
                  else Ω_l.edgeChildTysOf pid cid))
              backC)
          | none => ρ
        else ρ) =
        (if (C.absId != a₀ && C.absId != a₁ && (C.waitsOn.contains a₀ || C.waitsOn.contains a₁)) = true then
          match ρ.getBack C.absId with
          | some backC => ρ.setBack C.absId (remapMergedChildOutBackCore a_new a₀ a₁
              (C.allInSlotData et_ctx)
              (((C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).allInSlotData
                (fun pid cid =>
                  if pid == a_new then et_ctx a₀ cid ++ et_ctx a₁ cid
                  else if cid == a_new then et_ctx pid a₀ ++ et_ctx pid a₁
                  else et_ctx pid cid))
              backC)
          | none => ρ
        else ρ) := by
      by_cases hcond : (C.absId != a₀ && C.absId != a₁ && (C.waitsOn.contains a₀ || C.waitsOn.contains a₁)) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        have hCA : C.absId ≠ a_new := hfresh C hC hcond.1.1 hcond.1.2
        have hall_C : C.allInSlotData Ω_l.edgeChildTysOf = C.allInSlotData et_ctx :=
          allInSlotData_congr_waits fun w hw => by
            obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist C hC w hw
            exact edgeChildTysOf_eq_of_mem hnd het hT C.absId
        have hall_Ca : ((C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).allInSlotData
              (fun pid cid =>
                if pid == a_new then Ω_l.edgeChildTysOf a₀ cid ++ Ω_l.edgeChildTysOf a₁ cid
                else if cid == a_new then Ω_l.edgeChildTysOf pid a₀ ++ Ω_l.edgeChildTysOf pid a₁
                else Ω_l.edgeChildTysOf pid cid) =
            ((C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).allInSlotData
              (fun pid cid =>
                if pid == a_new then et_ctx a₀ cid ++ et_ctx a₁ cid
                else if cid == a_new then et_ctx pid a₀ ++ et_ctx pid a₁
                else et_ctx pid cid) :=
          allInSlotData_congr_waits fun w' hw' => by
            simp only [LLBCSharp.RegionAbs.rewriteWaitsOn, List.mem_map] at hw'
            obtain ⟨w₁, ⟨w, hw, rfl⟩, rfl⟩ := hw'
            have hC_id : ((C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).absId = C.absId := rfl
            rw [hC_id]
            by_cases h0 : w = a₀
            · simp only [h0, beq_self_eq_true, ↓reduceIte]
              split
              · simp [het0, het1]
              · simp [het0, het1]
            · by_cases h1 : w = a₁
              · simp only [h1, beq_false_of_ne hne.symm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                simp [het0, het1]
              · have hneA := hnotA C hC w hw h0 h1
                simp only [beq_false_of_ne h0, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte,
                  beq_false_of_ne hneA, beq_false_of_ne hCA]
                obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist C hC w hw
                exact edgeChildTysOf_eq_of_mem hnd het hT C.absId
        rw [hall_C, hall_Ca]; rfl
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact Eq.trans
      (congrArg (LLBCSharp.remapWaitingBacks a_new a₀ a₁ Ω_l.edgeChildTysOf rest) hρ_eq)
      (ih _ (fun B hB => hxs B (List.mem_cons_of_mem _ hB)))

private theorem synthesizeMergeAbsWaitsITree_eq_mergeAbsBackCore
    {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l : State} {A₀ A₁ A : RegionAbs} {et_ctx : AbsId → AbsId → List DataTy}
    {k : ContITree E R} {ρ : SemEnv E} {vb₀ vb₁ : BackClosure E}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A)
    (hne : A₀.absId ≠ A₁.absId)
    (hnd : (Ω_l.abs.map RegionAbs.absId).Nodup)
    (hwf_wo : Ω_l.WaitsOnWF)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hnotA₀ : A.absId ∉ A₀.waitsOn) (hnotA₁ : A.absId ∉ A₁.waitsOn)
    (hfresh : ∀ B ∈ Ω_l.abs, B.absId ≠ A₀.absId → B.absId ≠ A₁.absId → B.absId ≠ A.absId)
    (hnotA : ∀ B ∈ Ω_l.abs, ∀ w ∈ B.waitsOn, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A.absId)
    (het : ∀ B ∈ Ω_l.abs, ∀ cid, et_ctx B.absId cid = B.edgeOutTysFor cid)
    (h0 : ρ.getBack A₀.absId = some vb₀) (h1 : ρ.getBack A₁.absId = some vb₁) :
    LLBCSharp.synthesizeMergeAbsWaitsITree Ω_l A₀ A₁ A k ρ =
      k (remapWaitingBacksCore A.absId A₀.absId A₁.absId
        et_ctx Ω_l.abs (ρ.setBack A.absId (mergeAbsBackCore A₀ A₁ A et_ctx vb₀ vb₁))) := by
  have hmem₀ := List.mem_of_find?_eq_some hA₀
  have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hall₀ : A₀.allInSlotData Ω_l.edgeChildTysOf = A₀.allInSlotData et_ctx :=
    allInSlotData_congr_waits fun w hw => by
      obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₀ hmem₀ w hw
      exact edgeChildTysOf_eq_of_mem hnd het hT A₀.absId
  have hall₁ : A₁.allInSlotData Ω_l.edgeChildTysOf = A₁.allInSlotData et_ctx :=
    allInSlotData_congr_waits fun w hw => by
      obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₁ hmem₁ w hw
      exact edgeChildTysOf_eq_of_mem hnd het hT A₁.absId
  have hallA : A.allInSlotData
        (fun pid cid =>
          if pid == A.absId then A₀.edgeOutTysFor cid ++ A₁.edgeOutTysFor cid
          else if cid == A.absId then Ω_l.edgeChildTysOf pid A₀.absId ++ Ω_l.edgeChildTysOf pid A₁.absId
          else Ω_l.edgeChildTysOf pid cid) =
      A.allInSlotData
        (fun pid cid =>
          if pid == A.absId then et_ctx A₀.absId cid ++ et_ctx A₁.absId cid
          else if cid == A.absId then et_ctx pid A₀.absId ++ et_ctx pid A₁.absId
          else et_ctx pid cid) :=
    allInSlotData_congr_waits fun w hw => by
      obtain ⟨hw_mem, _, _, _⟩ := hm.waitsOn_subset hw
      rcases hw_mem with hw0 | hw1
      · have hneA : w ≠ A.absId := fun he => hnotA₀ (he ▸ hw0)
        simp only [beq_false_of_ne hneA, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₀ hmem₀ w hw0
        rw [edgeChildTysOf_eq_of_mem hnd het hT A₀.absId,
          edgeChildTysOf_eq_of_mem hnd het hT A₁.absId]
      · have hneA : w ≠ A.absId := fun he => hnotA₁ (he ▸ hw1)
        simp only [beq_false_of_ne hneA, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₁ hmem₁ w hw1
        rw [edgeChildTysOf_eq_of_mem hnd het hT A₀.absId,
          edgeChildTysOf_eq_of_mem hnd het hT A₁.absId]
  dsimp only [LLBCSharp.synthesizeMergeAbsWaitsITree]
  rw [h1, h0]
  dsimp only
  let edgeTys := Ω_l.edgeChildTysOf
  let edgeTys' : AbsId → AbsId → List DataTy := fun pid cid =>
    if pid == A.absId then A₀.edgeOutTysFor cid ++ A₁.edgeOutTysFor cid
    else if cid == A.absId then edgeTys pid A₀.absId ++ edgeTys pid A₁.absId
    else edgeTys pid cid
  let remapCons (c_old : AbsId) : LLBCSharp.SlotKey → LLBCSharp.SlotKey
    | .childOut p c idx => if c == c_old then .childOut p A.absId idx else .childOut p c idx
    | k => k
  have hback_eq :
      (fun allIns : List DataVal =>
        let inTable := (A.allInSlotData edgeTys').zip allIns
        let argsFor₁ := (A₁.allInSlotData edgeTys).map
          (fun (k, τ) => lookupSlotDataVal inTable (remapCons A₁.absId k, τ))
        LeanDev.ITree.ITree.bind (vb₁ argsFor₁) fun allOuts₁ =>
          let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
          let childVals₁ := allOuts₁.drop A₁.allOutSlotData.length
          let outTable₁ := A₁.allOutSlotData.zip outVals₁
          let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
          let argsFor₀ := (A₀.allInSlotData edgeTys).map
            (fun (k, τ) =>
              lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ inTable)
                (remapCons A₀.absId k, τ))
          LeanDev.ITree.ITree.bind (vb₀ argsFor₀) fun allOuts₀ =>
            let outVals₀ := allOuts₀.take A₀.allOutSlotData.length
            let childVals₀ := allOuts₀.drop A₀.allOutSlotData.length
            let outTable₀ := A₀.allOutSlotData.zip outVals₀
            let mergedOutVals := A.allOutSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
            .ret (mergedOutVals ++ childVals₀ ++ childVals₁)) =
      mergeAbsBackCore A₀ A₁ A et_ctx vb₀ vb₁ := by
    funext allIns
    dsimp only [mergeAbsBackCore, edgeTys, edgeTys', remapCons]
    rw [hallA, hall₁, hall₀]
    rfl
  exact (congrArg (fun b => k (LLBCSharp.remapWaitingBacks A.absId A₀.absId A₁.absId
    Ω_l.edgeChildTysOf Ω_l.abs (ρ.setBack A.absId b))) hback_eq).trans
    (congrArg k (remapWaitingBacks_congr_core hne hnd hwf_wo het hfresh hnotA hmem₀ hmem₁ rfl rfl
      Ω_l.abs _ fun _ h => h))

private theorem list_sum_add_of_nodup {α : Type _} (f : α → Nat) {xs : List α} {a b : α}
    (hnd : xs.Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    f a + f b ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.nodup_cons, List.mem_cons, List.map_cons, List.sum_cons] at hnd ha hb ⊢
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · have := mem_le_sum (f := f) hb; omega
    · have := mem_le_sum (f := f) ha; omega
    · have := ih hnd.2 ha hb; omega

private theorem list_nodup_append_disj_key {α β : Type _} (key : α → β) {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ p ∈ xs, ∀ q ∈ ys, key p ≠ key q) :
    (xs ++ ys).Nodup :=
  List.nodup_append.mpr ⟨hx, hy, fun p hp q hq heq => hdisj p hp q hq (congrArg key heq)⟩

private theorem MergeAbs.proj_sub_perm {A₀ A₁ A : RegionAbs} (hm : LLBCSharp.MergeAbs A₀ A₁ A) :
    (∃ d₀ u₀ d₁ u₁,
      A₀.projLoansData.Perm (d₀ ++ u₀) ∧ A₁.projLoansData.Perm (d₁ ++ u₁) ∧
      A.projLoansData.Perm (u₀ ++ u₁)) ∧
    (∃ d₀ u₀ d₁ u₁,
      A₀.projBorrowsData.Perm (d₀ ++ u₀) ∧ A₁.projBorrowsData.Perm (d₁ ++ u₁) ∧
      A.projBorrowsData.Perm (u₀ ++ u₁)) := by
  induction hm with
  | union A₀' A₁' _ _ =>
    exact ⟨⟨[], A₀'.projLoansData, [], A₁'.projLoansData, .refl _, .refl _,
        by simp [LLBCSharp.RegionAbs.projLoansData]⟩,
      ⟨[], A₀'.projBorrowsData, [], A₁'.projBorrowsData, .refl _, .refl _,
        by simp [LLBCSharp.RegionAbs.projBorrowsData]⟩⟩
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih
  | @projCancel A₀' A₁' A' σ τ₀ τ₁ R₀ R₁ pre₀ suf₀ pre₁ suf₁ hprojs₀ hprojs₁ _ _ _ ih =>
    obtain ⟨⟨dl0, ul0, dl1, ul1, hpl0, hpl1, hplA⟩, ⟨db0, ub0, db1, ub1, hpb0, hpb1, hpbA⟩⟩ := ih
    refine ⟨?_, ?_⟩
    · have h0 : A₀'.projLoansData.Perm
          ((LLBCSharp.AbsProj.projLoans σ τ₀ R₀).projLoansSlotData?.toList ++
            ({ A₀' with projs := pre₀ ++ suf₀ } : RegionAbs).projLoansData) := by
        simp only [LLBCSharp.RegionAbs.projLoansData, hprojs₀, List.filterMap_append,
          List.filterMap_cons]
        cases h : LLBCSharp.AbsProj.projLoansSlotData? (.projLoans σ τ₀ R₀) with
        | none => simp
        | some s =>
          simp only [Option.toList_some, List.singleton_append, List.append_assoc]
          exact List.perm_middle
      have h_none0 : LLBCSharp.AbsProj.projLoansSlotData? (.projBorrows σ τ₁ R₁) = none := rfl
      have h1 : A₁'.projLoansData = ({ A₁' with projs := pre₁ ++ suf₁ } : RegionAbs).projLoansData := by
        simp [LLBCSharp.RegionAbs.projLoansData, hprojs₁, h_none0]
      refine ⟨(LLBCSharp.AbsProj.projLoans σ τ₀ R₀).projLoansSlotData?.toList ++ dl0, ul0, dl1, ul1,
        ?_, h1 ▸ hpl1, hplA⟩
      rw [List.append_assoc]
      exact h0.trans (hpl0.append_left _)
    · have h_none1 : LLBCSharp.AbsProj.projBorrowsSlotData? (.projLoans σ τ₀ R₀) = none := rfl
      have h0 : A₀'.projBorrowsData = ({ A₀' with projs := pre₀ ++ suf₀ } : RegionAbs).projBorrowsData := by
        simp [LLBCSharp.RegionAbs.projBorrowsData, hprojs₀, h_none1]
      have h1 : A₁'.projBorrowsData.Perm
          ((LLBCSharp.AbsProj.projBorrows σ τ₁ R₁).projBorrowsSlotData?.toList ++
            ({ A₁' with projs := pre₁ ++ suf₁ } : RegionAbs).projBorrowsData) := by
        simp only [LLBCSharp.RegionAbs.projBorrowsData, hprojs₁, List.filterMap_append,
          List.filterMap_cons]
        cases h : LLBCSharp.AbsProj.projBorrowsSlotData? (.projBorrows σ τ₁ R₁) with
        | none => simp
        | some s =>
          simp only [Option.toList_some, List.singleton_append, List.append_assoc]
          exact List.perm_middle
      refine ⟨db0, ub0, (LLBCSharp.AbsProj.projBorrows σ τ₁ R₁).projBorrowsSlotData?.toList ++ db1, ub1,
        h0 ▸ hpb0, ?_, hpbA⟩
      rw [List.append_assoc]
      exact h1.trans (hpb1.append_left _)

private theorem val_activeLoansMutData_eq (v : LLBCSharp.Val) :
    v.activeLoansMutData = (activeLoanMutTys v).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  induction v <;> simp [LLBCSharp.Val.activeLoansMutData, activeLoanMutTys, *]

private theorem val_activeBorrowsMutData_eq (v : LLBCSharp.Val) :
    v.activeBorrowsMutData = (activeBorrowMutTys v).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  induction v <;> simp [LLBCSharp.Val.activeBorrowsMutData, activeBorrowMutTys, *]

private theorem mergeAbs_inSlotData_nodup {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A)
    (hnd₀ : A₀.inSlotData.Nodup) (hnd₁ : A₁.inSlotData.Nodup)
    (hdlm : ∀ p ∈ regionAbsLoanMutTys A₀, ∀ q ∈ regionAbsLoanMutTys A₁, p.1 ≠ q.1)
    (hdisjPL : ∀ p ∈ A₀.projLoansData, ∀ q ∈ A₁.projLoansData, p.1 ≠ q.1) :
    A.inSlotData.Nodup := by
  let f : LLBCSharp.Loan × LLBCSharp.Ty → LLBCSharp.SlotKey × DataTy :=
    fun (ℓ, τ) => (.loan ℓ, LLBCSharp.eraseTyData τ)
  have hlm_eq : ∀ X : RegionAbs,
      X.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) =
        (regionAbsLoanMutTys X).map f := fun X => by
    simp only [LLBCSharp.RegionAbs.loansMutData, regionAbsLoanMutTys, List.map_flatMap]
    congr 1; funext v; rw [val_activeLoansMutData_eq, List.map_map]; rfl
  obtain ⟨hnd_lm0, hnd_pl0, _⟩ := List.nodup_append.mp hnd₀
  obtain ⟨hnd_lm1, hnd_pl1, _⟩ := List.nodup_append.mp hnd₁
  rw [hlm_eq] at hnd_lm0 hnd_lm1
  obtain ⟨_, lm₀_rem, _, _, hp_l0, _, hp_lA⟩ := MergeAbs.slot_decomp hm
  have hnd_lmA : (A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).Nodup := by
    rw [hlm_eq]
    refine (hp_lA.map f).nodup_iff.mpr ?_
    rw [List.map_append]
    have hnd_rem : (lm₀_rem.map f).Nodup :=
      (List.nodup_append.mp (by rw [← List.map_append]; exact (hp_l0.map f).nodup_iff.mp hnd_lm0)).1
    refine List.nodup_append.mpr ⟨hnd_rem, hnd_lm1, fun p hp q hq heq => ?_⟩
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have hp0 : p' ∈ regionAbsLoanMutTys A₀ := hp_l0.symm.subset (List.mem_append_left _ hp')
    have hne := hdlm p' hp0 q' hq'
    dsimp only [f] at heq
    exact hne (by injection (congrArg Prod.fst heq))
  obtain ⟨⟨d0, u0, d1, u1, hpu0, hpu1, hpuA⟩, _⟩ := MergeAbs.proj_sub_perm hm
  have hnd_plA : A.projLoansData.Nodup := by
    refine hpuA.nodup_iff.mpr ?_
    have h0 := (List.nodup_append.mp (hpu0.nodup_iff.mp hnd_pl0)).2.1
    have h1 := (List.nodup_append.mp (hpu1.nodup_iff.mp hnd_pl1)).2.1
    refine List.nodup_append.mpr ⟨h0, h1, fun p hp q hq heq => ?_⟩
    exact hdisjPL p (hpu0.symm.subset (List.mem_append_right _ hp))
      q (hpu1.symm.subset (List.mem_append_right _ hq)) (congrArg Prod.fst heq)
  refine List.nodup_append.mpr ⟨hnd_lmA, hnd_plA, fun p hp q hq heq => ?_⟩
  obtain ⟨⟨ℓ, τ⟩, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hq
  cases r <;> simp [LLBCSharp.AbsProj.projLoansSlotData?] at hr
  rcases hr with ⟨_, _, rfl⟩
  cases heq

private theorem mergeAbs_outSlotData_nodup {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A)
    (hnd₀ : A₀.outSlotData.Nodup) (hnd₁ : A₁.outSlotData.Nodup)
    (hdbm : ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1)
    (hdisjPB : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1) :
    A.outSlotData.Nodup := by
  let f : LLBCSharp.Loan × LLBCSharp.Ty → LLBCSharp.SlotKey × DataTy :=
    fun (ℓ, τ) => (.loan ℓ, LLBCSharp.eraseTyData τ)
  have hbm_eq : ∀ X : RegionAbs,
      X.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) =
        (regionAbsBorrowMutTys X).map f := fun X => by
    simp only [LLBCSharp.RegionAbs.borrowsMutData, regionAbsBorrowMutTys, List.map_flatMap]
    congr 1; funext v; rw [val_activeBorrowsMutData_eq, List.map_map]; rfl
  obtain ⟨hnd_bm0, hnd_pb0, _⟩ := List.nodup_append.mp hnd₀
  obtain ⟨hnd_bm1, hnd_pb1, _⟩ := List.nodup_append.mp hnd₁
  rw [hbm_eq] at hnd_bm0 hnd_bm1
  obtain ⟨bm₁_rem, _, _, hp_b1, _, hp_bA, _⟩ := MergeAbs.slot_decomp hm
  have hnd_bmA : (A.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).Nodup := by
    rw [hbm_eq]
    refine (hp_bA.map f).nodup_iff.mpr ?_
    rw [List.map_append]
    have hnd_rem : (bm₁_rem.map f).Nodup :=
      (List.nodup_append.mp (by rw [← List.map_append]; exact (hp_b1.map f).nodup_iff.mp hnd_bm1)).1
    refine List.nodup_append.mpr ⟨hnd_bm0, hnd_rem, fun p hp q hq heq => ?_⟩
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have hq1 : q' ∈ regionAbsBorrowMutTys A₁ := hp_b1.symm.subset (List.mem_append_left _ hq')
    have hne := hdbm p' hp' q' hq1
    dsimp only [f] at heq
    exact hne (by injection (congrArg Prod.fst heq))
  obtain ⟨_, ⟨d0, u0, d1, u1, hpu0, hpu1, hpuA⟩⟩ := MergeAbs.proj_sub_perm hm
  have hnd_pbA : A.projBorrowsData.Nodup := by
    refine hpuA.nodup_iff.mpr ?_
    have h0 := (List.nodup_append.mp (hpu0.nodup_iff.mp hnd_pb0)).2.1
    have h1 := (List.nodup_append.mp (hpu1.nodup_iff.mp hnd_pb1)).2.1
    refine List.nodup_append.mpr ⟨h0, h1, fun p hp q hq heq => ?_⟩
    exact hdisjPB p (hpu0.symm.subset (List.mem_append_right _ hp))
      q (hpu1.symm.subset (List.mem_append_right _ hq)) (congrArg Prod.fst heq)
  refine List.nodup_append.mpr ⟨hnd_bmA, hnd_pbA, fun p hp q hq heq => ?_⟩
  obtain ⟨⟨ℓ, τ⟩, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hq
  cases r <;> simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr
  rcases hr with ⟨_, _, rfl⟩
  cases heq

private theorem allInSlotData_nodup_of (edgeChildTys : AbsId → AbsId → List DataTy) {A : RegionAbs}
    (h_in : A.inSlotData.Nodup) (h_ppl : A.pendingProjLoansData.Nodup) (h_w : A.waitsOn.Nodup) :
    (A.allInSlotData edgeChildTys).Nodup := by
  dsimp only [LLBCSharp.RegionAbs.allInSlotData]
  exact List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨h_in, h_ppl, fun p hp1 q hp2 heq =>
        pendingProjLoansData_not_inSlotData A (heq ▸ hp2) hp1⟩,
      nodup_childOutSlotData edgeChildTys A.absId h_w,
      fun p hp1 q hp2 heq => childOutSlotData_not_pre edgeChildTys A (heq ▸ hp2) hp1⟩

private theorem allOutSlotData_nodup_of {A : RegionAbs}
    (h_out : A.outSlotData.Nodup) (h_ppb : A.pendingProjBorrowsData.Nodup) :
    A.allOutSlotData.Nodup := by
  refine List.nodup_append.mpr ⟨h_out, h_ppb, fun p hp q hq heq => ?_⟩
  subst heq
  obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hq
  cases r <;> simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr
  rcases hr with ⟨_, _, rfl⟩
  rcases List.mem_append.mp hp with hp_bm | hp_pb
  · obtain ⟨⟨_, _⟩, _, h1⟩ := List.mem_map.mp hp_bm; cases h1
  · obtain ⟨r', _, hr'⟩ := List.mem_filterMap.mp hp_pb
    cases r' <;> simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr'

private theorem mergeAbs_containsBorrowShrRes_left {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan} :
    A₀.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    intro h0; simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_true]
    exact .inl h0
  | @mutCancel A₀' A₁' A' _ _ pre₀ suf₀ _ _ hvals₀ _ _ ih =>
    intro h0; apply ih
    simpa only [LLBCSharp.RegionAbs.containsBorrowShrRes, hvals₀, List.any_append, List.any_cons,
      List.any_nil, LLBCSharp.Val.containsBorrowShrRes, Bool.or_false] using h0
  | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih => exact ih

private theorem findSome?_rewriteWaitsOnAll (xs : List RegionAbs) (a_new a_old : AbsId)
    (ℓ : LLBCSharp.Loan) :
    (xs.map (·.rewriteWaitsOn a_new a_old)).findSome?
        (fun B => B.vals.findSome? (LLBCSharp.Val.findSharedLoan? ℓ)) =
      xs.findSome? (fun B => B.vals.findSome? (LLBCSharp.Val.findSharedLoan? ℓ)) := by
  induction xs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, List.findSome?_cons]
    have hB : (B.rewriteWaitsOn a_new a_old).vals = B.vals := rfl
    rw [hB]; cases B.vals.findSome? (LLBCSharp.Val.findSharedLoan? ℓ) <;> simp [ih]

private theorem mergeAbs_containsProjsLoan_of {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan} :
    (A₀.containsProjsLoan ℓ = Bool.true ∨ A₁.containsProjsLoan ℓ = Bool.true) →
    A.containsProjsLoan ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    intro h; simp only [LLBCSharp.RegionAbs.containsProjsLoan, List.any_append, Bool.or_eq_true]
    exact h
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih
  | projCancel hp₀ hp₁ _ _ hm' ih =>
    intro h; apply ih
    rcases h with h0 | h1
    · left; simpa only [LLBCSharp.RegionAbs.containsProjsLoan, hp₀, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.AbsProj.containsLoan, Bool.or_false] using h0
    · right; simpa only [LLBCSharp.RegionAbs.containsProjsLoan, hp₁, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.AbsProj.containsLoan, Bool.or_false] using h1

private theorem abs_disj_loansMut_of_unique {Ω : LLBCSharp.State}
    (hulm : Ω.UniqueLoanMut) (hnd : (Ω.abs.map LLBCSharp.RegionAbs.absId).Nodup)
    {A₀ A₁ : RegionAbs} (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ∀ p ∈ regionAbsLoanMutTys A₀, ∀ q ∈ regionAbsLoanMutTys A₁, p.1 ≠ q.1 := by
  rintro ⟨ℓ, τ₀⟩ hp ⟨ℓ', τ₁⟩ hq heq; simp only at heq; subst heq
  have hcv : ∀ v : LLBCSharp.Val, ((activeLoanMutTys v).map Prod.fst).count ℓ = v.countLoanMut ℓ := fun v => by
    induction v <;> simp_all [activeLoanMutTys, LLBCSharp.Val.countLoanMut, List.count_append]
    · split <;> simp_all [eq_comm]
  have hvs : ∀ vs : List LLBCSharp.Val, ((vs.flatMap activeLoanMutTys).map Prod.fst).count ℓ =
      (vs.map (fun v => v.countLoanMut ℓ)).sum := fun vs => by
    induction vs with | nil => simp | cons v vs ih => simp [List.map_append, List.count_append, hcv, ih]
  have hc0 : 1 ≤ A₀.countLoanMut ℓ := by
    have hpos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hp)
    rw [show regionAbsLoanMutTys A₀ = A₀.vals.flatMap activeLoanMutTys from rfl, hvs] at hpos; exact hpos
  have hc1 : 1 ≤ A₁.countLoanMut ℓ := by
    have hpos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hq)
    rw [show regionAbsLoanMutTys A₁ = A₁.vals.flatMap activeLoanMutTys from rfl, hvs] at hpos; exact hpos
  have hsum := list_sum_add_of_nodup (fun B : RegionAbs => B.countLoanMut ℓ)
    (List.Pairwise.of_map LLBCSharp.RegionAbs.absId (fun {_ _} h he => h (congrArg _ he)) hnd) hA₀ hA₁
    (fun h => hne (congrArg LLBCSharp.RegionAbs.absId h))
  have hle := (hulm ℓ).2.2.1
  change (Ω.abs.map fun B => B.countLoanMut ℓ).sum ≤ 1 at hle; omega

private theorem abs_disj_borrowsMut_of_unique {Ω : LLBCSharp.State}
    (hubm : Ω.UniqueBorrowMut) (hnd : (Ω.abs.map LLBCSharp.RegionAbs.absId).Nodup)
    {A₀ A₁ : RegionAbs} (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1 := by
  rintro ⟨ℓ, τ₀⟩ hp ⟨ℓ', τ₁⟩ hq heq; simp only at heq; subst heq
  have hcv : ∀ v : LLBCSharp.Val, ((activeBorrowMutTys v).map Prod.fst).count ℓ ≤ v.countBorrowMut ℓ := by
    intro v; induction v with
    | borrowMut ℓ' z ih =>
      simp only [activeBorrowMutTys, LLBCSharp.Val.countBorrowMut, List.map_cons, List.map_nil,
        List.count_cons, List.count_nil, Nat.zero_add]
      split <;> simp_all <;> omega
    | pair _ _ ih₀ ih₁ =>
      simp only [activeBorrowMutTys, List.map_append, List.count_append, LLBCSharp.Val.countBorrowMut]
      omega
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [activeBorrowMutTys, LLBCSharp.Val.countBorrowMut]
  have hvs : ∀ vs : List LLBCSharp.Val, ((vs.flatMap activeBorrowMutTys).map Prod.fst).count ℓ ≤
      (vs.map (fun v => v.countBorrowMut ℓ)).sum := fun vs => by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons]
      have := hcv v; omega
  have hc0 : 1 ≤ A₀.countBorrowMut ℓ :=
    Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hp)) (hvs A₀.vals)
  have hc1 : 1 ≤ A₁.countBorrowMut ℓ :=
    Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hq)) (hvs A₁.vals)
  have hsum := list_sum_add_of_nodup (fun B : RegionAbs => B.countBorrowMut ℓ)
    (List.Pairwise.of_map LLBCSharp.RegionAbs.absId (fun {_ _} h he => h (congrArg _ he)) hnd) hA₀ hA₁
    (fun h => hne (congrArg LLBCSharp.RegionAbs.absId h))
  have hle := (hubm ℓ).2.2.1
  change (Ω.abs.map fun B => B.countBorrowMut ℓ).sum ≤ 1 at hle; omega

private def rwMergeId (a_new a₀ a₁ id : AbsId) : AbsId :=
  if (if id == a₀ then a_new else id) == a₁ then a_new
  else if id == a₀ then a_new else id

private theorem rwMergeId_left (a_new a₀ a₁ : AbsId) :
    rwMergeId a_new a₀ a₁ a₀ = a_new := by
  dsimp only [rwMergeId]; simp only [beq_self_eq_true, ↓reduceIte]; split <;> rfl

private theorem rwMergeId_right {a_new a₀ a₁ : AbsId} (hne : a₀ ≠ a₁) :
    rwMergeId a_new a₀ a₁ a₁ = a_new := by
  dsimp only [rwMergeId]; simp [beq_false_of_ne hne.symm]

private theorem rwMergeId_other {a_new a₀ a₁ x : AbsId} (h0 : x ≠ a₀) (h1 : x ≠ a₁) :
    rwMergeId a_new a₀ a₁ x = x := by
  dsimp only [rwMergeId]; simp [beq_false_of_ne h0, beq_false_of_ne h1]

/-- Stage 1b `StateRelITree.mergeAbsWaits` soundness over `OwnStateNested`, producing
    `ctx' = mergeWaitsCtx ctx A₀ A₁ A` and preserving `WaitsOnWF` and `PendingProjWF`. -/
theorem stateRel_mergeAbsWaits_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {L : LLBCSharp.Loan → LLBCSharp.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBCSharp.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBCSharp.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A₀ A₁ A : RegionAbs}
    {k_r : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hu : Ω_l.UniqueLoanShr) (hulm : Ω_l.UniqueLoanMut) (hubm : Ω_l.UniqueBorrowMut)
    (hwf_wo : Ω_l.WaitsOnWF) (hwf_pp : Ω_l.PendingProjWF)
    (hnd_in : ∀ B ∈ Ω_l.abs, B.inSlotData.Nodup)
    (hnd_out : ∀ B ∈ Ω_l.abs, B.outSlotData.Nodup)
    (hnd_pendIn : ∀ B ∈ Ω_l.abs, B.pendingProjLoansData.Nodup)
    (hnd_pendOut : ∀ B ∈ Ω_l.abs, B.pendingProjBorrowsData.Nodup)
    (hdisjProjLoans : ∀ p ∈ A₀.projLoansData, ∀ q ∈ A₁.projLoansData, p.1 ≠ q.1)
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : LLBCSharp.MergeAbs A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
      LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧
        LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : A₀.uniqProjCancel A₁ = Bool.true)
    (hnoBoth : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn))
    (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ∉ A₁.waitsOn)
    (hdisjPendingLoans : ∀ p ∈ A₀.pendingProjLoansData, ∀ q ∈ A₁.pendingProjLoansData, p.1 ≠ q.1)
    (hdisjPendingBorrows : ∀ p ∈ A₀.pendingProjBorrowsData, ∀ q ∈ A₁.pendingProjBorrowsData, p.1 ≠ q.1)
    (hnoReach : Ω_l.waitsReachable A₀.absId A₁.absId = Bool.false ∧
      Ω_l.waitsReachable A₁.absId A₀.absId = Bool.false)
    (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
      Val.borrowMut ℓ (.ignored τ) ∈ A.vals)
    (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
      A.containsLoanMut ℓ = Bool.true) :
    let Ω_r := ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
      A.absId A₁.absId).pushAbs A
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω_l ρ -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (LLBCSharp.synthesizeMergeAbsWaitsITree Ω_l A₀ A₁ A k_r ρ) Φ ={M}=∗
      ∃ ctx' ρ' fracsAbsReq' fracsAbsOut',
        ⌜Ω_r.WaitsOnWF ∧ Ω_r.PendingProjWF ∧
          ρ'.vars = ρ.vars ∧ ctx' = mergeWaitsCtx ctx A₀ A₁ A⌝ ∗
        OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx' fracsEnv loanFracsEnv
          fracsAbsReq' fracsAbsOut' f_pool qTargets ls_pool L_ext S_ext Ω_r ρ' ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ := by
  intro Ω_r
  let Ω₁ := Ω_l.removeAbs A₀.absId
  let Ω₂ := Ω₁.removeAbs A₁.absId
  let Ω_rw := (Ω₂.rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId
  let ctx' := mergeWaitsCtx ctx A₀ A₁ A
  have hmem₀ := List.mem_of_find?_eq_some hA₀
  have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hmem₁' : A₁ ∈ Ω₁.abs := List.mem_filter.mpr ⟨hmem₁, by simp [hne.symm]⟩
  iintro Hst Hwp
  icases OwnStateNested.extract_pure $$ Hst with
    ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hperEdge⟩, Hst⟩
  have hall : Ω_l.AllUniqueAbs := hnd
  have heq_abs : ∀ {X Y : RegionAbs}, X ∈ Ω_l.abs → Y ∈ Ω_l.abs → X.absId = Y.absId → X = Y :=
    fun {X Y} hX hY he => Option.some.inj
      ((findAbs?_eq_some_of_mem_nodup' hnd hX).symm.trans (by rw [he]; exact findAbs?_eq_some_of_mem_nodup' hnd hY))
  have hcons_iff : ∀ {P C : RegionAbs}, P ∈ Ω_l.abs → C ∈ Ω_l.abs →
      (C.absId ∈ ctx.consumers P.absId ↔ P.absId ∈ C.waitsOn) := fun {P C} hP hC =>
    ⟨fun hc => by
      obtain ⟨D, hD, hDid, hDw⟩ := (hperEdge P hP).2.1 C.absId |>.mp hc
      exact (heq_abs hD hC hDid) ▸ hDw,
     fun hw => (hperEdge P hP).2.1 C.absId |>.mpr ⟨C, hC, rfl, hw⟩⟩
  have hwf_wo' := LLBCSharp.StateRelITree.mergeAbsWaits_preserves_waitsOnWF
    hall hA₀ hA₁ hne hm hfreshAbs hnoBoth hnoReach hwf_wo
  have hwf_pp' := LLBCSharp.StateRelITree.mergeAbsWaits_preserves_pendingProjWF
    hA₀ hA₁ hm huniq₀ huniq₁ hfreshAbs hnoCancelBorrow hnoCancelLoan hwf_pp hwf_wo
  have hsameRank := LLBCSharp.waitsReachable_sameRank_of_noReach hall hwf_wo hne hnoReach
  have hfreshΩ : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → C.absId ≠ A.absId :=
    fun C hC h0 h1 hCid =>
      hfreshAbs ⟨C, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hC, by simp [h0]⟩, by simp [h1]⟩, hCid⟩
  have hnotA_mem : ∀ B ∈ Ω_l.abs, ∀ w ∈ B.waitsOn, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A.absId :=
    fun B hB w hw h0 h1 => by
      obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist B hB w hw
      exact hfreshΩ T hT h0 h1
  have hnotA₀ : A.absId ∉ A₀.waitsOn := fun h => by
    by_cases h0 : A.absId = A₀.absId
    · exact hwf_wo.irrefl A₀ hmem₀ (h0 ▸ h)
    · by_cases h1 : A.absId = A₁.absId
      · obtain ⟨rank, hrk, hreq⟩ := hsameRank
        have := hrk A₀ hmem₀ A.absId h
        rw [h1] at this; omega
      · exact hnotA_mem A₀ hmem₀ A.absId h h0 h1 rfl
  have hnotA₁ : A.absId ∉ A₁.waitsOn := fun h => by
    by_cases h0 : A.absId = A₀.absId
    · obtain ⟨rank, hrk, hreq⟩ := hsameRank
      have := hrk A₁ hmem₁ A.absId h
      rw [h0] at this; omega
    · by_cases h1 : A.absId = A₁.absId
      · exact hwf_wo.irrefl A₁ hmem₁ (h1 ▸ h)
      · exact hnotA_mem A₁ hmem₁ A.absId h h0 h1 rfl
  have hnd₁ : (Ω₁.abs.map LLBCSharp.RegionAbs.absId).Nodup :=
    State.absIds_nodup_removeAbs hnd A₀.absId
  have hfreshA₂ : A.absId ∉ Ω₂.abs.map LLBCSharp.RegionAbs.absId := fun hm_a => by
    rcases List.mem_map.mp hm_a with ⟨B, hB, hBid⟩
    exact hfreshAbs ⟨B, hB, hBid⟩
  have hfreshA_rw : A.absId ∉ Ω_rw.abs.map LLBCSharp.RegionAbs.absId := by
    rw [absIds_rewriteWaitsOnAll, absIds_rewriteWaitsOnAll]
    exact hfreshA₂
  have hnd_rw : (Ω_rw.abs.map LLBCSharp.RegionAbs.absId).Nodup := by
    rw [absIds_rewriteWaitsOnAll, absIds_rewriteWaitsOnAll]
    exact State.absIds_nodup_removeAbs hnd₁ A₁.absId
  have hnd_r : (Ω_r.abs.map LLBCSharp.RegionAbs.absId).Nodup := by
    change ((Ω_rw.abs ++ [A]).map LLBCSharp.RegionAbs.absId).Nodup
    rw [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr ⟨hnd_rw, (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩),
      fun _ h₁ _ h₂ he => by
        simp only [List.mem_singleton] at h₂; subst h₂; subst he; exact hfreshA_rw h₁⟩
  unfold OwnStateNested
  icases Hst with ⟨%edges, ⟨_, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  have hneA_edges : ∀ e ∈ edges,
      (e.prodId ≠ A₀.absId → e.prodId ≠ A₁.absId → e.prodId ≠ A.absId) ∧
      (e.consId ≠ A₀.absId → e.consId ≠ A₁.absId → e.consId ≠ A.absId) := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, _⟩⟩ := hedges e he
    exact ⟨fun h0 h1 hp => hfreshΩ P hP (hPid ▸ h0) (hPid ▸ h1) (hPid ▸ hp),
      fun h0 h1 hc => hfreshΩ C hC (hCid ▸ h0) (hCid ▸ h1) (hCid ▸ hc)⟩
  have hnoEdge01 : ∀ e ∈ edges,
      ((e.prodId = A₀.absId ∨ e.prodId = A₁.absId) → e.consId ≠ A₀.absId ∧ e.consId ≠ A₁.absId) ∧
      ((e.consId = A₀.absId ∨ e.consId = A₁.absId) → e.prodId ≠ A₀.absId ∧ e.prodId ≠ A₁.absId) := by
    have hc_disj : ∀ e ∈ edges,
        (e.consId = A₀.absId ∨ e.consId = A₁.absId) → e.prodId ≠ A₀.absId ∧ e.prodId ≠ A₁.absId := by
      intro e he hcons
      obtain ⟨_, ⟨C, hC, hCid, hPw⟩⟩ := hedges e he
      have hdisj_w01 := hm.waitsOn_disjoint
      rcases hcons with h0 | h1
      · have hCA := LLBCSharp.eq_of_find?_of_countP_le_one hA₀ (hall.uniqueAbsAt A₀.absId) hC
          (beq_iff_eq.mpr (hCid.trans h0))
        subst hCA
        exact ⟨fun h => hwf_wo.irrefl C hmem₀ (h ▸ hPw), fun h => hdisj_w01.2 (h ▸ hPw)⟩
      · have hCA := LLBCSharp.eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hC
          (beq_iff_eq.mpr (hCid.trans h1))
        subst hCA
        exact ⟨fun h => hdisj_w01.1 (h ▸ hPw), fun h => hwf_wo.irrefl C hmem₁ (h ▸ hPw)⟩
    intro e he
    refine ⟨?_, hc_disj e he⟩
    intro hprod
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hn := hc_disj e he (.inl hc)
      rcases hprod with h | h
      · exact hn.1 h
      · exact hn.2 h
    · have hn := hc_disj e he (.inr hc)
      rcases hprod with h | h
      · exact hn.1 h
      · exact hn.2 h
  let edges' := edges.map (remapMergeEdge A.absId A₀.absId A₁.absId)
  have hnoBoth_cons : ∀ c ∈ ctx.consumers A₀.absId, c ∉ ctx.consumers A₁.absId := by
    intro c hc0 hc1
    obtain ⟨C₀, hC₀, hC0id, h0w⟩ := (hperEdge A₀ hmem₀).2.1 c |>.mp hc0
    obtain ⟨C₁, hC₁, hC1id, h1w⟩ := (hperEdge A₁ hmem₁).2.1 c |>.mp hc1
    have hCeq : C₀ = C₁ := heq_abs hC₀ hC₁ (hC0id.trans hC1id.symm)
    have hne0 : C₀.absId ≠ A₀.absId := fun h => hwf_wo.irrefl C₀ hC₀ (h ▸ h0w)
    have hne1 : C₀.absId ≠ A₁.absId := fun h => hwf_wo.irrefl C₀ hC₀ (h ▸ (hCeq ▸ h1w))
    exact hnoBoth C₀ hC₀ hne0 hne1 ⟨h0w, hCeq ▸ h1w⟩
  have hw0_cons : ∀ pid ∈ A₀.waitsOn,
      A₀.absId ∈ ctx.consumers pid ∧ ctx.edgeChildTys pid A₁.absId = [] := fun pid hpid => by
    obtain ⟨P, hP, rfl⟩ := hwf_wo.targets_exist A₀ hmem₀ pid hpid
    refine ⟨(hcons_iff hP hmem₀).mpr hpid, ?_⟩
    rw [(hperEdge P hP).2.2.1 A₁.absId]
    apply LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem
    rw [← (hperEdge P hP).2.2.2, hcons_iff hP hmem₁]
    exact hdisjWaits P.absId hpid
  have hw1_cons : ∀ pid ∈ A₁.waitsOn,
      A₀.absId ∉ ctx.consumers pid ∧ ctx.edgeChildTys pid A₀.absId = [] := fun pid hpid => by
    obtain ⟨P, hP, rfl⟩ := hwf_wo.targets_exist A₁ hmem₁ pid hpid
    refine ⟨?_, ?_⟩
    · rw [hcons_iff hP hmem₀]; exact fun h => hdisjWaits P.absId h hpid
    · rw [(hperEdge P hP).2.2.1 A₀.absId]
      apply LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem
      rw [← (hperEdge P hP).2.2.2, hcons_iff hP hmem₀]
      exact fun h => hdisjWaits P.absId h hpid
  have he0_nil : ∀ c ∈ ctx.consumers A₁.absId, ctx.edgeChildTys A₀.absId c = [] := fun c hc => by
    rw [(hperEdge A₀ hmem₀).2.2.1 c]
    apply LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem
    rw [← (hperEdge A₀ hmem₀).2.2.2]
    exact fun h0 => hnoBoth_cons c h0 hc
  have he1_nil : ∀ c ∈ ctx.consumers A₀.absId, ctx.edgeChildTys A₁.absId c = [] := fun c hc => by
    rw [(hperEdge A₁ hmem₁).2.2.1 c]
    apply LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem
    rw [← (hperEdge A₁ hmem₁).2.2.2]
    exact hnoBoth_cons c hc
  have hout_cons_all : ∀ P ∈ Ω_l.abs,
      ∀ p ∈ edgesExtraOuts edges P.absId, p.1 ∈ ctx.consumers P.absId := by
    intro P hP p hp
    simp only [edgesExtraOuts, List.mem_map, List.mem_filter, beq_iff_eq] at hp
    obtain ⟨e, ⟨he, hpe⟩, rfl⟩ := hp
    obtain ⟨_, C, hC, hCid, hPw⟩ := hedges e he
    exact (hperEdge P hP).2.1 e.consId |>.mpr ⟨C, hC, hCid, hpe ▸ hPw⟩
  icases (OwnAbsListNested.focus_abs_join hnd hmem₀).mp $$ Habs with ⟨HA₀, Habs₁⟩
  ihave Habs₁' : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω₁.abs
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs₁]
  · dsimp only [Ω₁, LLBCSharp.State.removeAbs]; iexact Habs₁
  icases (OwnAbsListNested.focus_abs_join hnd₁ hmem₁').mp $$ Habs₁' with ⟨HA₁, Hrest⟩
  icases OwnAbsEntryNested.extract_dom_join $$ HA₀ with ⟨HA₀, ⟨%hqdom₀, %hfdom₀⟩⟩
  icases OwnAbsEntryNested.extract_dom_join $$ HA₁ with ⟨HA₁, ⟨%hqdom₁, %hfdom₁⟩⟩
  icases ownAbsEntryNested_extract_getBack $$ HA₀ with ⟨HA₀, %hget₀_some⟩
  icases ownAbsEntryNested_extract_getBack $$ HA₁ with ⟨HA₁, %hget₁_some⟩
  cases hget₀ : ρ.getBack A₀.absId with
  | none => simp [hget₀] at hget₀_some
  | some vb₀ =>
  cases hget₁ : ρ.getBack A₁.absId with
  | none => simp [hget₁] at hget₁_some
  | some vb₁ =>
  irevert Hwp
  rw [synthesizeMergeAbsWaitsITree_eq_mergeAbsBackCore hm hne hnd hwf_wo hA₀ hA₁ hnotA₀ hnotA₁
    hfreshΩ hnotA_mem (fun B hB => (hperEdge B hB).2.2.1) hget₀ hget₁]
  iintro Hwp
  let back := mergeAbsBackCore A₀ A₁ A ctx.edgeChildTys vb₀ vb₁
  let ρ' := remapWaitingBacksCore A.absId A₀.absId A₁.absId
    ctx.edgeChildTys Ω_l.abs (ρ.setBack A.absId back)
  have hρ_vars : ρ'.vars = ρ.vars := by
    have hloop : ∀ (xs : List RegionAbs) (σ_ρ : SemEnv Eff),
        (remapWaitingBacksCore A.absId A₀.absId A₁.absId
          ctx.edgeChildTys xs σ_ρ).vars = σ_ρ.vars := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons C rest ih =>
        intro σ_ρ; dsimp only [remapWaitingBacksCore]
        rw [ih]; split
        · cases σ_ρ.getBack C.absId <;> rfl
        · rfl
    exact (hloop Ω_l.abs (ρ.setBack A.absId back)).trans rfl
  have hgetA' : ρ'.getBack A.absId = some back := by
    dsimp only [ρ']
    rw [remapWaitingBacksCore_getBack_eq_of_fresh _ _ _ _ A.absId Ω_l.abs _ hfreshΩ]
    simp [SemEnv.getBack_setBack]
  have hrem₁ : ∀ C ∈ Ω₂.abs, C.absId ≠ A.absId ∧ C.absId ≠ A₀.absId ∧ C.absId ≠ A₁.absId ∧
      (∀ w ∈ C.waitsOn, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A.absId) ∧
      (∀ c ∈ ctx.consumers C.absId, c ≠ A₀.absId → c ≠ A₁.absId → c ≠ A.absId) ∧
      C.inSlotData.Nodup ∧ C.pendingProjLoansData.Nodup ∧ C.waitsOn.Nodup ∧
      ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn) ∧
      ¬ (A₀.absId ∈ ctx.consumers C.absId ∧ A₁.absId ∈ ctx.consumers C.absId) ∧
      (A₀.absId ∈ C.waitsOn → C.absId ∈ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₁.absId C.absId = []) ∧
      (A₁.absId ∈ C.waitsOn → C.absId ∉ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₀.absId C.absId = []) ∧
      (A₀.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₁.absId = []) ∧
      (A₁.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₀.absId = []) ∧
      (∀ p ∈ edgesExtraOuts edges C.absId, p.1 ∈ ctx.consumers C.absId) ∧
      (∀ v_back, ρ.getBack C.absId = some v_back →
        if C.waitsOn.contains A₀.absId || C.waitsOn.contains A₁.absId then
          let C_after := (C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId
          ρ'.getBack C.absId = some (remapMergedChildOutBackCore A.absId A₀.absId A₁.absId
            (C.allInSlotData ctx.edgeChildTys)
            (C_after.allInSlotData ctx'.edgeChildTys) v_back)
        else ρ'.getBack C.absId = some v_back) := fun C hC => by
    have hC_l : C ∈ Ω_l.abs := by
      simp only [Ω₂, Ω₁, LLBCSharp.State.removeAbs, List.mem_filter] at hC; exact hC.1.1
    have hne₀ : C.absId ≠ A₀.absId := by
      simp only [Ω₂, Ω₁, LLBCSharp.State.removeAbs, List.mem_filter, bne_iff_ne] at hC; exact hC.1.2
    have hne₁ : C.absId ≠ A₁.absId := by
      simp only [Ω₂, Ω₁, LLBCSharp.State.removeAbs, List.mem_filter, bne_iff_ne] at hC; exact hC.2
    have hneA : C.absId ≠ A.absId := hfreshΩ C hC_l hne₀ hne₁
    have hnotA_c : ∀ c ∈ ctx.consumers C.absId, c ≠ A₀.absId → c ≠ A₁.absId → c ≠ A.absId := by
      intro c hc h0 h1
      obtain ⟨D, hD, rfl, _⟩ := (hperEdge C hC_l).2.1 c |>.mp hc
      exact hfreshΩ D hD h0 h1
    have hnoBoth_c : ¬ (A₀.absId ∈ ctx.consumers C.absId ∧ A₁.absId ∈ ctx.consumers C.absId) := by
      rintro ⟨hc0, hc1⟩
      rw [hcons_iff hC_l hmem₀] at hc0
      rw [hcons_iff hC_l hmem₁] at hc1
      exact hdisjWaits C.absId hc0 hc1
    have hcons0_c : A₀.absId ∈ C.waitsOn → C.absId ∈ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₁.absId C.absId = [] := by
      intro h0w
      refine ⟨(hcons_iff hmem₀ hC_l).mpr h0w, ?_⟩
      rw [(hperEdge A₁ hmem₁).2.2.1 C.absId]
      apply LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem
      rw [← (hperEdge A₁ hmem₁).2.2.2, hcons_iff hmem₁ hC_l]
      exact fun h1w => hnoBoth C hC_l hne₀ hne₁ ⟨h0w, h1w⟩
    have hcons1_c : A₁.absId ∈ C.waitsOn → C.absId ∉ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₀.absId C.absId = [] := by
      intro h1w
      refine ⟨?_, ?_⟩
      · rw [hcons_iff hmem₀ hC_l]; exact fun h0w => hnoBoth C hC_l hne₀ hne₁ ⟨h0w, h1w⟩
      · rw [(hperEdge A₀ hmem₀).2.2.1 C.absId]
        apply LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem
        rw [← (hperEdge A₀ hmem₀).2.2.2, hcons_iff hmem₀ hC_l]
        exact fun h0w => hnoBoth C hC_l hne₀ hne₁ ⟨h0w, h1w⟩
    have hprod0_c : A₀.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₁.absId = [] := by
      intro hc0
      rw [hcons_iff hC_l hmem₀] at hc0
      rw [(hperEdge C hC_l).2.2.1 A₁.absId]
      apply LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem
      rw [← (hperEdge C hC_l).2.2.2, hcons_iff hC_l hmem₁]
      exact hdisjWaits C.absId hc0
    have hprod1_c : A₁.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₀.absId = [] := by
      intro hc1
      rw [hcons_iff hC_l hmem₁] at hc1
      rw [(hperEdge C hC_l).2.2.1 A₀.absId]
      apply LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem
      rw [← (hperEdge C hC_l).2.2.2, hcons_iff hC_l hmem₀]
      exact fun hc0 => hdisjWaits C.absId hc0 hc1
    refine ⟨hneA, hne₀, hne₁, fun w hw => hnotA_mem C hC_l w hw, hnotA_c,
      hnd_in C hC_l, hnd_pendIn C hC_l, hwf_wo.nodup C hC_l, hnoBoth C hC_l hne₀ hne₁,
      hnoBoth_c, hcons0_c, hcons1_c, hprod0_c, hprod1_c, hout_cons_all C hC_l, fun v_back hgb => ?_⟩
    dsimp only [ρ']
    rw [remapWaitingBacksCore_getBack_mem _ _ _ _ hnd hC_l hne₀ hne₁]
    have hgb_set : (ρ.setBack A.absId back).getBack C.absId = some v_back := by
      rw [SemEnv.getBack_setBack]; simp [hneA, hgb]
    rw [hgb_set]
    cases hcw : (C.waitsOn.contains A₀.absId || C.waitsOn.contains A₁.absId)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, Option.map_some]
      congr 2
      have hC_after_id : ((C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId).absId = C.absId := rfl
      refine allInSlotData_congr_waits fun w' _ => ?_
      rw [hC_after_id]; dsimp only [ctx', mergeWaitsCtx]
      by_cases hwA : w' == A.absId
      · simp [hwA]
      · simp [hwA, beq_false_of_ne hneA, beq_false_of_ne hne₀, beq_false_of_ne hne₁]
  have hdlm := abs_disj_loansMut_of_unique hulm hnd hmem₀ hmem₁ hne
  have hdbm := abs_disj_borrowsMut_of_unique hubm hnd hmem₀ hmem₁ hne
  have hnd_inA : A.inSlotData.Nodup :=
    mergeAbs_inSlotData_nodup hm (hnd_in A₀ hmem₀) (hnd_in A₁ hmem₁) hdlm hdisjProjLoans
  have hnd_outA : A.outSlotData.Nodup :=
    mergeAbs_outSlotData_nodup hm (hnd_out A₀ hmem₀) (hnd_out A₁ hmem₁) hdbm hdisjProjBorrows
  have hpend_eq := MergeAbs.pendingProj_eq_append hm
  have hnd_pendInA : A.pendingProjLoansData.Nodup := by
    rw [hpend_eq.1]
    exact list_nodup_append_disj_key Prod.fst (hnd_pendIn A₀ hmem₀) (hnd_pendIn A₁ hmem₁) hdisjPendingLoans
  have hnd_pendOutA : A.pendingProjBorrowsData.Nodup := by
    rw [hpend_eq.2]
    exact list_nodup_append_disj_key Prod.fst (hnd_pendOut A₀ hmem₀) (hnd_pendOut A₁ hmem₁) hdisjPendingBorrows
  have hwaits_eq : A.waitsOn = A₀.waitsOn ++ A₁.waitsOn := MergeAbs.waitsOn_eq_append hm
    (hwf_wo.nodup A₀ hmem₀) (hwf_wo.nodup A₁ hmem₁) hdisjWaits
    (hwf_wo.irrefl A₀ hmem₀) (hwf_wo.irrefl A₁ hmem₁)
    hnotA₀ hnotA₁
  have hnd_wA : A.waitsOn.Nodup := by
    rw [hwaits_eq]
    exact List.nodup_append.mpr ⟨hwf_wo.nodup A₀ hmem₀, hwf_wo.nodup A₁ hmem₁,
      fun w hw0 w' hw1 heq => hdisjWaits w hw0 (heq ▸ hw1)⟩
  have hnd_allIn₀ := allInSlotData_nodup_of ctx.edgeChildTys (hnd_in A₀ hmem₀) (hnd_pendIn A₀ hmem₀) (hwf_wo.nodup A₀ hmem₀)
  have hnd_allIn₁ := allInSlotData_nodup_of ctx.edgeChildTys (hnd_in A₁ hmem₁) (hnd_pendIn A₁ hmem₁) (hwf_wo.nodup A₁ hmem₁)
  have hnd_allInA := allInSlotData_nodup_of ctx'.edgeChildTys hnd_inA hnd_pendInA hnd_wA
  have hnd_allOut₀ := allOutSlotData_nodup_of (hnd_out A₀ hmem₀) (hnd_pendOut A₀ hmem₀)
  have hnd_allOut₁ := allOutSlotData_nodup_of (hnd_out A₁ hmem₁) (hnd_pendOut A₁ hmem₁)
  have hnd_allOutA := allOutSlotData_nodup_of hnd_outA hnd_pendOutA
  have hnoUncanc' : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false ∧ A.containsBorrowMut ℓ = Bool.false := fun ℓ hlm0 hbm1 => by
    have hna_lm := hnoUncanc ℓ hlm0 hbm1
    refine ⟨hna_lm, ?_⟩
    have hndA : Ω_l.abs.Nodup :=
      List.Pairwise.of_map LLBCSharp.RegionAbs.absId (fun {_ _} h he => h (congrArg _ he)) hnd
    have hneA : A₀ ≠ A₁ := fun h => hne (congrArg LLBCSharp.RegionAbs.absId h)
    have hsum := list_sum_add_of_nodup (LLBCSharp.RegionAbs.countBorrowMut ℓ) hndA hmem₀ hmem₁ hneA
    have hamo := (hubm ℓ).2.2.1
    change (Ω_l.abs.map (LLBCSharp.RegionAbs.countBorrowMut ℓ)).sum ≤ 1 at hamo
    have hc1 := regionAbs_containsBorrowMut_pos hbm1
    have hc0_le : A₀.countBorrowMut ℓ = 0 := by omega
    have hbm0 : A₀.containsBorrowMut ℓ = Bool.false := by
      rw [Bool.eq_false_iff]; intro h; have := regionAbs_containsBorrowMut_pos h; omega
    have hc1_le : A₁.countBorrowMut ℓ ≤ 1 := by omega
    exact MergeAbs.containsBorrowMut_false_of_cancel hm hbm0 hc1_le hlm0 hna_lm
  have hback_rel : ∀ vb₀' vb₁' : BackClosure Eff,
      ρ.getBack A₀.absId = some vb₀' → ρ.getBack A₁.absId = some vb₁' →
      ρ'.getBack A.absId = some (mergeAbsBackCore A₀ A₁ A ctx.edgeChildTys vb₀' vb₁') := fun vb₀' vb₁' h0 h1 => by
    rw [hget₀] at h0; cases h0
    rw [hget₁] at h1; cases h1
    exact hgetA'
  let rem₁ : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ then none else fracsAbsOut A₁.absId ℓ
  let keep₁ : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ then fracsAbsOut A₁.absId ℓ else none
  let fracsAbsReq' : AbsId → FracMap := fun a =>
    if a == A.absId then FracMap.add (fun ℓ => optQpSub (fracsAbsReq A₀.absId ℓ) (rem₁ ℓ)) (fracsAbsReq A₁.absId)
    else fracsAbsReq a
  let fracsAbsOut' : AbsId → FracMap := fun a =>
    if a == A.absId then FracMap.add (fracsAbsOut A₀.absId) keep₁ else fracsAbsOut a
  have hf1_split : ∀ ℓ, fracsAbsOut A₁.absId ℓ = optQpAdd (rem₁ ℓ) (keep₁ ℓ) := fun ℓ => by
    simp only [rem₁, keep₁]; split <;> simp
  have hrem₁_loanShr : ∀ ℓ, (rem₁ ℓ).isSome = Bool.true → A₀.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
    simp only [rem₁] at hs; split at hs
    · simp at hs
    · rename_i hA
      rw [hfdom₁ ℓ] at hs
      exact MergeAbs.containsTopBorrowShrRes_cancel_imp_loanShr hm hs (Bool.eq_false_iff.mpr hA)
  have hrem₁_none : ∀ ℓ, A₀.containsLoanShr ℓ = Bool.false → rem₁ ℓ = none := fun ℓ h =>
    Option.not_isSome_iff_eq_none.mp (fun hs => by rw [hrem₁_loanShr ℓ (by simpa using hs)] at h; cases h)
  have hqreq_none : ∀ {B : RegionAbs} {fr : FracMap},
      (∀ ℓ, (fr ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true) →
      ∀ ℓ, B.containsLoanShr ℓ = Bool.false → fr ℓ = none := fun hd ℓ h =>
    Option.not_isSome_iff_eq_none.mp (fun hs => by rw [hd ℓ (by simpa using hs)] at h; cases h)
  have hfold_rw : ∀ fr : AbsId → FracMap, foldAbsFrac Ω_rw.abs fr = foldAbsFrac Ω₂.abs fr := fun fr => by
    have hrew : ∀ (xs : List RegionAbs) (a b : AbsId),
        foldAbsFrac (xs.map (·.rewriteWaitsOn a b)) fr = foldAbsFrac xs fr := by
      intro xs a b
      induction xs with
      | nil => rfl
      | cons B Bs ih =>
        rw [List.map_cons, foldAbsFrac]; dsimp only [List.foldr_cons]
        rw [show (B.rewriteWaitsOn a b).absId = B.absId from rfl]
        exact congrArg ((fr B.absId).add ·) ih
    dsimp only [Ω_rw, LLBCSharp.State.rewriteWaitsOnAll]
    rw [hrew, hrew]
  have hfold_l : foldAbsFrac Ω_l.abs fracsAbsOut =
      FracMap.add (FracMap.add (fracsAbsOut A₀.absId) (fracsAbsOut A₁.absId)) (foldAbsFrac Ω₂.abs fracsAbsOut) := by
    have hf0 := foldAbsFrac_removeAbs fracsAbsOut hmem₀ hnd
    have hf1 := foldAbsFrac_removeAbs fracsAbsOut hmem₁' hnd₁
    dsimp only [Ω₂, Ω₁, LLBCSharp.State.removeAbs] at hf0 hf1 ⊢
    rw [hf0, hf1, FracMap.add_assoc]
  have hfold_r : foldAbsFrac Ω_r.abs fracsAbsOut' =
      FracMap.add (foldAbsFrac Ω₂.abs fracsAbsOut) (FracMap.add (fracsAbsOut A₀.absId) keep₁) := by
    change foldAbsFrac (Ω_rw.abs ++ [A]) fracsAbsOut' = _
    rw [foldAbsFrac_append, foldAbsFrac_cons, foldAbsFrac_nil, FracMap.add_empty]
    have hcon : foldAbsFrac Ω_rw.abs fracsAbsOut' = foldAbsFrac Ω_rw.abs fracsAbsOut := by
      apply foldAbsFrac_congr; intro B hB
      have hneB : B.absId ≠ A.absId := fun he => hfreshA_rw (he ▸ List.mem_map_of_mem hB)
      simp [fracsAbsOut', hneB]
    rw [hcon, hfold_rw]; simp [fracsAbsOut']
  have hFt : ∀ ℓ,
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsAbsOut)) ℓ =
      optQpAdd (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_r.env fracsEnv) (foldAbsFrac Ω_r.abs fracsAbsOut')) ℓ)
        (rem₁ ℓ) := by
    intro ℓ
    have henv_r : Ω_r.env = Ω_l.env := rfl
    simp only [FracMap.add_apply, henv_r]
    rw [congrFun hfold_l ℓ, congrFun hfold_r ℓ, FracMap.add_apply, FracMap.add_apply,
      FracMap.add_apply, hf1_split ℓ]
    have harr : ∀ a b c d e f2 : Option ShrFrac,
        optQpAdd a (optQpAdd b (optQpAdd (optQpAdd c (optQpAdd d e)) f2)) =
        optQpAdd (optQpAdd a (optQpAdd b (optQpAdd f2 (optQpAdd c e)))) d :=
      fun a b c d e f2 => by
        have h_inner : optQpAdd (optQpAdd c (optQpAdd d e)) f2 =
            optQpAdd (optQpAdd f2 (optQpAdd c e)) d := by
          rw [optQpAdd_comm _ f2]
          have hc : optQpAdd c (optQpAdd d e) = optQpAdd (optQpAdd c e) d := by
            rw [optQpAdd_assoc, optQpAdd_comm d e, ← optQpAdd_assoc]
          rw [hc, ← optQpAdd_assoc]
        have h_outer := congrArg (fun x => optQpAdd a (optQpAdd b x)) h_inner
        exact h_outer.trans (by
          rw [← optQpAdd_assoc b _ d, ← optQpAdd_assoc a _ d])
    exact harr _ _ _ _ _ _
  have hmemR : ∀ {B}, B ∈ Ω_r.abs ↔ (B ∈ Ω_rw.abs ∨ B = A) := fun {B} => by
    change B ∈ Ω_rw.abs ++ [A] ↔ _
    simp only [List.mem_append, List.mem_singleton]
  have hmem_rw : ∀ {B}, B ∈ Ω_rw.abs ↔
      ∃ C ∈ Ω₂.abs, B = (C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId := by
    intro B; simp only [Ω_rw, LLBCSharp.State.rewriteWaitsOnAll, List.mem_map]
    constructor
    · rintro ⟨C1, ⟨C0, hC0, rfl⟩, rfl⟩; exact ⟨C0, hC0, rfl⟩
    · rintro ⟨C0, hC0, rfl⟩; exact ⟨C0.rewriteWaitsOn A.absId A₀.absId, ⟨C0, hC0, rfl⟩, rfl⟩
  have hmem₂ : ∀ {B}, B ∈ Ω₂.abs ↔ (B ∈ Ω_l.abs ∧ B.absId ≠ A₀.absId ∧ B.absId ≠ A₁.absId) := by
    intro B; simp only [Ω₂, Ω₁, LLBCSharp.State.removeAbs, List.mem_filter, bne_iff_ne]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  have hedges' : HandoffEdgesWF Ω_r edges' := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hPw⟩⟩ := hedges e he
    have hno := hnoEdge01 e he
    refine ⟨?_, ?_⟩
    · by_cases hp0 : e.prodId = A₀.absId
      · simp only [remapMergeEdge, beq_iff_eq.mpr hp0, Bool.true_or, ↓reduceIte]
        exact ⟨A, hmemR.mpr (.inr rfl), rfl⟩
      · by_cases hp1 : e.prodId = A₁.absId
        · simp only [remapMergeEdge, beq_false_of_ne hp0, beq_iff_eq.mpr hp1, Bool.false_or, ↓reduceIte]
          exact ⟨A, hmemR.mpr (.inr rfl), rfl⟩
        · have hp_f : (e.prodId == A₀.absId || e.prodId == A₁.absId) = Bool.false := by
            simp [beq_false_of_ne, hp0, hp1]
          have hP2 : P ∈ Ω₂.abs := hmem₂.mpr ⟨hP, hPid ▸ hp0, hPid ▸ hp1⟩
          simp only [remapMergeEdge, hp_f, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(P.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
            hmemR.mpr (.inl (hmem_rw.mpr ⟨P, hP2, rfl⟩)), hPid⟩
    · by_cases hc0 : e.consId = A₀.absId
      · have hno_p := hno.2 (.inl hc0)
        have hp_f : (e.prodId == A₀.absId || e.prodId == A₁.absId) = Bool.false := by
          simp [beq_false_of_ne, hno_p.1, hno_p.2]
        simp only [remapMergeEdge, beq_iff_eq.mpr hc0, Bool.true_or, hp_f, ↓reduceIte, Bool.false_eq_true]
        refine ⟨A, hmemR.mpr (.inr rfl), rfl, ?_⟩
        rw [hwaits_eq, List.mem_append]
        have hCA := LLBCSharp.eq_of_find?_of_countP_le_one hA₀ (hall.uniqueAbsAt A₀.absId) hC
          (beq_iff_eq.mpr (hCid.trans hc0))
        subst hCA; exact .inl hPw
      · by_cases hc1 : e.consId = A₁.absId
        · have hno_p := hno.2 (.inr hc1)
          have hp_f : (e.prodId == A₀.absId || e.prodId == A₁.absId) = Bool.false := by
            simp [beq_false_of_ne, hno_p.1, hno_p.2]
          simp only [remapMergeEdge, beq_false_of_ne hc0, beq_iff_eq.mpr hc1, Bool.false_or, hp_f,
            ↓reduceIte, Bool.false_eq_true]
          refine ⟨A, hmemR.mpr (.inr rfl), rfl, ?_⟩
          rw [hwaits_eq, List.mem_append]
          have hCA := LLBCSharp.eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hC
            (beq_iff_eq.mpr (hCid.trans hc1))
          subst hCA; exact .inr hPw
        · have hc_f : (e.consId == A₀.absId || e.consId == A₁.absId) = Bool.false := by
            simp [beq_false_of_ne, hc0, hc1]
          have hC2 : C ∈ Ω₂.abs := hmem₂.mpr ⟨hC, hCid ▸ hc0, hCid ▸ hc1⟩
          refine ⟨(C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
            hmemR.mpr (.inl (hmem_rw.mpr ⟨C, hC2, rfl⟩)), by simp [remapMergeEdge, hc_f, hCid], ?_⟩
          dsimp only [LLBCSharp.RegionAbs.rewriteWaitsOn, remapMergeEdge]
          simp only [List.mem_map]
          refine ⟨if e.prodId == A₀.absId then A.absId else e.prodId, ⟨e.prodId, hPw, rfl⟩, ?_⟩
          by_cases h0 : e.prodId = A₀.absId
          · simp [h0]
          · by_cases h1 : e.prodId = A₁.absId
            · simp [h1, hne.symm]
            · simp [h0, h1]
  have hfind_st : ∀ ℓ, Ω_r.findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := fun ℓ => by
    have h1 := findSharedLoanVal?_mergeAbs hall hu hA₀ hA₁ hne hm ℓ
    have heq_rw : Ω_rw.abs.findSome? (fun B => B.vals.findSome? (LLBCSharp.Val.findSharedLoan? ℓ)) =
        Ω₂.abs.findSome? (fun B => B.vals.findSome? (LLBCSharp.Val.findSharedLoan? ℓ)) := by
      dsimp only [Ω_rw, LLBCSharp.State.rewriteWaitsOnAll]
      rw [findSome?_rewriteWaitsOnAll, findSome?_rewriteWaitsOnAll]
    dsimp only [Ω_r, LLBCSharp.State.findSharedLoanVal?, LLBCSharp.State.pushAbs]
    dsimp only [LLBCSharp.State.findSharedLoanVal?, LLBCSharp.State.pushAbs] at h1
    rw [List.findSome?_append, heq_rw, ← List.findSome?_append]
    exact h1
  have hcl_imp : ∀ ℓ, Ω_r.containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := by
    rintro ℓ (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · rcases hmemR.mp hB with hB_rw | rfl
      · obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB_rw
        exact .inr ⟨C, (hmem₂.mp hC2).1, hc⟩
      · rcases MergeAbs.containsLoanShr_imp hm hc with h0 | h1
        · exact .inr ⟨A₀, hmem₀, h0⟩
        · exact .inr ⟨A₁, hmem₁, h1⟩
  have hclm_imp : ∀ ℓ, Ω_r.containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := by
    rintro ℓ (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · rcases hmemR.mp hB with hB_rw | rfl
      · obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB_rw
        exact .inr ⟨C, (hmem₂.mp hC2).1, hc⟩
      · rcases MergeAbs.containsLoanMut_imp hm hc with h0 | h1
        · exact .inr ⟨A₀, hmem₀, h0⟩
        · exact .inr ⟨A₁, hmem₁, h1⟩
  have hcbr_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → ¬ Ω_l.containsLoanShr ℓ → Ω_r.containsBorrowShrRes ℓ := by
    rintro ℓ (h | ⟨B, hB, hc⟩) hns
    · exact .inl h
    · by_cases h0 : B.absId = A₀.absId
      · rw [LLBCSharp.eq_of_find?_of_countP_le_one hA₀ (hall.uniqueAbsAt A₀.absId) hB (beq_iff_eq.mpr h0)] at hc
        exact .inr ⟨A, hmemR.mpr (.inr rfl), MergeAbs.containsBorrowShrRes_left hm hc⟩
      · by_cases h1 : B.absId = A₁.absId
        · rw [LLBCSharp.eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hB (beq_iff_eq.mpr h1)] at hc
          have hnls₀ : A₀.containsLoanShr ℓ = Bool.false :=
            Bool.eq_false_iff.mpr fun hls0 => hns (.inr ⟨A₀, hmem₀, hls0⟩)
          exact .inr ⟨A, hmemR.mpr (.inr rfl),
            MergeAbs.containsBorrowShrRes_left_or_right_of_no_loanShr hm hnls₀ hc⟩
        · exact .inr ⟨(B.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
            hmemR.mpr (.inl (hmem_rw.mpr ⟨B, hmem₂.mpr ⟨hB, h0, h1⟩, rfl⟩)), hc⟩
  have hcl_pin : ∀ ℓ, Ω_l.containsLoan ℓ → ¬ Ω_l.containsLoanShr ℓ → ¬ Ω_l.containsLoanMut ℓ →
      Ω_r.containsLoan ℓ := by
    rintro ℓ (h | ⟨B, hB, hc⟩) hns hnm
    · exact .inl h
    · have hnls₀ : A₀.containsLoanShr ℓ = Bool.false :=
        Bool.eq_false_iff.mpr fun h => hns (.inr ⟨A₀, hmem₀, h⟩)
      have hnlm₀ : A₀.containsLoanMut ℓ = Bool.false :=
        Bool.eq_false_iff.mpr fun h => hnm (.inr ⟨A₀, hmem₀, h⟩)
      have hbor : B.containsBorrowShrRes ℓ = Bool.true ∨ B.containsBorrowMut ℓ = Bool.true ∨
          B.containsProjsLoan ℓ = Bool.true := by
        simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
          Bool.or_eq_true] at hc
        rcases hc with hv | hk
        · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hv
          rcases LLBCSharp.Val.containsLoan_iff_four.mp hcw with h1 | h2 | h3 | h4
          · exact absurd (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h1⟩⟩) hns
          · exact .inl (List.any_eq_true.mpr ⟨w, hw, h2⟩)
          · exact absurd (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h3⟩⟩) hnm
          · exact .inr (.inl (List.any_eq_true.mpr ⟨w, hw, h4⟩))
        · exact .inr (.inr hk)
      have hA_loan : ∀ {ℓ'},
          (A.containsBorrowShrRes ℓ' = Bool.true ∨ A.containsBorrowMut ℓ' = Bool.true ∨
            A.containsProjsLoan ℓ' = Bool.true) → A.containsLoan ℓ' = Bool.true := by
        intro ℓ' h_any
        simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan, Bool.or_eq_true]
        rcases h_any with h_bsr | h_bm | h_kp
        · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp h_bsr
          exact .inl (List.any_eq_true.mpr ⟨w, hw, LLBCSharp.Val.containsLoan_iff_four.mpr (.inr (.inl hcw))⟩)
        · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp h_bm
          exact .inl (List.any_eq_true.mpr ⟨w, hw, LLBCSharp.Val.containsLoan_iff_four.mpr (.inr (.inr (.inr hcw)))⟩)
        · exact .inr h_kp
      by_cases h0 : B.absId = A₀.absId
      · rw [LLBCSharp.eq_of_find?_of_countP_le_one hA₀ (hall.uniqueAbsAt A₀.absId) hB (beq_iff_eq.mpr h0)] at hbor
        refine .inr ⟨A, hmemR.mpr (.inr rfl), hA_loan ?_⟩
        rcases hbor with h2 | h4 | h5
        · exact .inl (mergeAbs_containsBorrowShrRes_left hm h2)
        · exact .inr (.inl (MergeAbs.containsBorrowMut_left_or_right hm hnlm₀ (.inl h4)))
        · exact .inr (.inr (mergeAbs_containsProjsLoan_of hm (.inl h5)))
      · by_cases h1 : B.absId = A₁.absId
        · rw [LLBCSharp.eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hB (beq_iff_eq.mpr h1)] at hbor
          refine .inr ⟨A, hmemR.mpr (.inr rfl), hA_loan ?_⟩
          rcases hbor with h2 | h4 | h5
          · exact .inl (MergeAbs.containsBorrowShrRes_left_or_right_of_no_loanShr hm hnls₀ h2)
          · exact .inr (.inl (MergeAbs.containsBorrowMut_left_or_right hm hnlm₀ (.inr h4)))
          · exact .inr (.inr (mergeAbs_containsProjsLoan_of hm (.inr h5)))
        · exact .inr ⟨(B.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
            hmemR.mpr (.inl (hmem_rw.mpr ⟨B, hmem₂.mpr ⟨hB, h0, h1⟩, rfl⟩)), hc⟩
  have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
    have hp0 : (Ω_l.abs.flatMap fun B => B.vals.flatMap valAllSymBs).Perm
        (A₀.vals.flatMap valAllSymBs ++ Ω₁.abs.flatMap fun B => B.vals.flatMap valAllSymBs) := by
      have hfm : ∀ {B : RegionAbs} {xs : List RegionAbs}, (xs.map RegionAbs.absId).Nodup → B ∈ xs →
          (xs.flatMap fun C => C.vals.flatMap valAllSymBs).Perm
            (B.vals.flatMap valAllSymBs ++ ((xs.filter (·.absId != B.absId)).flatMap fun C => C.vals.flatMap valAllSymBs)) := by
        intro B xs hnd_x hB_x
        induction xs with
        | nil => cases hB_x
        | cons C cs ih =>
          obtain ⟨hC_not, hnd_cs⟩ := List.nodup_cons.mp hnd_x
          rcases List.mem_cons.mp hB_x with rfl | hB_cs
          · have hf : cs.filter (·.absId != B.absId) = cs :=
              List.filter_eq_self.mpr fun D hD => bne_iff_ne.mpr fun h => hC_not (h ▸ List.mem_map_of_mem hD)
            rw [List.filter_cons, bne_self_eq_false]; simp [hf]
          · have hneCB : C.absId ≠ B.absId := fun h => hC_not (h ▸ List.mem_map_of_mem hB_cs)
            rw [List.filter_cons]; simp only [bne_iff_ne.mpr hneCB, ↓reduceIte, List.flatMap_cons]
            exact ((ih hnd_cs hB_cs).append_left _).trans (List.perm_append_comm_assoc _ _ _)
      exact hfm hnd hmem₀
    have hp1 : (Ω₁.abs.flatMap fun B => B.vals.flatMap valAllSymBs).Perm
        (A₁.vals.flatMap valAllSymBs ++ Ω₂.abs.flatMap fun B => B.vals.flatMap valAllSymBs) := by
      have hfm : ∀ {B : RegionAbs} {xs : List RegionAbs}, (xs.map RegionAbs.absId).Nodup → B ∈ xs →
          (xs.flatMap fun C => C.vals.flatMap valAllSymBs).Perm
            (B.vals.flatMap valAllSymBs ++ ((xs.filter (·.absId != B.absId)).flatMap fun C => C.vals.flatMap valAllSymBs)) := by
        intro B xs hnd_x hB_x
        induction xs with
        | nil => cases hB_x
        | cons C cs ih =>
          obtain ⟨hC_not, hnd_cs⟩ := List.nodup_cons.mp hnd_x
          rcases List.mem_cons.mp hB_x with rfl | hB_cs
          · have hf : cs.filter (·.absId != B.absId) = cs :=
              List.filter_eq_self.mpr fun D hD => bne_iff_ne.mpr fun h => hC_not (h ▸ List.mem_map_of_mem hD)
            rw [List.filter_cons, bne_self_eq_false]; simp [hf]
          · have hneCB : C.absId ≠ B.absId := fun h => hC_not (h ▸ List.mem_map_of_mem hB_cs)
            rw [List.filter_cons]; simp only [bne_iff_ne.mpr hneCB, ↓reduceIte, List.flatMap_cons]
            exact ((ih hnd_cs hB_cs).append_left _).trans (List.perm_append_comm_assoc _ _ _)
      exact hfm hnd₁ hmem₁'
    have hrw_fm : (Ω_rw.abs.flatMap fun B => B.vals.flatMap valAllSymBs) =
        (Ω₂.abs.flatMap fun B => B.vals.flatMap valAllSymBs) := by
      dsimp only [Ω_rw, LLBCSharp.State.rewriteWaitsOnAll]
      simp [List.flatMap_map]
    have habs_perm : (Ω_r.abs.flatMap fun B => B.vals.flatMap valAllSymBs).Perm
        (Ω_l.abs.flatMap fun B => B.vals.flatMap valAllSymBs) := by
      change ((Ω_rw.abs ++ [A]).flatMap fun B => B.vals.flatMap valAllSymBs).Perm _
      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hrw_fm]
      refine (List.perm_append_comm.trans ?_).trans hp0.symm
      exact ((MergeAbs.vals_symBs_perm' hm).append_right _).trans
        (by rw [List.append_assoc]; exact hp1.symm.append_left _)
    exact habs_perm.append_left _
  have hproj_some' : ∀ B ∈ Ω_r.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧
        (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro B hB p hp hnp
    rcases hmemR.mp hB with hB_rw | rfl
    · obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB_rw
      exact hproj_some C (hmem₂.mp hC2).1 p hp hnp
    · rcases MergeAbs.projs_mem hm hp with hp0 | hp1
      · exact hproj_some A₀ hmem₀ p hp0 hnp
      · exact hproj_some A₁ hmem₁ p hp1 hnp
  ihave HA_raw : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ' ctx' (fracsAbsReq' A.absId) (fracsAbsOut' A.absId) A
      (edgesExtraOuts edges A₀.absId ++ edgesExtraOuts edges A₁.absId)
      (edgesExtraIns edges A₀.absId ++ edgesExtraIns edges A₁.absId)
      (edgesExtraShrOuts edges A₀.absId ++ edgesExtraShrOuts edges A₁.absId)
      (edgesExtraShrIns edges A₀.absId ++ edgesExtraShrIns edges A₁.absId) $$ [HA₀ HA₁]
  · simp only [fracsAbsReq', fracsAbsOut', beq_self_eq_true, ↓reduceIte]
    iapply (OwnAbsEntryNested.mergeAbsWaits hm
      (hwf_wo.irrefl A₀ hmem₀) (hwf_wo.irrefl A₁ hmem₁)
      hnotA₀ hnotA₁
      hdisjWaits (hwf_wo.nodup A₀ hmem₀) (hwf_wo.nodup A₁ hmem₁)
      hnd_allIn₀ hnd_allIn₁ hnd_allInA hnd_allOut₀ hnd_allOut₁ hnd_allOutA
      hnoUncanc' hnoUncancProj hdbm hdisjProjBorrows huniqProjCancel
      hnoBoth_cons hw0_cons hw1_cons he0_nil he1_nil
      (hout_cons_all A₀ hmem₀) (hout_cons_all A₁ hmem₁)
      hresLoan_indep hback_rel)
    isplitl [HA₀]
    · iexact HA₀
    · iexact HA₁
  have hp_out_A : (edgesExtraOuts edges A₀.absId ++ edgesExtraOuts edges A₁.absId).Perm
      (edgesExtraOuts edges' A.absId) :=
    (edgesExtraOuts_remapMergeEdge_new A.absId A₀.absId A₁.absId
      hne hneA_edges (fun e he => (hnoEdge01 e he).1)).symm
  have hp_in_A : (edgesExtraIns edges A₀.absId ++ edgesExtraIns edges A₁.absId).Perm
      (edgesExtraIns edges' A.absId) :=
    (edgesExtraIns_remapMergeEdge_new A.absId A₀.absId A₁.absId
      hne hneA_edges (fun e he => (hnoEdge01 e he).2)).symm
  have hp_sout_A : (edgesExtraShrOuts edges A₀.absId ++ edgesExtraShrOuts edges A₁.absId).Perm
      (edgesExtraShrOuts edges' A.absId) :=
    (edgesExtraShrOuts_remapMergeEdge_new A.absId A₀.absId A₁.absId
      hne hneA_edges (fun e he => (hnoEdge01 e he).1)).symm
  have hp_sin_A : (edgesExtraShrIns edges A₀.absId ++ edgesExtraShrIns edges A₁.absId).Perm
      (edgesExtraShrIns edges' A.absId) :=
    (edgesExtraShrIns_remapMergeEdge_new A.absId A₀.absId A₁.absId
      hne hneA_edges (fun e he => (hnoEdge01 e he).2)).symm
  ihave HA : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ' ctx' (fracsAbsReq' A.absId) (fracsAbsOut' A.absId) A
      (edgesExtraOuts edges' A.absId) (edgesExtraIns edges' A.absId)
      (edgesExtraShrOuts edges' A.absId) (edgesExtraShrIns edges' A.absId) $$ [HA_raw]
  · iapply (ownAbsEntryNested_perm_extra hp_out_A hp_in_A
      (extraShrEval_perm hp_sout_A).mp (extraShrEval_perm hp_sin_A.symm).mp
      (fun h => (h ▸ hp_sout_A).nil_eq.symm) (fun h => (h ▸ hp_sin_A).nil_eq.symm))
    iexact HA_raw
  ihave Hrest_rw : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsAbsReq' fracsAbsOut' Ω_rw.abs
      (edgesExtraOuts edges') (edgesExtraIns edges')
      (edgesExtraShrOuts edges') (edgesExtraShrIns edges') $$ [Hrest]
  · have hrest_out : ∀ B ∈ Ω_rw.abs, (fun cid => (edgesExtraOuts edges cid).map
        (remapMergeExtraOut A.absId A₀.absId A₁.absId)) B.absId =
        edgesExtraOuts edges' B.absId := fun B hB => by
      obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB
      have hC_l := (hmem₂.mp hC2).1
      have hne0 := (hmem₂.mp hC2).2.1
      have hne1 := (hmem₂.mp hC2).2.2
      have hneA : C.absId ≠ A.absId := hfreshΩ C hC_l hne0 hne1
      exact (edgesExtraOuts_remapMergeEdge_other A.absId A₀.absId A₁.absId C.absId
        hneA hne0 hne1 edges).symm
    have hrest_in : ∀ B ∈ Ω_rw.abs, (fun cid => (edgesExtraIns edges cid).map
        (remapMergeExtraIn A.absId A₀.absId A₁.absId)) B.absId =
        edgesExtraIns edges' B.absId := fun B hB => by
      obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB
      have hC_l := (hmem₂.mp hC2).1
      have hne0 := (hmem₂.mp hC2).2.1
      have hne1 := (hmem₂.mp hC2).2.2
      have hneA : C.absId ≠ A.absId := hfreshΩ C hC_l hne0 hne1
      exact (edgesExtraIns_remapMergeEdge_other A.absId A₀.absId A₁.absId C.absId
        hneA hne0 hne1 edges).symm
    have hrest_sout : ∀ B ∈ Ω_rw.abs, edgesExtraShrOuts edges' B.absId =
        (edgesExtraShrOuts edges B.absId).map
          (fun p => (if p.1 == A₀.absId || p.1 == A₁.absId then A.absId else p.1, p.2)) := fun B hB => by
      obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB
      have hC_l := (hmem₂.mp hC2).1
      have hne0 := (hmem₂.mp hC2).2.1
      have hne1 := (hmem₂.mp hC2).2.2
      have hneA : C.absId ≠ A.absId := hfreshΩ C hC_l hne0 hne1
      exact edgesExtraShrOuts_remapMergeEdge_other A.absId A₀.absId A₁.absId C.absId
        hneA hne0 hne1 edges
    have hrest_sin : ∀ B ∈ Ω_rw.abs, edgesExtraShrIns edges' B.absId =
        (edgesExtraShrIns edges B.absId).map
          (fun p => (if p.1 == A₀.absId || p.1 == A₁.absId then A.absId else p.1, p.2)) := fun B hB => by
      obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB
      have hC_l := (hmem₂.mp hC2).1
      have hne0 := (hmem₂.mp hC2).2.1
      have hne1 := (hmem₂.mp hC2).2.2
      have hneA : C.absId ≠ A.absId := hfreshΩ C hC_l hne0 hne1
      exact edgesExtraShrIns_remapMergeEdge_other A.absId A₀.absId A₁.absId C.absId
        hneA hne0 hne1 edges
    ihave Hrest0 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω₂.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Hrest]
    · dsimp only [Ω₂, LLBCSharp.State.removeAbs]; iexact Hrest
    ihave Hrest1 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsAbsReq fracsAbsOut Ω_rw.abs
        (fun cid => (edgesExtraOuts edges cid).map (remapMergeExtraOut A.absId A₀.absId A₁.absId))
        (fun cid => (edgesExtraIns edges cid).map (remapMergeExtraIn A.absId A₀.absId A₁.absId))
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Hrest0]
    · dsimp only [Ω_rw, LLBCSharp.State.rewriteWaitsOnAll]
      iapply (OwnAbsListNested.remapWaitingBacksCore hne hresLoan_indep hrem₁)
      iexact Hrest0
    ihave Hrest2 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsAbsReq' fracsAbsOut' Ω_rw.abs
        (fun cid => (edgesExtraOuts edges cid).map (remapMergeExtraOut A.absId A₀.absId A₁.absId))
        (fun cid => (edgesExtraIns edges cid).map (remapMergeExtraIn A.absId A₀.absId A₁.absId))
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Hrest1]
    · iapply (OwnAbsListNested.congr_fracs_join
        (q₀ := fracsAbsReq) (q₁ := fracsAbsReq') (f₀ := fracsAbsOut) (f₁ := fracsAbsOut')
        (abs := Ω_rw.abs)
        (fun B hB => by
          have hneB : B.absId ≠ A.absId := fun he => hfreshA_rw (he ▸ List.mem_map_of_mem hB)
          simp [fracsAbsReq', hneB])
        (fun B hB => by
          have hneB : B.absId ≠ A.absId := fun he => hfreshA_rw (he ▸ List.mem_map_of_mem hB)
          simp [fracsAbsOut', hneB]))
      iexact Hrest1
    dsimp only [OwnAbsListNested]
    iapply (BI.BigSepL.bigSepL_mono
      (Φ := fun _ B => OwnAbsEntryNested γt M L S S_sym ρ' ctx'
        (fracsAbsReq' B.absId) (fracsAbsOut' B.absId) B
        ((fun cid => (edgesExtraOuts edges cid).map (remapMergeExtraOut A.absId A₀.absId A₁.absId)) B.absId)
        ((fun cid => (edgesExtraIns edges cid).map (remapMergeExtraIn A.absId A₀.absId A₁.absId)) B.absId)
        (edgesExtraShrOuts edges B.absId) (edgesExtraShrIns edges B.absId))
      fun {_ B} hk => ?_)
    · have hBm := List.mem_of_getElem? hk
      rw [← hrest_out B hBm, ← hrest_in B hBm]
      exact ownAbsEntryNested_perm_extra .rfl .rfl
        (by rw [hrest_sout B hBm, extraShrEval_map_fst (f := fun id =>
          if id == A₀.absId || id == A₁.absId then A.absId else id)])
        (by rw [hrest_sin B hBm, extraShrEval_map_fst (f := fun id =>
          if id == A₀.absId || id == A₁.absId then A.absId else id)])
        (fun h => by simp [hrest_sout B hBm, h])
        (fun h => by simp [hrest_sin B hBm, h])
    · iexact Hrest2
  imodintro
  iexists ctx', ρ', fracsAbsReq', fracsAbsOut'
  isplitl []
  · ipureintro; exact ⟨hwf_wo', hwf_pp', hρ_vars, rfl⟩
  isplitr [Hwp]
  · iexists edges'
    isplitl []
    · ipureintro
      refine ⟨⟨hnd_r, hsb_perm.nodup_iff.mpr hsb_nd,
        (fun σ hm_s => hsb_some σ (hsb_perm.mem_iff.mp hm_s)), hproj_some',
        hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hedges'⟩
      · intro ℓ ⟨id, v, hget, hcls⟩
        have hcn : rem₁ ℓ = none := hrem₁_none ℓ (Bool.eq_false_iff.mpr fun h0 => by
          have := (hu ℓ).2.2.2
          exact this ⟨⟨id, v, hget, val_containsLoanShr_pos hcls⟩, abs_containsLoanShr_pos hmem₀ h0⟩)
        have h00 := hshr_e ℓ ⟨id, v, hget, hcls⟩
        rw [hFt ℓ, hcn, optQpAdd_none_right] at h00
        exact h00
      · intro ℓ B hB hc
        rcases hmemR.mp hB with hB_rw | rfl
        · obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB_rw
          have hneA : C.absId ≠ A.absId := fun he => hfreshA₂ (he ▸ List.mem_map_of_mem hC2)
          have hC_l := (hmem₂.mp hC2).1
          have hneC0 : A₀.absId ≠ C.absId := (hmem₂.mp hC2).2.1.symm
          simp only [fracsAbsReq', LLBCSharp.RegionAbs.rewriteWaitsOn, beq_false_of_ne hneA,
            Bool.false_eq_true, ↓reduceIte]
          have hcn : rem₁ ℓ = none := hrem₁_none ℓ (Bool.eq_false_iff.mpr fun h0 => by
            have hndA : Ω_l.abs.Nodup :=
      List.Pairwise.of_map LLBCSharp.RegionAbs.absId (fun {_ _} h he => h (congrArg _ he)) hnd
            have hneA0C : A₀ ≠ C := fun h => hneC0 (congrArg LLBCSharp.RegionAbs.absId h)
            have hsum := list_sum_add_of_nodup (fun X => LLBCSharp.listSumCnt (LLBCSharp.Val.countLoanShr ℓ) X.vals)
              hndA hmem₀ hC_l hneA0C
            have hc' : C.containsLoanShr ℓ = Bool.true := hc
            have hp0 := regionAbs_listSumCnt_loanShr_pos h0
            have hpC := regionAbs_listSumCnt_loanShr_pos hc'
            have hamo := (hu ℓ).2.2.1
            dsimp only [LLBCSharp.absSumCnt] at hamo
            omega)
          have h00 := hshr_a ℓ C hC_l hc
          rw [hFt ℓ, hcn, optQpAdd_none_right] at h00
          exact h00
        · simp only [fracsAbsReq', beq_self_eq_true, ↓reduceIte, FracMap.add_apply]
          rcases MergeAbs.containsLoanShr_imp hm hc with h0 | h1
          · have h1n : A₁.containsLoanShr ℓ = Bool.false := by
              rw [Bool.eq_false_iff]; intro h1
              have hndA : Ω_l.abs.Nodup :=
      List.Pairwise.of_map LLBCSharp.RegionAbs.absId (fun {_ _} h he => h (congrArg _ he)) hnd
              have hneA01 : A₀ ≠ A₁ := fun h => hne (congrArg LLBCSharp.RegionAbs.absId h)
              have hsum := list_sum_add_of_nodup (fun X => LLBCSharp.listSumCnt (LLBCSharp.Val.countLoanShr ℓ) X.vals)
                hndA hmem₀ hmem₁ hneA01
              have hp0 := regionAbs_listSumCnt_loanShr_pos h0
              have hp1 := regionAbs_listSumCnt_loanShr_pos h1
              have hamo := (hu ℓ).2.2.1
              dsimp only [LLBCSharp.absSumCnt] at hamo
              omega
            rw [hqreq_none hqdom₁ ℓ h1n, optQpAdd_none_right]
            have h00 := hshr_a ℓ A₀ hmem₀ h0
            rw [hFt ℓ] at h00
            exact optQpLe_optQpSub h00
          · have h0n : A₀.containsLoanShr ℓ = Bool.false := by
              rw [Bool.eq_false_iff]; intro h0
              have hndA : Ω_l.abs.Nodup :=
      List.Pairwise.of_map LLBCSharp.RegionAbs.absId (fun {_ _} h he => h (congrArg _ he)) hnd
              have hneA01 : A₀ ≠ A₁ := fun h => hne (congrArg LLBCSharp.RegionAbs.absId h)
              have hsum := list_sum_add_of_nodup (fun X => LLBCSharp.listSumCnt (LLBCSharp.Val.countLoanShr ℓ) X.vals)
                hndA hmem₀ hmem₁ hneA01
              have hp0 := regionAbs_listSumCnt_loanShr_pos h0
              have hp1 := regionAbs_listSumCnt_loanShr_pos h1
              have hamo := (hu ℓ).2.2.1
              dsimp only [LLBCSharp.absSumCnt] at hamo
              omega
            have hcn : rem₁ ℓ = none := hrem₁_none ℓ h0n
            rw [hqreq_none hqdom₀ ℓ h0n, hcn, optQpSub_none_left, optQpAdd_none_left]
            have h11 := hshr_a ℓ A₁ hmem₁ h1
            rw [hFt ℓ, hcn, optQpAdd_none_right] at h11
            exact h11
      · intro ℓ q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
        have hcn : rem₁ ℓ = none := hrem₁_none ℓ (Bool.eq_false_iff.mpr fun h => hnoc (.inr ⟨A₀, hmem₀, h⟩))
        refine ⟨hcbr_imp ℓ hbor hnoc, fun hc => hnoc (hcl_imp ℓ hc), ?_⟩
        rw [hFt ℓ, hcn, optQpAdd_none_right] at hft; exact hft
      · intro ℓ hs; apply hS ℓ
        rw [hFt ℓ]
        cases hft' : FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_r.env fracsEnv) (foldAbsFrac Ω_r.abs fracsAbsOut')) ℓ with
        | none =>
          simp only [FracMap.add_apply] at hs hft'
          rw [hft'] at hs; simp at hs
        | some _ => cases rem₁ ℓ <;> simp [optQpAdd]
      · intro ℓ v_shr hf
        obtain ⟨u_pl, hv_s, hSℓ, hns, hmv⟩ := hval ℓ v_shr ((hfind_st ℓ).symm.trans hf)
        exact ⟨u_pl, hv_s, hSℓ, hns, hmv.congr_env fun σ _ => by rw [hρ_vars]⟩
      · exact (hagree.congr_env (fun σ _ => by rw [hρ_vars])).congr_state
          (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ)
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
        exact ⟨hcl_pin ℓ hcl hnshr hnmut, fun hc => hnshr (hcl_imp ℓ hc), fun hc => hnmut (hclm_imp ℓ hc), hLeq⟩
      · exact hS_ext
      · intro P hP
        have hfind_app_fst : ∀ (l₁ l₂ : List (AbsId × List DataTy)) {cid : AbsId},
            cid ∈ l₁.map Prod.fst →
            ((l₁ ++ l₂).find? (fun p => p.1 == cid)).elim [] Prod.snd =
              (l₁.find? (fun p => p.1 == cid)).elim [] Prod.snd := by
          intro l₁ l₂ cid hmem
          induction l₁ with
          | nil => cases hmem
          | cons hd tl ih =>
            simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with rfl | htl
            · simp [List.find?]
            · by_cases he : hd.1 == cid
              · simp [List.find?, he]
              · have hef : (hd.1 == cid) = false := Bool.eq_false_iff.mpr he
                rw [List.cons_append, List.find?, List.find?, hef]
                exact ih htl
        have hfind_rwA : ∀ (l : List (AbsId × List DataTy)),
            (A.absId ∈ l.map Prod.fst → A.absId = A₀.absId ∨ A.absId = A₁.absId) →
            ¬ (A₀.absId ∈ l.map Prod.fst ∧ A₁.absId ∈ l.map Prod.fst) →
            ((l.map (fun p => (rwMergeId A.absId A₀.absId A₁.absId p.1, p.2))).find?
                (fun p => p.1 == A.absId)).elim [] Prod.snd =
              (l.find? (fun p => p.1 == A₀.absId)).elim [] Prod.snd ++
                (l.find? (fun p => p.1 == A₁.absId)).elim [] Prod.snd := by
          intro l hna hnb
          induction l with
          | nil => rfl
          | cons hd tl ih =>
            have hna' : A.absId ∈ tl.map Prod.fst → A.absId = A₀.absId ∨ A.absId = A₁.absId :=
              fun h => hna (List.mem_cons_of_mem _ h)
            have hnb' : ¬ (A₀.absId ∈ tl.map Prod.fst ∧ A₁.absId ∈ tl.map Prod.fst) :=
              fun ⟨h0, h1⟩ => hnb ⟨List.mem_cons_of_mem _ h0, List.mem_cons_of_mem _ h1⟩
            by_cases h0 : hd.1 = A₀.absId
            · have hn1 : A₁.absId ∉ tl.map Prod.fst := fun h =>
                hnb ⟨List.mem_cons.mpr (.inl h0.symm), List.mem_cons_of_mem _ h⟩
              have hnone1 : tl.find? (fun p => p.1 == A₁.absId) = none := by
                rw [List.find?_eq_none]; intro p hp
                exact ne_eq _ _ |>.mpr (fun he => hn1 (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp he⟩))
              rw [List.map_cons, List.find?, List.find?, List.find?]
              simp only [h0, rwMergeId_left, beq_self_eq_true, beq_false_of_ne hne, hnone1]
              dsimp only [Option.elim]; exact (List.append_nil _).symm
            · by_cases h1 : hd.1 = A₁.absId
              · have hn0 : A₀.absId ∉ tl.map Prod.fst := fun h =>
                  hnb ⟨List.mem_cons_of_mem _ h, List.mem_cons.mpr (.inl h1.symm)⟩
                have hnone0 : tl.find? (fun p => p.1 == A₀.absId) = none := by
                  rw [List.find?_eq_none]; intro p hp
                  exact ne_eq _ _ |>.mpr (fun he => hn0 (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp he⟩))
                rw [List.map_cons, List.find?, List.find?, List.find?]
                simp only [h1, rwMergeId_right hne, beq_self_eq_true, beq_false_of_ne hne.symm, hnone0]
                rfl
              · have hhd_nA : hd.1 ≠ A.absId := fun h => by
                  rcases hna (List.mem_cons.mpr (.inl h.symm)) with he | he
                  · exact h0 (h.trans he)
                  · exact h1 (h.trans he)
                simp only [List.map_cons, List.find?, rwMergeId_other h0 h1,
                  beq_false_of_ne hhd_nA, beq_false_of_ne h0, beq_false_of_ne h1]
                exact ih hna' hnb'
        have hfind_rw_other : ∀ (l : List (AbsId × List DataTy)) {cid : AbsId},
            cid ≠ A.absId → cid ≠ A₀.absId → cid ≠ A₁.absId →
            ((l.map (fun p => (rwMergeId A.absId A₀.absId A₁.absId p.1, p.2))).find?
                (fun p => p.1 == cid)).elim [] Prod.snd =
              (l.find? (fun p => p.1 == cid)).elim [] Prod.snd := by
          intro l cid hA h0 h1
          induction l with
          | nil => rfl
          | cons hd tl ih =>
            rw [List.map_cons, List.find?, List.find?]
            have heq_b : (rwMergeId A.absId A₀.absId A₁.absId hd.1 == cid) = (hd.1 == cid) := by
              by_cases ha0 : hd.1 = A₀.absId
              · simp [ha0, rwMergeId_left, beq_false_of_ne hA.symm, beq_false_of_ne h0.symm]
              · by_cases ha1 : hd.1 = A₁.absId
                · simp [ha1, rwMergeId_right hne, beq_false_of_ne hA.symm, beq_false_of_ne h1.symm]
                · simp [rwMergeId_other ha0 ha1]
            rw [heq_b]; cases hd.1 == cid
            · exact ih
            · rfl
        have hnodup_map_on : ∀ (f : AbsId → AbsId) (l : List AbsId),
            (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup := by
          intro f l hinj hndl
          induction l with
          | nil => simp
          | cons x xs ih =>
            obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hndl
            refine List.nodup_cons.mpr ⟨?_, ih (fun a ha b hb =>
              hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hxs⟩
            simp only [List.mem_map]; rintro ⟨y, hy, hfy⟩
            exact hx (hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hfy ▸ hy)
        rcases hmemR.mp hP with hP_rw | hPA
        · obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hP_rw
          have hC_l := (hmem₂.mp hC2).1
          have hne0 := (hmem₂.mp hC2).2.1
          have hne1 := (hmem₂.mp hC2).2.2
          have hneA : C.absId ≠ A.absId := hfreshΩ C hC_l hne0 hne1
          let rw := rwMergeId A.absId A₀.absId A₁.absId
          have hcons_rw : ctx'.consumers C.absId = (ctx.consumers C.absId).map rw := by
            dsimp only [ctx', mergeWaitsCtx]; rw [beq_false_of_ne hneA]; rfl
          have hP_cons : ((C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId).consumers =
              (ctx.consumers C.absId).map rw := by
            simp only [LLBCSharp.RegionAbs.rewriteWaitsOn_consumers, List.map_map]
            rw [(hperEdge C hC_l).2.2.2]; rfl
          have hnotA_c : ∀ c ∈ ctx.consumers C.absId, c ≠ A₀.absId → c ≠ A₁.absId → c ≠ A.absId := by
            intro c hc h0 h1
            obtain ⟨D, hD, rfl, _⟩ := (hperEdge C hC_l).2.1 c |>.mp hc
            exact hfreshΩ D hD h0 h1
          have hnoBoth_c : ¬ (A₀.absId ∈ ctx.consumers C.absId ∧ A₁.absId ∈ ctx.consumers C.absId) := by
            rintro ⟨hc0, hc1⟩
            rw [hcons_iff hC_l hmem₀] at hc0
            rw [hcons_iff hC_l hmem₁] at hc1
            exact hdisjWaits C.absId hc0 hc1
          have hP_absId : ((C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId).absId = C.absId := rfl
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hP_absId, hcons_rw]
            refine hnodup_map_on rw (ctx.consumers C.absId) (fun x hx y hy hxy => ?_) (hperEdge C hC_l).1
            dsimp only [rw] at hxy
            by_cases hx0 : x = A₀.absId
            · subst hx0; rw [rwMergeId_left] at hxy
              by_cases hy0 : y = A₀.absId
              · exact hy0.symm
              · by_cases hy1 : y = A₁.absId
                · exact False.elim (hnoBoth_c ⟨hx, hy1 ▸ hy⟩)
                · rw [rwMergeId_other hy0 hy1] at hxy
                  exact False.elim (hnotA_c y hy hy0 hy1 hxy.symm)
            · by_cases hx1 : x = A₁.absId
              · subst hx1; rw [rwMergeId_right hne] at hxy
                by_cases hy0 : y = A₀.absId
                · exact False.elim (hnoBoth_c ⟨hy0 ▸ hy, hx⟩)
                · by_cases hy1 : y = A₁.absId
                  · exact hy1.symm
                  · rw [rwMergeId_other hy0 hy1] at hxy
                    exact False.elim (hnotA_c y hy hy0 hy1 hxy.symm)
              · rw [rwMergeId_other hx0 hx1] at hxy
                by_cases hy0 : y = A₀.absId
                · subst hy0; rw [rwMergeId_left] at hxy; exact False.elim (hnotA_c x hx hx0 hx1 hxy)
                · by_cases hy1 : y = A₁.absId
                  · subst hy1; rw [rwMergeId_right hne] at hxy; exact False.elim (hnotA_c x hx hx0 hx1 hxy)
                  · rw [rwMergeId_other hy0 hy1] at hxy; exact hxy
          · intro cid
            rw [hP_absId, hcons_rw, List.mem_map]
            constructor
            · rintro ⟨d, hd, rfl⟩
              obtain ⟨D₀, hD₀, hD0_id, hCw⟩ := (hperEdge C hC_l).2.1 d |>.mp hd
              by_cases hd0 : d = A₀.absId
              · have hDA : D₀ = A₀ := heq_abs hD₀ hmem₀ (hD0_id.trans hd0)
                subst hd0 hDA
                refine ⟨A, hmemR.mpr (.inr rfl), ?_, ?_⟩
                · dsimp only [rw]; rw [rwMergeId_left]
                · rw [hwaits_eq]; exact List.mem_append_left _ hCw
              · by_cases hd1 : d = A₁.absId
                · have hDA : D₀ = A₁ := heq_abs hD₀ hmem₁ (hD0_id.trans hd1)
                  subst hd1 hDA
                  refine ⟨A, hmemR.mpr (.inr rfl), ?_, ?_⟩
                  · dsimp only [rw]; rw [rwMergeId_right hne]
                  · rw [hwaits_eq]; exact List.mem_append_right _ hCw
                · have hne0' : D₀.absId ≠ A₀.absId := hD0_id ▸ hd0
                  have hne1' : D₀.absId ≠ A₁.absId := hD0_id ▸ hd1
                  refine ⟨(D₀.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
                    hmemR.mpr (.inl (hmem_rw.mpr ⟨D₀, hmem₂.mpr ⟨hD₀, hne0', hne1'⟩, rfl⟩)), ?_, ?_⟩
                  · change D₀.absId = rw d; dsimp only [rw]; rw [hD0_id, rwMergeId_other hd0 hd1]
                  · simp only [LLBCSharp.RegionAbs.rewriteWaitsOn, List.mem_map]
                    exact ⟨if C.absId == A₀.absId then A.absId else C.absId, ⟨C.absId, hCw, rfl⟩,
                      by simp [beq_false_of_ne hne0, beq_false_of_ne hne1]⟩
            · rintro ⟨D, hD, rfl, hCw⟩
              rcases hmemR.mp hD with hD_rw | rfl
              · obtain ⟨D₀, hD2, rfl⟩ := hmem_rw.mp hD_rw
                have hD0_l := (hmem₂.mp hD2).1
                have hd0 := (hmem₂.mp hD2).2.1
                have hd1 := (hmem₂.mp hD2).2.2
                simp only [LLBCSharp.RegionAbs.rewriteWaitsOn, List.mem_map] at hCw
                obtain ⟨w₁, ⟨w, hw, rfl⟩, hw_eq⟩ := hCw
                have hw0 : w ≠ A₀.absId := by
                  intro h; subst h; simp only [beq_self_eq_true, ↓reduceIte] at hw_eq
                  split at hw_eq <;> exact hneA hw_eq.symm
                have hw1 : w ≠ A₁.absId := by
                  intro h; subst h; simp [hne.symm] at hw_eq
                  exact hneA hw_eq.symm
                have hwC : w = C.absId := by
                  simpa [beq_false_of_ne hw0, beq_false_of_ne hw1] using hw_eq
                refine ⟨D₀.absId, (hcons_iff hC_l hD0_l).mpr (hwC ▸ hw), ?_⟩
                dsimp only [rw]; exact rwMergeId_other hd0 hd1
              · rw [hwaits_eq, List.mem_append] at hCw
                rcases hCw with hC0 | hC1
                · exact ⟨A₀.absId, (hcons_iff hC_l hmem₀).mpr hC0, rwMergeId_left ..⟩
                · exact ⟨A₁.absId, (hcons_iff hC_l hmem₁).mpr hC1, rwMergeId_right hne⟩
          · intro cid
            rw [hP_absId]
            have hedge_rw : ((C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId).edgeOutTys =
                C.edgeOutTys.map (fun p => (rw p.1, p.2)) := by
              simp only [LLBCSharp.RegionAbs.rewriteWaitsOn_edgeOutTys, List.map_map]; rfl
            have hA_in_c : A.absId ∈ C.edgeOutTys.map Prod.fst → A.absId = A₀.absId ∨ A.absId = A₁.absId := by
              change A.absId ∈ C.consumers → _
              rw [← (hperEdge C hC_l).2.2.2]
              intro hc
              by_cases h0 : A.absId = A₀.absId
              · exact .inl h0
              · by_cases h1 : A.absId = A₁.absId
                · exact .inr h1
                · exact False.elim (hnotA_c A.absId hc h0 h1 rfl)
            have hnb_c : ¬ (A₀.absId ∈ C.edgeOutTys.map Prod.fst ∧ A₁.absId ∈ C.edgeOutTys.map Prod.fst) := by
              change ¬ (A₀.absId ∈ C.consumers ∧ A₁.absId ∈ C.consumers)
              rw [← (hperEdge C hC_l).2.2.2]; exact hnoBoth_c
            by_cases hcidA : cid = A.absId
            · subst hcidA
              dsimp only [ctx', mergeWaitsCtx]
              simp only [beq_false_of_ne hneA, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
              rw [(hperEdge C hC_l).2.2.1 A₀.absId, (hperEdge C hC_l).2.2.1 A₁.absId]
              dsimp only [LLBCSharp.RegionAbs.edgeOutTysFor]
              rw [hedge_rw]
              exact (hfind_rwA C.edgeOutTys hA_in_c hnb_c).symm
            · by_cases hcid01 : cid = A₀.absId ∨ cid = A₁.absId
              · have hbeq01 : (cid == A₀.absId || cid == A₁.absId) = Bool.true := by
                  rcases hcid01 with rfl | rfl <;> simp
                have hlhs : ctx'.edgeChildTys C.absId cid = [] := by
                  dsimp only [ctx', mergeWaitsCtx]
                  simp [beq_false_of_ne hneA, beq_false_of_ne hcidA, hbeq01]
                rw [hlhs]; symm
                apply LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem
                rw [hP_cons, List.mem_map]
                rintro ⟨x, hx, hxeq⟩
                dsimp only [rw] at hxeq
                by_cases hx0 : x = A₀.absId
                · rw [hx0, rwMergeId_left] at hxeq; exact hcidA hxeq.symm
                · by_cases hx1 : x = A₁.absId
                  · rw [hx1, rwMergeId_right hne] at hxeq; exact hcidA hxeq.symm
                  · rw [rwMergeId_other hx0 hx1] at hxeq
                    rcases hcid01 with rfl | rfl
                    · exact hx0 hxeq
                    · exact hx1 hxeq
              · have hcid0 : cid ≠ A₀.absId := fun h => hcid01 (.inl h)
                have hcid1 : cid ≠ A₁.absId := fun h => hcid01 (.inr h)
                have hlhs : ctx'.edgeChildTys C.absId cid = ctx.edgeChildTys C.absId cid := by
                  dsimp only [ctx', mergeWaitsCtx]
                  simp [beq_false_of_ne hneA, beq_false_of_ne hcidA,
                    beq_false_of_ne hcid0, beq_false_of_ne hcid1]
                rw [hlhs, (hperEdge C hC_l).2.2.1 cid]
                dsimp only [LLBCSharp.RegionAbs.edgeOutTysFor]
                rw [hedge_rw]
                exact (hfind_rw_other C.edgeOutTys hcidA hcid0 hcid1).symm
          · rw [hP_absId, hcons_rw, hP_cons]
        · rw [hPA]
          have hA_edges := LLBCSharp.MergeAbs.edgeOutTys_eq hm
          have hA_cons : A.consumers = A₀.consumers ++ A₁.consumers := by
            dsimp only [LLBCSharp.RegionAbs.consumers]; rw [hA_edges, List.map_append]
          have hcons_A : ctx'.consumers A.absId = A.consumers := by
            dsimp only [ctx', mergeWaitsCtx]
            simp only [beq_self_eq_true, ↓reduceIte]
            rw [(hperEdge A₀ hmem₀).2.2.2, (hperEdge A₁ hmem₁).2.2.2, hA_cons]
          refine ⟨?_, ?_, ?_, hcons_A⟩
          · rw [hcons_A, hA_cons]
            refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
            · rw [← (hperEdge A₀ hmem₀).2.2.2]; exact (hperEdge A₀ hmem₀).1
            · rw [← (hperEdge A₁ hmem₁).2.2.2]; exact (hperEdge A₁ hmem₁).1
            · intro c hc0 c' hc1 heq
              rw [← (hperEdge A₀ hmem₀).2.2.2] at hc0
              rw [← (hperEdge A₁ hmem₁).2.2.2] at hc1
              exact hnoBoth_cons c hc0 (heq ▸ hc1)
          · intro cid
            dsimp only [ctx', mergeWaitsCtx]
            simp only [beq_self_eq_true, ↓reduceIte, List.mem_append]
            constructor
            · rintro (hc0 | hc1)
              · obtain ⟨D₀, hD₀, rfl, h0w⟩ := (hperEdge A₀ hmem₀).2.1 cid |>.mp hc0
                have hne0' : D₀.absId ≠ A₀.absId := fun h => hwf_wo.irrefl D₀ hD₀ (h ▸ h0w)
                have hne1' : D₀.absId ≠ A₁.absId := fun h => by
                  obtain ⟨_, hrk, _⟩ := hsameRank
                  have := hrk D₀ hD₀ A₀.absId h0w
                  rw [h] at this; omega
                refine ⟨(D₀.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
                  hmemR.mpr (.inl (hmem_rw.mpr ⟨D₀, hmem₂.mpr ⟨hD₀, hne0', hne1'⟩, rfl⟩)), rfl, ?_⟩
                simp only [LLBCSharp.RegionAbs.rewriteWaitsOn, List.mem_map]
                exact ⟨A.absId, ⟨A₀.absId, h0w, by simp⟩, by simp⟩
              · obtain ⟨D₁, hD₁, rfl, h1w⟩ := (hperEdge A₁ hmem₁).2.1 cid |>.mp hc1
                have hne0' : D₁.absId ≠ A₀.absId := fun h => by
                  obtain ⟨_, hrk, _⟩ := hsameRank
                  have := hrk D₁ hD₁ A₁.absId h1w
                  rw [h] at this; omega
                have hne1' : D₁.absId ≠ A₁.absId := fun h => hwf_wo.irrefl D₁ hD₁ (h ▸ h1w)
                refine ⟨(D₁.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
                  hmemR.mpr (.inl (hmem_rw.mpr ⟨D₁, hmem₂.mpr ⟨hD₁, hne0', hne1'⟩, rfl⟩)), rfl, ?_⟩
                simp only [LLBCSharp.RegionAbs.rewriteWaitsOn, List.mem_map]
                exact ⟨if A₁.absId == A₀.absId then A.absId else A₁.absId, ⟨A₁.absId, h1w, rfl⟩,
                  by simp [beq_false_of_ne hne.symm]⟩
            · rintro ⟨D, hD, rfl, hAw⟩
              rcases hmemR.mp hD with hD_rw | rfl
              · obtain ⟨D₀, hD2, rfl⟩ := hmem_rw.mp hD_rw
                have hD0_l := (hmem₂.mp hD2).1
                simp only [LLBCSharp.RegionAbs.rewriteWaitsOn, List.mem_map] at hAw
                obtain ⟨w₁, ⟨w, hw, rfl⟩, hw_eq⟩ := hAw
                by_cases hw0 : w = A₀.absId
                · exact .inl ((hcons_iff hmem₀ hD0_l).mpr (hw0 ▸ hw))
                · by_cases hw1 : w = A₁.absId
                  · exact .inr ((hcons_iff hmem₁ hD0_l).mpr (hw1 ▸ hw))
                  · simp only [beq_false_of_ne hw0, beq_false_of_ne hw1, Bool.false_eq_true,
                      ↓reduceIte] at hw_eq
                    exact absurd hw_eq (hnotA_mem D₀ hD0_l w hw hw0 hw1)
              · rw [hwaits_eq, List.mem_append] at hAw
                exact hAw.elim (fun h => absurd h hnotA₀) (fun h => absurd h hnotA₁)
          · intro cid
            dsimp only [ctx', mergeWaitsCtx]
            simp only [beq_self_eq_true, ↓reduceIte]
            rw [(hperEdge A₀ hmem₀).2.2.1 cid, (hperEdge A₁ hmem₁).2.2.1 cid]
            dsimp only [LLBCSharp.RegionAbs.edgeOutTysFor]
            rw [hA_edges]
            by_cases hc0 : cid ∈ A₀.consumers
            · have hc1 : cid ∉ A₁.consumers := by
                rw [← (hperEdge A₀ hmem₀).2.2.2] at hc0
                rw [← (hperEdge A₁ hmem₁).2.2.2]
                exact hnoBoth_cons cid hc0
              have h1_nil : A₁.edgeOutTysFor cid = [] := LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem hc1
              dsimp only [LLBCSharp.RegionAbs.edgeOutTysFor] at h1_nil
              rw [h1_nil, List.append_nil]
              exact (hfind_app_fst A₀.edgeOutTys A₁.edgeOutTys hc0).symm
            · have h0_nil : A₀.edgeOutTysFor cid = [] := LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem hc0
              dsimp only [LLBCSharp.RegionAbs.edgeOutTysFor] at h0_nil
              rw [h0_nil, List.nil_append]
              exact (LLBCSharp.RegionAbs.edgeOutTys_find?_append_of_not_mem A₀.edgeOutTys A₁.edgeOutTys hc0).symm
    · isplitl [Henv]
      · dsimp only [Ω_r, LLBCSharp.State.pushAbs, LLBCSharp.State.rewriteWaitsOnAll,
          LLBCSharp.State.removeAbs]
        iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} _ => ?_) $$ Henv
        exact OwnIdEntry.congr_env (fun _ => by rw [hρ_vars]) fun σ _ => by rw [hρ_vars]
      isplitl [Hrest_rw HA]
      · dsimp only [Ω_r, LLBCSharp.State.pushAbs]
        iapply (OwnAbsListNested.pushAbs_join Ω_rw.abs A).mpr
        isplitl [Hrest_rw]
        · iexact Hrest_rw
        · iexact HA
      isplitl [Hpool]; · iexact Hpool
      · iapply (symRawShrBagOf_perm (hsb_perm.symm)).mp; iexact Hsb
  · iexact Hwp

end JoinNestedHelpers

end LeanDev.LLBCSharp.IrisWP
