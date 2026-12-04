import LeanDev.LLBCSharp.IrisWP.StateRelSoundProj
import LeanDev.LLBCSharp.IrisWP.LLBCBridgeRules

/-!
# `StateRelITree` Live Soundness Helpers (`StateRelSound`)

Shared ownership, fraction accounting, hole evaluation, and reborrow helpers
supporting `LLBCSharp` symbolic soundness proofs.
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

/-! ## Hole Evaluation & Ownership Helpers -/

section StateRelHelpers

private theorem evalHolePrevData?_of_dataValLookup? {ρ : DataEnv} {h : Hole} {id : Ident}
    {hv_root hu : DataVal} (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hρ : ρ.lookup? (identKey id) = some hv_root)
    (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    evalHolePrevData? ρ h = some hu := by
  induction h generalizing hu with
  | id x =>
    dsimp only [Hole.root] at hr; cases hr
    dsimp only [holeToValHole, dataValLookup?] at hlk; cases hlk
    exact hρ
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h δ ih =>
    cases δ <;>
      simp only [Hole.insideAbs, Hole.root, holeToValHole, evalHolePrevData?, dataValLookup?] at hna hr hlk ⊢
    all_goals first
      | exact ih hna hr hlk
      | (cases hprev : dataValLookup? hv_root (holeToValHole h) with
         | none => rw [hprev] at hlk; cases hlk
         | some w =>
           rw [ih hna hr hprev]; rw [hprev] at hlk
           cases w <;> simp_all [fstDataOpt, sndDataOpt, inlDataOpt, inrDataOpt])

theorem evalValData_of_isPlainVal {Ω : State} {ρ : DataEnv} {v : Val}
    (hplain : v.isPlainVal = Bool.true)
    (hsym : ∀ σ τ, valContainsSymWithTy v σ τ = Bool.true →
      ∃ hv, ρ.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)) :
    ∃ hv, EvalValData Ω ρ v (some hv) ∧ DataValHasTy hv (eraseTyData v.ty) := by
  induction v with
  | lit l =>
    refine ⟨.lit (evalLitData l), .lit l, ?_⟩
    cases l <;> constructor
  | rawPtr bi off τ =>
    exact ⟨.rawPtr bi off, .rawPtr bi off τ, .rawPtr bi off⟩
  | sym σ τ =>
    obtain ⟨hv, hρ, hty⟩ := hsym σ τ (by simp [valContainsSymWithTy])
    exact ⟨hv, by rw [← hρ]; exact .sym σ τ, hty⟩
  | left v' τ₁ ih =>
    obtain ⟨hv, hev, hty⟩ := ih hplain fun σ τ hc => hsym σ τ (by simpa [valContainsSymWithTy] using hc)
    exact ⟨.inl hv, .left τ₁ hev, .inl hty⟩
  | right v' τ₀ ih =>
    obtain ⟨hv, hev, hty⟩ := ih hplain fun σ τ hc => hsym σ τ (by simpa [valContainsSymWithTy] using hc)
    exact ⟨.inr hv, .right τ₀ hev, .inr hty⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    obtain ⟨hv₀, hev₀, hty₀⟩ := ih₀ hplain.1 fun σ τ hc => hsym σ τ (by simp [valContainsSymWithTy, hc])
    obtain ⟨hv₁, hev₁, hty₁⟩ := ih₁ hplain.2 fun σ τ hc => hsym σ τ (by simp [valContainsSymWithTy, hc])
    exact ⟨.pair hv₀ hv₁, .pair hev₀ hev₁, .pair hty₀ hty₁⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

end StateRelHelpers

/-! ## Shared Reborrow, Fraction Accounting & Rewriting Helpers -/

section StateRelConstructors

def srQv (x : Option ShrFrac) (p : List LLBC.ValStep) : Rat :=
  ((optToNFrac x).fn p).val

theorem srQv_nonneg (x : Option ShrFrac) (p : List LLBC.ValStep) : 0 ≤ srQv x p :=
  ((optToNFrac x).fn p).property

theorem srQv_none (p : List LLBC.ValStep) : srQv none p = 0 := by
  dsimp only [srQv, optToNFrac]; rfl

theorem srQv_add (x y : Option ShrFrac) (p : List LLBC.ValStep) :
    srQv (optQpAdd x y) p = srQv x p + srQv y p := by
  cases x with
  | none => simp only [srQv_none, optQpAdd]; grind
  | some qx =>
    cases y with
    | none => simp only [srQv_none, optQpAdd]; grind
    | some qy => rfl

theorem srQv_sub_le (a b : Option ShrFrac) (p : List LLBC.ValStep) :
    srQv a p - srQv b p ≤ srQv (optQpSub a b) p := by
  dsimp only [srQv, optQpSub]
  rw [optToNFrac_nfracToOpt]
  dsimp only [NFrac.sub, Qnn.sub]
  split
  · exact Rat.le_refl
  · grind

theorem srQv_sub_cases (a b : Option ShrFrac) (p : List LLBC.ValStep) :
    srQv (optQpSub a b) p = 0 ∨ srQv (optQpSub a b) p = srQv a p - srQv b p := by
  dsimp only [srQv, optQpSub]
  rw [optToNFrac_nfracToOpt]
  dsimp only [NFrac.sub, Qnn.sub]
  split
  · right; rfl
  · left; rfl

theorem optQpLe_of_srQv_le {x y : Option ShrFrac} (h : ∀ p, srQv x p ≤ srQv y p) :
    optQpLe x y := by
  cases x with
  | none => trivial
  | some qx =>
    cases y with
    | none =>
      obtain ⟨p, hp⟩ := qx.property
      have h0 := h p
      rw [srQv_none] at h0
      dsimp only [srQv, optToNFrac] at h0
      grind
    | some qy => intro p; exact h p

theorem srQv_inj {x y : Option ShrFrac} (h : ∀ p, srQv x p = srQv y p) : x = y := by
  apply optToNFrac_inj
  cases hx : optToNFrac x
  cases hy : optToNFrac y
  congr
  funext p
  exact Subtype.ext (by have := h p; dsimp only [srQv] at this; rw [hx, hy] at this; exact this)

theorem llbcVal_update_self_of_lookup {v u : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v.lookup vh = some u) : v.update vh u = some v := by
  induction vh generalizing u with
  | here => simp [LLBC.Val.lookup] at hlook; simp [LLBC.Val.update, hlook]
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.lookup] at hlook <;> simp only [LLBC.Val.update] <;>
      split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_›

theorem val_isBot_eq_of_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') (hb : w.isBot = u.isBot) :
    v_r'.isBot = v_r.isBot := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · cases hvl; cases hvu; exact hb
  · rw [Val.update_prepend] at hvu
    cases v_r <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hvu <;>
      try contradiction
    all_goals rcases hvu with ⟨_, _, rfl⟩; rfl

theorem val_containsBorrowShrRes_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ) :
    v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsBorrowShrRes] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsBorrowShrRes, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsBorrowShrRes, ih₁ hvl hup]

theorem list_set_flatMap_perm {α β : Type} (f : α → List β) {xs : List α} {i : Nat} {a b : α}
    (hget : xs[i]? = some a) (hp : (f b).Perm (f a)) :
    ((xs.set i b).flatMap f).Perm (xs.flatMap f) := by
  induction xs generalizing i with
  | nil => cases hget
  | cons x xs ih =>
    cases i with
    | zero => cases hget; simpa using hp.append_right _
    | succ i' => simpa using (ih hget).append_left _

theorem list_set_flatMap_eq {α β : Type} (f : α → List β) {xs : List α} {i : Nat} {a b : α}
    (hget : xs[i]? = some a) (heq : f b = f a) : (xs.set i b).flatMap f = xs.flatMap f := by
  induction xs generalizing i with
  | nil => cases hget
  | cons x xs ih => cases i <;> simp_all

theorem list_set_any_eq {α : Type} (f : α → Bool) {xs : List α} {i : Nat} {a b : α}
    (hget : xs[i]? = some a) (heq : f b = f a) : (xs.set i b).any f = xs.any f := by
  induction xs generalizing i with
  | nil => cases hget
  | cons x xs ih => cases i <;> simp_all

theorem hasPlainTy_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasPlainTy v.ty = Bool.true := by
  induction v with
  | lit l => cases l <;> rfl
  | rawPtr _ _ _ => simp [Val.hasPlainTy, Val.ty]
  | sym σ τ => simp [Val.hasPlainTy, Val.ty]
  | left v _ ih => simp [Val.hasPlainTy, Val.ty, ih h]
  | right v _ ih => simp [Val.hasPlainTy, Val.ty, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.hasPlainTy, Val.ty, ih₀ h.1, ih₁ h.2]
  | _ => simp [Val.isPlainVal] at h

theorem ownShrPayload_plain_cells {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {q : PosFrac} {a : PL.Addr} {fb fl : FracMap} {v : Val} {τ : Ty}
    {v_llbc : LLBC.Val} {hu : DataVal} (hp : v.hasPlainTy τ = Bool.true) :
    OwnShrPayload (GF := GF) γt L S ρ q a fb fl v v_llbc hu S_sym ⊢
      ⌜ShrPlainValTy τ v_llbc hu ∧ fb = FracMap.empty ∧ fl = FracMap.empty⌝ ∗
        shrValCellsN γt q.val a v_llbc := by
  induction v generalizing q τ a fb fl v_llbc hu with
  | lit l =>
    dsimp only [OwnShrPayload]
    iintro ⟨%⟨rfl, rfl, hfb, hfl⟩, Hc⟩
    iframe Hc; ipureintro; refine ⟨?_, hfb, hfl⟩
    cases l <;> cases τ <;> simp [Val.hasPlainTy] at hp
    · exact .bool _
    · exact .int _
    · exact .unit
  | rawPtr bi off τ₀ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%⟨rfl, rfl, hfb, hfl⟩, Hc⟩
    iframe Hc; ipureintro; refine ⟨?_, hfb, hfl⟩
    cases τ <;> simp [Val.hasPlainTy] at hp
    exact .rawPtr bi off _
  | sym _ τ₀ =>
    simp only [Val.hasPlainTy, beq_iff_eq] at hp; subst hp
    dsimp only [OwnShrPayload]
    iintro ⟨%⟨_, hpt, _, hfb, hfl⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨hpt, hfb, hfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true] at hp <;> try contradiction
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨rfl, rfl, rfl, rfl⟩, H₀, H₁⟩
    icases ih₀ hp.1 $$ H₀ with ⟨%⟨p₀, rfl, rfl⟩, Hc₀⟩
    icases ih₁ hp.2 $$ H₁ with ⟨%⟨p₁, rfl, rfl⟩, Hc₁⟩
    dsimp only [shrValCellsN]
    rw [show NFrac.step .fst q.val = (q.step .fst).val from rfl,
        show NFrac.step .snd q.val = (q.step .snd).val from rfl]
    iframe Hc₀ Hc₁
    ipureintro; exact ⟨.pair p₀ p₁, by simp, by simp⟩
  | left _ τ₁' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    rcases hp with ⟨rfl, hp₀⟩
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₁_llbc, %h₀, %⟨rfl, hsz, rfl⟩, Htag, H, Hpad⟩
    icases ih hp₀ $$ H with ⟨%⟨p₀, hfb, hfl⟩, Hc⟩
    dsimp only [shrValCellsN]
    rw [show q.val.here = Qnn.ofQp q.here from rfl, pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp,
        show NFrac.step .left q.val = (q.step .left).val from rfl]
    iframe Htag Hc Hpad
    ipureintro; exact ⟨.left p₀ hsz, hfb, hfl⟩
  | right _ τ₀' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    rcases hp with ⟨rfl, hp₁⟩
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₀_llbc, %h₀, %⟨rfl, hsz, rfl⟩, Htag, H, Hpad⟩
    icases ih hp₁ $$ H with ⟨%⟨p₀, hfb, hfl⟩, Hc⟩
    dsimp only [shrValCellsN]
    rw [show q.val.here = Qnn.ofQp q.here from rfl, pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp,
        show NFrac.step .right q.val = (q.step .right).val from rfl]
    iframe Htag Hc Hpad
    ipureintro; exact ⟨.right p₀ hsz, hfb, hfl⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    cases τ <;> simp [Val.hasPlainTy] at hp

private theorem evalHoleITree_insideAbs_false {Eff : LeanDev.ITree.Effect} {h : Hole}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (he : evalHoleITree h = some k) : h.insideAbs = Bool.false := by
  induction h generalizing k with
  | id _ => rfl
  | abs _ _ => cases he
  | step h δ ih =>
    cases δ <;> dsimp [evalHoleITree, Option.map] at he <;>
      cases h1 : evalHoleITree h <;> rw [h1] at he
    all_goals first | exact ih h1 | cases he

theorem val_ty_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') (hty : w.ty = u.ty) :
    v_r'.ty = v_r.ty := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simp [Val.ty, ih hvl hup]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.ty, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.ty, ih₁ hvl hup]

private theorem val_containsBorrowShrRes_of_lookup_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hc : v_r.containsBorrowShrRes ℓ = Bool.true) :
    v_r'.containsBorrowShrRes ℓ = Bool.true ∨ u.containsBorrowShrRes ℓ = Bool.true := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      have hc' : z.containsBorrowShrRes ℓ = Bool.true := by simpa [Val.containsBorrowShrRes] using hc
      exact (ih hvl hup hc').imp (fun h => by simpa [Val.containsBorrowShrRes] using h) (fun h => h)
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        rcases hc with hc0 | hc1
        · exact (ih₀ hvl hup hc0).imp (fun h => by simp [Val.containsBorrowShrRes, h]) id
        · exact .inl (by simp [Val.containsBorrowShrRes, hc1])
      · rcases hvu with ⟨z₁', hup, rfl⟩
        rcases hc with hc0 | hc1
        · exact .inl (by simp [Val.containsBorrowShrRes, hc0])
        · exact (ih₁ hvl hup hc1).imp (fun h => by simp [Val.containsBorrowShrRes, h]) id

private theorem containsBorrowShrRes_of_val_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      exact ih hlook
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      · simp [Val.containsBorrowShrRes, ih₀ hlook]
      · simp [Val.containsBorrowShrRes, ih₁ hlook]

theorem val_containsBorrowShrRes_of_update_imp {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (huw : u.containsBorrowShrRes ℓ = Bool.true → w.containsBorrowShrRes ℓ = Bool.true)
    (hc : v_r.containsBorrowShrRes ℓ = Bool.true) :
    v_r'.containsBorrowShrRes ℓ = Bool.true :=
  (val_containsBorrowShrRes_of_lookup_update hvl hvu hc).elim id fun hu =>
    containsBorrowShrRes_of_val_lookup (Val.lookup_of_update hvu) (huw hu)

abbrev holeHasLLBCAddr : Hole → Bool := Hole.hasLLBCAddr

private theorem valHasNoBorrowMutAndLoans_lookup_false :
    ∀ {vh : ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → valHasNoBorrowMutAndLoans u = Bool.false →
      valHasNoBorrowMutAndLoans v = Bool.false
  | .here, _, _, hl, hno => by cases hl; exact hno
  | .step vh δ, v, u, hl, hno => by
    cases δ <;> simp only [Val.lookup] at hl
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl; cases p <;> try cases hl
        refine valHasNoBorrowMutAndLoans_lookup_false hm ?_
        all_goals try exact hno
        all_goals try rfl
        all_goals simp [valHasNoBorrowMutAndLoans, hno]

theorem shrTokBag_clear_single_congr_loanMap {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L L' : Loan → LLBC.Loan} {S : ShrCtx}
    {f_pool : FracMap} {ls_pool : List Loan} (ℓ : Loan)
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hL : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ') :
    shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
      shrTokBag γt L' S (fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ') ls_pool := by
  let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ'
  have hL_congr : ∀ ℓ' ∈ ls_pool, (f_pool' ℓ').isSome = Bool.true → L ℓ' = L' ℓ' := fun ℓ' _ his => by
    have hne : ℓ' ≠ ℓ := by rintro rfl; simp [f_pool'] at his
    exact (hL ℓ' hne).symm
  cases hfp : f_pool ℓ with
  | none =>
    have hf_eq : f_pool' = f_pool := funext fun ℓ' => by
      by_cases he : ℓ' = ℓ
      · subst he; simp [f_pool', hfp]
      · simp [f_pool', he]
    change shrTokBag γt L S f_pool ls_pool ⊢ shrTokBag γt L' S f_pool' ls_pool
    rw [hf_eq]
    exact shrTokBag_congr_loanMap fun ℓ' hmem his => hL_congr ℓ' hmem (by rw [hf_eq]; exact his)
  | some q =>
    have hmem : ℓ ∈ ls_pool := hcov ℓ (by simp [hfp])
    iintro Hpool
    icases (shrTokBag_extract_single γt L S hfp hmem hls).mp $$ Hpool with ⟨_, Hpool'⟩
    iapply (shrTokBag_congr_loanMap hL_congr) $$ Hpool'

theorem val_containsLoanShr_of_findSharedLoan? {z w : Val} {ℓ : Loan}
    (hz : z.findSharedLoan? ℓ = some w) : z.containsLoanShr ℓ = Bool.true := by
  induction z with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hz
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simp only [Val.findSharedLoan?] at hz; simp [Val.containsLoanShr, ih hz]
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hz
    cases h0 : z₀.findSharedLoan? ℓ with
    | some w₀ => rw [h0] at hz; cases hz; simp [Val.containsLoanShr, ih₀ h0]
    | none => rw [h0] at hz; simp [Val.containsLoanShr, ih₁ hz]
  | loanShr ℓ' z ih =>
    simp only [Val.findSharedLoan?] at hz
    by_cases h' : ℓ' = ℓ
    · subst h'; simp [Val.containsLoanShr]
    · simp [beq_false_of_ne h'] at hz; simp [Val.containsLoanShr, ih hz]

private theorem evalVal_sym_of_stripLoans {Ω : State} {ρ : DataEnv} {σ : SymId} {τ : Ty}
    {hv : DataVal} :
    ∀ {v : Val}, v.stripLoans = .sym σ τ → EvalValData Ω ρ v (some hv) →
      ρ.lookup? (.sym σ) = some hv := by
  intro v hst hev
  induction v with
  | sym σ' τ' => cases hst; exact (EvalValData.det hev (.sym σ τ)).symm
  | loanShr ℓ' w ih => cases hev with | loanShr _ hw => exact ih hst hw
  | lit _ | rawPtr _ _ _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | borrowMut _ _
  | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ => simp [Val.stripLoans] at hst

private theorem evalVal_borrowMut_sym_of_stripLoans {Ω : State} {ρ : DataEnv}
    {ℓ' : Loan} {σ : SymId} {τ : Ty} {hv : DataVal} :
    ∀ {v : Val}, v.stripLoans = .borrowMut ℓ' (.sym σ τ) → EvalValData Ω ρ v (some hv) →
      ρ.lookup? (.sym σ) = some hv := by
  intro v hst hev
  induction v with
  | borrowMut ℓ₀ w =>
    simp only [Val.stripLoans, Val.borrowMut.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact (EvalValData.det hev (.borrowMut ℓ₀ (.sym σ τ))).symm
  | loanShr ℓ₀ w ih => cases hev with | loanShr _ hw => exact ih hst hw
  | lit _ | rawPtr _ _ _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | sym _ _
  | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ => simp [Val.stripLoans] at hst

private theorem evalVal_symB_of_stripLoans {Ω : State} {ρ : DataEnv} {σ : SymId} {τ : Ty}
    {hv : DataVal} :
    ∀ {v : Val}, v.stripLoans = .symB σ τ → EvalValData Ω ρ v (some hv) →
      ρ.lookup? (.sym σ) = some hv := by
  intro v hst hev
  induction v with
  | symB σ' τ' => cases hst; exact (EvalValData.det hev (.symB σ τ)).symm
  | loanShr ℓ' w ih => cases hev with | loanShr _ hw => exact ih hst hw
  | lit _ | rawPtr _ _ _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | borrowMut _ _
  | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => simp [Val.stripLoans] at hst

private theorem evalVal_borrowMut_symB_of_stripLoans {Ω : State} {ρ : DataEnv}
    {ℓ' : Loan} {σ : SymId} {τ : Ty} {hv : DataVal} :
    ∀ {v : Val}, v.stripLoans = .borrowMut ℓ' (.symB σ τ) → EvalValData Ω ρ v (some hv) →
      ρ.lookup? (.sym σ) = some hv := by
  intro v hst hev
  induction v with
  | borrowMut ℓ₀ w =>
    simp only [Val.stripLoans, Val.borrowMut.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact (EvalValData.det hev (.borrowMut ℓ₀ (.symB σ τ))).symm
  | loanShr ℓ₀ w ih => cases hev with | loanShr _ hw => exact ih hst hw
  | lit _ | rawPtr _ _ _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | sym _ _
  | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ => simp [Val.stripLoans] at hst

private theorem evalHoleITree_eq_ret_of_evalHolePrevData? {Eff : LeanDev.ITree.Effect} :
    ∀ {h : Hole} {ρ : SemEnv Eff}
      {f : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal} {hu : DataVal},
      evalHoleITree (E := Eff) h = some f → evalHolePrevData? ρ.vars h = some hu →
      f ρ = LeanDev.ITree.ITree.ret hu
  | .id x, ρ, f, hu, he, hp => by
    simp only [evalHoleITree, Option.some.injEq] at he; subst he
    simp only [evalHolePrevData?, SemEnv.getVar] at hp ⊢
    rw [hp]
  | .abs _ _, _, _, _, he, _ => by cases he
  | .step h δ, ρ, f, hu, he, hp => by
    cases δ <;> dsimp [evalHoleITree] at he <;> dsimp [evalHolePrevData?] at hp
    · cases h1 : evalHoleITree (E := Eff) h <;> rw [h1] at he <;> cases he
      rcases hp1 : evalHolePrevData? ρ.vars h with _ | d
      · rw [hp1] at hp; cases hp
      · rw [hp1] at hp
        have ih := evalHoleITree_eq_ret_of_evalHolePrevData? h1 hp1
        cases d <;> simp [fstDataOpt] at hp
        cases hp; simp [ih, LeanDev.ITree.bind_ret]
    · cases h1 : evalHoleITree (E := Eff) h <;> rw [h1] at he <;> cases he
      rcases hp1 : evalHolePrevData? ρ.vars h with _ | d
      · rw [hp1] at hp; cases hp
      · rw [hp1] at hp
        have ih := evalHoleITree_eq_ret_of_evalHolePrevData? h1 hp1
        cases d <;> simp [sndDataOpt] at hp
        cases hp; simp [ih, LeanDev.ITree.bind_ret]
    · cases h1 : evalHoleITree (E := Eff) h <;> rw [h1] at he <;> cases he
      rcases hp1 : evalHolePrevData? ρ.vars h with _ | d
      · rw [hp1] at hp; cases hp
      · rw [hp1] at hp
        have ih := evalHoleITree_eq_ret_of_evalHolePrevData? h1 hp1
        cases d <;> simp [inlDataOpt] at hp
        cases hp; simp [ih, LeanDev.ITree.bind_ret]
    · cases h1 : evalHoleITree (E := Eff) h <;> rw [h1] at he <;> cases he
      rcases hp1 : evalHolePrevData? ρ.vars h with _ | d
      · rw [hp1] at hp; cases hp
      · rw [hp1] at hp
        have ih := evalHoleITree_eq_ret_of_evalHolePrevData? h1 hp1
        cases d <;> simp [inrDataOpt] at hp
        cases hp; simp [ih, LeanDev.ITree.bind_ret]
    · exact evalHoleITree_eq_ret_of_evalHolePrevData? he hp
    · exact evalHoleITree_eq_ret_of_evalHolePrevData? he hp

private theorem translateValITree_eval_ret {Eff : LeanDev.ITree.Effect} {Ω : State} {ρ : SemEnv Eff}
    {v : Val} {f : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {hv? : Option DataVal} {hv : DataVal}
    (htr : TranslateValITree Ω v f) (hev : EvalValData Ω ρ.vars v hv?) (heq : hv? = some hv) :
    f ρ = LeanDev.ITree.ITree.ret hv := by
  induction htr generalizing hv? hv with
  | lit _ => cases hev; cases heq; rfl
  | rawPtr _ _ _ => cases hev; cases heq; rfl
  | sym σ _ =>
    cases hev
    change ρ.vars.lookup? (.sym σ) = some hv at heq
    simp [SemEnv.getVar, heq]
  | symB σ _ =>
    cases hev
    change ρ.vars.lookup? (.sym σ) = some hv at heq
    simp [SemEnv.getVar, heq]
  | pair _ _ ih₀ ih₁ =>
    cases hev with
    | pair he₀ he₁ =>
      rename_i dv₀? dv₁?
      cases dv₀? <;> cases dv₁? <;> simp [pairDataOpt] at heq
      subst heq; simp [ih₀ he₀ rfl, ih₁ he₁ rfl, LeanDev.ITree.bind_ret]
  | left _ _ ih =>
    cases hev with
    | left _ he' =>
      rename_i dv?
      cases dv? <;> simp at heq
      subst heq; simp [ih he' rfl, LeanDev.ITree.bind_ret]
  | right _ _ ih =>
    cases hev with
    | right _ he' =>
      rename_i dv?
      cases dv? <;> simp at heq
      subst heq; simp [ih he' rfl, LeanDev.ITree.bind_ret]
  | borrowMut _ _ ih => cases hev with | borrowMut _ he' => exact ih he' heq
  | loanShr _ _ ih => cases hev with | loanShr _ he' => exact ih he' heq
  | borrowShr _ hf _ ih => cases hev with | borrowShr _ hf' he' => rw [hf] at hf'; cases hf'; exact ih he' heq
  | borrowRes _ hf _ ih => cases hev with | borrowRes _ hf' he' => rw [hf] at hf'; cases hf'; exact ih he' heq
  | bot _ => cases hev; cases heq
  | loanMut _ _ => cases hev; cases heq
  | ignored _ => cases hev; cases heq

theorem freshSharedBorrow_eval_eq_ret {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {Ω_l : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    {u_pl : LLBC.Val} {hv_s : DataVal}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (he : HoleOrValITree Ω_l h v f_v)
    (hev_v : EvalValData Ω_l ρ.vars v (some hv_s)) (hs : S ℓ = some (u_pl, hv_s)) :
    ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id w) ⊢
      ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id w) ∗
      ⌜f_v ρ = LeanDev.ITree.ITree.ret hv_s⌝ := by
  cases he with
  | noneHole _ htr =>
    iintro Henv; isplitl [Henv]; · iexact Henv
    ipureintro; exact translateValITree_eval_ret htr hev_v rfl
  | someHole hsome =>
    by_cases hsym_or :
        (∃ σ τ, v.stripLoans = .sym σ τ) ∨ (∃ σ τ, v.stripLoans = .symB σ τ) ∨
        (∃ ℓ' σ τ, v.stripLoans = .borrowMut ℓ' (.sym σ τ)) ∨
        (∃ ℓ' σ τ, v.stripLoans = .borrowMut ℓ' (.symB σ τ))
    · iintro Henv; isplitl [Henv]; · iexact Henv
      ipureintro
      dsimp only [holeToITreeState] at hsome
      rw [hlook] at hsome; dsimp only [Option.map, Val.stripLoans] at hsome
      rcases hsym_or with ⟨σ, τ, hst⟩ | ⟨σ, τ, hst⟩ | ⟨ℓ', σ, τ, hst⟩ | ⟨ℓ', σ, τ, hst⟩
      · have hρσ := evalVal_sym_of_stripLoans hst hev_v
        rw [hst] at hsome; cases hsome; simp [SemEnv.getVar, hρσ]
      · have hρσ := evalVal_symB_of_stripLoans hst hev_v
        rw [hst] at hsome; cases hsome; simp [SemEnv.getVar, hρσ]
      · have hρσ := evalVal_borrowMut_sym_of_stripLoans hst hev_v
        rw [hst] at hsome; cases hsome; simp [SemEnv.getVar, hρσ]
      · have hρσ := evalVal_borrowMut_symB_of_stripLoans hst hev_v
        rw [hst] at hsome; cases hsome; simp [SemEnv.getVar, hρσ]
    · have h_ev : evalHoleITree (E := Eff) h = some f_v := by
        dsimp only [holeToITreeState] at hsome
        rw [hlook] at hsome; dsimp only [Option.map, Val.stripLoans] at hsome
        cases hst : v.stripLoans with
        | sym σ τ => exact absurd (.inl ⟨σ, τ, hst⟩) hsym_or
        | symB σ τ => exact absurd (.inr (.inl ⟨σ, τ, hst⟩)) hsym_or
        | borrowMut ℓ' w =>
          cases w with
          | sym σ τ => exact absurd (.inr (.inr (.inl ⟨ℓ', σ, τ, hst⟩))) hsym_or
          | symB σ τ => exact absurd (.inr (.inr (.inr ⟨ℓ', σ, τ, hst⟩))) hsym_or
          | _ => rw [hst] at hsome; exact hsome
        | bot _ | loanMut _ _ => rw [hst] at hsome; cases hsome
        | lit _ | rawPtr _ _ _ | left _ _ | right _ _ | pair _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
          rw [hst] at hsome; exact hsome
      have hna : h.insideAbs = Bool.false := evalHoleITree_insideAbs_false h_ev
      cases hr_eq : h.root with
      | abs _ _ =>
        have hin : h.insideAbs = Bool.true := by
          rw [← ofRoot_append_holeToValHole h, hr_eq, Hole.insideAbs_append]; rfl
        rw [hin] at hna; cases hna
      | id id_r =>
        have hlook' := hlook
        rw [State.lookup_eq_root_valLookup, hr_eq] at hlook'
        change Option.bind (Ω_l.get? id_r) (fun v_r => v_r.lookup (holeToValHole h)) = some (.loanShr ℓ v) at hlook'
        cases hg_eq : Ω_l.get? id_r with
        | none => rw [hg_eq] at hlook'; cases hlook'
        | some v_r =>
          rw [hg_eq] at hlook'
          change v_r.lookup (holeToValHole h) = some (.loanShr ℓ v) at hlook'
          have hno_shr : valHasNoBorrowMutAndLoans v_r = Bool.false :=
            valHasNoBorrowMutAndLoans_lookup_false hlook' rfl
          have hnb_r : v_r.isBot = Bool.false := by
            cases hvb : v_r.isBot with
            | false => rfl
            | true => cases v_r <;> simp_all [Val.isBot, valHasNoBorrowMutAndLoans]
          iintro Henv
          icases (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).1 $$ Henv with ⟨Hid_r, Hrest⟩
          icases (OwnIdEntry_equiv id_r v_r).mp $$ Hid_r with ⟨%v_llbc, %hv_r, ⟨%hvar, %hno, %hρ_r⟩, Hpt, Hvf_r⟩
          icases ((BI.and_intro .rfl OwnValLoanFrac.valMatchesLLBC).trans BI.persistent_and_sep_mp) $$ Hvf_r with
            ⟨Hvf_r, %hm_r⟩
          have hhu_ex : ∃ hu, dataValLookup? hv_r (holeToValHole h) = some hu ∧ hu = hv_s := by
            cases hins : (holeToValHole h).insideSharedValue with
            | false =>
              obtain ⟨u_sub, hu, _, hvl_hv, hm_u⟩ := ValMatchesLLBCOwn.lookup hlook' hm_r hins
              have hSℓ : S ℓ = some (u_sub, hu) := hm_u.1
              rw [hs] at hSℓ; cases hSℓ
              exact ⟨hv_s, hvl_hv, rfl⟩
            | true =>
              obtain ⟨u_sub, hu, _, hvl_hv, hm_u⟩ := ValMatchesLLBCOwn.lookup_shr hlook' hm_r hins
              have hSℓ : S ℓ = some (u_sub, hu) := hm_u.1
              rw [hs] at hSℓ; cases hSℓ
              exact ⟨hv_s, hvl_hv, rfl⟩
          rcases hhu_ex with ⟨hu, hvl_hv, rfl⟩
          isplitl [Hpt Hvf_r Hrest]
          · iapply (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).2
            isplitl [Hpt Hvf_r]
            · iapply (OwnIdEntry_equiv id_r v_r).mpr
              iexists v_llbc, hv_r
              isplitl []; · ipureintro; exact ⟨hvar, hno, hρ_r⟩
              iframe Hpt Hvf_r
            · iexact Hrest
          · ipureintro
            exact evalHoleITree_eq_ret_of_evalHolePrevData? h_ev
              (evalHolePrevData?_of_dataValLookup? hna hr_eq (hρ_r hnb_r) hvl_hv)

theorem mrg_optQpAdd_isSome {x y : Option ShrFrac} :
    (optQpAdd x y).isSome = (x.isSome || y.isSome) := by
  cases x <;> cases y <;> rfl

/-- Renaming a single `borrow^{s,r} ℓ₀` node to `ℓ₁` inside an environment entry, when `ℓ₁` is
    interpreted exactly like `ℓ₀` (`L ℓ₁ = L ℓ₀`, `S ℓ₁ = S ℓ₀`): the node keeps its token and its
    fraction moves from `ℓ₀` to `ℓ₁` in the entry's fraction map. -/
theorem rb_entry_rename {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {id : Ident} {v v' w w' : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan} {τ : Ty}
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    (hnode : (w = .borrowShr ℓ₀ τ ∧ w' = .borrowShr ℓ₁ τ) ∨ (w = .borrowRes ℓ₀ τ ∧ w' = .borrowRes ℓ₁ τ))
    (hlook : v.lookup vh = some w) (hupd : v.update vh w' = some v') :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id v ⊢
      ∃ q fb_ctx, ⌜FE id = FracMap.add (FracMap.single ℓ₀ q) fb_ctx⌝ ∗
        OwnIdEntry γt L S S_sym ρ uMap bMap
          (fun id' => if id' == id then FracMap.add (FracMap.single ℓ₁ q) fb_ctx else FE id') LE id v' := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%hvar, %hno, %hr⟩, Hpt, Hv⟩
  have hbot : v'.isBot = v.isBot :=
    val_isBot_eq_of_update hlook hupd (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
  have hno' : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v' = Bool.true := fun hn => by
    have hv0 := hno hn
    rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact valHasNoBorrowMutAndLoans_of_update hv0 rfl hupd
    · have := valHasNoBorrowMutAndLoans_of_lookup hv0 hlook
      simp [valHasNoBorrowMutAndLoans] at this
  cases hshr : vh.insideSharedValue
  · icases (OwnValLoanFrac.lookup_update_acc hlook hshr) $$ Hv with
      ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
    ihave Hw : ∃ q, ⌜fb_u = FracMap.single ℓ₀ q⌝ ∗
        OwnValLoanFrac (GF := GF) γt L S ρ (FracMap.single ℓ₁ q) fl_u w' u_llbc hu S_sym $$ [Hu]
    · rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only [OwnValLoanFrac]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
      · dsimp only [OwnValLoanFrac]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
    icases Hw with ⟨%q, %hfbu, Hw⟩
    icases Hclose $$ %L %S %ρ %w' %u_llbc %hu %(FracMap.single ℓ₁ q) %fl_u %v'
      %⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hv'⟩
    have hve : v_llbc' = v_llbc := by
      rw [llbcVal_update_self_of_lookup hvl] at hvl'; exact (Option.some.inj hvl').symm
    have hhe : hv' = hv := by
      rw [dataValUpdate?_self hv vh hhl] at hhl'; exact (Option.some.inj hhl').symm
    subst hve; subst hhe
    iexists q, fb_ctx; isplitl []; · ipureintro; rw [hfb, hfbu]
    iapply (OwnIdEntry_equiv id v').mpr
    iexists v_llbc', hv'
    isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
    iframe Hpt; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfl]; iexact Hv'
  · icases (OwnValLoanFrac.lookup_shr_acc hshr hlook) $$ Hv with
      ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
    ihave Hw : ∃ q, ⌜fb_u = FracMap.single ℓ₀ q⌝ ∗
        OwnShrPayload (GF := GF) γt L S ρ q_u a_u (FracMap.single ℓ₁ q) fl_u w' u_llbc hu S_sym $$ [Hu]
    · rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only [OwnShrPayload]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr, Hcells⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr Hcells; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
      · dsimp only [OwnShrPayload]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr, Hcells⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr Hcells; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
    icases Hw with ⟨%q, %hfbu, Hw⟩
    icases Hclose $$ %L %S %ρ %w' %u_llbc %(FracMap.single ℓ₁ q) %fl_u %v'
      %⟨hupd, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %h', Hv'⟩
    obtain ⟨hvl', _, _⟩ := h'
    have hve : v_llbc' = v_llbc := by
      rw [llbcVal_update_self_of_lookup hvl] at hvl'; exact (Option.some.inj hvl').symm
    subst hve
    iexists q, fb_ctx; isplitl []; · ipureintro; rw [hfb, hfbu]
    iapply (OwnIdEntry_equiv id v').mpr
    iexists v_llbc', hv
    isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
    iframe Hpt; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfl]; iexact Hv'

/-- Depositing a token at `ℓ₁` into a bag (generic list bookkeeping). -/
theorem rb_bag_deposit {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap} {ls : List Loan}
    (ℓ : Loan) (q : ShrFrac)
    (hls : ls.Nodup) (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    optShrTok (GF := GF) γt L S ℓ (some q) ∗ shrTokBag γt L S f ls ⊢
      ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ', ((FracMap.add (FracMap.single ℓ q) f) ℓ').isSome = Bool.true → ℓ' ∈ ls'⌝ ∗
        shrTokBag γt L S (FracMap.add (FracMap.single ℓ q) f) ls' := by
  iintro H
  ihave H' := (shrTokBag_deposit_single γt L S ℓ q hls hcov) $$ H
  iexists (if ℓ ∈ ls then ls else ℓ :: ls); iframe H'; ipureintro
  refine ⟨by by_cases hm : ℓ ∈ ls <;> simp [hm, hls], fun ℓ' h => ?_⟩
  rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
  rcases h with h | h
  · have : ℓ' = ℓ := by by_cases he : ℓ' = ℓ; exact he; simp [FracMap.single, he] at h
    subst this; by_cases hm : ℓ' ∈ ls <;> simp [hm]
  · have := hcov ℓ' h; by_cases hm : ℓ ∈ ls <;> simp [hm, this]

/-- Moving (part of) the `ℓ₀`-token of a bag onto `ℓ₁` when `ℓ₁` is interpreted like `ℓ₀`. -/
theorem rb_bag_move {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀)
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) (keep : Bool) {f : FracMap} {ls : List Loan}
    (hls : ls.Nodup) (hcov : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls) (hf₀ : (f ℓ₀).isSome = Bool.true) :
    shrTokBag (GF := GF) γt L S f ls ⊢
      ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ, ((fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
          else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) ℓ).isSome =
          Bool.true → ℓ ∈ ls'⌝ ∗
        shrTokBag γt L S (fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
          else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) ls' := by
  obtain ⟨q₀, hq₀⟩ := Option.isSome_iff_exists.mp hf₀
  have hmem : ℓ₀ ∈ ls := hcov ℓ₀ hf₀
  have hren : ∀ q, optShrTok (GF := GF) γt L S ℓ₀ (some q) ⊢ optShrTok γt L S ℓ₁ (some q) := fun q => by
    dsimp only [optShrTok]; rw [hLℓ, hSℓ]
  let fm : FracMap := fun ℓ' => if ℓ' == ℓ₀ then none else f ℓ'
  have hcovm : ∀ ℓ, (fm ℓ).isSome = Bool.true → ℓ ∈ ls := fun ℓ h => by
    simp only [fm] at h; split at h
    · simp at h
    · exact hcov ℓ h
  iintro Hbag
  icases (shrTokBag_extract_single γt L S hq₀ hmem hls).1 $$ Hbag with ⟨Htok, Hrest⟩
  ihave Hmid : (∃ (qm : ShrFrac) (g : FracMap) (lsg : List Loan),
      ⌜lsg.Nodup ∧ (∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ lsg) ∧
        (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) = some qm ∧
        g = fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none) else f ℓ⌝ ∗
      optShrTok (GF := GF) γt L S ℓ₁ (some qm) ∗ shrTokBag γt L S g lsg) $$ [Htok Hrest]
  · cases keep with
    | true =>
      ihave Hsplit : optShrTok (GF := GF) γt L S ℓ₀ (some q₀.half) ∗ optShrTok γt L S ℓ₀ (some q₀.half) $$ [Htok]
      · iapply (optShrTok_split γt L S ℓ₀ (some q₀.half) (some q₀.half)).1
        have : optQpAdd (some q₀.half) (some q₀.half) = some q₀ := optQpAdd_half_self (some q₀)
        rw [this]; iexact Htok
      icases Hsplit with ⟨Hk, Hm⟩
      icases (rb_bag_deposit ℓ₀ q₀.half hls hcovm) $$ [Hk Hrest] with ⟨%lsg, ⟨%hlsg, %hcovg⟩, Hg⟩
      · iframe Hk Hrest
      iexists q₀.half, _, lsg
      isplitl []
      · ipureintro
        refine ⟨hlsg, hcovg, by simp [hq₀], ?_⟩
        funext ℓ; simp only [FracMap.add_apply, FracMap.single, fm, hq₀, Option.map_some, ↓reduceIte]
        by_cases h0 : ℓ = ℓ₀
        · subst h0; simp [optQpAdd]
        · simp [h0, optQpAdd]
      iframe Hg; iapply (hren q₀.half) $$ Hm
    | false =>
      iexists q₀, fm, ls
      isplitl []
      · ipureintro; refine ⟨hls, hcovm, by simp [hq₀], ?_⟩
        funext ℓ; simp only [fm]; by_cases h0 : ℓ = ℓ₀ <;> simp [h0]
      iframe Hrest; iapply (hren q₀) $$ Htok
  icases Hmid with ⟨%qm, %g, %lsg, ⟨%hlsg, %hcovg, %hqm, %hg⟩, Hm, Hg⟩
  icases (rb_bag_deposit ℓ₁ qm hlsg hcovg) $$ [Hm Hg] with ⟨%ls', ⟨%hls', %hcov'⟩, Hres⟩
  · iframe Hm Hg
  have hfeq : FracMap.add (FracMap.single ℓ₁ qm) g =
      (fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
        else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) := by
    funext ℓ; rw [hg, hqm]; simp only [FracMap.add_apply, FracMap.single]
    by_cases h0 : ℓ = ℓ₀
    · subst h0; simp [hne.symm, optQpAdd]
    · by_cases h1 : ℓ = ℓ₁
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte, h0, beq_iff_eq]
        exact optQpAdd_comm (some qm) (f ℓ)
      · simp [h0, h1, optQpAdd]
  rw [hfeq] at hcov'
  iexists ls'; isplitl []; · ipureintro; exact ⟨hls', hcov'⟩
  have hent : shrTokBag (GF := GF) γt L S (FracMap.add (FracMap.single ℓ₁ qm) g) ls' ⊢
      shrTokBag γt L S (fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
        else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) ls' := by
    rw [hfeq]
  iapply hent; iexact Hres

theorem rb_val_activeLoanMutTys_of_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : activeLoanMutTys w = activeLoanMutTys u) :
    activeLoanMutTys v_r' = activeLoanMutTys v_r := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [activeLoanMutTys] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [activeLoanMutTys, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [activeLoanMutTys, ih₁ hvl hup]

theorem rb_val_activeBorrowMutTys_of_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : activeBorrowMutTys w = activeBorrowMutTys u) (hty : w.ty = u.ty) :
    activeBorrowMutTys v_r' = activeBorrowMutTys v_r := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [activeBorrowMutTys] using ih hvl hup
  | borrowMut ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simp [activeBorrowMutTys, val_ty_update hvl hup hty]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [activeBorrowMutTys, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [activeBorrowMutTys, ih₁ hvl hup]

theorem rb_val_containsLoanShr_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : w.containsLoanShr ℓ = u.containsLoanShr ℓ) :
    v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoanShr] using ih hvl hup
  | loanShr ℓ' z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simp [Val.containsLoanShr, ih hvl hup]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoanShr, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoanShr, ih₁ hvl hup]

theorem rb_val_containsBorrowShrRes_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v.lookup vh = some u) (hc : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      all_goals simp [Val.containsBorrowShrRes, ih hvl]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      · simp [Val.containsBorrowShrRes, ih₀ hvl]
      · simp [Val.containsBorrowShrRes, ih₁ hvl]

/-- Accounting relation for moving fractions between `ℓ₀` and `ℓ₁`. -/
def rbAcct (ℓ₀ ℓ₁ : Loan) (T T' : FracMap) : Prop :=
  (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → T' ℓ = T ℓ) ∧ optQpAdd (T' ℓ₀) (T' ℓ₁) = optQpAdd (T ℓ₀) (T ℓ₁)

theorem rbAcct.refl (ℓ₀ ℓ₁ : Loan) (T : FracMap) : rbAcct ℓ₀ ℓ₁ T T := ⟨fun _ _ _ => rfl, rfl⟩

theorem rbAcct.trans {ℓ₀ ℓ₁ : Loan} {T T' T'' : FracMap} (h₁ : rbAcct ℓ₀ ℓ₁ T T')
    (h₂ : rbAcct ℓ₀ ℓ₁ T' T'') : rbAcct ℓ₀ ℓ₁ T T'' :=
  ⟨fun ℓ h0 h1 => (h₂.1 ℓ h0 h1).trans (h₁.1 ℓ h0 h1), h₂.2.trans h₁.2⟩

theorem rbAcct.add_right {ℓ₀ ℓ₁ : Loan} {T T' : FracMap} (h : rbAcct ℓ₀ ℓ₁ T T') (R : FracMap) :
    rbAcct ℓ₀ ℓ₁ (FracMap.add T R) (FracMap.add T' R) := by
  refine ⟨fun ℓ h0 h1 => by simp only [FracMap.add_apply, h.1 ℓ h0 h1], ?_⟩
  simp only [FracMap.add_apply]
  apply srQv_inj; intro p; have := congrArg (fun x => srQv x p) h.2; simp only [srQv_add] at this ⊢; grind

theorem rbAcct.add_left {ℓ₀ ℓ₁ : Loan} {T T' : FracMap} (h : rbAcct ℓ₀ ℓ₁ T T') (R : FracMap) :
    rbAcct ℓ₀ ℓ₁ (FracMap.add R T) (FracMap.add R T') := by
  refine ⟨fun ℓ h0 h1 => by simp only [FracMap.add_apply, h.1 ℓ h0 h1], ?_⟩
  simp only [FracMap.add_apply]
  apply srQv_inj; intro p; have := congrArg (fun x => srQv x p) h.2; simp only [srQv_add] at this ⊢; grind

theorem rbAcct.single_move {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (q : ShrFrac) (c : FracMap) :
    rbAcct ℓ₀ ℓ₁ (FracMap.add (FracMap.single ℓ₀ q) c) (FracMap.add (FracMap.single ℓ₁ q) c) := by
  refine ⟨fun ℓ h0 h1 => by simp [FracMap.add_apply, FracMap.single, h0, h1], ?_⟩
  simp only [FracMap.add_apply, FracMap.single, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hne, Ne.symm hne]
  apply srQv_inj; intro p; simp only [srQv_add, srQv_none]; grind

theorem rb_acct_keep (x y : Option ShrFrac) :
    optQpAdd (x.map ShrFrac.half) (optQpAdd y (x.map ShrFrac.half)) = optQpAdd x y := by
  apply srQv_inj; intro p; have hh := congrArg (fun z => srQv z p) (optQpAdd_half_self x)
  simp only [srQv_add] at hh ⊢; grind

theorem rb_step_env {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {LE : Ident → FracMap}
    {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    {Ω Ω' : State} {h : Hole} {w w' : Val} {τ : Ty}
    (hnode : (w = .borrowShr ℓ₀ τ ∧ w' = .borrowShr ℓ₁ τ) ∨ (w = .borrowRes ℓ₀ τ ∧ w' = .borrowRes ℓ₁ τ))
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω')
    (FE : Ident → FracMap) :
    ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id v) ⊢
      ∃ FE', ⌜Ω'.abs = Ω.abs ∧ rbAcct ℓ₀ ℓ₁ (foldEnvFrac Ω.env FE) (foldEnvFrac Ω'.env FE')⌝ ∗
        ([∗map] id ↦ v ∈ Ω'.env, OwnIdEntry γt L S S_sym ρ uMap bMap FE' LE id v) := by
  obtain ⟨id, v_root, v_root', _, hget, hvl, hvu, hΩ'⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  subst hΩ'
  iintro Henv
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases (rb_entry_rename hLℓ hSℓ hnode hvl hvu) $$ Hid with ⟨%q, %fb_ctx, %hFE, Hid'⟩
  iexists (fun id' => if id' == id then FracMap.add (FracMap.single ℓ₁ q) fb_ctx else FE id')
  isplitl []
  · ipureintro; refine ⟨rfl, ?_⟩
    have hset := foldEnvFrac_set_of_some FE (FracMap.add (FracMap.single ℓ₁ q) fb_ctx) (w := v_root') hget
    simp only at hset
    dsimp only [State.set]
    rw [hset, foldEnvFrac_delete FE hget, hFE]
    exact (rbAcct.single_move hne q fb_ctx).add_right _
  · dsimp only [State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
    isplitl [Hid']; · iexact Hid'
    iapply (BI.BigSepM.bigSepM_mono fun {id' w''} hdel => ?_) $$ Hrest
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
    · cases hdel
    · rename_i hne_id
      have hne' : id' ≠ id := fun he => hne_id (by subst he; rfl)
      exact OwnIdEntry.congr_frac (by simp [beq_false_of_ne hne'])

/-- `w'` is `w` with some `borrow^{s,r} ℓ₀` nodes renamed to `ℓ₁`. -/
inductive RbRen (ℓ₀ ℓ₁ : Loan) : Val → Val → Prop where
  | refl (w : Val) : RbRen ℓ₀ ℓ₁ w w
  | shr (τ : Ty) : RbRen ℓ₀ ℓ₁ (.borrowShr ℓ₀ τ) (.borrowShr ℓ₁ τ)
  | res (τ : Ty) : RbRen ℓ₀ ℓ₁ (.borrowRes ℓ₀ τ) (.borrowRes ℓ₁ τ)
  | pair {a a' b b' : Val} : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ b b' → RbRen ℓ₀ ℓ₁ (.pair a b) (.pair a' b')
  | left {a a' : Val} (τ : Ty) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.left a τ) (.left a' τ)
  | right {a a' : Val} (τ : Ty) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.right a τ) (.right a' τ)
  | borrowMut {a a' : Val} (ℓ : Loan) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.borrowMut ℓ a) (.borrowMut ℓ a')
  | loanShr {a a' : Val} (ℓ : Loan) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.loanShr ℓ a) (.loanShr ℓ a')

theorem RbRen.trans {ℓ₀ ℓ₁ : Loan} {a b c : Val} (h₁ : RbRen ℓ₀ ℓ₁ a b) (h₂ : RbRen ℓ₀ ℓ₁ b c) :
    RbRen ℓ₀ ℓ₁ a c := by
  induction h₁ generalizing c with
  | refl => exact h₂
  | shr τ => cases h₂ with
    | refl => exact .shr τ
    | shr => exact .shr τ
  | res τ => cases h₂ with
    | refl => exact .res τ
    | res => exact .res τ
  | pair _ _ ih₀ ih₁ => cases h₂ with
    | refl => exact .pair (ih₀ (.refl _)) (ih₁ (.refl _))
    | pair h₀ h₁ => exact .pair (ih₀ h₀) (ih₁ h₁)
  | left τ _ ih => cases h₂ with
    | refl => exact .left τ (ih (.refl _))
    | left _ h => exact .left τ (ih h)
  | right τ _ ih => cases h₂ with
    | refl => exact .right τ (ih (.refl _))
    | right _ h => exact .right τ (ih h)
  | borrowMut ℓ _ ih => cases h₂ with
    | refl => exact .borrowMut ℓ (ih (.refl _))
    | borrowMut _ h => exact .borrowMut ℓ (ih h)
  | loanShr ℓ _ ih => cases h₂ with
    | refl => exact .loanShr ℓ (ih (.refl _))
    | loanShr _ h => exact .loanShr ℓ (ih h)

/-- A single-node rename at a hole is an `RbRen`. -/
theorem RbRen.of_update {ℓ₀ ℓ₁ : Loan} {v v' w w' : Val} {vh : ValHole}
    (hw : RbRen ℓ₀ ℓ₁ w w') (hvl : v.lookup vh = some w) (hvu : v.update vh w' = some v') :
    RbRen ℓ₀ ℓ₁ v v' := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .left τ (ih hvl hup)
  | right z τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .right τ (ih hvl hup)
  | borrowMut ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .borrowMut ℓ (ih hvl hup)
  | loanShr ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .loanShr ℓ (ih hvl hup)
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; exact .pair (ih₀ hvl hup) (.refl _)
      · rcases hvu with ⟨z₁', hup, rfl⟩; exact .pair (.refl _) (ih₁ hvl hup)

def rbOptRel (ℓ₀ ℓ₁ : Loan) : Option Val → Option Val → Prop
  | none, none => True
  | some x, some x' => RbRen ℓ₀ ℓ₁ x x'
  | _, _ => False

theorem rbOptRel_refl (ℓ₀ ℓ₁ : Loan) : ∀ o : Option Val, rbOptRel ℓ₀ ℓ₁ o o
  | none => trivial
  | some x => RbRen.refl x

/-- State-level partial renaming of `borrow^{s,r} ℓ₀` nodes to `ℓ₁`. -/
structure RbStRen (ℓ₀ ℓ₁ : Loan) (Ωa Ωb : State) : Prop where
  env : ∀ id, rbOptRel ℓ₀ ℓ₁ (Ωa id) (Ωb id)
  abs : List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Ωa.abs Ωb.abs

theorem rbOptRel_trans {ℓ₀ ℓ₁ : Loan} : ∀ {a b c : Option Val},
    rbOptRel ℓ₀ ℓ₁ a b → rbOptRel ℓ₀ ℓ₁ b c → rbOptRel ℓ₀ ℓ₁ a c
  | none, none, none, _, _ => trivial
  | some _, some _, some _, h₁, h₂ => RbRen.trans h₁ h₂
  | none, some _, _, h, _ => h.elim
  | some _, none, _, h, _ => h.elim
  | none, none, some _, _, h => h.elim
  | some _, some _, none, _, h => h.elim

theorem forall₂_rbRen_trans {ℓ₀ ℓ₁ : Loan} : ∀ {xs ys zs : List Val},
    List.Forall₂ (RbRen ℓ₀ ℓ₁) xs ys → List.Forall₂ (RbRen ℓ₀ ℓ₁) ys zs → List.Forall₂ (RbRen ℓ₀ ℓ₁) xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => .cons (RbRen.trans h₁ h₂) (forall₂_rbRen_trans t₁ t₂)

theorem forall₂_rbRen_refl {ℓ₀ ℓ₁ : Loan} : ∀ (xs : List Val), List.Forall₂ (RbRen ℓ₀ ℓ₁) xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (forall₂_rbRen_refl xs)

theorem rb_forall₂_map {α : Type} {R : α → α → Prop} {f : α → α} :
    ∀ {xs : List α}, (∀ x ∈ xs, R x (f x)) → List.Forall₂ R xs (xs.map f)
  | [], _ => .nil
  | x :: _, h => .cons (h x (List.mem_cons_self ..)) (rb_forall₂_map fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem rb_forall₂_abs_refl {ℓ₀ ℓ₁ : Loan} : ∀ (As₀ : List RegionAbs),
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) As₀ As₀
  | [] => .nil
  | _ :: As => .cons ⟨rfl, forall₂_rbRen_refl _⟩ (rb_forall₂_abs_refl As)

theorem RbStRen.refl (ℓ₀ ℓ₁ : Loan) (Ω : State) : RbStRen ℓ₀ ℓ₁ Ω Ω :=
  ⟨fun _ => rbOptRel_refl _ _ _, rb_forall₂_abs_refl _⟩

theorem RbStRen.trans {ℓ₀ ℓ₁ : Loan} {Ωa Ωb Ωc : State} (h₁ : RbStRen ℓ₀ ℓ₁ Ωa Ωb)
    (h₂ : RbStRen ℓ₀ ℓ₁ Ωb Ωc) : RbStRen ℓ₀ ℓ₁ Ωa Ωc := by
  refine ⟨fun id => rbOptRel_trans (h₁.env id) (h₂.env id), ?_⟩
  have key : ∀ {Aa Ab Ac : List RegionAbs},
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Aa Ab →
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Ab Ac →
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Aa Ac := by
    intro Aa Ab Ac h h'
    induction h generalizing Ac with
    | nil => cases h'; exact .nil
    | cons hab _ ih =>
      cases h' with
      | cons hbc t => exact .cons ⟨hab.1.trans hbc.1, forall₂_rbRen_trans hab.2 hbc.2⟩ (ih t)
  exact key h₁.abs h₂.abs

theorem forall₂_set_rbRen {ℓ₀ ℓ₁ : Loan} : ∀ {xs : List Val} {i : Nat} {a b : Val},
    xs[i]? = some a → RbRen ℓ₀ ℓ₁ a b → List.Forall₂ (RbRen ℓ₀ ℓ₁) xs (xs.set i b)
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, 0, a, b, h, hr => by simp at h; subst h; exact .cons hr (forall₂_rbRen_refl xs)
  | x :: xs, i + 1, a, b, h, hr => .cons (.refl x) (forall₂_set_rbRen (by simpa using h) hr)

/-- One renaming step yields an `RbStRen`. -/
theorem RbStRen.of_step {ℓ₀ ℓ₁ : Loan} {Ω Ω' : State} {h : Hole} {w w' : Val}
    (hw : RbRen ℓ₀ ℓ₁ w w') (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) :
    RbStRen ℓ₀ ℓ₁ Ω Ω' := by
  cases hia : h.insideAbs
  · obtain ⟨id, v_root, v_root', _, hget, hvl, hvu, hΩ'⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ'
    refine ⟨fun id' => ?_, ?_⟩
    · simp only [State.set_apply]; split
      · rename_i he; have : id' = id := by simpa using he
        subst this; rw [hget]; exact RbRen.of_update hw hvl hvu
      · exact rbOptRel_refl _ _ _
    · exact rb_forall₂_abs_refl _
  · obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    subst hΩ'
    refine ⟨fun id' => rbOptRel_refl _ _ _, ?_⟩
    simp only [State.updateAbsVals]
    have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
    have hBid : B.absId = absId := by simpa using List.find?_some hfind
    refine rb_forall₂_map fun C hC => ?_
    by_cases hCid : C.absId = absId
    · have hCB : C = B := abs_eq_of_nodup_absId hnd hC hB (hCid.trans hBid.symm)
      subst hCB
      simp only [hCid, beq_self_eq_true, ↓reduceIte]
      exact ⟨by simp, forall₂_set_rbRen hidx (RbRen.of_update hw hvl hvu)⟩
    · simp only [beq_false_of_ne hCid, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp, forall₂_rbRen_refl _⟩

theorem rb_absIds_eq {ℓ₀ ℓ₁ : Loan} : ∀ {xs ys : List RegionAbs},
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) xs ys →
    ys.map RegionAbs.absId = xs.map RegionAbs.absId
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by simp [h.1, rb_absIds_eq t]

theorem RbStRen.of_rewrite {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ωa Ωb)
    (hnd : (Ωa.abs.map RegionAbs.absId).Nodup) : RbStRen ℓ₀ ℓ₁ Ωa Ωb := by
  induction hrew with
  | refl => exact RbStRen.refl _ _ _
  | @stepShr Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    have h₁ := ih
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := (rb_absIds_eq h₁.abs) ▸ hnd
    exact h₁.trans (RbStRen.of_step (.shr τ) hlook hupd hnd₁)
  | @stepRes Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    have h₁ := ih
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := (rb_absIds_eq h₁.abs) ▸ hnd
    exact h₁.trans (RbStRen.of_step (.res τ) hlook hupd hnd₁)

theorem rb_rewriteBorrowShr_toRes {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (h : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂ := by
  induction h with
  | refl => exact .refl _
  | step _ hlook hupd huniq ih => exact .stepShr ih hlook hupd huniq

theorem rb_srv_fresh_syms {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    ∀ σ, v_f.containsSym σ = Bool.true → Ω.FreshSym σ := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => intro σ hc; simp [Val.containsSym] at hc
  | @sym _ σ' _ _ hfresh _ _ =>
    intro σ hc; simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hfresh
  | left _ _ ih | right _ _ ih => intro σ hc; exact ih σ (by simpa [Val.containsSym] using hc)
  | pair _ _ _ iha ihb =>
    intro σ hc; simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact iha σ hc
    · exact ihb σ hc
  | loanShr_keep _ ih => exact ih
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    intro σ hc; exact ih σ (by simpa [Val.containsSym] using hc)

theorem rb_plain_props {v : Val} (hp : v.isPlainVal = Bool.true) :
    (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧ (∀ ℓ, v.containsLoan ℓ = Bool.false) := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨h1, h2⟩ := ih hp; exact ⟨fun ℓ => h1 ℓ, fun ℓ => h2 ℓ⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    obtain ⟨a1, a2⟩ := ih₀ hp.1; obtain ⟨b1, b2⟩ := ih₁ hp.2
    exact ⟨fun ℓ => by simp [Val.containsBorrowShrRes, a1 ℓ, b1 ℓ],
      fun ℓ => by simp [Val.containsLoan, a2 ℓ, b2 ℓ]⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

/-- A loan whose shared value mentions a borrow of itself makes every value mentioning that borrow
    non-evaluable (derivations are finite). -/
theorem rb_evalVal_noSelf {Ω : State} {ρ : DataEnv} {ℓ : Loan} {w : Val}
    (hfind : Ω.findSharedLoanVal? ℓ = some w) (hw : w.containsBorrowShrRes ℓ = Bool.true) :
    ∀ {z : Val} {hv? : Option DataVal}, EvalValData Ω ρ z hv? → z.containsBorrowShrRes ℓ = Bool.true → False := by
  intro z hv? hev
  induction hev with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ => intro h; simp [Val.containsBorrowShrRes] at h
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih₀ h
    · exact ih₁ h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; exact ih (by simpa [Val.containsBorrowShrRes] using h)
  | @borrowShr ℓ' _ w' _ hf _ ih =>
    intro h
    have he : ℓ = ℓ' := by simpa [Val.containsBorrowShrRes] using h
    subst he; rw [hfind] at hf; cases hf; exact ih hw
  | @borrowRes ℓ' _ w' _ hf _ ih =>
    intro h
    have he : ℓ = ℓ' := by simpa [Val.containsBorrowShrRes] using h
    subst he; rw [hfind] at hf; cases hf; exact ih hw

theorem rb_evalVal_left_inv {Ω : State} {ρ : DataEnv} {v : Val} {τ : Ty} {hv : DataVal}
    (h : EvalValData Ω ρ (.left v τ) (some hv)) : ∃ hv', hv = .inl hv' ∧ EvalValData Ω ρ v (some hv') := by
  generalize hx : (some hv : Option DataVal) = x at h
  cases h with
  | left _ h₀ =>
    rename_i hv?
    cases hv? with
    | none => cases hx
    | some a => simp only [Option.map_some, Option.some.injEq] at hx; exact ⟨a, hx, h₀⟩

theorem rb_evalVal_right_inv {Ω : State} {ρ : DataEnv} {v : Val} {τ : Ty} {hv : DataVal}
    (h : EvalValData Ω ρ (.right v τ) (some hv)) : ∃ hv', hv = .inr hv' ∧ EvalValData Ω ρ v (some hv') := by
  generalize hx : (some hv : Option DataVal) = x at h
  cases h with
  | right _ h₀ =>
    rename_i hv?
    cases hv? with
    | none => cases hx
    | some a => simp only [Option.map_some, Option.some.injEq] at hx; exact ⟨a, hx, h₀⟩

theorem rb_evalVal_pair_inv {Ω : State} {ρ : DataEnv} {a b : Val} {hv : DataVal}
    (h : EvalValData Ω ρ (.pair a b) (some hv)) :
    ∃ ha hb, hv = .pair ha hb ∧ EvalValData Ω ρ a (some ha) ∧ EvalValData Ω ρ b (some hb) := by
  generalize hx : (some hv : Option DataVal) = x at h
  cases h with
  | pair h₀ h₁ =>
    rename_i hv₀? hv₁?
    cases hv₀? with
    | none => simp [pairDataOpt] at hx
    | some a' =>
      cases hv₁? with
      | none => simp [pairDataOpt] at hx
      | some b' => simp only [pairDataOpt, Option.some.injEq] at hx; exact ⟨a', b', hx, h₀, h₁⟩

theorem rb_mem_allSyms_iff {v : Val} {σ : SymId} : σ ∈ v.allSyms ↔ v.containsSym σ = Bool.true := by
  induction v with
  | sym σ' _ | symB σ' _ => simp [Val.allSyms, Val.containsSym]
  | pair _ _ ih₀ ih₁ => simp [Val.allSyms, Val.containsSym, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.allSyms, Val.containsSym, ih]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.allSyms, Val.containsSym]

theorem rb_find_pushAbs_none {Ω : State} {A : RegionAbs} {ℓ : Loan}
    (hA : A.vals.findSome? (fun v => v.findSharedLoan? ℓ) = none) :
    (Ω.pushAbs A).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  unfold State.findSharedLoanVal?
  simp only [State.pushAbs, List.findSome?_append, List.findSome?_cons, List.findSome?_nil, hA]
  cases (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) <;>
    cases Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) <;> rfl

theorem rb_find_pushAbs_some {Ω : State} {A : RegionAbs} {ℓ : Loan} {w : Val}
    (hΩ : Ω.findSharedLoanVal? ℓ = none)
    (hA : A.vals.findSome? (fun v => v.findSharedLoan? ℓ) = some w) :
    (Ω.pushAbs A).findSharedLoanVal? ℓ = some w := by
  unfold State.findSharedLoanVal? at hΩ ⊢
  simp only [State.pushAbs, List.findSome?_append, List.findSome?_cons, hA]
  revert hΩ
  cases (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) <;>
    cases Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) <;> simp

theorem rb_bag_congr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f g : FracMap} {ls : List Loan}
    (h : ∀ ℓ, f ℓ = g ℓ) :
    shrTokBag (GF := GF) γt L S f ls ⊢ shrTokBag γt L S g ls := by
  have hfg : f = g := funext h
  subst hfg; exact .rfl

/-- Moving half of the `ℓ₀`-token of a bag onto the (empty) entry `ℓ₁` interpreted like `ℓ₀`. -/
theorem rb_bag_move_half {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀)
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) {f g : FracMap} {ls : List Loan}
    (hls : ls.Nodup) (hcov : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls) {p : ShrFrac}
    (hf₀ : f ℓ₀ = some p) (hf₁ : f ℓ₁ = none)
    (hg : ∀ ℓ, g ℓ = if ℓ = ℓ₀ then some p.half else if ℓ = ℓ₁ then some p.half else f ℓ) :
    shrTokBag (GF := GF) γt L S f ls ⊢
      ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ ∗ shrTokBag γt L S g ls' := by
  have hF : (fun ℓ => if ℓ == ℓ₀ then (if Bool.true = Bool.true then (f ℓ₀).map ShrFrac.half else none)
      else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if Bool.true = Bool.true then (f ℓ₀).map ShrFrac.half else f ℓ₀)
      else f ℓ) = g := by
    funext ℓ; rw [hg ℓ]
    by_cases h0 : ℓ = ℓ₀
    · subst h0; simp [hf₀]
    · by_cases h1 : ℓ = ℓ₁
      · subst h1; simp [h0, hf₀, hf₁, optQpAdd]
      · simp [h0, h1]
  have h := rb_bag_move (GF := GF) (γt := γt) (L := L) (S := S) (f := f) (ls := ls) hne hLℓ hSℓ
    Bool.true hls hcov (by rw [hf₀]; rfl)
  rw [hF] at h
  exact h

theorem rb_update_foldEnv {Ω Ω' : State} {h : Hole} {w w' : Val}
    (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω') (F : Ident → FracMap) :
    foldEnvFrac Ω'.env F = foldEnvFrac Ω.env F := by
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id, v_root, v_root', _, hget, _, _, hΩ'⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ'
    have hset := foldEnvFrac_set_of_some F (F id) (w := v_root') hget
    have hF : (fun id' => if id' == id then F id else F id') = F := funext fun id' => by
      by_cases he : id' = id
      · subst he; simp
      · simp [beq_false_of_ne he]
    simp only [hF] at hset
    dsimp only [State.set]
    rw [hset, foldEnvFrac_delete F hget]
  | true =>
    obtain ⟨absId, idx, B, v_r, v_r', _, _, _, _, _, _, hΩ'⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
    subst hΩ'; rfl

theorem rb_rewrite_foldEnv {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ωa Ωb)
    (F : Ident → FracMap) : foldEnvFrac Ωb.env F = foldEnvFrac Ωa.env F := by
  induction hrew with
  | refl => rfl
  | stepShr _ hlook hupd _ ih => rw [rb_update_foldEnv hlook hupd F, ih]
  | stepRes _ hlook hupd _ ih => rw [rb_update_foldEnv hlook hupd F, ih]

theorem rb_pushAbs_contains {Ω : State} {A : RegionAbs} {P : Val → Bool} :
    ((∃ id v, (Ω.pushAbs A) id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ (Ω.pushAbs A).abs, B.vals.any P = Bool.true)) ↔
    (((∃ id v, Ω id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ Ω.abs, B.vals.any P = Bool.true)) ∨
      A.vals.any P = Bool.true) := by
  constructor
  · rintro (⟨id, v, hg, hp⟩ | ⟨B, hB, hp⟩)
    · exact .inl (.inl ⟨id, v, hg, hp⟩)
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact .inl (.inr ⟨B, hB, hp⟩)
      · exact .inr hp
  · rintro ((⟨id, v, hg, hp⟩ | ⟨B, hB, hp⟩) | hp)
    · exact .inl ⟨id, v, hg, hp⟩
    · exact .inr ⟨B, by simp [State.pushAbs, hB], hp⟩
    · exact .inr ⟨A, by simp [State.pushAbs], hp⟩

theorem rb_core_fold {Ω₂ : State} {A : RegionAbs} {FE' : Ident → FracMap}
    {FO' FO'' : AbsId → FracMap} {pool₃ fNew : FracMap}
    (hFO : ∀ B ∈ Ω₂.abs, FO'' B.absId = FO' B.absId) (hA : FO'' A.absId = fNew) (ℓ : Loan) :
    FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₂.pushAbs A).env FE') (foldAbsFrac (Ω₂.pushAbs A).abs FO'')) ℓ =
      optQpAdd (pool₃ ℓ) (optQpAdd (FracMap.add (foldEnvFrac Ω₂.env FE') (foldAbsFrac Ω₂.abs FO') ℓ) (fNew ℓ)) := by
  simp only [State.pushAbs, foldAbsFrac_append, foldAbsFrac_cons, foldAbsFrac_nil, FracMap.add_empty, hA,
    foldAbsFrac_congr hFO, FracMap.add_apply, optQpAdd_assoc]

theorem rb_containsLoan_of_cbr {v : Val} {ℓ : Loan} (h : v.containsBorrowShrRes ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowShr _ _ | borrowRes _ _ => exact h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => simp [Val.containsBorrowShrRes] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.containsLoan, ih h]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Val.containsLoan, ih₀ h]
    · simp [Val.containsLoan, ih₁ h]

theorem rb_srv_valLiveAgree_fresh {Ω : State} {ρ : DataEnv} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} {hv : DataVal}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (hev : EvalValData Ω ρ v (some hv)) :
    ValLiveAgreeData v_f hv hv := by
  induction hpart generalizing hv with
  | lit l => cases hev; exact .lit l _
  | rawPtr bi off τ => cases hev; exact .rawPtr bi off τ _
  | borrowShr ℓ τ => exact .borrowShr ℓ τ hv
  | sym _ _ _ _ => exact .sym _ _ hv
  | pair _ _ _ ih₀ ih₁ =>
    generalize hout : (some hv : Option DataVal) = out at hev
    cases hev with | @pair _ _ a? b? g₀ g₁ =>
    cases a? with
    | none => simp [pairDataOpt] at hout
    | some a =>
      cases b? with
      | none => simp [pairDataOpt] at hout
      | some b => simp only [pairDataOpt_some_some, Option.some.injEq] at hout; subst hout; exact .pair (ih₀ g₀) (ih₁ g₁)
  | left τ _ ih =>
    generalize hout : (some hv : Option DataVal) = out at hev
    cases hev with | @left _ _ a? g₀ =>
    cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .left τ (ih g₀)
  | right τ _ ih =>
    generalize hout : (some hv : Option DataVal) = out at hev
    cases hev with | @right _ _ a? g₀ =>
    cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .right τ (ih g₀)
  | loanShr_keep _ ih =>
    cases hev with | loanShr _ g₀ => exact ih g₀
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    cases hev with | loanShr _ g₀ => exact .loanShr _ (ih g₀)

theorem rbl_val_cls_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v.lookup vh = some u) (hc : u.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      all_goals simp [Val.containsLoanShr, ih hvl]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      · simp [Val.containsLoanShr, ih₀ hvl]
      · simp [Val.containsLoanShr, ih₁ hvl]

theorem rb_findSharedLoan?_none {w : Val} {ℓ : Loan} (h : w.containsLoanShr ℓ = Bool.false) :
    w.findSharedLoan? ℓ = none := by
  cases hf : w.findSharedLoan? ℓ with
  | none => rfl
  | some _ => rw [val_containsLoanShr_of_findSharedLoan? hf] at h; cases h

theorem rb_atMostOne_of_pushAbs {cnt : Val → Nat} {Ω : State} {A : RegionAbs}
    (h : AtMostOneOf cnt (Ω.pushAbs A)) : AtMostOneOf cnt Ω := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hle : absSumCnt cnt Ω.abs ≤ absSumCnt cnt (Ω.pushAbs A).abs := by
    simp only [State.pushAbs, absSumCnt_append]; omega
  exact ⟨fun id w hg => h1 id w hg, fun id₁ id₂ w₁ w₂ hne hg₁ hg₂ hpos => h2 id₁ id₂ w₁ w₂ hne hg₁ hg₂ hpos,
    Nat.le_trans hle h3, fun ⟨he, ha⟩ => h4 ⟨he, Nat.le_trans ha hle⟩⟩

theorem rb_cls_of_find {Ω : State} {ℓ : Loan} {w : Val} (hf : Ω.findSharedLoanVal? ℓ = some w) :
    Ω.containsLoanShr ℓ := by
  simp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases h₁ : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    obtain ⟨⟨id, z⟩, hmem, hfz⟩ := List.exists_of_findSome?_eq_some h₁
    have hget := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem
    exact .inl ⟨id, z, hget, val_containsLoanShr_of_findSharedLoan? hfz⟩
  | none =>
    rw [h₁] at hf
    obtain ⟨A, hmemA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨z, hmemz, hfz⟩ := List.exists_of_findSome?_eq_some hfA
    exact .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨z, hmemz, val_containsLoanShr_of_findSharedLoan? hfz⟩⟩

theorem rb_foldAbs_of_ids {F : AbsId → FracMap} : ∀ {abs₁ abs₂ : List RegionAbs},
    abs₁.map RegionAbs.absId = abs₂.map RegionAbs.absId → foldAbsFrac abs₁ F = foldAbsFrac abs₂ F
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | A :: as₁, B :: as₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [foldAbsFrac_cons, foldAbsFrac_cons, h.1, rb_foldAbs_of_ids h.2]

end StateRelConstructors

end LeanDev.LLBCSharp.IrisWP
