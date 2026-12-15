import LeanDev.LLBCSharp.IrisWP.ReorgSoundSplitPending
import LeanDev.LLBCSharp.IrisWP.ReorgSound
import LeanDev.LLBCSharp.StateWF.SemanticsLoanShr

/-!
# Stage 1b Nested `splitPendingMutBorrow` Soundness (`ReorgSoundSplitPendingFinal`)

Companion module to `ReorgSoundSplitPending` implementing:
- Part 2C: `splitPendingOuter` and `splitPendingPipe`
- Chunk 3: `reorg_splitPendingMutBorrow_sound`
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section SplitPendingFinalSoundness

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ### Part 2C-0: Small Structural, Loan-Input, & Slot-Table Helpers -/

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem holeToITreeState_borrowMut_keep {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {Ω : State} {ρ : SemEnv Eff}
    {h : Hole} {id : Ident} {ℓ : Loan} {v : Val} {f_v fl_v : FracMap}
    {v_in_llbc : LLBC.Val} {hv_root hv_v : DataVal}
    {f_v_itree : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hr : h.root = .id id) (hbor : Ω.lookup h = some (.borrowMut ℓ v))
    (htr : holeToITreeState Ω h = some f_v_itree)
    (hρ : ρ.vars.lookup? (identKey id) = some hv_root)
    (hlk_hv : dataValLookup? hv_root (holeToValHole h) = some hv_v) :
    OwnValLoanFrac (GF := GF) γt L S ρ.vars f_v fl_v v v_in_llbc hv_v S_sym ⊢
      ⌜f_v_itree ρ = LeanDev.ITree.ITree.ret hv_v⌝ ∗
      OwnValLoanFrac (GF := GF) γt L S ρ.vars f_v fl_v v v_in_llbc hv_v S_sym := by
  have hprev : evalHolePrevData? ρ.vars h = some hv_v := (evalHolePrevData?_eq_dataValLookup? hr hρ).trans hlk_hv
  have hmap : (Ω.lookup h).map Val.stripLoans = some (.borrowMut ℓ v) := by simp [hbor, Val.stripLoans]
  cases v with
  | sym σ τ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%hσ, %hp, %hsz, %hf, %hfl⟩
    isplitl []
    · ipureintro; exact holeToITreeState_eq_ret htr ((readHoleStateData?_borrowMut_sym hmap).trans hσ)
    · ipureintro; exact ⟨hσ, hp, hsz, hf, hfl⟩
  | symB σ τ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%shrOrig, %hσ, %hs, %hm, %htok, %hsz, %hf, %hfl⟩
    isplitl []
    · ipureintro; exact holeToITreeState_eq_ret htr (by simp only [readHoleStateData?, hmap]; exact hσ)
    · iexists shrOrig; ipureintro; exact ⟨hσ, hs, hm, htok, hsz, hf, hfl⟩
  | _ =>
    iintro Hvf
    isplitl []
    · ipureintro; exact holeToITreeState_eq_ret htr (by simp only [readHoleStateData?, hmap]; exact hprev)
    · iexact Hvf

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupSlotDataVal_append_left_of_not_mem
    {t₀ t₁ : List ((SlotKey × DataTy) × DataVal)} {sk : SlotKey × DataTy}
    (h : ∀ p ∈ t₀, p.1.1 ≠ sk.1) :
    lookupSlotDataVal (t₀ ++ t₁) sk = lookupSlotDataVal t₁ sk := by
  induction t₀ with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
    have hne : x.1 ≠ sk := fun he => h x (.head _) (congrArg Prod.fst he)
    simp only [beq_false_of_ne hne]
    exact ih fun y hy => h y (.tail _ hy)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupSlotDataVal_append_eq_left_of_not_mem_right
    {t₀ t₁ : List ((SlotKey × DataTy) × DataVal)} {sk : SlotKey × DataTy}
    (h : ∀ p ∈ t₁, p.1.1 ≠ sk.1) :
    lookupSlotDataVal (t₀ ++ t₁) sk = lookupSlotDataVal t₀ sk := by
  induction t₀ with
  | nil =>
    dsimp only [List.nil_append]
    induction t₁ with
    | nil => rfl
    | cons y ys ih =>
      dsimp only [lookupSlotDataVal, List.findSome?_cons]
      have hne : y.1 ≠ sk := fun he => h y (.head _) (congrArg Prod.fst he)
      simp only [beq_false_of_ne hne]
      exact ih fun z hz => h z (.tail _ hz)
  | cons x xs ih =>
    dsimp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
    by_cases hx : x.1 == sk
    · simp [hx]
    · simp only [hx]; exact ih

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem evalValData_congr_findSharedLoanVal?_sym {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : DataEnv}
    (hfind : ∀ ℓ', Ω₂.findSharedLoanVal? ℓ' = Ω₁.findSharedLoanVal? ℓ')
    (hsym : ∀ σ, ρ₂.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    ∀ {w : Val} {hv? : Option DataVal}, EvalValData Ω₁ ρ₁ w hv? → EvalValData Ω₂ ρ₂ w hv? := by
  intro w hv? hew
  induction hew with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => rw [← hsym σ]; exact .sym σ τ
  | symB σ τ => rw [← hsym σ]; exact .symB σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfw _ ih => exact .borrowShr τ ((hfind _).trans hfw) ih
  | borrowRes τ hfw _ ih => exact .borrowRes τ ((hfind _).trans hfw) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem nestedAbsBorrowMutPayloadOK_no_loanMut_local :
    ∀ {v : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty},
      nestedAbsBorrowMutPayloadOK v = Bool.true → v.lookup vh ≠ some (.loanMut ℓ τ) := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro vh ℓ τ hok h
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · cases hok <;> simp [Val.lookup] at h
    · cases hok; all_goals (cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at h <;> cases h)
  | left w _ ih | right w _ ih | loanShr _ w ih =>
    intro vh ℓ τ hok h
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at h
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at h <;> try contradiction
      exact ih hok h
  | pair v₀ v₁ ih₀ ih₁ =>
    intro vh ℓ τ hok h
    simp only [nestedAbsBorrowMutPayloadOK, Bool.and_eq_true] at hok
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at h
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at h <;> try contradiction
      · exact ih₀ hok.1 h
      · exact ih₁ hok.2 h

private theorem list_split_getElem {α : Type _} :
    ∀ {xs : List α} {idx : Nat} {x : α}, xs[idx]? = some x →
      xs = xs.take idx ++ [x] ++ xs.drop (idx + 1)
  | [], _, _, h => by cases h
  | y :: ys, 0, x, h => by simp at h; subst h; rfl
  | y :: ys, idx + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa using congrArg (y :: ·) (list_split_getElem h)

private theorem list_set_split_getElem {α : Type _} :
    ∀ {xs : List α} {idx : Nat} {x y : α}, xs[idx]? = some x →
      xs.set idx y = xs.take idx ++ [y] ++ xs.drop (idx + 1)
  | [], _, _, _, h => by cases h
  | z :: zs, 0, _, y, h => by simp at h; rfl
  | z :: zs, idx + 1, x, y, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa using congrArg (z :: ·) (list_set_split_getElem h)

private theorem val_lookup_cnt_le' {cnt : Val → Nat}
    (hpair : ∀ a b, cnt (.pair a b) = cnt a + cnt b)
    (hleft : ∀ a τ, cnt (.left a τ) = cnt a)
    (hright : ∀ b τ, cnt (.right b τ) = cnt b)
    (hbm_le : ∀ ℓ a, cnt a ≤ cnt (.borrowMut ℓ a))
    (hls : ∀ ℓ a, cnt (.loanShr ℓ a) = cnt a) :
    ∀ {v u : Val} {vh : ValHole}, v.lookup vh = some u → cnt u ≤ cnt v := by
  intro v u vh hvl
  induction vh generalizing v u with
  | here => simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact Nat.le_refl _
  | step vh s ih =>
    cases hmid : v.lookup vh with
    | none => cases s <;> simp [Val.lookup, hmid] at hvl
    | some mid =>
      have ih_mid := ih hmid
      cases s <;> cases mid <;> simp only [Val.lookup, hmid, Option.some.injEq] at hvl <;> try contradiction
      · rename_i a b; rcases hvl with rfl; have := hpair a b; omega
      · rename_i a b; rcases hvl with rfl; have := hpair a b; omega
      · rename_i a τ_m; rcases hvl with rfl; have := hleft a τ_m; omega
      · rename_i b τ_m; rcases hvl with rfl; have := hright b τ_m; omega
      · rename_i ℓ_m a; rcases hvl with rfl; exact Nat.le_trans (hbm_le ℓ_m a) ih_mid
      · rename_i ℓ_m a; rcases hvl with rfl; have := hls ℓ_m a; omega

private theorem valHole_additive_gen' {cnt : Val → Nat}
    (hpair : ∀ a b, cnt (.pair a b) = cnt a + cnt b)
    (hleft : ∀ a τ, cnt (.left a τ) = cnt a)
    (hright : ∀ b τ, cnt (.right b τ) = cnt b)
    (hbm : ∀ ℓ a b, cnt (.borrowMut ℓ a) + cnt b = cnt (.borrowMut ℓ b) + cnt a)
    (hls : ∀ ℓ a, cnt (.loanShr ℓ a) = cnt a) :
    ∀ {vh : ValHole} {v u w v' : Val},
      v.lookup vh = some u → v.update vh w = some v' → cnt v' + cnt u = cnt v + cnt w := by
  intro vh; induction vh with
  | here =>
    intro v u w v' hvl hvu
    simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
    simp only [Val.update, Option.some.injEq] at hvu; subst hvu; omega
  | step vh s ih =>
    intro v u w v' hvl hvu
    cases hmid : v.lookup vh with
    | none => cases s <;> simp [Val.lookup, hmid] at hvl
    | some mid =>
      cases s <;> cases mid <;> simp only [Val.lookup, Val.update, hmid, Option.some.injEq] at hvl hvu <;> try contradiction
      · rename_i a b; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hpair a b; have h2 := hpair w b; omega
      · rename_i a b; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hpair a b; have h2 := hpair a w; omega
      · rename_i a τ_m; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hleft a τ_m; have h2 := hleft w τ_m; omega
      · rename_i b τ_m; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hright b τ_m; have h2 := hright w τ_m; omega
      · rename_i ℓ_m a; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hbm ℓ_m a w; omega
      · rename_i ℓ_m a; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hls ℓ_m a; have h2 := hls ℓ_m w; omega

private theorem absSumCnt_mem_le' {cnt : Val → Nat} {xs : List RegionAbs} {A : RegionAbs} (hA : A ∈ xs) :
    (A.vals.map cnt).sum ≤ absSumCnt cnt xs := by
  change listSumCnt cnt A.vals ≤ absSumCnt cnt xs
  induction xs with
  | nil => cases hA
  | cons B Bs ih =>
    dsimp only [absSumCnt] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hA with rfl | htl
    · omega
    · have := ih htl; omega

private theorem loansMutData_eq_map' (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction A.vals with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.map_append, ih]; congr 1
    induction v <;> simp_all [Val.activeLoansMutData, activeLoanMutTys, List.map_append]

private theorem borrowsMutData_eq_map' (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  induction A.vals with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.map_append, ih]; congr 1
    induction v <;> simp_all [Val.activeBorrowsMutData, activeBorrowMutTys, List.map_append]

private theorem splitPendingByTy_loanMut_fst {R : List RegionVar} {ℓ_r : Loan} {τ_l τ : Ty} :
    (splitPendingByTy R (.loanMut ℓ_r τ_l) τ).1 = .loanMut ℓ_r τ_l ∧
    (splitPendingByTy R (.loanMut ℓ_r τ_l) τ).2.1 = [] := by
  cases τ <;> simp [splitPendingByTy] <;> split <;> simp

private theorem loanSplitTyOK_of_bool {R : List RegionVar} {τ : Ty}
    (hb : (τ.hasBorrows == Bool.false ||
      match τ with
      | .refMut ρ' _ => R.contains ρ' && τ.hasBorrows && τ.flatMut && τ.noRefInRef
      | _ => Bool.false) = Bool.true) : LoanSplitTyOK R τ := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with h0 | h1
  · exact .inl h0
  · cases τ with
    | refMut ρ' τ' =>
      simp only [Bool.and_eq_true] at h1
      exact .inr ⟨ρ', τ', rfl, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
    | _ => cases h1

private theorem pipeVals_borrows_count_pos' {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {w : Val},
      SplitPendingArgOK R v τ = Bool.true →
      w ∈ (splitPendingByTy R v τ).2.1 →
      ∀ ℓ_b dty, (ℓ_b, dty) ∈ w.activeBorrowsMutData → 1 ≤ v.countBorrowMut ℓ_b := by
  intro v τ w hsplit hw ℓ_b dty hm
  rcases (splitPendingByTy_pipeVals_props hsplit w hw).1 with ⟨ℓ₀, τ₀, rfl, _⟩ | ⟨ℓ₀, τ₀, rfl⟩
  · simp only [Val.activeBorrowsMutData, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, _⟩ := hm
    induction v generalizing τ with
    | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOK] at hsplit <;> simp [splitPendingByTy] at hw
    | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOK] at hsplit; simp [splitPendingByTy] at hw
    | symB _ _ => dsimp only [splitPendingByTy] at hw; split at hw <;> simp at hw
    | borrowShr _ _ =>
      cases τ with
      | ref ρ' τ' =>
        simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
        simp only [splitPendingByTy, hsplit.1.1.1.1, ↓reduceIte, List.mem_singleton] at hw
        cases hw
      | _ => simp [SplitPendingArgOK] at hsplit
    | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
      cases τ <;> simp [SplitPendingArgOK] at hsplit
    | sym _ _ => simp [splitPendingByTy] at hw
    | loanMut _ τ_r =>
      simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
      rcases hsplit with ⟨rfl, _⟩
      rw [splitPendingByTy_loanMut_fst.2] at hw; cases hw
    | borrowMut ℓ_m u _ =>
      cases τ with
      | refMut ρ' τ' =>
        simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
        simp only [splitPendingByTy, hsplit.1.1, ↓reduceIte, List.mem_singleton] at hw
        cases hw; simp [Val.countBorrowMut]
      | _ => simp [SplitPendingArgOK] at hsplit
    | left u _ ih | right u _ ih =>
      cases τ with
      | sum _ _ =>
        simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
        have := ih hsplit.2 (by simpa [splitPendingByTy] using hw); simp [Val.countBorrowMut]; exact this
      | _ => simp [SplitPendingArgOK] at hsplit
    | pair v₀ v₁ ih₀ ih₁ =>
      cases τ with
      | pair _ _ =>
        simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
        simp only [splitPendingByTy, List.mem_append] at hw
        simp only [Val.countBorrowMut]
        rcases hw with hw | hw
        · have := ih₀ hsplit.1 hw; omega
        · have := ih₁ hsplit.2 hw; omega
      | _ => simp [SplitPendingArgOK] at hsplit
  · simp [Val.activeBorrowsMutData] at hm

private theorem containsLoan_splitPendingByTy {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {ℓ' : Loan},
      SplitPendingArgOK R v τ = Bool.true →
      v.containsLoan ℓ' = Bool.true →
      (splitPendingByTy R v τ).1.containsLoan ℓ' = Bool.true ∨
        ∃ w ∈ (splitPendingByTy R v τ).2.1, w.containsLoan ℓ' = Bool.true := by
  intro v τ ℓ' hsplit hcl
  induction v generalizing τ with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOK] at hsplit <;> simp [Val.containsLoan] at hcl
  | rawPtr _ _ _ | sym _ _ | symB _ _ => simp [Val.containsLoan] at hcl
  | borrowShr ℓ_s τ_v =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      refine .inr ⟨.borrowShr ℓ_s τ_v, ?_, hcl⟩
      simp only [splitPendingByTy, hsplit.1.1.1.1, ↓reduceIte]
      exact .head _
    | _ => simp [SplitPendingArgOK] at hsplit
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOK] at hsplit
  | loanMut _ _ =>
    rw [splitPendingByTy_loanMut_fst.1]; exact .inl hcl
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
      have hmemR : ρ' ∈ R := List.contains_iff_mem.mp hsplit.1.1
      simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcl
      rcases hcl with rfl | hwc
      · refine .inr ⟨.borrowMut ℓ' (.ignored τ'), ?_, by simp [Val.containsLoan]⟩
        simp [splitPendingByTy, hmemR]
      · rcases ih hsplit.2 hwc with h1 | ⟨u, hu, _⟩
        · exact .inl (by simp [splitPendingByTy, hmemR, h1])
        · rw [(splitPendingByTy_snd_eq_nil_of_hasBorrows_false hsplit.2 hsplit.1.2).1] at hu
          cases hu
    | _ => simp [SplitPendingArgOK] at hsplit
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      rcases ih hsplit.2 (by simpa [Val.containsLoan] using hcl) with h1 | ⟨u, hu, hcu⟩
      · exact .inl (by simpa [splitPendingByTy, Val.containsLoan] using h1)
      · exact .inr ⟨u, by simpa [splitPendingByTy] using hu, hcu⟩
    | _ => simp [SplitPendingArgOK] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [Val.containsLoan, Bool.or_eq_true] at hcl
      rcases hcl with hc0 | hc1
      · rcases ih₀ hsplit.1 hc0 with h1 | ⟨u, hu, hcu⟩
        · exact .inl (by simp [splitPendingByTy, Val.containsLoan, h1])
        · exact .inr ⟨u, by simp [splitPendingByTy, hu], hcu⟩
      · rcases ih₁ hsplit.2 hc1 with h1 | ⟨u, hu, hcu⟩
        · exact .inl (by simp [splitPendingByTy, Val.containsLoan, h1])
        · exact .inr ⟨u, by simp [splitPendingByTy, hu], hcu⟩
    | _ => simp [SplitPendingArgOK] at hsplit

private theorem val_containsBorrowShrRes_update_self_eq {u u₀ w u' : Val} {vh : ValHole}
    (hvl : u.lookup vh = some u₀) (hvu : u.update vh w = some u')
    (hu₀ : ∀ ℓ', u₀.containsBorrowShrRes ℓ' = Bool.false)
    (hw : ∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.false) :
    ∀ ℓ', u'.containsBorrowShrRes ℓ' = u.containsBorrowShrRes ℓ' := by
  induction u generalizing vh u' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ'; simp [Val.containsBorrowShrRes, ih hvl ha ℓ']
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; intro ℓ'; simp [Val.containsBorrowShrRes, iha hvl ha ℓ']
      · cases hb : b.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; intro ℓ'; simp [Val.containsBorrowShrRes, ihb hvl hb ℓ']

private theorem val_containsTopBorrowShrRes_update_self_eq {u u₀ w u' : Val} {vh : ValHole}
    (hvl : u.lookup vh = some u₀) (hvu : u.update vh w = some u')
    (hu₀ : ∀ ℓ', u₀.containsTopBorrowShrRes ℓ' = Bool.false)
    (hw : ∀ ℓ', w.containsTopBorrowShrRes ℓ' = Bool.false) :
    ∀ ℓ', u'.containsTopBorrowShrRes ℓ' = u.containsTopBorrowShrRes ℓ' := by
  induction u generalizing vh u' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ'; simp [Val.containsTopBorrowShrRes, ih hvl ha ℓ']
  | loanShr _ a _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ'; rfl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; intro ℓ'; simp [Val.containsTopBorrowShrRes, iha hvl ha ℓ']
      · cases hb : b.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; intro ℓ'; simp [Val.containsTopBorrowShrRes, ihb hvl hb ℓ']

private theorem containsLoanMut_of_lookup {v u : Val} {vh : ValHole} {ℓ' : Loan}
    (hvl : v.lookup vh = some u) (hc : u.containsLoanMut ℓ' = Bool.true) :
    v.containsLoanMut ℓ' = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      simpa [Val.containsLoanMut] using ih hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · simp [Val.containsLoanMut, iha hvl]
      · simp [Val.containsLoanMut, ihb hvl]

private theorem containsLoanMut_of_val_update' {v w v' : Val} {vh : ValHole} {ℓ' : Loan}
    (hvu : v.update vh w = some v') (hc : v'.containsLoanMut ℓ' = Bool.true) :
    v.containsLoanMut ℓ' = Bool.true ∨ w.containsLoanMut ℓ' = Bool.true := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> cases hvu
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> try contradiction
      cases ha : a.update vh' w <;> simp [ha] at hvu
      subst hvu; simpa [Val.containsLoanMut] using ih ha hc
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> try contradiction
      · cases ha : a.update vh' w <;> simp [ha] at hvu; subst hvu
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        rcases hc with hc | hc
        · rcases iha ha hc with h1 | h2; exact .inl (.inl h1); exact .inr h2
        · exact .inl (.inr hc)
      · cases hb : b.update vh' w <;> simp [hb] at hvu; subst hvu
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        rcases hc with hc | hc
        · exact .inl (.inl hc)
        · rcases ihb hb hc with h1 | h2; exact .inl (.inr h1); exact .inr h2

private theorem containsLoanMut_splitPendingByTy_fst {R : List RegionVar} {v : Val} {τ : Ty} {ℓ' : Loan}
    (hc : (splitPendingByTy R v τ).1.containsLoanMut ℓ' = Bool.true) :
    v.containsLoanMut ℓ' = Bool.true := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowRes _ _ | ignored _
  | loanShr _ _ =>
    cases τ <;> simp_all [splitPendingByTy, Val.containsLoanMut]
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ => dsimp only [splitPendingByTy] at hc; split at hc <;> simp [Val.containsLoanMut] at hc
    | _ => simp [splitPendingByTy, Val.containsLoanMut] at hc
  | loanMut _ _ =>
    rw [splitPendingByTy_loanMut_fst.1] at hc; exact hc
  | symB _ _ => dsimp only [splitPendingByTy] at hc; split at hc <;> simp [Val.containsLoanMut] at hc
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ => simp only [splitPendingByTy, Val.containsLoanMut] at hc ⊢; exact ih hc
    | _ => simp only [splitPendingByTy, Val.containsLoanMut] at hc ⊢; exact hc
  | pair a b iha ihb =>
    cases τ with
    | pair _ _ =>
      simp only [splitPendingByTy, Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
      rcases hc with hc | hc; exact .inl (iha hc); exact .inr (ihb hc)
    | _ => simp_all [splitPendingByTy]
  | borrowMut _ w ih =>
    cases τ with
    | refMut _ _ =>
      dsimp only [splitPendingByTy] at hc; split at hc <;> simp only [Val.containsLoanMut] at hc ⊢ <;> exact ih hc
    | _ => simp_all [splitPendingByTy]

private theorem valContainsSym_of_lookup {v u : Val} {vh : ValHole} {σ : SymId}
    (hvl : v.lookup vh = some u) (hc : u.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      simpa [Val.containsSym] using ih hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · simp [Val.containsSym, iha hvl]
      · simp [Val.containsSym, ihb hvl]

private theorem valContainsSym_of_update {v w v' : Val} {vh : ValHole} {σ : SymId}
    (hvu : v.update vh w = some v') (hc : v'.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true ∨ w.containsSym σ = Bool.true := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> cases hvu
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> try contradiction
      cases ha : a.update vh' w <;> simp [ha] at hvu
      subst hvu; simpa [Val.containsSym] using ih ha hc
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> try contradiction
      · cases ha : a.update vh' w <;> simp [ha] at hvu; subst hvu
        simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
        rcases hc with hc | hc
        · rcases iha ha hc with h1 | h2; exact .inl (.inl h1); exact .inr h2
        · exact .inl (.inr hc)
      · cases hb : b.update vh' w <;> simp [hb] at hvu; subst hvu
        simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
        rcases hc with hc | hc
        · exact .inl (.inl hc)
        · rcases ihb hb hc with h1 | h2; exact .inl (.inr h1); exact .inr h2

private theorem valContainsSym_splitPending_fst {R : List RegionVar} {v : Val} {τ : Ty} {σ : SymId}
    (hc : (splitPendingByTy R v τ).1.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowRes _ _ | ignored _
  | loanShr _ _ =>
    cases τ <;> simp_all [splitPendingByTy, Val.containsSym]
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ => dsimp only [splitPendingByTy] at hc; split at hc <;> simp [Val.containsSym] at hc
    | _ => simp [splitPendingByTy, Val.containsSym] at hc
  | loanMut _ _ =>
    rw [splitPendingByTy_loanMut_fst.1] at hc; exact hc
  | symB _ _ => dsimp only [splitPendingByTy] at hc; split at hc <;> simp_all [Val.containsSym]
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ => simp only [splitPendingByTy, Val.containsSym] at hc ⊢; exact ih hc
    | _ => simp only [splitPendingByTy, Val.containsSym] at hc ⊢; exact hc
  | pair a b iha ihb =>
    cases τ with
    | pair _ _ =>
      simp only [splitPendingByTy, Val.containsSym, Bool.or_eq_true] at hc ⊢
      rcases hc with hc | hc; exact .inl (iha hc); exact .inr (ihb hc)
    | _ => simp_all [splitPendingByTy]
  | borrowMut _ w ih =>
    cases τ with
    | refMut _ _ =>
      dsimp only [splitPendingByTy] at hc; split at hc <;> simp only [Val.containsSym] at hc ⊢ <;> exact ih hc
    | _ => simp_all [splitPendingByTy]

private theorem mem_valAllSymBs_of_mem_pipeProjs {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {σ : SymId} {τ_s : Ty},
      AbsProj.projBorrows σ τ_s R ∈ (splitPendingByTy R v τ).2.2 →
      σ ∈ valAllSymBs v := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    intro τ σ τ_s hp; cases τ <;> simp [splitPendingByTy] at hp
  | borrowShr _ _ =>
    intro τ σ τ_s hp; cases τ <;> simp [splitPendingByTy] at hp; split at hp <;> simp at hp
  | loanMut _ _ =>
    intro τ σ τ_s hp; cases τ with
    | refMut _ _ => dsimp only [splitPendingByTy] at hp; split at hp <;> simp at hp
    | _ => simp [splitPendingByTy] at hp
  | symB σ' _ =>
    intro τ σ τ_s hp; dsimp only [splitPendingByTy] at hp; split at hp <;> simp at hp
    obtain ⟨rfl, rfl, _⟩ := hp; simp [valAllSymBs]
  | left w _ ih | right w _ ih =>
    intro τ σ τ_s hp; cases τ with
    | sum _ _ => simp only [splitPendingByTy] at hp; simp [valAllSymBs]; exact ih hp
    | _ => simp [splitPendingByTy] at hp
  | borrowMut _ w ih =>
    intro τ σ τ_s hp; cases τ with
    | refMut _ _ =>
      dsimp only [splitPendingByTy] at hp; split at hp
      · simp at hp
      · simp only [valAllSymBs]; exact ih hp
    | _ => simp [splitPendingByTy] at hp
  | pair a b iha ihb =>
    intro τ σ τ_s hp; cases τ with
    | pair _ _ =>
      simp only [splitPendingByTy, List.mem_append, valAllSymBs] at hp ⊢
      rcases hp with hp | hp; exact .inl (iha hp); exact .inr (ihb hp)
    | _ => simp [splitPendingByTy] at hp

private theorem valHasSymBTy_of_mem_pipeProjs {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {σ : SymId} {τ_s : Ty},
      SplitPendingArgOK R v τ = Bool.true →
      AbsProj.projBorrows σ τ_s R ∈ (splitPendingByTy R v τ).2.2 →
      valHasSymBTy σ τ_s v := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    intro τ σ τ_s _ hp; cases τ <;> simp [splitPendingByTy] at hp
  | borrowShr _ _ =>
    intro τ σ τ_s _ hp; cases τ <;> simp [splitPendingByTy] at hp; split at hp <;> simp at hp
  | loanMut _ _ =>
    intro τ σ τ_s _ hp; cases τ with
    | refMut _ _ => dsimp only [splitPendingByTy] at hp; split at hp <;> simp at hp
    | _ => simp [splitPendingByTy] at hp
  | symB σ' τ' =>
    intro τ σ τ_s hsplit hp
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    dsimp only [splitPendingByTy] at hp; split at hp <;> simp at hp
    obtain ⟨rfl, rfl, _⟩ := hp; exact ⟨rfl, rfl⟩
  | left w _ ih | right w _ ih =>
    intro τ σ τ_s hsplit hp; cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTy] at hp; exact ih hsplit.2 hp
    | _ => simp [splitPendingByTy] at hp
  | borrowMut _ w ih =>
    intro τ σ τ_s hsplit hp; cases τ with
    | refMut _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      dsimp only [splitPendingByTy] at hp; split at hp
      · simp at hp
      · exact ih hsplit.2 hp
    | _ => simp [splitPendingByTy] at hp
  | pair a b iha ihb =>
    intro τ σ τ_s hsplit hp; cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTy, List.mem_append] at hp
      rcases hp with hp | hp; exact .inl (iha hsplit.1 hp); exact .inr (ihb hsplit.2 hp)
    | _ => simp [splitPendingByTy] at hp

private theorem valAllSymBs_of_lookup_symB {v u : Val} {vh : ValHole} {σ : SymId}
    (hvl : v.lookup vh = some u) (hm : σ ∈ valAllSymBs u) :
    σ ∈ valAllSymBs v := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hm
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hm
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      simpa [valAllSymBs] using ih hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hm
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · simp [valAllSymBs, iha hvl]
      · simp [valAllSymBs, ihb hvl]

private theorem stateValSymBs_of_env_mem {Ω : State} {id : Ident} {v : Val} {σ : SymId}
    (hg : Ω.env.get? id = some v) (hm : σ ∈ valAllSymBs v) :
    σ ∈ stateValSymBs Ω :=
  List.mem_append_left _ (mem_stateEnvSymBs_iff.mpr ⟨id, v, hg, mem_valAllSymBs_iff.mp hm⟩)

private theorem val_containsBorrowShrRes_of_lookup_sp {v u : Val} {vh : ValHole} {ℓ' : Loan}
    (hvl : v.lookup vh = some u) (hc : u.containsBorrowShrRes ℓ' = Bool.true) :
    v.containsBorrowShrRes ℓ' = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      simpa [Val.containsBorrowShrRes] using ih hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · simp [Val.containsBorrowShrRes, iha hvl]
      · simp [Val.containsBorrowShrRes, ihb hvl]

private theorem containsBorrowShrRes_of_val_lookup_update_false_sp {v u w v' : Val} {vh : ValHole} {ℓ' : Loan}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hu : u.containsBorrowShrRes ℓ' = Bool.false)
    (hv : v.containsBorrowShrRes ℓ' = Bool.true) :
    v'.containsBorrowShrRes ℓ' = Bool.true := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hu] at hv; cases hv
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hu] at hv; cases hv
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; simpa [Val.containsBorrowShrRes] using ih hvl ha hv
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hu] at hv; cases hv
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu; subst hvu
        simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hv ⊢
        rcases hv with h | h; exact .inl (iha hvl ha h); exact .inr h
      · cases hb : b.update vh' w <;> simp [Val.update_prepend, hb] at hvu; subst hvu
        simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hv ⊢
        rcases hv with h | h; exact .inl h; exact .inr (ihb hvl hb h)

private theorem valAllSymBs_splitPending_sublist {R : List RegionVar} {v : Val} {τ : Ty} :
    (valAllSymBs (splitPendingByTy R v τ).1).Sublist (valAllSymBs v) := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _
  | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTy, valAllSymBs]
  | borrowShr _ _ =>
    cases τ <;> simp [splitPendingByTy, valAllSymBs]; split <;> simp [valAllSymBs]
  | loanMut _ _ =>
    rw [splitPendingByTy_loanMut_fst.1]; exact .refl _
  | symB _ _ => dsimp only [splitPendingByTy]; split <;> simp [valAllSymBs]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTy]; split
      · exact ih
      · simpa [valAllSymBs] using ih
    | _ => simp [splitPendingByTy]
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ => simpa [splitPendingByTy, valAllSymBs] using ih
    | _ => simp [splitPendingByTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ => simpa [splitPendingByTy, valAllSymBs] using ih₀.append ih₁
    | _ => simp [splitPendingByTy]

private theorem valAllSymBs_update_loanMut {v v' w : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hvl : v.lookup vh = some (.loanMut ℓ τ)) (hvu : v.update vh w = some v') :
    (valAllSymBs v').Perm (valAllSymBs w ++ valAllSymBs v) := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | loanMut _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; simp [valAllSymBs]
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | borrowMut _ w₀ ih | left w₀ _ ih | right w₀ _ ih | loanShr _ w₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; simpa [valAllSymBs] using ih hvl ha
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : v₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; simpa [valAllSymBs, List.append_assoc] using (ih₀ hvl ha).append_right (valAllSymBs v₁)
      · cases hb : v₁.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu
        have hperm := (ih₁ hvl hb).append_left (valAllSymBs v₀)
        simp only [valAllSymBs]
        exact hperm.trans (by
          rw [← List.append_assoc]
          exact (List.perm_append_comm.append_right _).trans (by simp [List.append_assoc]))

private theorem activeBorrowMutTys_update_loanMut {v v' w : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hok : nestedAbsValNoNestedRef v = Bool.true)
    (hvl : v.lookup vh = some (.loanMut ℓ τ)) (hvu : v.update vh w = some v')
    (hbm : activeBorrowMutTys w = []) :
    activeBorrowMutTys v' = activeBorrowMutTys v := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | loanMut _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; simp [activeBorrowMutTys, hbm]
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | borrowMut _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      exact absurd hvl (nestedAbsBorrowMutPayloadOK_no_loanMut_local hok)
  | left w₀ _ ih | right w₀ _ ih | loanShr _ w₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; simpa [activeBorrowMutTys] using ih hok hvl ha
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · simp only [nestedAbsValNoNestedRef, Bool.and_eq_true] at hok
      cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : v₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; simp [activeBorrowMutTys, ih₀ hok.1 hvl ha]
      · cases hb : v₁.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; simp [activeBorrowMutTys, ih₁ hok.2 hvl hb]

private theorem absMutLoanInputsNested_split_mid {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      L₁.length = hvs₁.length →
      absMutLoanInputsNested (GF := GF) γt L (L₁ ++ L₂) (hvs₁ ++ hvs₂) nestedIns ⊢
        ∃ nested₁ nested₂, ⌜nestedIns = nested₁ ++ nested₂ ∧
            nested₁.length = (L₁.filter (fun p => isNestedMutSlot p.2)).length⌝ ∗
          absMutLoanInputsNested γt L L₁ hvs₁ nested₁ ∗
          absMutLoanInputsNested γt L L₂ hvs₂ nested₂
  | [], _, [], _, nestedIns, _ => by
    dsimp only [List.nil_append, absMutLoanInputsNested]
    iintro H; iexists [], nestedIns
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl []; · dsimp only [absMutLoanInputsNested]; exact .rfl
    · iexact H
  | [], _, _ :: _, _, _, h => by cases h
  | _ :: _, _, [], _, _, h => by cases h
  | (ℓ₁, τ₁) :: L₁, L₂, hv₁ :: hvs₁, hvs₂, nestedIns, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    dsimp only [List.cons_append, absMutLoanInputsNested]
    by_cases hnest : isNestedMutSlot τ₁ = Bool.true
    · simp only [hnest, ↓reduceIte]
      cases nestedIns with
      | nil => exact BI.false_elim
      | cons nr nestedRest =>
        rcases nr with ⟨v_gb, shr_gb⟩
        iintro ⟨Hhead, Hrest⟩
        icases absMutLoanInputsNested_split_mid (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hlen $$ Hrest with
          ⟨%n₁, %n₂, ⟨%hn_eq, %hn_len⟩, H₁, H₂⟩
        iexists ((v_gb, shr_gb) :: n₁), n₂
        isplitl []; · ipureintro; exact ⟨congrArg ((v_gb, shr_gb) :: ·) hn_eq, by simp [hnest, hn_len]⟩
        isplitl [Hhead H₁]
        · isplitl [Hhead]
          · iexact Hhead
          · iexact H₁
        · iexact H₂
    · have hnf : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hnest
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhead, Hrest⟩
      icases absMutLoanInputsNested_split_mid (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hlen $$ Hrest with
        ⟨%n₁, %n₂, ⟨%hn_eq, %hn_len⟩, H₁, H₂⟩
      iexists n₁, n₂
      isplitl []; · ipureintro; exact ⟨hn_eq, by simp [hnf, hn_len]⟩
      isplitl [Hhead H₁]
      · isplitl [Hhead]
        · iexact Hhead
        · iexact H₁
      · iexact H₂

private theorem absMutLoanInputsNested_insert_nested {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ℓ : Loan} {τ : Ty} {v_gb : LLBC.Val} {shr_gb : ShrList} {hv_v : DataVal}
    (hnest : isNestedMutSlot τ = Bool.true) :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List DataVal} {n₁ n₂ : List (LLBC.Val × ShrList)},
      (absMutLoanInputsNested (GF := GF) γt L L₁ hvs₁ n₁ ∗
       ((L ℓ ↦mut[γt] v_gb) ∗ symRawShrTokBag γt shr_gb ∗
         ⌜SymTyMatchesOwn τ v_gb hv_v ∧ SymShrTokMatch shr_gb (symShrLeaves τ v_gb hv_v)⌝) ∗
       absMutLoanInputsNested γt L L₂ hvs₂ n₂) ⊢
        absMutLoanInputsNested γt L (L₁ ++ [(ℓ, τ)] ++ L₂) (hvs₁ ++ [hv_v] ++ hvs₂) (n₁ ++ [(v_gb, shr_gb)] ++ n₂)
  | [], _, [], _, [], _ => by
    simp only [List.nil_append, List.singleton_append, absMutLoanInputsNested, hnest, ↓reduceIte]
    iintro ⟨_, Hmid, H₂⟩
    isplitl [Hmid]
    · iexact Hmid
    · iexact H₂
  | [], _, [], _, _ :: _, _ | [], _, _ :: _, _, _, _ | _ :: _, _, [], _, _, _ => by
    dsimp only [absMutLoanInputsNested]; iintro ⟨Hfalse, _⟩; iexfalso; iexact Hfalse
  | (ℓ₁, τ₁) :: L₁, L₂, hv₁ :: hvs₁, hvs₂, n₁, n₂ => by
    dsimp only [List.cons_append, List.append_assoc, absMutLoanInputsNested]
    by_cases hn₁ : isNestedMutSlot τ₁ = Bool.true
    · simp only [hn₁, ↓reduceIte]
      cases n₁ with
      | nil => iintro ⟨Hfalse, _⟩; iexfalso; iexact Hfalse
      | cons nr n₁' =>
        rcases nr with ⟨v_1, shr_1⟩
        dsimp only [List.cons_append]
        iintro ⟨⟨Hhead, H₁⟩, Hmid, H₂⟩
        isplitl [Hhead]; · iexact Hhead
        iapply (absMutLoanInputsNested_insert_nested (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hnest)
        iframe H₁ Hmid H₂
    · have hnf₁ : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hn₁
      simp only [hnf₁, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨Hhead, H₁⟩, Hmid, H₂⟩
      isplitl [Hhead]; · iexact Hhead
      iapply (absMutLoanInputsNested_insert_nested (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hnest)
      iframe H₁ Hmid H₂

private theorem absNestedLoanResiduals_split_nested {ctx : NestedResCtx GF}
    {ℓ : Loan} {τ : Ty} {v_gb : LLBC.Val} {shr_gb : ShrList} {hv_v : DataVal}
    (hnest : isNestedMutSlot τ = Bool.true) :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List DataVal} {n₁ n₂ : List (LLBC.Val × ShrList)},
      L₁.length = hvs₁.length →
      n₁.length = (L₁.filter (fun p => isNestedMutSlot p.2)).length →
      absNestedLoanResiduals ctx (L₁ ++ [(ℓ, τ)] ++ L₂) (hvs₁ ++ [hv_v] ++ hvs₂) (n₁ ++ [(v_gb, shr_gb)] ++ n₂) ⊢
        absNestedLoanResiduals ctx L₁ hvs₁ n₁ ∗
        ctx.resLoan ℓ v_gb shr_gb hv_v ∗
        absNestedLoanResiduals ctx L₂ hvs₂ n₂
  | [], L₂, [], hvs₂, [], n₂, _, _ => by
    simp only [List.nil_append, List.singleton_append, absNestedLoanResiduals, hnest, ↓reduceIte]
    exact (BI.emp_sep (PROP := IProp GF)).mpr
  | [], _, [], _, _ :: _, _, _, hnl => by simp at hnl
  | [], _, _ :: _, _, _, _, hl, _ | _ :: _, _, [], _, _, _, hl, _ => by cases hl
  | (ℓ₁, τ₁) :: L₁, L₂, hv₁ :: hvs₁, hvs₂, n₁, n₂, hl, hnl => by
    simp only [List.length_cons, Nat.succ.injEq] at hl
    simp only [List.cons_append]
    dsimp only [absNestedLoanResiduals]
    by_cases hn₁ : isNestedMutSlot τ₁ = Bool.true
    · simp only [hn₁, ↓reduceIte]
      cases n₁ with
      | nil => simp [hn₁] at hnl
      | cons nr n₁' =>
        rcases nr with ⟨v_1, shr_1⟩
        simp only [List.filter_cons, hn₁, ↓reduceIte, List.length_cons, Nat.succ.injEq] at hnl
        simp only [List.cons_append]
        iintro ⟨Hhead, Hrest⟩
        icases absNestedLoanResiduals_split_nested hnest hl hnl $$ Hrest with ⟨H₁, Hmid, H₂⟩
        isplitl [Hhead H₁]
        · isplitl [Hhead]
          · iexact Hhead
          · iexact H₁
        · iframe Hmid H₂
    · have hnf₁ : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hn₁
      simp only [hnf₁, Bool.false_eq_true, ↓reduceIte]
      simp only [List.filter_cons, hnf₁, Bool.false_eq_true, ↓reduceIte] at hnl
      exact absNestedLoanResiduals_split_nested hnest hl hnl

private theorem absNestedLoanResiduals_insert_plain {ctx : NestedResCtx GF} :
    ∀ {L_mid L₁ L₂ : List (Loan × Ty)} {hvs_mid hvs₁ hvs₂ : List DataVal} {n₁ n₂ : List (LLBC.Val × ShrList)},
      L₁.length = hvs₁.length →
      L_mid.length = hvs_mid.length →
      (∀ p ∈ L_mid, isNestedMutSlot p.2 = Bool.false) →
      n₁.length = (L₁.filter (fun p => isNestedMutSlot p.2)).length →
      (absNestedLoanResiduals ctx L₁ hvs₁ n₁ ∗ absNestedLoanResiduals ctx L₂ hvs₂ n₂) ⊢
        absNestedLoanResiduals ctx (L₁ ++ L_mid ++ L₂) (hvs₁ ++ hvs_mid ++ hvs₂) (n₁ ++ n₂)
  | L_mid, [], L₂, hvs_mid, [], hvs₂, [], n₂, _, hm, hnon, _ => by
    dsimp only [List.nil_append, absNestedLoanResiduals]
    revert hvs_mid hm hnon
    induction L_mid with
    | nil =>
      intro hvs_mid hm _; cases hvs_mid with | nil => exact BI.emp_sep.mp | cons _ _ => cases hm
    | cons p ps ih =>
      intro hvs_mid hm hnon
      cases hvs_mid with
      | nil => cases hm
      | cons hv hvs =>
        simp only [List.length_cons, Nat.succ.injEq] at hm
        have hnp := hnon p (.head _)
        simp only [List.cons_append, absNestedLoanResiduals, hnp, Bool.false_eq_true, ↓reduceIte]
        exact ih hvs hm (fun q hq => hnon q (.tail _ hq))
  | _, [], _, _, [], _, _ :: _, _, _, _, _, hnl => by simp at hnl
  | _, [], _, _, _ :: _, _, _, _, hl, _, _, _ => by cases hl
  | _, _ :: _, _, _, [], _, _, _, hl, _, _, _ => by cases hl
  | L_mid, (ℓ₁, τ₁) :: L₁, L₂, hvs_mid, hv₁ :: hvs₁, hvs₂, n₁, n₂, hl, hm, hnon, hnl => by
    simp only [List.length_cons, Nat.succ.injEq] at hl
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append]
    dsimp only [absNestedLoanResiduals]
    by_cases hn₁ : isNestedMutSlot τ₁ = Bool.true
    · simp only [hn₁, ↓reduceIte]
      cases n₁ with
      | nil => simp [hn₁] at hnl
      | cons nr n₁' =>
        rcases nr with ⟨v_1, shr_1⟩
        simp only [List.filter_cons, hn₁, ↓reduceIte, List.length_cons, Nat.succ.injEq] at hnl
        dsimp only [List.cons_append]
        iintro ⟨⟨Hhead, H₁⟩, H₂⟩
        isplitl [Hhead]; · iexact Hhead
        iapply (absNestedLoanResiduals_insert_plain hl hm hnon hnl); iframe H₁ H₂
    · have hnf₁ : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hn₁
      simp only [hnf₁, Bool.false_eq_true, ↓reduceIte]
      simp only [List.filter_cons, hnf₁, Bool.false_eq_true, ↓reduceIte] at hnl
      exact absNestedLoanResiduals_insert_plain hl hm hnon hnl

private theorem loanSlotLookupMatch_of_map_eq {remTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ls : List (Loan × Ty)} {hvs : List DataVal},
      (ls.map (fun p => (.loan p.1, eraseTyData p.2))).map (lookupSlotDataVal remTable) = hvs →
      LoanSlotLookupMatch remTable ls hvs
  | [], [], _ => trivial
  | (ℓ, τ) :: ls, dv :: hvs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨h.1, loanSlotLookupMatch_of_map_eq h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem absPendingProjOutputs_congr_childOut {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {A₀ A₁ : RegionAbs} {vals₀ vals₁ : List DataVal}
    (hloanChild : ∀ ℓ₁ k, ctx.loanChildSlot? ℓ₁ = some k → ∃ pid cid i, k = .childOut pid cid i)
    (hnd₀ : (A₀.allInSlotData ctx.edgeChildTys).Nodup)
    (hnd₁ : (A₁.allInSlotData ctx.edgeChildTys).Nodup)
    (hlen₀ : vals₀.length = (A₀.allInSlotData ctx.edgeChildTys).length)
    (hlen₁ : vals₁.length = (A₁.allInSlotData ctx.edgeChildTys).length)
    (hwaits : A₁.waitsOn = A₀.waitsOn) (hid : A₁.absId = A₀.absId)
    (hchild_vals : vals₁.drop (A₁.numInSlots + A₁.pendingProjLoansData.length) =
        vals₀.drop (A₀.numInSlots + A₀.pendingProjLoansData.length))
    {ps : List AbsProj} {hvs : List DataVal} :
    absPendingProjOutputs (GF := GF) γt M ctx
        (appliedTable ++ (A₀.allInSlotData ctx.edgeChildTys).zip vals₀) ps hvs =
      absPendingProjOutputs γt M ctx
        (appliedTable ++ (A₁.allInSlotData ctx.edgeChildTys).zip vals₁) ps hvs := by
  refine absPendingProjOutputs_congr_inTable fun _ τ_p _ k _ hk => ?_
  obtain ⟨pid, cid, j, rfl⟩ := hloanChild _ _ hk
  have hdrop_eq : ∀ {A : RegionAbs} {vals : List DataVal},
      (A.allInSlotData ctx.edgeChildTys).Nodup → vals.length = (A.allInSlotData ctx.edgeChildTys).length →
      lookupSlotDataVal (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip vals) (.childOut pid cid j, eraseTyData τ_p) =
      lookupSlotDataVal (appliedTable ++ (A.childOutSlotData ctx.edgeChildTys).zip
        (vals.drop (A.numInSlots + A.pendingProjLoansData.length))) (.childOut pid cid j, eraseTyData τ_p) := by
    intro A vals _ hvlen
    dsimp only [lookupSlotDataVal]
    cases hfs : appliedTable.findSome? (fun x => if (x.1 == (SlotKey.childOut pid cid j, eraseTyData τ_p)) = true then some x.2 else none) with
    | some _ => rw [List.findSome?_append, List.findSome?_append, hfs]; rfl
    | none =>
      rw [List.findSome?_append, List.findSome?_append, hfs]
      have hlen_prefix : (A.inSlotData ++ A.pendingProjLoansData).length = A.numInSlots + A.pendingProjLoansData.length := by
        rw [List.length_append, RegionAbs.inSlotData_length]
        dsimp only [RegionAbs.projLoansData]
        rw [show A.numLoansMutI = A.numLoansMut from rfl, ← RegionAbs.numInSlots_eq A]
      have hlen_tk : (vals.take (A.numInSlots + A.pendingProjLoansData.length)).length =
          (A.inSlotData ++ A.pendingProjLoansData).length := by
        rw [List.length_take, hvlen, RegionAbs.allInSlotData, List.length_append, hlen_prefix]; omega
      have hzip : (A.allInSlotData ctx.edgeChildTys).zip vals =
          ((A.inSlotData ++ A.pendingProjLoansData).zip (vals.take (A.numInSlots + A.pendingProjLoansData.length))) ++
          ((A.childOutSlotData ctx.edgeChildTys).zip (vals.drop (A.numInSlots + A.pendingProjLoansData.length))) := by
        dsimp only [RegionAbs.allInSlotData]
        conv => lhs; rw [← List.take_append_drop (A.numInSlots + A.pendingProjLoansData.length) vals]
        exact List.zip_append hlen_tk.symm
      rw [hzip, List.findSome?_append]
      have hnone : (((A.inSlotData ++ A.pendingProjLoansData).zip (vals.take (A.numInSlots + A.pendingProjLoansData.length))).findSome?
          (fun x => if (x.1 == (SlotKey.childOut pid cid j, eraseTyData τ_p)) = true then some x.2 else none)) = none := by
        rw [List.findSome?_eq_none_iff]
        intro x hx; have hx1 := (List.of_mem_zip hx).1
        have hne : x.1.1 ≠ SlotKey.childOut pid cid j := by
          rcases List.mem_append.mp hx1 with h1 | h1
          · rcases mem_inSlotData_slotKey h1 with ⟨_, hEq⟩ | ⟨_, _, hEq⟩ <;> rw [hEq] <;> intro h <;> cases h
          · obtain ⟨_, _, hEq⟩ := mem_pendingProjLoansData_slotKey h1; rw [hEq]; intro h; cases h
        have hne_p : x.1 ≠ (SlotKey.childOut pid cid j, eraseTyData τ_p) := fun he => hne (congrArg Prod.fst he)
        simp [beq_false_of_ne hne_p]
      rw [hnone]; rfl
  rw [hdrop_eq hnd₀ hlen₀, hdrop_eq hnd₁ hlen₁, hchild_vals]
  simp [RegionAbs.childOutSlotData, hwaits, hid]

private theorem extraInsEval_congr_childOut {ctx : NestedResCtx GF}
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {A₀ A₁ : RegionAbs} {vals₀ vals₁ : List DataVal}
    {consId : AbsId} {extraIn : List (AbsId × (List DataVal → IProp GF))}
    (_hnd₀ : (A₀.allInSlotData ctx.edgeChildTys).Nodup)
    (_hnd₁ : (A₁.allInSlotData ctx.edgeChildTys).Nodup)
    (hlen₀ : vals₀.length = (A₀.allInSlotData ctx.edgeChildTys).length)
    (hlen₁ : vals₁.length = (A₁.allInSlotData ctx.edgeChildTys).length)
    (hwaits : A₁.waitsOn = A₀.waitsOn) (hid : A₁.absId = A₀.absId)
    (hchild_vals : vals₁.drop (A₁.numInSlots + A₁.pendingProjLoansData.length) =
        vals₀.drop (A₀.numInSlots + A₀.pendingProjLoansData.length)) :
    extraInsEval (GF := GF) ctx consId extraIn (appliedTable ++ (A₀.allInSlotData ctx.edgeChildTys).zip vals₀) =
      extraInsEval ctx consId extraIn (appliedTable ++ (A₁.allInSlotData ctx.edgeChildTys).zip vals₁) := by
  refine extraInsEval_congr_table ctx consId fun p _ => ?_
  dsimp only [extractChildVals]; apply List.map_congr_left; intro k hk
  obtain ⟨j, dty, rfl⟩ : ∃ j dty, k = (.childOut p.1 consId j, dty) := by
    obtain ⟨i, _, hi⟩ := List.mem_mapIdx.mp hk; exact ⟨i, _, hi.symm⟩
  dsimp only [lookupSlotDataVal]
  have hdrop_eq : ∀ {A : RegionAbs} {vals : List DataVal},
      vals.length = (A.allInSlotData ctx.edgeChildTys).length →
      (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip vals).findSome?
          (fun x => if (x.1 == (SlotKey.childOut p.1 consId j, dty)) = true then some x.2 else none) =
      (appliedTable ++ (A.childOutSlotData ctx.edgeChildTys).zip
          (vals.drop (A.numInSlots + A.pendingProjLoansData.length))).findSome?
          (fun x => if (x.1 == (SlotKey.childOut p.1 consId j, dty)) = true then some x.2 else none) := by
    intro A vals hvlen
    cases hfs : appliedTable.findSome? (fun x => if (x.1 == (SlotKey.childOut p.1 consId j, dty)) = true then some x.2 else none) with
    | some _ => rw [List.findSome?_append, List.findSome?_append, hfs]; rfl
    | none =>
      rw [List.findSome?_append, List.findSome?_append, hfs]
      have hlen_prefix : (A.inSlotData ++ A.pendingProjLoansData).length = A.numInSlots + A.pendingProjLoansData.length := by
        rw [List.length_append, RegionAbs.inSlotData_length]
        dsimp only [RegionAbs.projLoansData]
        rw [show A.numLoansMutI = A.numLoansMut from rfl, ← RegionAbs.numInSlots_eq A]
      have hlen_tk : (vals.take (A.numInSlots + A.pendingProjLoansData.length)).length =
          (A.inSlotData ++ A.pendingProjLoansData).length := by
        rw [List.length_take, hvlen, RegionAbs.allInSlotData, List.length_append, hlen_prefix]; omega
      have hzip : (A.allInSlotData ctx.edgeChildTys).zip vals =
          ((A.inSlotData ++ A.pendingProjLoansData).zip (vals.take (A.numInSlots + A.pendingProjLoansData.length))) ++
          ((A.childOutSlotData ctx.edgeChildTys).zip (vals.drop (A.numInSlots + A.pendingProjLoansData.length))) := by
        dsimp only [RegionAbs.allInSlotData]
        conv => lhs; rw [← List.take_append_drop (A.numInSlots + A.pendingProjLoansData.length) vals]
        exact List.zip_append hlen_tk.symm
      rw [hzip, List.findSome?_append]
      have hnone : (((A.inSlotData ++ A.pendingProjLoansData).zip (vals.take (A.numInSlots + A.pendingProjLoansData.length))).findSome?
          (fun x => if (x.1 == (SlotKey.childOut p.1 consId j, dty)) = true then some x.2 else none)) = none := by
        rw [List.findSome?_eq_none_iff]
        intro x hx; have hx1 := (List.of_mem_zip hx).1
        have hne : x.1.1 ≠ SlotKey.childOut p.1 consId j := by
          rcases List.mem_append.mp hx1 with h1 | h1
          · rcases mem_inSlotData_slotKey h1 with ⟨_, hEq⟩ | ⟨_, _, hEq⟩ <;> rw [hEq] <;> intro h <;> cases h
          · obtain ⟨_, _, hEq⟩ := mem_pendingProjLoansData_slotKey h1; rw [hEq]; intro h; cases h
        have hne_p : x.1 ≠ (SlotKey.childOut p.1 consId j, dty) := fun he => hne (congrArg Prod.fst he)
        simp [beq_false_of_ne hne_p]
      rw [hnone]; rfl
  rw [hdrop_eq hlen₀, hdrop_eq hlen₁, hchild_vals]
  simp [RegionAbs.childOutSlotData, hwaits, hid]

def outerNestedLoanIds (R : List RegionVar) : Val → Ty → List Loan
  | .loanMut ℓ_r τ_r, .refMut ρ' _ => if R.contains ρ' && τ_r.containsAnyRegion R then [ℓ_r] else []
  | .left w _, .sum τ₀ _ => outerNestedLoanIds R w τ₀
  | .right w _, .sum _ τ₁ => outerNestedLoanIds R w τ₁
  | .pair v₀ v₁, .pair τ₀ τ₁ => outerNestedLoanIds R v₀ τ₀ ++ outerNestedLoanIds R v₁ τ₁
  | _, _ => []

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanIds_eq_nil_of_hasBorrows_false {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty},
      τ.hasBorrows = Bool.false → outerNestedLoanIds R v τ = []
  | .loanMut _ _, τ, hb => by cases τ <;> simp [Ty.hasBorrows] at hb <;> simp [outerNestedLoanIds]
  | .left w _, τ, hb => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simpa [outerNestedLoanIds] using outerNestedLoanIds_eq_nil_of_hasBorrows_false hb.1
    | _ => simp [outerNestedLoanIds]
  | .right w _, τ, hb => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simpa [outerNestedLoanIds] using outerNestedLoanIds_eq_nil_of_hasBorrows_false hb.2
    | _ => simp [outerNestedLoanIds]
  | .pair v₀ v₁, τ, hb => by
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [outerNestedLoanIds,
        outerNestedLoanIds_eq_nil_of_hasBorrows_false hb.1,
        outerNestedLoanIds_eq_nil_of_hasBorrows_false hb.2]
    | _ => simp [outerNestedLoanIds]
  | .lit _, τ, _ | .rawPtr _ _ _, τ, _ | .bot _, τ, _ | .sym _ _, τ, _
  | .borrowMut _ _, τ, _ | .loanShr _ _, τ, _ | .borrowShr _ _, τ, _
  | .borrowRes _ _, τ, _ | .symB _ _, τ, _ | .ignored _, τ, _ => by
    cases τ <;> simp [outerNestedLoanIds]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanVals_map_fst {L : Loan → LLBC.Loan} {S_sym : SymCtx} {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList},
      OuterLoansMatch R L S_sym v τ v_tpl v_full shr_full →
      (outerNestedLoanVals R v τ v_full).map Prod.fst = outerNestedLoanIds R v τ := by
  intro v τ v_tpl v_full shr_full ho
  induction ho with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | symB _ _ _ _ _
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ =>
    simp [outerNestedLoanVals, outerNestedLoanIds]
  | loanMut ℓ_r τ_r _ v_f _ hok _ _ =>
    rcases hok with hb0 | ⟨ρ', τ', rfl, hmem, _, _, _⟩
    · cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanVals, outerNestedLoanIds]
    · simp only [outerNestedLoanVals, outerNestedLoanIds]
      split <;> simp
  | borrowMut _ _ _ _ _ _ _ _ _ _ => simp [outerNestedLoanVals, outerNestedLoanIds]
  | left _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ ih =>
    simpa [outerNestedLoanVals, outerNestedLoanIds] using ih
  | pair _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 =>
    simp [outerNestedLoanVals, outerNestedLoanIds, List.map_append, ih0, ih1]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanIds_mem_count_pos {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {ℓ_r : Loan}, ℓ_r ∈ outerNestedLoanIds R v τ → 1 ≤ v.countLoanMut ℓ_r := by
  intro v; induction v with
  | loanMut ℓ₀ τ₀ =>
    intro τ ℓ_r hm; cases τ with
    | refMut ρ' _ =>
      simp only [outerNestedLoanIds] at hm
      split at hm
      · simp only [List.mem_singleton] at hm; subst hm; simp [Val.countLoanMut]
      · cases hm
    | _ => simp [outerNestedLoanIds] at hm
  | left w _ ih =>
    intro τ ℓ_r hm; cases τ with
    | sum τ₀ τ₁ => simp only [outerNestedLoanIds] at hm; exact ih hm
    | _ => simp [outerNestedLoanIds] at hm
  | right w _ ih =>
    intro τ ℓ_r hm; cases τ with
    | sum τ₀ τ₁ => simp only [outerNestedLoanIds] at hm; exact ih hm
    | _ => simp [outerNestedLoanIds] at hm
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ ℓ_r hm; cases τ with
    | pair τ₀ τ₁ =>
      simp only [outerNestedLoanIds, List.mem_append] at hm
      simp only [Val.countLoanMut]
      rcases hm with h0 | h1
      · have := ih₀ h0; omega
      · have := ih₁ h1; omega
    | _ => simp [outerNestedLoanIds] at hm
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | symB _ _ | ignored _ =>
    intro τ ℓ_r hm; cases τ <;> simp [outerNestedLoanIds] at hm

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanIds_nodup {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty},
      (∀ ℓ_r, v.countLoanMut ℓ_r ≤ 1) →
      (outerNestedLoanIds R v τ).Nodup := by
  intro v; induction v with
  | loanMut ℓ₀ τ₀ =>
    intro τ _; cases τ with
    | refMut ρ' _ => dsimp only [outerNestedLoanIds]; split <;> simp
    | _ => simp [outerNestedLoanIds]
  | left w _ ih =>
    intro τ h; cases τ with
    | sum τ₀ τ₁ => simp only [outerNestedLoanIds]; exact ih (fun ℓ_r => by simpa [Val.countLoanMut] using h ℓ_r)
    | _ => simp [outerNestedLoanIds]
  | right w _ ih =>
    intro τ h; cases τ with
    | sum τ₀ τ₁ => simp only [outerNestedLoanIds]; exact ih (fun ℓ_r => by simpa [Val.countLoanMut] using h ℓ_r)
    | _ => simp [outerNestedLoanIds]
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ h; cases τ with
    | pair τ₀ τ₁ =>
      have h01 : ∀ ℓ_r, v₀.countLoanMut ℓ_r + v₁.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by
        simpa [Val.countLoanMut] using h ℓ_r
      simp only [outerNestedLoanIds, List.nodup_append]
      refine ⟨ih₀ (fun ℓ_r => by have := h01 ℓ_r; omega),
              ih₁ (fun ℓ_r => by have := h01 ℓ_r; omega), fun x hx y hy he => ?_⟩
      subst he
      have hc0 := outerNestedLoanIds_mem_count_pos hx
      have hc1 := outerNestedLoanIds_mem_count_pos hy
      have := h01 x; omega
    | _ => simp [outerNestedLoanIds]
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | symB _ _ | ignored _ =>
    intro τ _; cases τ <;> simp [outerNestedLoanIds]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mem_pipeProjs_pending_of_mem_ids {R : List RegionVar} {v : Val} {τ : Ty} {ℓ_r : Loan}
    (h : ℓ_r ∈ outerNestedLoanIds R v τ) :
    ∃ τ_r, AbsProj.pendingProjBorrows ℓ_r τ_r R ∈ (splitPendingByTy R v τ).2.2 := by
  induction v generalizing τ with
  | loanMut ℓ₀ τ₀ =>
    cases τ with
    | refMut ρ' _ =>
      simp only [outerNestedLoanIds] at h
      split at h
      · next hcond =>
        simp only [List.mem_singleton] at h; subst h
        exact ⟨τ₀, by simp only [splitPendingByTy, hcond, ↓reduceIte, List.mem_singleton]⟩
      · cases h
    | _ => simp [outerNestedLoanIds] at h
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => simp only [outerNestedLoanIds] at h; simpa [splitPendingByTy] using ih h
    | _ => simp [outerNestedLoanIds] at h
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => simp only [outerNestedLoanIds] at h; simpa [splitPendingByTy] using ih h
    | _ => simp [outerNestedLoanIds] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [outerNestedLoanIds, List.mem_append] at h
      simp only [splitPendingByTy, List.mem_append]
      rcases h with h0 | h1
      · obtain ⟨τ_r, hm⟩ := ih₀ h0; exact ⟨τ_r, .inl hm⟩
      · obtain ⟨τ_r, hm⟩ := ih₁ h1; exact ⟨τ_r, .inr hm⟩
    | _ => simp [outerNestedLoanIds] at h
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | symB _ _ | ignored _ =>
    cases τ <;> simp [outerNestedLoanIds] at h

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem allocSplitLoanGhostMaps {keys : List Loan} (hnd : keys.Nodup) :
    ⊢@{IProp GF} |==>
      ∃ γOf : Loan → GName,
        [∗list] ℓ ∈ keys,
          Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
            (γOf ℓ) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val) := by
  induction keys with
  | nil =>
    iintro; imodintro; iexists (fun _ => default)
    iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons ℓ rest ih =>
    obtain ⟨hnot, hnd_r⟩ := List.nodup_cons.mp hnd
    iintro
    imod (Iris.ghost_map_alloc_empty
      (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)) with ⟨%γ₀, Hauth₀⟩
    imod (ih hnd_r) with ⟨%γOf, Hrest⟩
    imodintro
    iexists (fun ℓ' => if ℓ' == ℓ then γ₀ else γOf ℓ')
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hauth₀]
    · simp only [beq_self_eq_true, ↓reduceIte]; iexact Hauth₀
    · iapply (BI.BigSepL.bigSepL_mono (l := rest) fun {_ ℓ'} hlk => by
        have hm : ℓ' ∈ rest := List.mem_of_getElem? hlk
        have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne (fun heq => hnot (heq ▸ hm))
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact .rfl) $$ Hrest

def splitLoanGhostElem (γ : GName) (v : LLBC.Val) : IProp GF :=
  Iris.ghost_map_elem (H := LLBC.Iris.RtStateF) γ DFrac.discard (LLBC.Iris.RtLoc.anon 0) v

private instance {γ : GName} {v : LLBC.Val} : Persistent (splitLoanGhostElem (GF := GF) γ v) := by
  dsimp only [splitLoanGhostElem]; infer_instance

def splitLoanCtx (ctx : NestedResCtx GF) (keys : List Loan) (γOf : Loan → GName) : NestedResCtx GF :=
  { ctx with resLoan := fun ℓ v shr hv =>
      if ℓ ∈ keys then iprop(⌜shr = []⌝ ∗ splitLoanGhostElem (γOf ℓ) v)
      else ctx.resLoan ℓ v shr hv }

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem universalNestedCtxWF_splitLoanCtx {ctx : NestedResCtx GF}
    {keys : List Loan} {γOf : Loan → GName}
    (h : UniversalNestedCtxWF ctx) : UniversalNestedCtxWF (splitLoanCtx ctx keys γOf) where
  loanChildSlot_isChildOut := h.loanChildSlot_isChildOut
  hresLoan_indep := fun ℓ v shr hv₁ hv₂ => by
    dsimp only [splitLoanCtx]; split
    · exact .rfl
    · exact h.hresLoan_indep ℓ v shr hv₁ hv₂
  hresLoan_dup := fun ℓ v shr hv => by
    dsimp only [splitLoanCtx]; split
    · iintro #H; isplitl [] <;> iexact H
    · exact h.hresLoan_dup ℓ v shr hv
  hresBor_dup := h.hresBor_dup

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absNestedLoanResiduals_splitLoanCtx_eq {ctx : NestedResCtx GF}
    {keys : List Loan} {γOf : Loan → GName} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal} {ns : List (LLBC.Val × ShrList)},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.true → p.1 ∉ keys) →
      absNestedLoanResiduals (splitLoanCtx ctx keys γOf) slots hvs ns =
        absNestedLoanResiduals ctx slots hvs ns
  | [], [], [], _ | [], [], _ :: _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, ns, hno => by
    dsimp only [absNestedLoanResiduals]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases ns with
      | nil => rfl
      | cons x xs =>
        rcases x with ⟨v_gb, shr_gb⟩
        have hnot : ℓ ∉ keys := hno (ℓ, τ) (.head _) hn
        dsimp only
        rw [show (splitLoanCtx ctx keys γOf).resLoan ℓ v_gb shr_gb hv = ctx.resLoan ℓ v_gb shr_gb hv from by
          dsimp only [splitLoanCtx]; simp only [hnot, ↓reduceIte]]
        rw [absNestedLoanResiduals_splitLoanCtx_eq fun p hp => hno p (.tail _ hp)]
    · simp only [Bool.eq_false_iff.mpr hn, Bool.false_eq_true, ↓reduceIte]
      exact absNestedLoanResiduals_splitLoanCtx_eq fun p hp => hno p (.tail _ hp)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_splitLoanCtx_eq {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName}
    {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List AbsProj} {hvs : List DataVal},
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ ps → ℓ ∉ keys) →
      absPendingProjOutputs (GF := GF) γt M (splitLoanCtx ctx keys γOf) inTable ps hvs =
        absPendingProjOutputs γt M ctx inTable ps hvs
  | [], [], _ | [], _ :: _, _ => rfl
  | .pendingProjBorrows ℓ τ R :: ps, hvs, hno => by
    dsimp only [absPendingProjOutputs]
    have hnot : ℓ ∉ keys := hno ℓ τ R (.head _)
    cases giveBackDataTy? R τ with
    | none =>
      have hatom : pendingProjBorrowShrAtom (GF := GF) γt M (splitLoanCtx ctx keys γOf) ℓ τ R =
          pendingProjBorrowShrAtom γt M ctx ℓ τ R := by
        dsimp only [pendingProjBorrowShrAtom, splitLoanCtx]
        simp only [hnot, ↓reduceIte]
      rw [hatom, absPendingProjOutputs_splitLoanCtx_eq (ps := ps) (fun a b c hm => hno a b c (.tail _ hm))]
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons hv hvs' =>
        dsimp only
        have hval : lookupPendingLoanInVal (splitLoanCtx ctx keys γOf) inTable ℓ τ =
            lookupPendingLoanInVal ctx inTable ℓ τ := rfl
        have hatom : pendingProjBorrowAtom (GF := GF) γt M (splitLoanCtx ctx keys γOf) ℓ τ R
              (lookupPendingLoanInVal ctx inTable ℓ τ) hv =
            pendingProjBorrowAtom γt M ctx ℓ τ R (lookupPendingLoanInVal ctx inTable ℓ τ) hv := by
          dsimp only [pendingProjBorrowAtom, splitLoanCtx]; simp [hnot]
        rw [hval, hatom, absPendingProjOutputs_splitLoanCtx_eq (ps := ps) (hvs := hvs')
          (fun a b c hm => hno a b c (.tail _ hm))]
  | .projLoans _ _ _ :: ps, hvs, hno | .projBorrows _ _ _ :: ps, hvs, hno
  | .pendingProjLoans _ _ _ :: ps, hvs, hno =>
    absPendingProjOutputs_splitLoanCtx_eq (ps := ps) fun a b c hm => hno a b c (.tail _ hm)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_splitLoanCtx_eq {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName} :
    ∀ {ps : List AbsProj},
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ ps → ℓ ∉ keys) →
      absPendingProjShrOutputs (GF := GF) γt M (splitLoanCtx ctx keys γOf) ps =
        absPendingProjShrOutputs γt M ctx ps
  | [], _ => rfl
  | .pendingProjBorrows ℓ τ R :: ps, hno => by
    have hnot : ℓ ∉ keys := hno ℓ τ R (.head _)
    have hatom : pendingProjBorrowShrAtom (GF := GF) γt M (splitLoanCtx ctx keys γOf) ℓ τ R =
        pendingProjBorrowShrAtom γt M ctx ℓ τ R := by
      dsimp only [pendingProjBorrowShrAtom, splitLoanCtx]
      simp only [hnot, ↓reduceIte]
    dsimp only [absPendingProjShrOutputs]
    rw [hatom, absPendingProjShrOutputs_splitLoanCtx_eq fun a b c hm => hno a b c (.tail _ hm)]
  | .projLoans _ _ _ :: ps, hno | .projBorrows _ _ _ :: ps, hno
  | .pendingProjLoans _ _ _ :: ps, hno =>
    absPendingProjShrOutputs_splitLoanCtx_eq (ps := ps) fun a b c hm => hno a b c (.tail _ hm)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_splitLoanCtx_eq {γt : LLBC.ThreadId}
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName} :
    ∀ ps : List AbsProj,
      absPendingProjShrInputs (GF := GF) γt (splitLoanCtx ctx keys γOf) ps =
        absPendingProjShrInputs γt ctx ps
  | [] => rfl
  | .pendingProjLoans _ _ _ :: ps => by
    dsimp only [absPendingProjShrInputs, splitLoanCtx]
    exact congrArg _ (absPendingProjShrInputs_splitLoanCtx_eq ps)
  | .projLoans _ _ _ :: ps | .projBorrows _ _ _ :: ps
  | .pendingProjBorrows _ _ _ :: ps =>
    absPendingProjShrInputs_splitLoanCtx_eq ps

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrInputs_splitLoanCtx_eq
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName} (consId : AbsId) :
    ∀ ws : List AbsId,
      absChildOutShrInputs (GF := GF) (splitLoanCtx ctx keys γOf) consId ws =
        absChildOutShrInputs ctx consId ws
  | [] => rfl
  | _ :: ws => by
    dsimp only [absChildOutShrInputs]
    rw [show (splitLoanCtx ctx keys γOf).remAbsShr = ctx.remAbsShr from rfl,
      absChildOutShrInputs_splitLoanCtx_eq consId ws]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrOutputs_splitLoanCtx_eq
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName} (prodId : AbsId) :
    ∀ cs : List AbsId,
      absChildOutShrOutputs (GF := GF) (splitLoanCtx ctx keys γOf) prodId cs =
        absChildOutShrOutputs ctx prodId cs
  | [] => rfl
  | _ :: cs => by
    dsimp only [absChildOutShrOutputs]
    rw [show (splitLoanCtx ctx keys γOf).remAbsShr = ctx.remAbsShr from rfl,
      absChildOutShrOutputs_splitLoanCtx_eq prodId cs]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_splitLoanCtx_eq {γt : LLBC.ThreadId}
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName} :
    ∀ ps : List AbsProj, ∀ hvs : List DataVal,
      absPendingProjInputs (GF := GF) γt (splitLoanCtx ctx keys γOf) ps hvs =
        absPendingProjInputs γt ctx ps hvs
  | [], hvs => by cases hvs <;> rfl
  | .pendingProjLoans _ _ _ :: ps, hvs => by
    dsimp only [absPendingProjInputs]
    cases giveBackDataTy? _ _ with
    | none =>
      dsimp only [pendingProjLoanShrAtom]
      rw [show (splitLoanCtx ctx keys γOf).resBor = ctx.resBor from rfl,
        absPendingProjInputs_splitLoanCtx_eq ps hvs]
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons _ hvs' =>
        dsimp only [pendingProjLoanAtom]
        rw [show (splitLoanCtx ctx keys γOf).resBor = ctx.resBor from rfl,
          absPendingProjInputs_splitLoanCtx_eq ps hvs']
  | .projLoans _ _ _ :: ps, hvs | .projBorrows _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs =>
    absPendingProjInputs_splitLoanCtx_eq ps hvs

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutInputs_splitLoanCtx_eq
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName} (consId : AbsId) :
    ∀ ws : List AbsId, ∀ hvs : List DataVal,
      absChildOutInputs (GF := GF) (splitLoanCtx ctx keys γOf) consId ws hvs =
        absChildOutInputs ctx consId ws hvs
  | [], [] | [], _ :: _ => rfl
  | _ :: ws, [] => by
    dsimp only [absChildOutInputs]
    rw [show (splitLoanCtx ctx keys γOf).edgeChildTys = ctx.edgeChildTys from rfl,
      show (splitLoanCtx ctx keys γOf).remAbs = ctx.remAbs from rfl]
    split
    · rw [absChildOutInputs_splitLoanCtx_eq consId ws]
    · rfl
  | _ :: ws, _ :: hvs => by
    dsimp only [absChildOutInputs]
    rw [show (splitLoanCtx ctx keys γOf).edgeChildTys = ctx.edgeChildTys from rfl,
      show (splitLoanCtx ctx keys γOf).remAbs = ctx.remAbs from rfl]
    split
    · rw [absChildOutInputs_splitLoanCtx_eq consId ws]
    · rfl

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraInsEval_splitLoanCtx_eq
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName}
    (consId : AbsId) (exs : List (AbsId × (List DataVal → IProp GF)))
    (inTable : List ((SlotKey × DataTy) × DataVal)) :
    extraInsEval (GF := GF) (splitLoanCtx ctx keys γOf) consId exs inTable =
      extraInsEval ctx consId exs inTable := by
  induction exs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [extraInsEval, List.foldr_cons] at ih ⊢
    rw [ih]; rfl

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutBorrowOutputsNested_splitLoanCtx_eq {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF}
    {keys : List Loan} {γOf : Loan → GName} :
    ∀ slots : List (Loan × Ty), ∀ hvs : List DataVal,
      absMutBorrowOutputsNested (GF := GF) γt L (splitLoanCtx ctx keys γOf) slots hvs =
        absMutBorrowOutputsNested γt L ctx slots hvs
  | [], hvs => by cases hvs <;> rfl
  | _ :: _, [] => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    dsimp only [absMutBorrowOutputsNested]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      rw [absMutBorrowOutputsNested_splitLoanCtx_eq rest hvs]; rfl
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      rw [absMutBorrowOutputsNested_splitLoanCtx_eq rest hvs]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutOutputs_splitLoanCtx_eq
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName} (prodId : AbsId) :
    ∀ cs : List AbsId, ∀ hvs : List DataVal,
      absChildOutOutputs (GF := GF) (splitLoanCtx ctx keys γOf) prodId cs hvs =
        absChildOutOutputs ctx prodId cs hvs
  | [], [] | [], _ :: _ => rfl
  | _ :: cs, [] => by
    dsimp only [absChildOutOutputs]
    rw [show (splitLoanCtx ctx keys γOf).edgeChildTys = ctx.edgeChildTys from rfl,
      show (splitLoanCtx ctx keys γOf).remAbs = ctx.remAbs from rfl]
    split
    · rw [absChildOutOutputs_splitLoanCtx_eq prodId cs]
    · rfl
  | _ :: cs, _ :: hvs => by
    dsimp only [absChildOutOutputs]
    rw [show (splitLoanCtx ctx keys γOf).edgeChildTys = ctx.edgeChildTys from rfl,
      show (splitLoanCtx ctx keys γOf).remAbs = ctx.remAbs from rfl]
    split
    · rw [absChildOutOutputs_splitLoanCtx_eq prodId cs]
    · rfl

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraOutsEval_splitLoanCtx_eq
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName}
    (prodId : AbsId) (exs : List (AbsId × (List DataVal → IProp GF)))
    (childVals : List DataVal) :
    extraOutsEval (GF := GF) (splitLoanCtx ctx keys γOf) prodId exs childVals =
      extraOutsEval ctx prodId exs childVals := by
  induction exs with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [extraOutsEval, List.foldr_cons] at ih ⊢
    rw [show edgeSliceOf (splitLoanCtx ctx keys γOf) prodId hd.1 childVals =
        edgeSliceOf ctx prodId hd.1 childVals from rfl, ih]

private theorem OwnAbsEntryNested.splitLoanCtx_transfer {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName}
    {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hno_l : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.true → p.1 ∉ keys)
    (hno_p : ∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs → ℓ ∉ keys) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ (splitLoanCtx ctx keys γOf) q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  by_cases hs : A.isStatic = Bool.true
  · simp only [hs, ↓reduceIte]; exact .rfl
  have hns : A.isStatic = Bool.false := Bool.eq_false_iff.mpr hs
  simp only [hns, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %hpure, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact hpure
  iframe Hraw Hpsh Hpmh Hres
  irevert Hinterp; dsimp only [InterpAbsNested]
  iintro ⟨%hbr, Hboth⟩
  isplitl []; · ipureintro; exact hbr
  isplit
  · iintro %hp %ls_in %hls Hbag Hraw_in Hpsh_in Hpsi Hpp_sh Hch_sh HexShr_in
    icases BI.and_elim_l $$ Hboth with Hsh
    ihave Hres_m := Hsh $$ %hp %ls_in %hls Hbag Hraw_in Hpsh_in Hpsi [Hpp_sh] [Hch_sh] HexShr_in
    · irevert Hpp_sh; rw [absPendingProjShrInputs_splitLoanCtx_eq]; iintro H; iexact H
    · irevert Hch_sh; rw [absChildOutShrInputs_splitLoanCtx_eq]; iintro H; iexact H
    imod Hres_m with ⟨%ls_out, %hls_out, Hbag_out, Hps_out, Hpp_out, Hch_so, HexShr_out⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    iframe Hbag_out Hps_out HexShr_out
    isplitl [Hpp_out]
    · rw [absPendingProjShrOutputs_splitLoanCtx_eq hno_p]; iexact Hpp_out
    · rw [show (splitLoanCtx ctx keys γOf).consumers = ctx.consumers from rfl,
        absChildOutShrOutputs_splitLoanCtx_eq]; iexact Hch_so
  · iintro %allIns %nestedIns %Φ_p %Ψ %ls_in %hlen Hwp Hinputs Hpmut Hpend_in Hchild_in
      Hch_sh Hpm Hres_in HexIn HexShr_in Hbag Hraw_in Hpsh Hpsi
    have hchild_eq : (splitLoanCtx ctx keys γOf).edgeChildTys = ctx.edgeChildTys := rfl
    have hchild_tys_eq : (splitLoanCtx ctx keys γOf).childTys = ctx.childTys := rfl
    icases BI.and_elim_r $$ Hboth with Hfn
    ihave Hres_m := Hfn $$ %allIns %nestedIns %Φ_p %Ψ %ls_in %hlen Hwp Hinputs Hpmut
      [Hpend_in] [Hchild_in] [Hch_sh] Hpm Hres_in [HexIn] HexShr_in Hbag Hraw_in Hpsh Hpsi
    · irevert Hpend_in; rw [absPendingProjInputs_splitLoanCtx_eq]; iintro H; iexact H
    · irevert Hchild_in; rw [absChildOutInputs_splitLoanCtx_eq]; iintro H; iexact H
    · irevert Hch_sh; rw [absChildOutShrInputs_splitLoanCtx_eq]; iintro H; iexact H
    · irevert HexIn; rw [hchild_eq, extraInsEval_splitLoanCtx_eq]; iintro H; iexact H
    imod Hres_m with ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, Hres_out, Hrem, Hch_so, Hbag_out, Hpso, HexOut, HexShr_out⟩
    imodintro; iexists allOuts, ls_out
    isplitl []; · ipureintro; rw [hchild_tys_eq]; exact hout
    iframe HΨ Hpout Hbag_out Hpso HexShr_out
    isplitl [Hbm]
    · rw [absMutBorrowOutputsNested_splitLoanCtx_eq]; iexact Hbm
    isplitl [Hpend_out]
    · irevert Hpend_out; rw [← hchild_eq, absPendingProjOutputs_splitLoanCtx_eq hno_p]; iintro H; iexact H
    isplitl [Hres_out]
    · rw [absNestedLoanResiduals_splitLoanCtx_eq hno_l]; iexact Hres_out
    isplitl [Hrem]
    · rw [show (splitLoanCtx ctx keys γOf).consumers = ctx.consumers from rfl,
        absChildOutOutputs_splitLoanCtx_eq]; iexact Hrem
    isplitl [Hch_so]
    · rw [show (splitLoanCtx ctx keys γOf).consumers = ctx.consumers from rfl,
        absChildOutShrOutputs_splitLoanCtx_eq]; iexact Hch_so
    · rw [extraOutsEval_splitLoanCtx_eq]; iexact HexOut

private theorem OwnAbsListNested.splitLoanCtx_transfer {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName}
    {fracsReq fracsOut : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)} :
    ∀ {abs : List RegionAbs},
      (∀ B ∈ abs, ∀ p ∈ regionAbsLoanMutTys B, isNestedMutSlot p.2 = Bool.true → p.1 ∉ keys) →
      (∀ B ∈ abs, ∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ B.projs → ℓ ∉ keys) →
      OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
        OwnAbsListNested γt M L S S_sym ρ (splitLoanCtx ctx keys γOf) fracsReq fracsOut abs extraOutsOf extraInOf extraShrOutsOf extraShrInOf :=
  fun {abs} hno_l hno_p =>
    BI.BigSepL.bigSepL_mono (l := abs) fun {_ B} hlk =>
      have hm : B ∈ abs := List.mem_of_getElem? hlk
      OwnAbsEntryNested.splitLoanCtx_transfer (hno_l B hm) (hno_p B hm)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absNestedLoanResiduals_append_eq {ctx : NestedResCtx GF} :
    ∀ {s₀ s₁ : List (Loan × Ty)} {h₀ h₁ : List DataVal} {n₀ n₁ : List (LLBC.Val × ShrList)},
      s₀.length = h₀.length →
      n₀.length = (s₀.filter (fun p => isNestedMutSlot p.2)).length →
      absNestedLoanResiduals (GF := GF) ctx (s₀ ++ s₁) (h₀ ++ h₁) (n₀ ++ n₁) ⊣⊢
        iprop(absNestedLoanResiduals ctx s₀ h₀ n₀ ∗ absNestedLoanResiduals ctx s₁ h₁ n₁)
  | [], _, [], _, [], _, _, _ => by
    simp only [List.nil_append, absNestedLoanResiduals]; exact BI.emp_sep.symm
  | [], _, [], _, _ :: _, _, _, hn => by simp at hn
  | [], _, _ :: _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, _, _, hlen, _ => by simp at hlen
  | (ℓ, τ) :: s₀, s₁, hv :: h₀, h₁, n₀, n₁, hlen, hn => by
    have hlen' : s₀.length = h₀.length := Nat.succ.inj hlen
    by_cases hnest : isNestedMutSlot τ = Bool.true
    · cases n₀ with
      | nil => simp [hnest] at hn
      | cons hd n₀' =>
        simp only [List.filter_cons, hnest, ↓reduceIte, List.length_cons, Nat.succ.injEq] at hn
        dsimp only [List.cons_append, absNestedLoanResiduals]
        simp only [hnest, ↓reduceIte]
        exact (BI.sep_congr_right (absNestedLoanResiduals_append_eq (s₀ := s₀) (s₁ := s₁)
          (h₀ := h₀) (h₁ := h₁) (n₀ := n₀') (n₁ := n₁) hlen' hn)).trans BI.sep_assoc.symm
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hnest
      dsimp only [List.cons_append, absNestedLoanResiduals]
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      simp only [List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte] at hn
      exact absNestedLoanResiduals_append_eq hlen' hn

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanIds_length_eq_filter_nested {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty},
      SplitPendingArgOK R v τ = Bool.true →
      (outerNestedLoanIds R v τ).length =
        ((activeLoanMutTys (splitPendingByTy R v τ).1).filter (fun p => isNestedMutSlot p.2)).length := by
  intro v; induction v with
  | lit l => intro τ h; cases l <;> cases τ <;> simp [SplitPendingArgOK] at h <;> simp [outerNestedLoanIds, splitPendingByTy, activeLoanMutTys]
  | rawPtr _ _ _ => intro τ h; cases τ <;> simp [SplitPendingArgOK] at h; simp [outerNestedLoanIds, splitPendingByTy, activeLoanMutTys]
  | sym _ _ => intro τ _; simp [outerNestedLoanIds, splitPendingByTy, activeLoanMutTys]
  | symB _ _ => intro τ _; dsimp only [splitPendingByTy, outerNestedLoanIds]; split <;> simp [activeLoanMutTys]
  | borrowShr _ _ =>
    intro τ h; cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simp only [outerNestedLoanIds, splitPendingByTy, h.1.1.1.1, ↓reduceIte, activeLoanMutTys, List.filter_nil]
      rfl
    | _ => simp [SplitPendingArgOK] at h
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    intro τ h; cases τ <;> simp [SplitPendingArgOK] at h
  | loanMut ℓ_r τ_r =>
    intro τ hsplit
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, hb⟩
    rw [splitPendingByTy_loanMut_fst.1]
    rcases loanSplitTyOK_of_bool hb with hb0 | ⟨ρ', τ', rfl, hmemR, hb_true, hflat, _⟩
    · have hnf : isNestedMutSlot τ_r = Bool.false := by simp [isNestedMutSlot, hb0]
      have hni : outerNestedLoanIds R (.loanMut ℓ_r τ_r) τ_r = [] := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanIds]
      simp [hnf, hni, activeLoanMutTys]
    · have hnest : isNestedMutSlot (.refMut ρ' τ') = Bool.true := by
        simp only [isNestedMutSlot]; rw [hb_true, Ty.flatMut_imp_nestedMutShapeOk hflat]
      have hmemR_in : ρ' ∈ R := List.contains_iff_mem.mp hmemR
      have hreg : (Ty.refMut ρ' τ').containsAnyRegion R = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ', hmemR_in, by simp [Ty.containsRegion]⟩
      simp [outerNestedLoanIds, hmemR_in, hreg, activeLoanMutTys, hnest]
  | borrowMut _ w ih =>
    intro τ hsplit; cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
      simp only [outerNestedLoanIds, splitPendingByTy, hsplit.1.1, ↓reduceIte]
      rw [← ih hsplit.2, outerNestedLoanIds_eq_nil_of_hasBorrows_false hsplit.1.2]
    | _ => simp [SplitPendingArgOK] at hsplit
  | left w _ ih | right w _ ih =>
    intro τ hsplit; cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simpa [outerNestedLoanIds, splitPendingByTy, activeLoanMutTys] using ih hsplit.2
    | _ => simp [SplitPendingArgOK] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ hsplit; cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [outerNestedLoanIds, splitPendingByTy, activeLoanMutTys,
        List.filter_append, List.length_append]
      rw [ih₀ hsplit.1, ih₁ hsplit.2]
    | _ => simp [SplitPendingArgOK] at hsplit

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem splitPendingOuter_alloc_pair_combine
    {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName}
    {s₀ s₁ : List (Loan × Ty)} {ids₀ ids₁ : List Loan}
    {vs₀ vs₁ : List (Loan × Ty × LLBC.Val)} {hvs : List DataVal}
    (hlen₀ : (hvs.take s₀.length).length = s₀.length)
    (hnl0 : (vs₀.map (fun q => (q.2.2, ([] : ShrList)))).length =
      (s₀.filter (fun p => isNestedMutSlot p.2)).length)
    (h0 : ([∗list] ℓ₁ ∈ ids₀,
        Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)) ==∗
      absNestedLoanResiduals (splitLoanCtx ctx keys γOf) s₀ (hvs.take s₀.length)
        (vs₀.map (fun q => (q.2.2, ([] : ShrList)))) ∗
      [∗list] q ∈ vs₀, splitLoanGhostElem (γOf q.1) q.2.2)
    (h1 : ([∗list] ℓ₁ ∈ ids₁,
        Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)) ==∗
      absNestedLoanResiduals (splitLoanCtx ctx keys γOf) s₁ (hvs.drop s₀.length)
        (vs₁.map (fun q => (q.2.2, ([] : ShrList)))) ∗
      [∗list] q ∈ vs₁, splitLoanGhostElem (γOf q.1) q.2.2) :
    ([∗list] ℓ₁ ∈ ids₀ ++ ids₁,
        Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)) ==∗
      absNestedLoanResiduals (splitLoanCtx ctx keys γOf) (s₀ ++ s₁) hvs
        ((vs₀ ++ vs₁).map (fun q => (q.2.2, ([] : ShrList)))) ∗
      [∗list] q ∈ vs₀ ++ vs₁, splitLoanGhostElem (γOf q.1) q.2.2 := by
  rw [List.map_append]
  have hgoal_eq := absNestedLoanResiduals_append_eq (ctx := splitLoanCtx ctx keys γOf)
    (s₀ := s₀) (s₁ := s₁) (h₀ := hvs.take s₀.length) (h₁ := hvs.drop s₀.length)
    (n₀ := vs₀.map (fun q => (q.2.2, ([] : ShrList))))
    (n₁ := vs₁.map (fun q => (q.2.2, ([] : ShrList))))
    hlen₀.symm hnl0
  rw [List.take_append_drop s₀.length hvs] at hgoal_eq
  iintro Hauths
  icases (BI.BigSepL.bigSepL_append (l₁ := ids₀) (l₂ := ids₁)).mp $$ Hauths with ⟨Ha0, Ha1⟩
  imod h0 $$ Ha0 with ⟨Hr0, Hf0⟩
  imod h1 $$ Ha1 with ⟨Hr1, Hf1⟩
  imodintro
  isplitl [Hr0 Hr1]
  · iapply hgoal_eq.mpr; iframe Hr0 Hr1
  · iapply (BI.BigSepL.bigSepL_append (l₁ := vs₀) (l₂ := vs₁)).mpr; iframe Hf0 Hf1

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem splitPendingOuter_alloc_residuals {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {R : List RegionVar} {ctx : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList} {hvs : List DataVal},
      SplitPendingArgOK R v τ = Bool.true →
      OuterLoansMatch R L S_sym v τ v_tpl v_full shr_full →
      hvs.length = (activeLoanMutTys (splitPendingByTy R v τ).1).length →
      (∀ ℓ₁ ∈ outerNestedLoanIds R v τ, ℓ₁ ∈ keys) →
      ([∗list] ℓ₁ ∈ outerNestedLoanIds R v τ,
        Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)) ==∗
        absNestedLoanResiduals (splitLoanCtx ctx keys γOf)
          (activeLoanMutTys (splitPendingByTy R v τ).1) hvs
          ((outerNestedLoanVals R v τ v_full).map (fun q => (q.2.2, []))) ∗
        [∗list] q ∈ outerNestedLoanVals R v τ v_full,
          splitLoanGhostElem (γOf q.1) q.2.2 := by
  intro v τ v_tpl v_full shr_full hvs hsplit ho hlen hsub
  induction ho generalizing hvs with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ =>
    cases hvs with
    | nil =>
      simp only [splitPendingByTy, activeLoanMutTys, outerNestedLoanIds, outerNestedLoanVals,
        List.map_nil, absNestedLoanResiduals]
      iintro _; imodintro; isplitl []
      · ipureintro; trivial
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    | cons _ _ => simp [splitPendingByTy, activeLoanMutTys] at hlen
  | borrowShr _ _ _ _ _ _ _ hmem _ _ _ =>
    simp only [splitPendingByTy, hmem, ↓reduceIte, activeLoanMutTys] at hlen ⊢
    cases hvs with
    | nil =>
      simp only [outerNestedLoanIds, outerNestedLoanVals, List.map_nil, absNestedLoanResiduals]
      iintro _; imodintro; isplitl []
      · ipureintro; trivial
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    | cons _ _ => cases hlen
  | symB σ τ_s _ _ _ =>
    dsimp only [splitPendingByTy] at hlen
    have hmt : activeLoanMutTys
        (if τ_s.containsAnyRegion R = Bool.true then (Val.ignored τ_s, ([] : List Val), [AbsProj.projBorrows σ τ_s R])
         else (Val.symB σ τ_s, ([] : List Val), [])).1 = [] := by
      split <;> rfl
    rw [hmt] at hlen; cases hvs with
    | nil =>
      simp only [splitPendingByTy, outerNestedLoanIds, outerNestedLoanVals, List.map_nil]
      rw [show activeLoanMutTys
          (if τ_s.containsAnyRegion R = Bool.true then (Val.ignored τ_s, ([] : List Val), [AbsProj.projBorrows σ τ_s R])
           else (Val.symB σ τ_s, ([] : List Val), [])).1 = [] from by
        split <;> rfl]
      iintro _; imodintro; isplitl []
      · rw [absNestedLoanResiduals_eq_emp rfl (fun _ h => by cases h)]; ipureintro; trivial
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    | cons _ _ => cases hlen
  | borrowMut ℓ_b ρ' w τ' _ w_full hmem hbt _ ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simp only [splitPendingByTy, hmem, ↓reduceIte] at hlen ⊢
    have hni : outerNestedLoanIds R w τ' = [] := outerNestedLoanIds_eq_nil_of_hasBorrows_false hbt
    have hnv : outerNestedLoanVals R w τ' w_full = [] :=
      outerNestedLoanVals_eq_nil_of_hasBorrows_false hbt
    have hsub_w : ∀ ℓ₁ ∈ outerNestedLoanIds R w τ', ℓ₁ ∈ keys := fun _ hm => by
      rw [hni] at hm; cases hm
    simpa [outerNestedLoanIds, outerNestedLoanVals, hni, hnv] using ih hsplit.2 hlen hsub_w
  | loanMut ℓ_r τ_r _ v_f _ hok _ _ =>
    rw [splitPendingByTy_loanMut_fst.1] at hlen ⊢
    rcases hvs with _ | ⟨hv, _ | _⟩ <;> simp [activeLoanMutTys] at hlen
    rcases hok with hb0 | ⟨ρ', τ', rfl, hmemR, hb_true, hflat, _⟩
    · have hnf : isNestedMutSlot τ_r = Bool.false := by simp [isNestedMutSlot, hb0]
      have hnv : outerNestedLoanVals R (.loanMut ℓ_r τ_r) τ_r v_f = [] := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanVals]
      have hni : outerNestedLoanIds R (.loanMut ℓ_r τ_r) τ_r = [] := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanIds]
      rw [hnv, hni]
      simp only [activeLoanMutTys, absNestedLoanResiduals, hnf, Bool.false_eq_true, ↓reduceIte,
        List.map_nil]
      iintro _; imodintro; isplitl []
      · ipureintro; trivial
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    · have hnest : isNestedMutSlot (.refMut ρ' τ') = Bool.true := by
        simp only [isNestedMutSlot]; rw [hb_true, Ty.flatMut_imp_nestedMutShapeOk hflat]
      have hmemR_in : ρ' ∈ R := List.contains_iff_mem.mp hmemR
      have hreg : (Ty.refMut ρ' τ').containsAnyRegion R = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ', hmemR_in, by simp [Ty.containsRegion]⟩
      have hmem_k : ℓ_r ∈ keys := by
        apply hsub
        simp only [outerNestedLoanIds, hreg, Bool.and_true, hmemR, ↓reduceIte]
        exact .head _
      simp only [outerNestedLoanIds, outerNestedLoanVals, hreg, Bool.and_true, hmemR, ↓reduceIte,
        List.map_cons, List.map_nil, activeLoanMutTys, absNestedLoanResiduals, hnest]
      iintro Hauth
      icases BI.BigSepL.bigSepL_cons.mp $$ Hauth with ⟨Hauth, _⟩
      imod (Iris.ghost_map_insert_persist (H := LLBC.Iris.RtStateF) (LLBC.Iris.RtLoc.anon 0) v_f
        (Iris.Std.LawfulPartialMap.get?_empty (M := LLBC.Iris.RtStateF) (LLBC.Iris.RtLoc.anon 0))) $$ Hauth with ⟨_, #Hfrag⟩
      imodintro
      isplitl []
      · isplitl []
        · dsimp only [splitLoanCtx]; simp only [hmem_k, ↓reduceIte]
          isplitl []; · ipureintro; trivial
          · dsimp only [splitLoanGhostElem]; iexact Hfrag
        · ipureintro; trivial
      · iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl []; · dsimp only [splitLoanGhostElem]; iexact Hfrag
        · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | left _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    exact ih hsplit.2 hlen hsub
  | pair v₀ v₁ τ₀ τ₁ _ _ v₀_f v₁_f _ _ ho0 ho1 ih0 ih1 =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simp only [splitPendingByTy, activeLoanMutTys] at hlen
    let L₀ := activeLoanMutTys (splitPendingByTy R v₀ τ₀).1
    let L₁ := activeLoanMutTys (splitPendingByTy R v₁ τ₁).1
    have hlen_app : hvs.length = L₀.length + L₁.length := by simpa [List.length_append] using hlen
    have hlen₀ : (hvs.take L₀.length).length = L₀.length := List.length_take_of_le (by omega)
    have hlen₁ : (hvs.drop L₀.length).length = L₁.length := by rw [List.length_drop, hlen_app]; omega
    have hnl0 : ((outerNestedLoanVals R v₀ τ₀ v₀_f).map (fun q => (q.2.2, ([] : ShrList)))).length =
        (L₀.filter (fun p => isNestedMutSlot p.2)).length := by
      have hm := outerNestedLoanVals_map_fst ho0
      have := (congrArg List.length hm).symm
      rw [List.length_map] at this ⊢
      exact this.symm.trans (outerNestedLoanIds_length_eq_filter_nested hsplit.1)
    exact splitPendingOuter_alloc_pair_combine hlen₀ hnl0
      (ih0 hsplit.1 hlen₀ (fun x hx => hsub x (List.mem_append_left _ hx)))
      (ih1 hsplit.2 hlen₁ (fun x hx => hsub x (List.mem_append_right _ hx)))

/-! ### Part 2C-1: `splitPendingOuter` -/

private theorem splitPendingOuter {M : CoPset} {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff} {ctx₀ : NestedResCtx GF}
    {keys : List Loan} {γOf : Loan → GName}
    {q_req f_out : FracMap} {A_outer : RegionAbs} {idx : Nat} {vh : ValHole}
    {v_rl v_rl' : Val} {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {v_tpl : LLBC.Val} {dv_v : DataVal} {shr_full : ShrList} {f_bor : FracMap} {pipeId : AbsId}
    {extraOuts_outer extraIn_outer : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts_outer extraShrIn_outer : List (AbsId × IProp GF)}
    (hsplit : SplitPendingArgOK R_reg v_gb τ_in = Bool.true)
    (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true)
    (hm : SplitPendingValMatch R_reg L S S_sym v_gb τ_in v_tpl dv_v shr_full f_bor)
    (hidx : A_outer.vals[idx]? = some v_rl)
    (hvl : v_rl.lookup vh = some (.loanMut ℓ τ_in))
    (hvu : v_rl.update vh (splitPendingByTy R_reg v_gb τ_in).1 = some v_rl')
    (hnest_ok : nestedAbsValNoNestedRef v_rl = Bool.true)
    (hnd_in : (A_outer.allInSlotData ctx₀.edgeChildTys).Nodup)
    (hnd_in' : (({ A_outer with vals := A_outer.vals.set idx v_rl' } : RegionAbs).allInSlotData ctx₀.edgeChildTys).Nodup)
    (hno_ℓ' : (SlotKey.loan ℓ, eraseTyData τ_in) ∉ ({ A_outer with vals := A_outer.vals.set idx v_rl' } : RegionAbs).allInSlotData ctx₀.edgeChildTys)
    (hctxWF : UniversalNestedCtxWF ctx₀)
    (hsub_keys : ∀ ℓ₁ ∈ outerNestedLoanIds R_reg v_gb τ_in, ℓ₁ ∈ keys)
    (hback' : ∃ oldBack, ρ.getBack A_outer.absId = some oldBack ∧
      ρ'.getBack A_outer.absId = some (fun remVals =>
        let A_outer' : RegionAbs := { A_outer with vals := A_outer.vals.set idx v_rl' }
        let remTable := (A_outer'.allInSlotData ctx₀.edgeChildTys).zip remVals
        let dv_loan := outerMergeLoansVal remTable (splitPendingByTy R_reg v_gb τ_in).1 dv_v
        let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
        oldBack ((A_outer.allInSlotData ctx₀.edgeChildTys).map (lookupSlotDataVal fullTable) ++
          remVals.drop (A_outer'.allInSlotData ctx₀.edgeChildTys).length))) :
    let ctx := splitLoanCtx ctx₀ keys γOf
    let A_outer' : RegionAbs := { A_outer with vals := A_outer.vals.set idx v_rl' }
    let P : List DataVal → IProp GF := fun _ =>
      iprop(∃ v_full,
        ⌜OuterLoansMatch R_reg L S_sym v_gb τ_in v_tpl v_full shr_full⌝ ∗
        ([∗list] q ∈ outerNestedLoanVals R_reg v_gb τ_in v_full,
          splitLoanGhostElem (γOf q.1) q.2.2) ∗
        ∃ dv_loan, ctx.resLoan ℓ v_full shr_full dv_loan)
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A_outer
        extraOuts_outer extraIn_outer extraShrOuts_outer extraShrIn_outer -∗
    (L ℓ ↦mut[γt] v_tpl) -∗
    symRawShrTokBag γt shr_full -∗
    ([∗list] ℓ₁ ∈ outerNestedLoanIds R_reg v_gb τ_in,
      Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
        (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)) -∗
    OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out A_outer'
      (extraOuts_outer ++ [(pipeId, P)]) extraIn_outer
      (extraShrOuts_outer ++ [(pipeId, iprop(emp))]) extraShrIn_outer := by
  intro ctx A_outer' P
  have hchild_eq : ctx.edgeChildTys = ctx₀.edgeChildTys := rfl
  let v_outer := (splitPendingByTy R_reg v_gb τ_in).1
  have houter_p := splitPendingByTy_outer_props hsplit
  have hprops := val_update_loanMut_preserves_props hnest_ok hvl hvu houter_p.1 houter_p.2.1 houter_p.2.2
  obtain ⟨_, hls_eq, hbr_eq, _, ⟨xs₀, xs₁, hlo_v, hlo_v'⟩⟩ := hprops
  have hbm_v : activeBorrowMutTys v_rl' = activeBorrowMutTys v_rl :=
    activeBorrowMutTys_update_loanMut hnest_ok hvl hvu houter_p.1
  obtain ⟨oldBack, hv_back_old, hv_back_new⟩ := hback'
  have hsplit_vals := list_split_getElem hidx
  have hset_vals : A_outer'.vals = A_outer.vals.take idx ++ [v_rl'] ++ A_outer.vals.drop (idx + 1) :=
    list_set_split_getElem hidx
  have hls_A : ∀ ℓ', A_outer'.containsLoanShr ℓ' = A_outer.containsLoanShr ℓ' := fun ℓ' => by
    dsimp only [RegionAbs.containsLoanShr]
    change (A_outer'.vals.any (Val.containsLoanShr ℓ')) = (A_outer.vals.any (Val.containsLoanShr ℓ'))
    rw [hset_vals]; conv => rhs; rw [hsplit_vals]
    simp [List.any_append, hls_eq ℓ']
  have htop_eq : ∀ ℓ', v_rl'.containsTopBorrowShrRes ℓ' = v_rl.containsTopBorrowShrRes ℓ' :=
    val_containsTopBorrowShrRes_update_self_eq hvl hvu (fun _ => rfl) fun ℓ' =>
      Bool.eq_false_iff.mpr fun ht => by
        have hcb := Val.containsBorrowShrRes_of_containsTopBorrowShrRes ht
        rw [houter_p.2.2 ℓ'] at hcb; cases hcb
  have hbr_A : ∀ ℓ', A_outer'.containsTopBorrowShrRes ℓ' = A_outer.containsTopBorrowShrRes ℓ' := fun ℓ' => by
    dsimp only [RegionAbs.containsTopBorrowShrRes]
    change (A_outer'.vals.any (Val.containsTopBorrowShrRes ℓ')) = (A_outer.vals.any (Val.containsTopBorrowShrRes ℓ'))
    rw [hset_vals]; conv => rhs; rw [hsplit_vals]
    simp [List.any_append, htop_eq ℓ']
  have hbm_A : regionAbsBorrowMutTys A_outer' = regionAbsBorrowMutTys A_outer := by
    dsimp only [regionAbsBorrowMutTys]
    change (A_outer'.vals.flatMap activeBorrowMutTys) = (A_outer.vals.flatMap activeBorrowMutTys)
    rw [hset_vals]; conv => rhs; rw [hsplit_vals]
    simp [List.flatMap_append, hbm_v]
  have hnb_A : A_outer'.numBorrowsMut = A_outer.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A_outer', ← regionAbsBorrowMutTys_length A_outer, hbm_A]
  have hnout_A : A_outer'.numOutSlots = A_outer.numOutSlots := by
    rw [RegionAbs.numOutSlots_eq, RegionAbs.numOutSlots_eq, hnb_A]
  have hallOut_A : A_outer'.allOutSlotData = A_outer.allOutSlotData := by
    simp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, borrowsMutData_eq_map',
      RegionAbs.projBorrowsData, RegionAbs.pendingProjBorrowsData, hbm_A, A_outer']
  let M₁ := (A_outer.vals.take idx).flatMap activeLoanMutTys ++ xs₀
  let M_out := activeLoanMutTys v_outer
  let M₂ := xs₁ ++ (A_outer.vals.drop (idx + 1)).flatMap activeLoanMutTys
  have hlm_A : regionAbsLoanMutTys A_outer = M₁ ++ [(ℓ, τ_in)] ++ M₂ := by
    dsimp only [regionAbsLoanMutTys, M₁, M₂]
    conv => lhs; rw [hsplit_vals]
    simp [List.flatMap_append, hlo_v, List.append_assoc]
  have hlm_A' : regionAbsLoanMutTys A_outer' = M₁ ++ M_out ++ M₂ := by
    dsimp only [regionAbsLoanMutTys, M₁, M_out, M₂, v_outer]
    change (A_outer'.vals.flatMap activeLoanMutTys) = _
    rw [hset_vals]; simp [List.flatMap_append, hlo_v', List.append_assoc]
  have hnest_ℓ : isNestedMutSlot τ_in = Bool.true := by
    simp [isNestedMutSlot, hborTy.1, Ty.flatMut_imp_nestedMutShapeOk hborTy.2]
  iintro HA Hpt_ℓ Hshr_ℓ Hauths
  irevert HA; dsimp only [OwnAbsEntryNested]
  have hisStatic_out : A_outer'.isStatic = A_outer.isStatic := rfl
  rw [hisStatic_out]
  by_cases hs_out : A_outer.isStatic = Bool.true
  · simp only [hs_out, ↓reduceIte]
    iintro ⟨_, %_, _, _, _, %hwf, _⟩
    exfalso
    have hv := ((RegionAbs.staticWFExt_iff A_outer).mp hwf).2.2.2.2 v_rl (List.mem_of_getElem? hidx)
    have hpay : ∀ {u : Val} {vh' : ValHole},
        u.lookup vh' = some (.loanMut ℓ τ_in) → u.isStaticShrPayload = Bool.true → False := by
      intro u; induction u with
      | pair a b iha ihb =>
        intro vh' h hp; simp only [LLBCSharp.Val.isStaticShrPayload, Bool.and_eq_true] at hp
        rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, vh'', rfl⟩
        · cases h
        · rw [Val.lookup_prepend] at h; cases δ <;> try contradiction
          · exact iha h hp.1
          · exact ihb h hp.2
      | left a _ ih | right a _ ih =>
        intro vh' h hp; rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, vh'', rfl⟩
        · cases h
        · rw [Val.lookup_prepend] at h; cases δ <;> try contradiction
          exact ih h hp
      | loanShr _ a ih =>
        intro vh' h hp; simp only [LLBCSharp.Val.isStaticShrPayload, Bool.and_eq_true] at hp
        rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, vh'', rfl⟩
        · cases h
        · rw [Val.lookup_prepend] at h; cases δ <;> try contradiction
          exact ih h hp.2
      | lit _ | rawPtr _ _ _ | sym _ _ =>
        intro vh' h _; rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, _, rfl⟩
        · cases h
        · rw [Val.lookup_prepend] at h; cases δ <;> cases h
      | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
        intro _ _ hp; cases hp
    cases v_rl with
    | loanMut ℓ' U =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
      · simp only [Val.lookup, Option.some.injEq, Val.loanMut.injEq] at hvl
        rcases hvl with ⟨_, rfl⟩
        simp [Val.isStaticAbsVal, hborTy.1] at hv
      · rw [Val.lookup_prepend] at hvl; cases δ <;> cases hvl
    | loanShr _ v_s =>
      simp only [Val.isStaticAbsVal, Bool.and_eq_true] at hv
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hvl
      · rw [Val.lookup_prepend] at hvl; cases δ <;> try contradiction
        exact hpay hvl hv.2
    | _ => cases hv
  have hns_out : A_outer.isStatic = Bool.false := Bool.eq_false_iff.mpr hs_out
  simp only [hns_out, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hv_back, %hq_req, %happlied_no, %hexIn_mem⟩, Hraw, Hpsh_own, Hpmh_own, Hres_own, Hinterp⟩
  rw [hv_back_old] at hv_back; cases hv_back
  irevert Hinterp; dsimp only [InterpAbsNested]; iintro ⟨%hbr_old, Hinterp_both⟩
  isplitl []
  · have hmono : ∀ ℓ_s p ℓ', NestedShrTriple A_outer'.vals ℓ_s p ℓ' →
        NestedShrTriple A_outer.vals ℓ_s p ℓ' := fun ℓ_s p ℓ' ⟨z, hz, hzt⟩ => by
      change z ∈ A_outer'.vals at hz
      rw [hset_vals] at hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (hz | rfl) | hz
      · exact ⟨z, hsplit_vals ▸ by simp [hz], hzt⟩
      · exact ⟨v_rl, hsplit_vals ▸ by simp, valShrTriples_update_loanMut hnest_ok hvl hvu houter_p.2.1 hzt⟩
      · exact ⟨z, hsplit_vals ▸ by simp [hz], hzt⟩
    iapply (TriplesAddrAgree.mono hmono) $$ Hag
  iexists _, rawHeld, appliedTable, projShrHeld, projMutHeld,
    iprop(resHeld ∗ (L ℓ ↦mut[γt] v_tpl) ∗ symRawShrTokBag γt shr_full ∗
      ([∗list] ℓ₁ ∈ outerNestedLoanIds R_reg v_gb τ_in,
        Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)))
  isplitl []
  · ipureintro; refine ⟨hv_back_new, fun ℓ' h => by rw [hls_A]; exact hq_req ℓ' h, happlied_no, hexIn_mem⟩
  iframe Hraw Hpsh_own Hpmh_own
  isplitl [Hres_own Hpt_ℓ Hshr_ℓ Hauths]; · iframe Hres_own Hpt_ℓ Hshr_ℓ Hauths
  dsimp only [InterpAbsNested]
  isplitl []
  · ipureintro; intro ℓ'; rw [hbr_A]; exact hbr_old ℓ'
  isplit
  · iintro %hp %ls_in %hls_in Hbag Hraw_in Hpsh_in Hpsi Hpp_sh Hch_sh HexShr_in
    icases BI.and_elim_l $$ Hinterp_both with Hsh
    ihave Hsh_res := Hsh $$ %hp %ls_in %hls_in Hbag Hraw_in Hpsh_in Hpsi Hpp_sh Hch_sh HexShr_in
    imod Hsh_res with ⟨%ls_out, %hls_out, Hbag_out, Hps_out, Hpp_out, Hch_so, HexShr_out⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    iframe Hbag_out Hps_out Hpp_out Hch_so
    iapply (extraShrEval_append _ _).mpr
    isplitl [HexShr_out]; · iexact HexShr_out
    · dsimp only [extraShrEval, List.foldr_cons, List.foldr_nil]
      isplitl [] <;> ipureintro <;> trivial
  icases BI.and_elim_r $$ Hinterp_both with Hinterp_fn
  iintro %remVals %nestedIns %Φ_p %Ψ %ls_in ⟨%hrem_len, %hls_in⟩ Hwp_new Hinputs Hpmut Hpending_in Hchild_in
    Hch_sh Hpm ⟨Hres_in, Hpt_ℓ, Hshr_ℓ, Hauths⟩ HexIn_eval HexShr_in Hbag Hraw_in Hpsh Hpsi
  let remTable := (A_outer'.allInSlotData ctx.edgeChildTys).zip remVals
  let dv_loan := outerMergeLoansVal remTable v_outer dv_v
  let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
  let fullArgs := (A_outer.allInSlotData ctx.edgeChildTys).map (lookupSlotDataVal fullTable)
  have hlen_lm' : A_outer'.numLoansMut = M₁.length + M_out.length + M₂.length := by
    rw [← regionAbsLoanMutTys_length A_outer', hlm_A']; simp [Nat.add_assoc]
  have hlen_lm : A_outer.numLoansMut = M₁.length + 1 + M₂.length := by
    rw [← regionAbsLoanMutTys_length A_outer, hlm_A]; simp [Nat.add_assoc]; omega
  have hnumIn_eq' : (A_outer'.allInSlotData ctx.edgeChildTys).length =
      A_outer'.numLoansMut + (A_outer'.projLoansData.length + A_outer'.pendingProjLoansData.length +
        (A_outer'.childOutSlotData ctx.edgeChildTys).length) := by
    simp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, List.length_append,
      loansMutData_eq_map', hlm_A', List.length_map]
    rw [← regionAbsLoanMutTys_length A_outer', hlm_A']; simp; omega
  have hle_lm' : A_outer'.numLoansMut ≤ remVals.length := by rw [hrem_len, hnumIn_eq']; omega
  let loanRem := remVals.take A_outer'.numLoansMut
  let tailRem := remVals.drop A_outer'.numLoansMut
  have hloanRem_len : loanRem.length = M₁.length + M_out.length + M₂.length :=
    (List.length_take_of_le hle_lm').trans hlen_lm'
  let hvs₁ := loanRem.take M₁.length
  let hvs_out := (loanRem.drop M₁.length).take M_out.length
  let hvs₂ := (loanRem.drop M₁.length).drop M_out.length
  have hlen_1 : hvs₁.length = M₁.length := by simp [hvs₁, hloanRem_len]; omega
  have hlen_out : hvs_out.length = M_out.length := by simp [hvs_out, hloanRem_len]; omega
  have hlen_2 : hvs₂.length = M₂.length := by simp [hvs₂, hloanRem_len]
  have hloan_split : loanRem = hvs₁ ++ (hvs_out ++ hvs₂) := by
    dsimp only [hvs₁, hvs_out, hvs₂]; rw [List.take_append_drop, List.take_append_drop]
  have hrem_split : remVals = hvs₁ ++ hvs_out ++ hvs₂ ++ tailRem := by
    have htd : remVals = loanRem ++ tailRem := (List.take_append_drop A_outer'.numLoansMut remVals).symm
    rw [htd, hloan_split]; simp [List.append_assoc]
  have hallIn_A' : A_outer'.allInSlotData ctx.edgeChildTys =
      M₁.map (fun p => (.loan p.1, eraseTyData p.2)) ++
      M_out.map (fun p => (.loan p.1, eraseTyData p.2)) ++
      M₂.map (fun p => (.loan p.1, eraseTyData p.2)) ++
      (A_outer.projLoansData ++ A_outer.pendingProjLoansData ++ A_outer.childOutSlotData ctx.edgeChildTys) := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
    rw [loansMutData_eq_map' A_outer', hlm_A']
    simp only [A_outer', List.map_map, Function.comp_def, List.map_append, List.append_assoc]; rfl
  have hallIn_A : A_outer.allInSlotData ctx.edgeChildTys =
      M₁.map (fun p => (.loan p.1, eraseTyData p.2)) ++
      [(SlotKey.loan ℓ, eraseTyData τ_in)] ++
      M₂.map (fun p => (.loan p.1, eraseTyData p.2)) ++
      (A_outer.projLoansData ++ A_outer.pendingProjLoansData ++ A_outer.childOutSlotData ctx.edgeChildTys) := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
    rw [loansMutData_eq_map' A_outer, hlm_A]
    simp only [List.map_map, Function.comp_def, List.map_append, List.append_assoc]; rfl
  have hnd_in_c : (A_outer.allInSlotData ctx.edgeChildTys).Nodup := hnd_in
  have hnd_in'_c : (A_outer'.allInSlotData ctx.edgeChildTys).Nodup := hnd_in'
  have hno_ℓ'_c : (SlotKey.loan ℓ, eraseTyData τ_in) ∉ A_outer'.allInSlotData ctx.edgeChildTys := hno_ℓ'
  have hmap_rem_eq : (A_outer'.allInSlotData ctx.edgeChildTys).map (lookupSlotDataVal remTable) = remVals := by
    apply List.ext_getElem (by simp [hrem_len])
    intro i hi₁ _
    rw [List.getElem_map]
    exact lookupSlotDataVal_zip_get hnd_in'_c hrem_len.symm i (by simpa using hi₁)
  have hmap_rem_parts :
      (M₁.map (fun p => (.loan p.1, eraseTyData p.2))).map (lookupSlotDataVal remTable) = hvs₁ ∧
      (M_out.map (fun p => (.loan p.1, eraseTyData p.2))).map (lookupSlotDataVal remTable) = hvs_out ∧
      (M₂.map (fun p => (.loan p.1, eraseTyData p.2))).map (lookupSlotDataVal remTable) = hvs₂ ∧
      (A_outer.projLoansData ++ A_outer.pendingProjLoansData ++ A_outer.childOutSlotData ctx.edgeChildTys).map
        (lookupSlotDataVal remTable) = tailRem := by
    have heq := hmap_rem_eq
    rw [hallIn_A', hrem_split] at heq
    simp only [List.map_append] at heq
    have h1 := List.append_inj heq (by simp [hlen_1, hlen_out, hlen_2])
    have h2 := List.append_inj h1.1 (by simp [hlen_1, hlen_out])
    have h3 := List.append_inj h2.1 (by simp [hlen_1])
    exact ⟨h3.1, h3.2, h2.2, by simpa only [List.map_append] using h1.2⟩
  have hfull_eq : fullArgs = hvs₁ ++ [dv_loan] ++ hvs₂ ++ tailRem := by
    dsimp only [fullArgs]
    rw [hallIn_A]
    have hcongr_not : ∀ s ∈ M₁.map (fun p => (.loan p.1, eraseTyData p.2)) ++
          M₂.map (fun p => (.loan p.1, eraseTyData p.2)) ++
          (A_outer.projLoansData ++ A_outer.pendingProjLoansData ++ A_outer.childOutSlotData ctx.edgeChildTys),
        lookupSlotDataVal fullTable s = lookupSlotDataVal remTable s := fun s hs => by
      have hne : (SlotKey.loan ℓ, eraseTyData τ_in) ≠ s := fun he => by
        subst he
        apply hno_ℓ'_c
        rw [hallIn_A']
        simp only [List.mem_append] at hs ⊢
        rcases hs with (hs | hs) | hs
        · exact .inl (.inl (.inl hs))
        · exact .inl (.inr hs)
        · exact .inr hs
      dsimp only [fullTable, lookupSlotDataVal, List.findSome?_cons]
      rw [beq_false_of_ne hne]; rfl
    rw [List.map_append, List.map_append, List.map_append,
        List.map_congr_left (fun s hs => hcongr_not s (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hs))))),
        List.map_singleton,
        show lookupSlotDataVal fullTable (SlotKey.loan ℓ, eraseTyData τ_in) = dv_loan from by
          dsimp only [fullTable, lookupSlotDataVal, List.findSome?_cons]; rw [beq_self_eq_true]; rfl,
        List.map_congr_left (fun s hs => hcongr_not s (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hs))))),
        List.map_congr_left (fun s hs => hcongr_not s (List.mem_append.mpr (.inr hs))),
        hmap_rem_parts.1, hmap_rem_parts.2.2.1, hmap_rem_parts.2.2.2]
  have hlook_match : LoanSlotLookupMatch remTable M_out hvs_out :=
    loanSlotLookupMatch_of_map_eq hmap_rem_parts.2.1
  ihave Hinputs' : absMutLoanInputsNested γt L (M₁ ++ (M_out ++ M₂)) (hvs₁ ++ (hvs_out ++ hvs₂)) nestedIns $$ [Hinputs]
  · rw [← List.append_assoc, ← hlm_A', ← hloan_split]; iexact Hinputs
  icases (absMutLoanInputsNested_split_mid (L₁ := M₁) (L₂ := M_out ++ M₂)
      (hvs₁ := hvs₁) (hvs₂ := hvs_out ++ hvs₂) hlen_1.symm) $$ Hinputs' with
    ⟨%n₁, %n_rest, ⟨%hn_eq, %hn_len⟩, Hinp1, Hinp_rest⟩
  icases (absMutLoanInputsNested_split_mid (L₁ := M_out) (L₂ := M₂)
      (hvs₁ := hvs_out) (hvs₂ := hvs₂) hlen_out.symm) $$ Hinp_rest with
    ⟨%n_out, %n₂, ⟨%hn_rest_eq, %hn_out_len⟩, Hinp_out, Hinp2⟩
  icases (mutLoanTok_plug_outerLoans hsplit hm hlook_match) $$ Hpt_ℓ Hshr_ℓ Hinp_out with
    ⟨%v_full, ⟨_, %houter_m, %hm_own, %htok_own, %hn_out_eq⟩, Hpt_full, Hshr_full⟩
  subst hn_out_eq
  have hfullArgs_len : fullArgs.length = (A_outer.allInSlotData ctx.edgeChildTys).length := by simp [fullArgs]
  have hfull_drops :
      (fullArgs.take A_outer.numLoansMut = hvs₁ ++ [dv_loan] ++ hvs₂) ∧
      ((fullArgs.drop A_outer.numLoansMut).take A_outer.projLoansData.length =
        (remVals.drop A_outer'.numLoansMut).take A_outer'.projLoansData.length) ∧
      ((fullArgs.drop A_outer.numInSlots).take A_outer.pendingProjLoansData.length =
        (remVals.drop A_outer'.numInSlots).take A_outer'.pendingProjLoansData.length) ∧
      (fullArgs.drop (A_outer.numInSlots + A_outer.pendingProjLoansData.length) =
        remVals.drop (A_outer'.numInSlots + A_outer'.pendingProjLoansData.length)) := by
    have hlen12 : (hvs₁ ++ [dv_loan] ++ hvs₂).length = A_outer.numLoansMut := by
      rw [hlen_lm]; simp [hlen_1, hlen_2, Nat.add_assoc]; omega
    have hlen12' : (hvs₁ ++ hvs_out ++ hvs₂).length = A_outer'.numLoansMut := by
      rw [hlen_lm']; simp [hlen_1, hlen_out, hlen_2, Nat.add_assoc]
    have hns_A : A_outer.numInSlots = A_outer.numLoansMut + A_outer.projLoansData.length := by
      rw [show A_outer.numLoansMut = A_outer.numLoansMutI from rfl]; exact RegionAbs.numInSlots_eq A_outer
    have hns_A' : A_outer'.numInSlots = A_outer'.numLoansMut + A_outer'.projLoansData.length := by
      rw [show A_outer'.numLoansMut = A_outer'.numLoansMutI from rfl]; exact RegionAbs.numInSlots_eq A_outer'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfull_eq, ← hlen12, List.take_left]
    · rw [hfull_eq, ← hlen12, List.drop_left, hrem_split, ← hlen12', List.drop_left]; rfl
    · rw [hns_A, hns_A', hfull_eq,
          show A_outer.numLoansMut + A_outer.projLoansData.length = (hvs₁ ++ [dv_loan] ++ hvs₂).length + A_outer.projLoansData.length by rw [hlen12],
          ← List.drop_drop, List.drop_left, hrem_split,
          show A_outer'.numLoansMut + A_outer'.projLoansData.length = (hvs₁ ++ hvs_out ++ hvs₂).length + A_outer'.projLoansData.length by rw [hlen12'],
          ← List.drop_drop, List.drop_left]; rfl
    · have hl1 : A_outer.numLoansMut + A_outer.projLoansData.length + A_outer.pendingProjLoansData.length =
          (hvs₁ ++ [dv_loan] ++ hvs₂).length + (A_outer.projLoansData.length + A_outer.pendingProjLoansData.length) := by rw [hlen12]; omega
      have hl2 : A_outer'.numLoansMut + A_outer'.projLoansData.length + A_outer'.pendingProjLoansData.length =
          (hvs₁ ++ hvs_out ++ hvs₂).length + (A_outer'.projLoansData.length + A_outer'.pendingProjLoansData.length) := by rw [hlen12']; omega
      have h_lhs : fullArgs.drop (A_outer.numInSlots + A_outer.pendingProjLoansData.length) =
          tailRem.drop (A_outer.projLoansData.length + A_outer.pendingProjLoansData.length) := by
        rw [hns_A, hfull_eq, hl1, ← List.drop_drop, List.drop_left]
      have h_rhs : remVals.drop (A_outer'.numInSlots + A_outer'.pendingProjLoansData.length) =
          tailRem.drop (A_outer'.projLoansData.length + A_outer'.pendingProjLoansData.length) := by
        rw [hns_A', hrem_split, hl2, ← List.drop_drop, List.drop_left]
      rw [h_lhs, h_rhs]; rfl
  have hexIn_eq : extraInsEval ctx A_outer.absId extraIn_outer (appliedTable ++ (A_outer.allInSlotData ctx.edgeChildTys).zip fullArgs) =
      extraInsEval ctx A_outer.absId extraIn_outer (appliedTable ++ (A_outer'.allInSlotData ctx.edgeChildTys).zip remVals) :=
    extraInsEval_congr_childOut hnd_in hnd_in' hfullArgs_len hrem_len rfl rfl hfull_drops.2.2.2.symm
  have hpend_eq : ∀ ps hvs,
      absPendingProjOutputs (GF := GF) γt M ctx (appliedTable ++ (A_outer.allInSlotData ctx.edgeChildTys).zip fullArgs) ps hvs =
      absPendingProjOutputs γt M ctx (appliedTable ++ (A_outer'.allInSlotData ctx.edgeChildTys).zip remVals) ps hvs :=
    fun ps hvs => absPendingProjOutputs_congr_childOut (ctx := ctx)
      (universalNestedCtxWF_splitLoanCtx hctxWF).loanChildSlot_isChildOut
      hnd_in_c hnd_in'_c hfullArgs_len hrem_len rfl rfl hfull_drops.2.2.2.symm
  ihave Hres_vs := Hinterp_fn $$ %fullArgs %(n₁ ++ [(v_full, shr_full)] ++ n₂) %Φ_p %Ψ %ls_in
    %(⟨hfullArgs_len, hls_in⟩) [Hwp_new] [Hinp1 Hpt_full Hshr_full Hinp2]
    [Hpmut] [Hpending_in] [Hchild_in] Hch_sh Hpm Hres_in [HexIn_eval] HexShr_in Hbag Hraw_in Hpsh Hpsi
  · irevert Hwp_new
    simp only [← hchild_eq]
    rw [List.drop_of_length_le (Nat.le_of_eq hrem_len), List.append_nil]
    iintro H; iexact H
  · rw [hlm_A, hfull_drops.1]
    iapply (absMutLoanInputsNested_insert_nested hnest_ℓ)
    isplitl [Hinp1]; · iexact Hinp1
    isplitl [Hpt_full Hshr_full]
    · iframe Hpt_full Hshr_full; ipureintro; exact ⟨hm_own, htok_own⟩
    · iexact Hinp2
  · rw [hfull_drops.2.1]; iexact Hpmut
  · rw [hfull_drops.2.2.1]; iexact Hpending_in
  · rw [hfull_drops.2.2.2]; iexact Hchild_in
  · rw [hexIn_eq]; iexact HexIn_eval
  imod Hres_vs with ⟨%allOuts, %ls_out, ⟨%hout_len, %hls_out⟩,
    HΨ, Hkp, Hpout, Hpend_out, Hres_out, Hrem_abs, Hch_so, Hbag_out, Hpso, HexOut_eval, HexShr_out⟩
  imod (splitPendingOuter_alloc_residuals hsplit houter_m hlen_out hsub_keys) $$ Hauths with ⟨Hres_out_M, #Hfrags⟩
  imodintro; iexists allOuts, ls_out
  isplitl []; · ipureintro; exact ⟨hout_len.trans (by rw [hallOut_A]), hls_out⟩
  rw [hallOut_A, hbm_A, hnb_A, hnout_A]
  iframe HΨ Hkp Hpout Hrem_abs Hch_so Hbag_out Hpso
  isplitl [Hpend_out]; · rw [← hpend_eq]; iexact Hpend_out
  ihave Hres_out' : absNestedLoanResiduals ctx (M₁ ++ [(ℓ, τ_in)] ++ M₂) (hvs₁ ++ [dv_loan] ++ hvs₂)
      (n₁ ++ [(v_full, shr_full)] ++ n₂) $$ [Hres_out]
  · rw [← hlm_A, ← hfull_drops.1]; iexact Hres_out
  icases (absNestedLoanResiduals_split_nested hnest_ℓ hlen_1.symm hn_len) $$ Hres_out' with ⟨Hres1, Hres_mid, Hres2⟩
  isplitl [Hres1 Hres_out_M Hres2]
  · rw [hlm_A', show remVals.take A_outer'.numLoansMut = hvs₁ ++ (hvs_out ++ hvs₂) from by
        change loanRem = _; rw [hloan_split],
      hn_eq, hn_rest_eq, List.append_assoc M₁ M_out M₂]
    iapply (absNestedLoanResiduals_append_eq hlen_1.symm hn_len).mpr
    isplitl [Hres1]; · iexact Hres1
    iapply (absNestedLoanResiduals_append_eq hlen_out.symm hn_out_len).mpr
    iframe Hres_out_M Hres2
  isplitl [HexOut_eval Hres_mid]
  · iapply (extraOutsEval_append ctx A_outer.absId _ _ _).mpr
    isplitl [HexOut_eval]; · iexact HexOut_eval
    · dsimp only [extraOutsEval, List.foldr_cons, List.foldr_nil, P]
      isplitr []
      · iexists v_full
        isplitl []; · ipureintro; exact houter_m
        isplitl []; · iexact Hfrags
        · iexists dv_loan; iexact Hres_mid
      · ipureintro; trivial
  · iapply (extraShrEval_append _ _).mpr
    isplitl [HexShr_out]; · iexact HexShr_out
    · dsimp only [extraShrEval, List.foldr_cons, List.foldr_nil]
      isplitl [] <;> ipureintro <;> trivial

/-! ### Part 2C-2: `splitPendingPipe` -/

private theorem absProjShrInputs_append' {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ ps₀ ps₁ : List AbsProj,
      absProjShrInputs (GF := GF) γt S_sym (ps₀ ++ ps₁) ⊣⊢
        absProjShrInputs γt S_sym ps₀ ∗ absProjShrInputs γt S_sym ps₁
  | [], _ => BI.emp_sep.symm
  | .projLoans _ _ _ :: ps, ps₁ =>
    (BI.sep_congr_right (absProjShrInputs_append' ps ps₁)).trans BI.sep_assoc.symm
  | .projBorrows _ _ _ :: ps, ps₁ | .pendingProjLoans _ _ _ :: ps, ps₁
  | .pendingProjBorrows _ _ _ :: ps, ps₁ =>
    absProjShrInputs_append' ps ps₁

private theorem absPendingProjShrInputs_append' {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ ps₀ ps₁ : List AbsProj,
      absPendingProjShrInputs (GF := GF) γt ctx (ps₀ ++ ps₁) ⊣⊢
        absPendingProjShrInputs γt ctx ps₀ ∗ absPendingProjShrInputs γt ctx ps₁
  | [], _ => BI.emp_sep.symm
  | .pendingProjLoans _ _ _ :: ps, ps₁ =>
    (BI.sep_congr_right (absPendingProjShrInputs_append' ps ps₁)).trans BI.sep_assoc.symm
  | .projLoans _ _ _ :: ps, ps₁ | .projBorrows _ _ _ :: ps, ps₁
  | .pendingProjBorrows _ _ _ :: ps, ps₁ =>
    absPendingProjShrInputs_append' ps ps₁

private theorem absPendingProjShrOutputs_append' {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} :
    ∀ ps₀ ps₁ : List AbsProj,
      absPendingProjShrOutputs (GF := GF) γt M ctx (ps₀ ++ ps₁) ⊣⊢
        absPendingProjShrOutputs γt M ctx ps₀ ∗ absPendingProjShrOutputs γt M ctx ps₁
  | [], _ => BI.emp_sep.symm
  | .pendingProjBorrows _ _ _ :: ps, ps₁ =>
    (BI.sep_congr_right (absPendingProjShrOutputs_append' ps ps₁)).trans BI.sep_assoc.symm
  | .projLoans _ _ _ :: ps, ps₁ | .projBorrows _ _ _ :: ps, ps₁
  | .pendingProjLoans _ _ _ :: ps, ps₁ =>
    absPendingProjShrOutputs_append' ps ps₁

private theorem absProjMutInputs_append' {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₀ ps₁ : List AbsProj} {hvs₀ hvs₁ : List DataVal},
      hvs₀.length = (ps₀.filterMap AbsProj.projLoansSlotData?).length →
      absProjMutInputs (GF := GF) γt S_sym (ps₀ ++ ps₁) (hvs₀ ++ hvs₁) ⊣⊢
        absProjMutInputs γt S_sym ps₀ hvs₀ ∗ absProjMutInputs γt S_sym ps₁ hvs₁ := by
  intro ps₀; induction ps₀ with
  | nil =>
    intro ps₁ hvs₀ hvs₁ hlen
    cases hvs₀ with
    | nil => exact BI.emp_sep.symm
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro ps₁ hvs₀ hvs₁ hlen
    cases p with
    | projLoans σ τ R =>
      dsimp only [List.cons_append, absProjMutInputs]
      cases hg : giveBackDataTy? R τ with
      | none =>
        simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hg, Option.map_none] at hlen
        exact ih hlen
      | some _ =>
        simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hg, Option.map_some] at hlen
        cases hvs₀ with
        | nil => cases hlen
        | cons _ _ => exact (BI.sep_congr_right (ih (by simpa using hlen))).trans BI.sep_assoc.symm
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [List.cons_append, absProjMutInputs]
      exact ih (by simpa [List.filterMap_cons, AbsProj.projLoansSlotData?] using hlen)

private theorem absPendingProjInputs_append' {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps₀ ps₁ : List AbsProj} {hvs₀ hvs₁ : List DataVal},
      hvs₀.length = (ps₀.filterMap AbsProj.pendingProjLoansSlotData?).length →
      absPendingProjInputs (GF := GF) γt ctx (ps₀ ++ ps₁) (hvs₀ ++ hvs₁) ⊣⊢
        absPendingProjInputs γt ctx ps₀ hvs₀ ∗ absPendingProjInputs γt ctx ps₁ hvs₁ := by
  intro ps₀; induction ps₀ with
  | nil =>
    intro ps₁ hvs₀ hvs₁ hlen
    cases hvs₀ with
    | nil => exact BI.emp_sep.symm
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro ps₁ hvs₀ hvs₁ hlen
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [List.cons_append, absPendingProjInputs]
      cases hg : giveBackDataTy? R τ with
      | none =>
        have hlen' : hvs₀.length = (ps.filterMap AbsProj.pendingProjLoansSlotData?).length := by
          simpa [AbsProj.pendingProjLoansSlotData?, hg] using hlen
        exact (BI.sep_congr_right (ih hlen')).trans BI.sep_assoc.symm
      | some dty =>
        have hlen' : hvs₀.length = (ps.filterMap AbsProj.pendingProjLoansSlotData?).length + 1 := by
          simpa [AbsProj.pendingProjLoansSlotData?, hg] using hlen
        cases hvs₀ with
        | nil => cases hlen'
        | cons _ _ =>
          exact (BI.sep_congr_right (ih (by simpa using hlen'))).trans BI.sep_assoc.symm
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [List.cons_append, absPendingProjInputs]
      exact ih (by simpa [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?] using hlen)

private theorem absPendingProjOutputs_append' {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps₀ ps₁ : List AbsProj} {hvs₀ hvs₁ : List DataVal},
      hvs₀.length = (ps₀.filterMap AbsProj.pendingProjBorrowsSlotData?).length →
      absPendingProjOutputs (GF := GF) γt M ctx inTable (ps₀ ++ ps₁) (hvs₀ ++ hvs₁) ⊣⊢
        absPendingProjOutputs γt M ctx inTable ps₀ hvs₀ ∗
        absPendingProjOutputs γt M ctx inTable ps₁ hvs₁ := by
  intro ps₀; induction ps₀ with
  | nil =>
    intro ps₁ hvs₀ hvs₁ hlen
    cases hvs₀ with
    | nil => exact BI.emp_sep.symm
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro ps₁ hvs₀ hvs₁ hlen
    cases p with
    | pendingProjBorrows ℓ τ R =>
      dsimp only [List.cons_append, absPendingProjOutputs]
      cases hg : giveBackDataTy? R τ with
      | none =>
        have hlen' : hvs₀.length = (ps.filterMap AbsProj.pendingProjBorrowsSlotData?).length := by
          simpa [AbsProj.pendingProjBorrowsSlotData?, hg] using hlen
        exact (BI.sep_congr_right (ih hlen')).trans BI.sep_assoc.symm
      | some dty =>
        have hlen' : hvs₀.length = (ps.filterMap AbsProj.pendingProjBorrowsSlotData?).length + 1 := by
          simpa [AbsProj.pendingProjBorrowsSlotData?, hg] using hlen
        cases hvs₀ with
        | nil => cases hlen'
        | cons _ _ =>
          exact (BI.sep_congr_right (ih (by simpa using hlen'))).trans BI.sep_assoc.symm
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      dsimp only [List.cons_append, absPendingProjOutputs]
      exact ih (by simpa [List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?] using hlen)

private theorem mem_allOutSlotData_cases {A : RegionAbs} {sk : SlotKey} {dty : DataTy}
    (h : (sk, dty) ∈ A.allOutSlotData) :
    (∃ ℓ_b, sk = .loan ℓ_b ∧ (ℓ_b, dty) ∈ A.borrowsMutData) ∨
    (∃ σ R, sk = .symProj σ R ∧ (sk, dty) ∈ A.projBorrowsData) ∨
    (∃ ℓ R, sk = .pending ℓ R ∧ (sk, dty) ∈ A.pendingProjBorrowsData) := by
  dsimp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData] at h
  rcases List.mem_append.mp h with ho | hp
  · rcases List.mem_append.mp ho with hb | hpb
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hb; cases hpe; exact .inl ⟨p.1, rfl, hp⟩
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hpb
      cases p with
      | projBorrows σ τ R =>
        simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hp
        rcases hp with ⟨_, _, hEq⟩; cases hEq
        exact .inr (.inl ⟨σ, R, rfl, List.mem_filterMap.mpr ⟨.projBorrows σ τ R, ‹_›, by simp [AbsProj.projBorrowsSlotData?, ‹_›]⟩⟩)
      | _ => simp [AbsProj.projBorrowsSlotData?] at hp
  · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hp
    cases p with
    | pendingProjBorrows ℓ τ R =>
      simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hp
      rcases hp with ⟨_, _, hEq⟩; cases hEq
      exact .inr (.inr ⟨ℓ, R, rfl, List.mem_filterMap.mpr ⟨.pendingProjBorrows ℓ τ R, ‹_›, by simp [AbsProj.pendingProjBorrowsSlotData?, ‹_›]⟩⟩)
    | _ => simp [AbsProj.pendingProjBorrowsSlotData?] at hp

private theorem countBorrowMut_pos_of_mem_borrowsMutData {vals : List Val} {ℓ_b : Loan} {dty : DataTy}
    (h : (ℓ_b, dty) ∈ vals.flatMap Val.activeBorrowsMutData) :
    1 ≤ (vals.map (Val.countBorrowMut ℓ_b)).sum := by
  have hval : ∀ u : Val, (ℓ_b, dty) ∈ u.activeBorrowsMutData → 1 ≤ u.countBorrowMut ℓ_b := by
    intro u hu; induction u with
    | borrowMut ℓ' w _ =>
      simp only [Val.activeBorrowsMutData, List.mem_singleton, Prod.mk.injEq] at hu
      obtain ⟨rfl, _⟩ := hu
      simp [Val.countBorrowMut]
    | pair a b iha ihb =>
      simp only [Val.activeBorrowsMutData, List.mem_append] at hu
      simp only [Val.countBorrowMut]
      rcases hu with ha | hb
      · have := iha ha; omega
      · have := ihb hb; omega
    | left w _ ih | right w _ ih | loanShr _ w ih =>
      simp only [Val.activeBorrowsMutData] at hu; exact ih hu
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
    | sym _ _ | symB _ _ | ignored _ => simp [Val.activeBorrowsMutData] at hu
  rw [List.mem_flatMap] at h; obtain ⟨w, hw, hwm⟩ := h
  have := hval w hwm
  have hle : w.countBorrowMut ℓ_b ≤ (vals.map (Val.countBorrowMut ℓ_b)).sum := by
    clear hwm this; induction vals with
    | nil => cases hw
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hw with rfl | hxs
      · omega
      · have := ih hxs; omega
  omega

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem zip_eq_zip_take_right {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.zip l₂ = l₁.zip (l₂.take l₁.length)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [zip_eq_zip_take_right xs ys]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_pipeProjs_emp {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {R : List RegionVar} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, (∃ σ τ_s, p = .projBorrows σ τ_s R) ∨
        (∃ ℓ_r ρ' τ', p = .pendingProjBorrows ℓ_r (.refMut ρ' τ') R ∧ τ'.hasBorrows = Bool.false)) →
      iprop(emp) ⊢ absPendingProjShrOutputs (GF := GF) γt M ctx ps
  | [], _ => by dsimp only [absPendingProjShrOutputs]; exact .rfl
  | p :: ps, hps => by
    have ih := absPendingProjShrOutputs_pipeProjs_emp (γt := γt) (M := M) (ctx := ctx) (R := R)
      (fun q hq => hps q (.tail _ hq))
    rcases hps p (.head _) with ⟨σ, τ_s, rfl⟩ | ⟨ℓ_r, ρ', τ', rfl, hτ'_nb⟩
    · exact ih
    · dsimp only [absPendingProjShrOutputs, pendingProjBorrowShrAtom]
      iintro _
      isplitl []
      · iintro %_ %_ %_ _; imodintro
        dsimp only [ProjResShr]
        rw [ProjResShrCore_refMut, LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hτ'_nb]
        simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      · iapply ih; ipureintro; trivial

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanPipeOutputs_to_absPendingProjOutputs
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {R : List RegionVar} {ctx₀ : NestedResCtx GF} {keys : List Loan} {γOf : Loan → GName}
    {inTable extraOut : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList},
      SplitPendingArgOK R v τ = Bool.true →
      OuterLoansMatch R L S_sym v τ v_tpl v_full shr_full →
      (∀ ℓ₁ ∈ outerNestedLoanIds R v τ, ℓ₁ ∈ keys) →
      ([∗list] q ∈ outerNestedLoanVals R v τ v_full, splitLoanGhostElem (γOf q.1) q.2.2) -∗
      outerNestedLoanPipeOutputs (GF := GF) γt R extraOut (outerNestedLoanVals R v τ v_full) -∗
        absPendingProjOutputs γt M (splitLoanCtx ctx₀ keys γOf) inTable (splitPendingByTy R v τ).2.2
          (((splitPendingByTy R v τ).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?).map
            (lookupSlotDataVal extraOut)) := by
  intro v τ v_tpl v_full shr_full hsplit ho hsub
  induction ho with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ =>
    simp only [splitPendingByTy, outerNestedLoanVals, outerNestedLoanPipeOutputs, List.filterMap_nil,
      List.map_nil, absPendingProjOutputs]
    iintro _ _; ipureintro; trivial
  | borrowShr _ _ _ _ _ _ _ hmem _ _ _ =>
    simp only [splitPendingByTy, hmem, ↓reduceIte, outerNestedLoanVals, outerNestedLoanPipeOutputs,
      List.filterMap_nil, List.map_nil, absPendingProjOutputs]
    iintro _ _; ipureintro; trivial
  | symB σ τ_s _ _ _ =>
    dsimp only [splitPendingByTy, outerNestedLoanVals, outerNestedLoanPipeOutputs]
    split
    · simp only [List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?, List.filterMap_nil,
        List.map_nil, absPendingProjOutputs]
      iintro _ _; ipureintro; trivial
    · simp only [List.filterMap_nil, List.map_nil, absPendingProjOutputs]
      iintro _ _; ipureintro; trivial
  | borrowMut _ _ _ _ _ _ hmem _ _ =>
    simp only [splitPendingByTy, outerNestedLoanVals, outerNestedLoanPipeOutputs, hmem, ↓reduceIte,
      List.filterMap_nil, List.map_nil, absPendingProjOutputs]
    iintro _ _; ipureintro; trivial
  | loanMut ℓ_r τ_r _ v_f _ hok _ _ =>
    rcases hok with hb0 | ⟨ρ', τ', rfl, hmemR, _, hflat, _⟩
    · have hnv : outerNestedLoanVals R (.loanMut ℓ_r τ_r) τ_r v_f = [] := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanVals]
      have hnp : (splitPendingByTy R (.loanMut ℓ_r τ_r) τ_r).2.2 = [] := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [splitPendingByTy]
      rw [hnv, hnp]
      simp only [outerNestedLoanPipeOutputs, List.filterMap_nil, List.map_nil, absPendingProjOutputs]
      iintro _ _; ipureintro; trivial
    · have hτ'_nb : τ'.hasBorrows = Bool.false := by
        simp only [Ty.flatMut, Bool.not_eq_true'] at hflat; exact hflat
      have hreg : (Ty.refMut ρ' τ').containsAnyRegion R = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ', List.contains_iff_mem.mp hmemR, by simp [Ty.containsRegion]⟩
      have hg : giveBackDataTy? R (.refMut ρ' τ') = some (eraseTyData τ') := by
        simp only [giveBackDataTy?, hmemR, ↓reduceIte]
      have hmem_k : ℓ_r ∈ keys := by
        apply hsub
        simp only [outerNestedLoanIds, hreg, Bool.and_true, hmemR, ↓reduceIte]
        exact .head _
      simp only [outerNestedLoanVals, splitPendingByTy, hreg, Bool.and_true, hmemR, ↓reduceIte,
        outerNestedLoanPipeOutputs, List.filterMap_cons, List.filterMap_nil,
        AbsProj.pendingProjBorrowsSlotData?, hg, Option.map_some, List.map_cons, List.map_nil,
        absPendingProjOutputs]
      iintro Hfrags ⟨Hmut, _⟩
      icases BI.BigSepL.bigSepL_cons.mp $$ Hfrags with ⟨#Hfrag_pipe, _⟩
      isplitl [Hmut]
      · dsimp only [pendingProjBorrowAtom]
        iintro %v_gb %shr_gb HresLoan
        irevert HresLoan; dsimp only [splitLoanCtx]; simp only [hmem_k, ↓reduceIte]
        iintro ⟨%_, Hfrag_new⟩
        ihave Hagree : splitLoanGhostElem (GF := GF) (γOf ℓ_r) v_gb ∗
            splitLoanGhostElem (GF := GF) (γOf ℓ_r) v_f $$ [Hfrag_new]
        · isplitl [Hfrag_new]
          · iexact Hfrag_new
          · iexact Hfrag_pipe
        irevert Hagree; dsimp only [splitLoanGhostElem]; iintro Hagree
        icases (Iris.ghost_map_elem_agree (H := LLBC.Iris.RtStateF) (γOf ℓ_r)
          (LLBC.Iris.RtLoc.anon 0) .discard .discard v_gb v_f) $$ Hagree with %hv_eq
        subst hv_eq
        imodintro
        isplitl []
        · dsimp only [ProjResShr]
          rw [ProjResShrCore_refMut, LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hτ'_nb]
          simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
        · iexact Hmut
      · ipureintro; trivial
  | left _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    exact ih hsplit.2 hsub
  | pair v₀ v₁ τ₀ τ₁ _ _ v₀_f v₁_f _ _ ho0 ho1 ih0 ih1 =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simp only [outerNestedLoanVals, splitPendingByTy, List.filterMap_append, List.map_append]
    let p₀ := (splitPendingByTy R v₀ τ₀).2.2
    let p₁ := (splitPendingByTy R v₁ τ₁).2.2
    let hvs₀ := (p₀.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal extraOut)
    let hvs₁ := (p₁.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal extraOut)
    have hlen₀ : hvs₀.length = (p₀.filterMap AbsProj.pendingProjBorrowsSlotData?).length := by
      simp [hvs₀]
    iintro Hfrags Hpipe
    icases (BI.BigSepL.bigSepL_append (l₁ := outerNestedLoanVals R v₀ τ₀ v₀_f)
      (l₂ := outerNestedLoanVals R v₁ τ₁ v₁_f)).mp $$ Hfrags with ⟨Hf0, Hf1⟩
    icases outerNestedLoanPipeOutputs_append.mp $$ Hpipe with ⟨Hp0, Hp1⟩
    iapply (absPendingProjOutputs_append' (ps₀ := p₀) (ps₁ := p₁) (hvs₀ := hvs₀) (hvs₁ := hvs₁) hlen₀).2
    isplitl [Hf0 Hp0]
    · iapply (ih0 hsplit.1 (fun x hx => hsub x (List.mem_append_left _ hx))) $$ Hf0 Hp0
    · iapply (ih1 hsplit.2 (fun x hx => hsub x (List.mem_append_right _ hx))) $$ Hf1 Hp1

private theorem splitPendingPipe {M : CoPset} {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff} {ctx₀ : NestedResCtx GF}
    {keys : List Loan} {γOf : Loan → GName}
    {q_req f_out f_bor : FracMap} {A_pipe : RegionAbs} {pre_p suf_p : List AbsProj}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {v_tpl : LLBC.Val} {dv_v : DataVal} {shr_full : ShrList} {absId : AbsId}
    {extraOuts_pipe extraIn_pipe : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts_pipe extraShrIn_pipe : List (AbsId × IProp GF)}
    (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)
    (hsplit : SplitPendingArgOK R_reg v_gb τ_in = Bool.true)
    (hm : SplitPendingValMatch R_reg L S S_sym v_gb τ_in v_tpl dv_v shr_full f_bor)
    (hctxWF : UniversalNestedCtxWF ctx₀)
    (hsub_keys : ∀ ℓ₁ ∈ outerNestedLoanIds R_reg v_gb τ_in, ℓ₁ ∈ keys)
    (hnoDupPipeProj : ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 →
      (SlotKey.symProj σ R) ∉ A_pipe.projBorrowsData.map Prod.fst)
    (hnoOtherPend_pipe : ∀ p ∈ pre_p ++ suf_p,
      ¬ (p.isPendingProjBorrows = Bool.true ∧
         ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧
           p.containsLoan ℓ' = Bool.true))
    (huniq_b_gb : ∀ ℓ_b, v_gb.countBorrowMut ℓ_b ≤ 1)
    (huniq_s_gb : ∀ σ, nestedCountSym σ v_gb ≤ 1)
    (huniq_l_gb : ∀ ℓ_r, v_gb.countLoanMut ℓ_r ≤ 1)
    (hno_ℓ_gb : v_gb.countLoanMut ℓ = 0)
    (huniq_b_disj : ∀ ℓ_b, (A_pipe.vals.map (Val.countBorrowMut ℓ_b)).sum + v_gb.countBorrowMut ℓ_b ≤ 1)
    (_hnd_in : (A_pipe.allInSlotData ctx₀.edgeChildTys).Nodup)
    (hnd_out : A_pipe.allOutSlotData.Nodup)
    (_hnd_out' : ({ A_pipe with
      vals := A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1,
      projs := pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2,
      noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb } : RegionAbs).allOutSlotData.Nodup)
    (hwaitsPipe : absId ∈ A_pipe.waitsOn)
    (hback' : ∃ oldBack, ρ.getBack A_pipe.absId = some oldBack ∧
      ρ'.getBack A_pipe.absId = some (fun pipeInVals =>
        let pipe_vals := (splitPendingByTy R_reg v_gb τ_in).2.1
        let pipe_projs := (splitPendingByTy R_reg v_gb τ_in).2.2
        let A_pipe' : RegionAbs := { A_pipe with
          vals := A_pipe.vals ++ pipe_vals,
          projs := pre_p ++ suf_p ++ pipe_projs,
          noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb }
        LeanDev.ITree.ITree.bind (oldBack pipeInVals) fun pipeOutVals =>
          let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
          let dv_pending := match giveBackDataTy? R_reg τ_in with
            | some dty => lookupSlotDataVal oldOutTable (.pending ℓ R_reg, dty)
            | none => .lit .unit
          let extraOut := pipeResolvedOutTable R_reg dv_pending v_gb τ_in
          .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
            pipeOutVals.drop A_pipe.allOutSlotData.length))) :
    let ctx := splitLoanCtx ctx₀ keys γOf
    let pipe_vals := (splitPendingByTy R_reg v_gb τ_in).2.1
    let pipe_projs := (splitPendingByTy R_reg v_gb τ_in).2.2
    let A_pipe' : RegionAbs := { A_pipe with
      vals := A_pipe.vals ++ pipe_vals,
      projs := pre_p ++ suf_p ++ pipe_projs,
      noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb }
    let P : List DataVal → IProp GF := fun _ =>
      iprop(∃ v_full,
        ⌜OuterLoansMatch R_reg L S_sym v_gb τ_in v_tpl v_full shr_full⌝ ∗
        ([∗list] q ∈ outerNestedLoanVals R_reg v_gb τ_in v_full,
          splitLoanGhostElem (γOf q.1) q.2.2) ∗
        ∃ dv_loan, ctx.resLoan ℓ v_full shr_full dv_loan)
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A_pipe
        extraOuts_pipe extraIn_pipe extraShrOuts_pipe extraShrIn_pipe -∗
    OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req (FracMap.add f_out f_bor) A_pipe'
      extraOuts_pipe (extraIn_pipe ++ [(absId, P)])
      extraShrOuts_pipe (extraShrIn_pipe ++ [(absId, iprop(emp))]) := by
  intro ctx pipe_vals pipe_projs A_pipe' P
  have hchild_eq : ctx.edgeChildTys = ctx₀.edgeChildTys := rfl
  have hpipeV := splitPendingByTy_pipeVals_props hsplit
  have hpipeP := splitPendingByTy_pipeProjs_props (R := R_reg) (v := v_gb) (τ := τ_in)
  have hpipe_p_simple : ∀ p ∈ pipe_projs,
      (∃ σ τ_s, p = .projBorrows σ τ_s R_reg) ∨ (∃ ℓ_r τ_r, p = .pendingProjBorrows ℓ_r τ_r R_reg) :=
    fun q hq => by
      rcases hpipeP q hq with ⟨σ, τ_s, he, _⟩ | ⟨ℓ_r, τ_r, he, _⟩
      · exact .inl ⟨σ, τ_s, he⟩
      · exact .inr ⟨ℓ_r, τ_r, he⟩
  have hpipe_p_refMut : ∀ p ∈ pipe_projs,
      (∃ σ τ_s, p = .projBorrows σ τ_s R_reg) ∨
      (∃ ℓ_r ρ' τ', p = .pendingProjBorrows ℓ_r (.refMut ρ' τ') R_reg ∧ τ'.hasBorrows = Bool.false) :=
    fun q hq => by
      rcases hpipeP q hq with ⟨σ, τ_s, he, _⟩ | ⟨ℓ_r, τ_r, he, hsp⟩
      · exact .inl ⟨σ, τ_s, he⟩
      · obtain ⟨ρ', τ', rfl, _, _, hτ'_nb⟩ := hsp hsplit
        exact .inr ⟨ℓ_r, ρ', τ', he, hτ'_nb⟩
  obtain ⟨oldBack, hv_back_old, hv_back_new⟩ := hback'
  have hls_A : ∀ ℓ', A_pipe'.containsLoanShr ℓ' = A_pipe.containsLoanShr ℓ' := fun ℓ' => by
    have hnone : (pipe_vals.any (Val.containsLoanShr ℓ')) = Bool.false :=
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h
        have hls := (hpipeV w hw).2.2.2.2.2.1 ℓ'
        rw [hls] at hc; cases hc
    simp [RegionAbs.containsLoanShr, A_pipe', List.any_append, hnone]
  have hlm_nil_pipe : pipe_vals.flatMap activeLoanMutTys = [] := by
    rw [List.flatMap_eq_nil_iff]; intro w hw
    exact (hpipeV w hw).2.2.1
  have hlm_A : regionAbsLoanMutTys A_pipe' = regionAbsLoanMutTys A_pipe := by
    simp [regionAbsLoanMutTys, A_pipe', List.flatMap_append, hlm_nil_pipe]
  have hnl_A : A_pipe'.numLoansMut = A_pipe.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A_pipe', ← regionAbsLoanMutTys_length A_pipe, hlm_A]
  have hnone_l_pipe : pipe_projs.filterMap AbsProj.projLoansSlotData? = [] := by
    rw [List.filterMap_eq_nil_iff]; intro p hp
    rcases hpipe_p_simple p hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hnone_pl_pipe : pipe_projs.filterMap AbsProj.pendingProjLoansSlotData? = [] := by
    rw [List.filterMap_eq_nil_iff]; intro p hp
    rcases hpipe_p_simple p hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hpl_A : A_pipe'.projLoansData = A_pipe.projLoansData := by
    simp [RegionAbs.projLoansData, A_pipe', hpending, List.filterMap_append, List.filterMap_cons,
      hnone_l_pipe, AbsProj.projLoansSlotData?]
  have hppl_A : A_pipe'.pendingProjLoansData = A_pipe.pendingProjLoansData := by
    simp [RegionAbs.pendingProjLoansData, A_pipe', hpending, List.filterMap_append, List.filterMap_cons,
      hnone_pl_pipe, AbsProj.pendingProjLoansSlotData?]
  have hnin_A : A_pipe'.numInSlots = A_pipe.numInSlots := by
    rw [show A_pipe'.numInSlots = A_pipe'.numLoansMutI + A_pipe'.projLoansData.length from RegionAbs.numInSlots_eq A_pipe',
        show A_pipe.numInSlots = A_pipe.numLoansMutI + A_pipe.projLoansData.length from RegionAbs.numInSlots_eq A_pipe,
        show A_pipe'.numLoansMutI = A_pipe'.numLoansMut from rfl, show A_pipe.numLoansMutI = A_pipe.numLoansMut from rfl,
        hnl_A, hpl_A]
  have hallIn_A : A_pipe'.allInSlotData ctx.edgeChildTys = A_pipe.allInSlotData ctx.edgeChildTys := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
    rw [loansMutData_eq_map' A_pipe', loansMutData_eq_map' A_pipe, hlm_A, hpl_A, hppl_A]; rfl
  have hbm_A : regionAbsBorrowMutTys A_pipe' = regionAbsBorrowMutTys A_pipe ++ pipe_vals.flatMap activeBorrowMutTys := by
    simp [regionAbsBorrowMutTys, A_pipe', List.flatMap_append]
  have hbmData_A : A_pipe'.borrowsMutData = A_pipe.borrowsMutData ++ pipe_vals.flatMap Val.activeBorrowsMutData := by
    simp [RegionAbs.borrowsMutData, A_pipe', List.flatMap_append]
  have hpbData_A : A_pipe'.projBorrowsData = (pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData? ++
      pipe_projs.filterMap AbsProj.projBorrowsSlotData? := by
    simp [RegionAbs.projBorrowsData, A_pipe', List.filterMap_append]
  have hpbData_old : A_pipe.projBorrowsData = (pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData? := by
    simp [RegionAbs.projBorrowsData, hpending, List.filterMap_append, List.filterMap_cons, AbsProj.projBorrowsSlotData?]
  have hpshIn_eq : absProjShrInputs (GF := GF) γt S_sym A_pipe'.projs ⊣⊢ absProjShrInputs γt S_sym A_pipe.projs := by
    have hpipe_nil : absProjShrInputs (GF := GF) γt S_sym pipe_projs = iprop(emp) := by
      have : ∀ ps, (∀ p ∈ ps, (∃ σ τ_s, p = .projBorrows σ τ_s R_reg) ∨
          (∃ ℓ_r τ_r, p = .pendingProjBorrows ℓ_r τ_r R_reg)) →
          absProjShrInputs (GF := GF) γt S_sym ps = iprop(emp) := by
        intro ps hps; induction ps with
        | nil => rfl
        | cons p ps ih =>
          rcases hps p (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
            exact ih fun q hq => hps q (.tail _ hq)
      exact this pipe_projs hpipe_p_simple
    calc absProjShrInputs γt S_sym (pre_p ++ suf_p ++ pipe_projs)
        ⊣⊢ absProjShrInputs γt S_sym (pre_p ++ suf_p) ∗ absProjShrInputs γt S_sym pipe_projs :=
          absProjShrInputs_append' _ _
      _ ⊣⊢ absProjShrInputs γt S_sym (pre_p ++ suf_p) := by rw [hpipe_nil]; exact BI.sep_emp
      _ ⊣⊢ absProjShrInputs γt S_sym pre_p ∗ absProjShrInputs γt S_sym suf_p :=
          absProjShrInputs_append' _ _
      _ ⊣⊢ absProjShrInputs γt S_sym A_pipe.projs := by
          rw [hpending, List.append_assoc]
          exact ((BI.sep_congr_right .rfl).trans
            (absProjShrInputs_append' pre_p ([.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)).symm)
  have hppshIn_eq : absPendingProjShrInputs (GF := GF) γt ctx A_pipe'.projs ⊣⊢ absPendingProjShrInputs γt ctx A_pipe.projs := by
    have hpipe_nil : absPendingProjShrInputs (GF := GF) γt ctx pipe_projs = iprop(emp) := by
      have : ∀ ps, (∀ p ∈ ps, (∃ σ τ_s, p = .projBorrows σ τ_s R_reg) ∨
          (∃ ℓ_r τ_r, p = .pendingProjBorrows ℓ_r τ_r R_reg)) →
          absPendingProjShrInputs (GF := GF) γt ctx ps = iprop(emp) := by
        intro ps hps; induction ps with
        | nil => rfl
        | cons p ps ih =>
          rcases hps p (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
            exact ih fun q hq => hps q (.tail _ hq)
      exact this pipe_projs hpipe_p_simple
    calc absPendingProjShrInputs γt ctx (pre_p ++ suf_p ++ pipe_projs)
        ⊣⊢ absPendingProjShrInputs γt ctx (pre_p ++ suf_p) ∗ absPendingProjShrInputs γt ctx pipe_projs :=
          absPendingProjShrInputs_append' _ _
      _ ⊣⊢ absPendingProjShrInputs γt ctx (pre_p ++ suf_p) := by rw [hpipe_nil]; exact BI.sep_emp
      _ ⊣⊢ absPendingProjShrInputs γt ctx pre_p ∗ absPendingProjShrInputs γt ctx suf_p :=
          absPendingProjShrInputs_append' _ _
      _ ⊣⊢ absPendingProjShrInputs γt ctx A_pipe.projs := by
          rw [hpending, List.append_assoc]
          exact ((BI.sep_congr_right .rfl).trans
            (absPendingProjShrInputs_append' pre_p ([.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)).symm)
  have hpshOut_split : (absProjShrOutputs (GF := GF) γt S_sym A_pipe.projs ∗ absProjShrOutputs γt S_sym pipe_projs) ⊢
      absProjShrOutputs γt S_sym A_pipe'.projs := by
    have h1 : absProjShrOutputs (GF := GF) γt S_sym A_pipe.projs ⊢ absProjShrOutputs γt S_sym (pre_p ++ suf_p) := by
      rw [hpending, List.append_assoc]
      iintro H
      icases (absProjShrOutputs_append pre_p _).mp $$ H with ⟨H1, H2⟩
      icases (absProjShrOutputs_append [.pendingProjBorrows ℓ τ_in R_reg] suf_p).mp $$ H2 with ⟨_, H3⟩
      iapply (absProjShrOutputs_append pre_p suf_p).mpr; iframe H1 H3
    iintro ⟨Ha, Hp⟩
    iapply (absProjShrOutputs_append (pre_p ++ suf_p) pipe_projs).mpr
    isplitl [Ha]; · iapply h1; iexact Ha
    · iexact Hp
  have hppshOut_split : absPendingProjShrOutputs (GF := GF) γt M ctx A_pipe.projs ⊢
      absPendingProjShrOutputs γt M ctx A_pipe'.projs := by
    rw [hpending, List.append_assoc]
    iintro H
    icases (absPendingProjShrOutputs_append' pre_p _).mp $$ H with ⟨H1, H2⟩
    icases (absPendingProjShrOutputs_append' [.pendingProjBorrows ℓ τ_in R_reg] suf_p).mp $$ H2 with ⟨_, H3⟩
    iapply (absPendingProjShrOutputs_append' (pre_p ++ suf_p) pipe_projs).mpr
    isplitl [H1 H3]
    · iapply (absPendingProjShrOutputs_append' pre_p suf_p).mpr; iframe H1 H3
    · iapply (absPendingProjShrOutputs_pipeProjs_emp hpipe_p_refMut); ipureintro; trivial
  iintro HA
  irevert HA; dsimp only [OwnAbsEntryNested]
  have hisStatic_pipe : A_pipe'.isStatic = A_pipe.isStatic := rfl
  rw [hisStatic_pipe]
  by_cases hs_pipe : A_pipe.isStatic = Bool.true
  · simp only [hs_pipe, ↓reduceIte]
    iintro ⟨_, %_, _, _, _, %hwf, _⟩
    have hp := ((RegionAbs.staticWFExt_iff A_pipe).mp hwf).1
    rw [hpending] at hp; simp at hp
  have hns_pipe : A_pipe.isStatic = Bool.false := Bool.eq_false_iff.mpr hs_pipe
  simp only [hns_pipe, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hv_back, %hq_req, %happlied_no, %hexIn_mem⟩, Hraw, Hpsh_own, Hpmh_own, Hres_own, Hinterp⟩
  rw [hv_back_old] at hv_back; cases hv_back
  irevert Hinterp; dsimp only [InterpAbsNested]; iintro ⟨%hbr_old, Hinterp_both⟩
  isplitl []
  · have hmono : ∀ ℓ_s p ℓ', NestedShrTriple A_pipe'.vals ℓ_s p ℓ' →
        NestedShrTriple A_pipe.vals ℓ_s p ℓ' := fun ℓ_s p ℓ' ⟨z, hz, hzt⟩ => by
      change z ∈ A_pipe'.vals at hz
      simp only [A_pipe', List.mem_append] at hz
      rcases hz with hz | hz
      · exact ⟨z, hz, hzt⟩
      · rcases (hpipeV z hz).1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> cases hzt
    iapply (TriplesAddrAgree.mono hmono) $$ Hag
  iexists _, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro
    refine ⟨hv_back_new, fun ℓ' h => by rw [hls_A]; exact hq_req ℓ' h, happlied_no, fun p hp => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hexIn_mem p hp
    · exact hwaitsPipe
  iframe Hraw Hpsh_own Hpmh_own Hres_own
  dsimp only [InterpAbsNested]
  isplitl []
  · ipureintro; intro ℓ'
    have h1 := hbr_old ℓ'
    have h2 := splitPendingValMatch_fb_isSome hm ℓ'
    dsimp only [RegionAbs.containsTopBorrowShrRes, A_pipe']
    rw [List.any_append]
    change (FracMap.add f_out f_bor ℓ').isSome =
      (A_pipe.containsTopBorrowShrRes ℓ' || (splitPendingByTy R_reg v_gb τ_in).2.1.any (Val.containsTopBorrowShrRes ℓ'))
    rw [← h1, ← h2, FracMap.add_apply]
    cases f_out ℓ' <;> cases f_bor ℓ' <;> simp [optQpAdd]
  isplit
  · iintro %hpure %ls_in %hls_in Hbag Hraw_in Hpsh_in Hpsi Hpp_sh Hch_sh HexShr_in
    have hnp_split := Bool.or_eq_false_iff.mp hpure.2
    have hA_np : A_pipe.noPureShr = Bool.false := hnp_split.1
    have hno_shr : noShrPipeSymB R_reg v_gb = Bool.true := by simpa using hnp_split.2
    have hf_bor_emp : f_bor = FracMap.empty := splitPendingValMatch_fb_eq_empty_of_noShrPipeSymB hm hno_shr
    have hpure_old : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A_pipe.noPureShr = Bool.false :=
      ⟨hpure.1, hA_np⟩
    icases (extraShrEval_append extraShrIn_pipe [(absId, iprop(emp))]).mp $$ HexShr_in with ⟨HexShr_old, _⟩
    icases BI.and_elim_l $$ Hinterp_both with Hsh_fn
    ihave Hsh_res := Hsh_fn $$ %hpure_old %ls_in %hls_in Hbag Hraw_in Hpsh_in [Hpsi] [Hpp_sh] [Hch_sh] HexShr_old
    · iapply hpshIn_eq.1; iexact Hpsi
    · iapply hppshIn_eq.1; iexact Hpp_sh
    · iexact Hch_sh
    imod Hsh_res with ⟨%ls_out, %hls_out, Hbag_out, Hps_out, Hpp_out, Hch_so, HexShr_out⟩
    imodintro; iexists ls_out
    rw [hf_bor_emp, FracMap.add_empty]
    isplitl []; · ipureintro; exact hls_out
    iframe Hbag_out Hch_so HexShr_out
    isplitl [Hps_out]
    · iapply hpshOut_split
      isplitl [Hps_out]; · iexact Hps_out
      · iapply (absProjShrOutputs_pipeProjs_emp_of_noShrPipeSymB hsplit hno_shr hm); ipureintro; trivial
    · iapply hppshOut_split; iexact Hpp_out
  · icases BI.and_elim_r $$ Hinterp_both with Hinterp_fn
    iintro %allIns %nestedIns %Φ_p %Ψ %ls_in ⟨%hallIn_len, %hls_in⟩ Hwp_new Hinputs Hpmut Hpending_in Hchild_in
      Hch_sh Hpm Hres_in HexIn_eval HexShr_in Hbag Hraw_in Hpsh Hpsi
    icases (extraInsEval_append ctx A_pipe.absId extraIn_pipe [(absId, P)] _).mp $$ HexIn_eval with ⟨HexIn_old, HP⟩
    icases (extraShrEval_append extraShrIn_pipe [(absId, iprop(emp))]).mp $$ HexShr_in with ⟨HexShr_old, _⟩
    irevert HP; dsimp only [extraInsEval, List.foldr_cons, List.foldr_nil, P]
    iintro ⟨⟨%v_full, %houter_m, #Hfrags, %dv_loan, HresLoan⟩, _⟩
    irevert Hwp_new
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
    iintro Hwp_new
    let Ψ_pipe : List DataVal → IProp GF := fun pipeOutVals =>
      LeanDev.ITree.Iris.wpMWithFail (E := Eff) M Φ_p
        (LeanDev.ITree.ITree.ret (E := LeanDev.ITree.BaseE ⊕ₑ Eff)
          (A_pipe'.allOutSlotData.map (lookupSlotDataVal
            (pipeResolvedOutTable R_reg
              (match giveBackDataTy? R_reg τ_in with
               | some dty => lookupSlotDataVal (A_pipe.allOutSlotData.zip pipeOutVals) (.pending ℓ R_reg, dty)
               | none => .lit .unit) v_gb τ_in ++ A_pipe.allOutSlotData.zip pipeOutVals)) ++
            pipeOutVals.drop A_pipe.allOutSlotData.length)) Ψ
    have hallIn_len' : allIns.length = (A_pipe.allInSlotData ctx.edgeChildTys).length := by rw [← hallIn_A]; exact hallIn_len
    have hpmut_eq : absProjMutInputs (GF := GF) γt S_sym A_pipe'.projs
          ((allIns.drop A_pipe'.numLoansMut).take A_pipe'.projLoansData.length) ⊣⊢
        absProjMutInputs γt S_sym A_pipe.projs
          ((allIns.drop A_pipe.numLoansMut).take A_pipe.projLoansData.length) := by
      rw [hnl_A, hpl_A]
      have hlen_l : ((allIns.drop A_pipe.numLoansMut).take A_pipe.projLoansData.length).length =
          (pre_p.filterMap AbsProj.projLoansSlotData?).length + (suf_p.filterMap AbsProj.projLoansSlotData?).length := by
        have h1 : A_pipe.projLoansData.length ≤ (allIns.drop A_pipe.numLoansMut).length := by
          rw [List.length_drop, hallIn_len', RegionAbs.allInSlotData, List.length_append, List.length_append,
            RegionAbs.inSlotData_length]
          rw [show A_pipe.numLoansMutI = A_pipe.numLoansMut from rfl]
          omega
        rw [List.length_take_of_le h1]
        simp [RegionAbs.projLoansData, hpending, List.filterMap_cons, List.filterMap_append, AbsProj.projLoansSlotData?]
      let vs := (allIns.drop A_pipe.numLoansMut).take A_pipe.projLoansData.length
      calc absProjMutInputs γt S_sym (pre_p ++ suf_p ++ pipe_projs) vs
          ⊣⊢ absProjMutInputs γt S_sym (pre_p ++ suf_p) vs ∗ absProjMutInputs γt S_sym pipe_projs [] := by
            conv => lhs; rw [← List.append_nil vs]
            exact absProjMutInputs_append' (ps₀ := pre_p ++ suf_p) (ps₁ := pipe_projs) (hvs₀ := vs) (hvs₁ := [])
              (by rw [hlen_l, List.filterMap_append, List.length_append])
        _ ⊣⊢ absProjMutInputs γt S_sym (pre_p ++ suf_p) vs := by
            have hpipe_e : absProjMutInputs (GF := GF) γt S_sym pipe_projs [] = iprop(emp) := by
              have hgo : ∀ ps, (∀ q ∈ ps, (∃ σ τ_s, q = .projBorrows σ τ_s R_reg) ∨
                  (∃ ℓ_r τ_r, q = .pendingProjBorrows ℓ_r τ_r R_reg)) →
                  absProjMutInputs (GF := GF) γt S_sym ps [] = iprop(emp) := by
                intro ps hps; induction ps with
                | nil => rfl
                | cons q qs ih =>
                  rcases hps q (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                    exact ih (fun r hr => hps r (.tail _ hr))
              exact hgo pipe_projs hpipe_p_simple
            rw [hpipe_e]; exact BI.sep_emp
        _ ⊣⊢ absProjMutInputs γt S_sym pre_p (vs.take (pre_p.filterMap AbsProj.projLoansSlotData?).length) ∗
            absProjMutInputs γt S_sym suf_p (vs.drop (pre_p.filterMap AbsProj.projLoansSlotData?).length) := by
            conv => lhs; rw [← List.take_append_drop (pre_p.filterMap AbsProj.projLoansSlotData?).length vs]
            refine absProjMutInputs_append' (ps₀ := pre_p) (ps₁ := suf_p) (List.length_take_of_le (by rw [hlen_l]; omega))
        _ ⊣⊢ absProjMutInputs γt S_sym A_pipe.projs vs := by
            rw [hpending, List.append_assoc]
            conv => rhs; rw [← List.take_append_drop (pre_p.filterMap AbsProj.projLoansSlotData?).length vs]
            exact ((BI.sep_congr_right .rfl).trans
              (absProjMutInputs_append' (ps₀ := pre_p) (ps₁ := .pendingProjBorrows ℓ τ_in R_reg :: suf_p)
                (List.length_take_of_le (by rw [hlen_l]; omega))).symm)
    have hppin_eq : absPendingProjInputs (GF := GF) γt ctx A_pipe'.projs
          ((allIns.drop A_pipe'.numInSlots).take A_pipe'.pendingProjLoansData.length) ⊣⊢
        absPendingProjInputs γt ctx A_pipe.projs
          ((allIns.drop A_pipe.numInSlots).take A_pipe.pendingProjLoansData.length) := by
      rw [hnin_A, hppl_A]
      have h1 : A_pipe.pendingProjLoansData.length ≤ (allIns.drop A_pipe.numInSlots).length := by
        rw [List.length_drop, hallIn_len', RegionAbs.allInSlotData, List.length_append, List.length_append,
          RegionAbs.inSlotData_length]
        have hns := RegionAbs.numInSlots_eq A_pipe
        dsimp only [RegionAbs.numLoansMut] at hns
        dsimp only [RegionAbs.projLoansData]
        omega
      let vs := (allIns.drop A_pipe.numInSlots).take A_pipe.pendingProjLoansData.length
      have hlen_p : vs.length = (pre_p.filterMap AbsProj.pendingProjLoansSlotData?).length +
          (suf_p.filterMap AbsProj.pendingProjLoansSlotData?).length := by
        rw [List.length_take_of_le h1]
        simp [RegionAbs.pendingProjLoansData, hpending, List.filterMap_cons, List.filterMap_append, AbsProj.pendingProjLoansSlotData?]
      calc absPendingProjInputs γt ctx (pre_p ++ suf_p ++ pipe_projs) vs
          ⊣⊢ absPendingProjInputs γt ctx (pre_p ++ suf_p) vs ∗ absPendingProjInputs γt ctx pipe_projs [] := by
            conv => lhs; rw [← List.append_nil vs]
            exact absPendingProjInputs_append' (ps₀ := pre_p ++ suf_p) (ps₁ := pipe_projs) (hvs₀ := vs) (hvs₁ := [])
              (by rw [hlen_p, List.filterMap_append, List.length_append])
        _ ⊣⊢ absPendingProjInputs γt ctx (pre_p ++ suf_p) vs := by
            have hpipe_e : absPendingProjInputs (GF := GF) γt ctx pipe_projs [] = iprop(emp) := by
              have hgo : ∀ ps, (∀ q ∈ ps, (∃ σ τ_s, q = .projBorrows σ τ_s R_reg) ∨
                  (∃ ℓ_r τ_r, q = .pendingProjBorrows ℓ_r τ_r R_reg)) →
                  absPendingProjInputs (GF := GF) γt ctx ps [] = iprop(emp) := by
                intro ps hps; induction ps with
                | nil => rfl
                | cons q qs ih =>
                  rcases hps q (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                    exact ih (fun r hr => hps r (.tail _ hr))
              exact hgo pipe_projs hpipe_p_simple
            rw [hpipe_e]; exact BI.sep_emp
        _ ⊣⊢ absPendingProjInputs γt ctx pre_p (vs.take (pre_p.filterMap AbsProj.pendingProjLoansSlotData?).length) ∗
            absPendingProjInputs γt ctx suf_p (vs.drop (pre_p.filterMap AbsProj.pendingProjLoansSlotData?).length) := by
            conv => lhs; rw [← List.take_append_drop (pre_p.filterMap AbsProj.pendingProjLoansSlotData?).length vs]
            refine absPendingProjInputs_append' (ps₀ := pre_p) (ps₁ := suf_p) (List.length_take_of_le (by rw [hlen_p]; omega))
        _ ⊣⊢ absPendingProjInputs γt ctx A_pipe.projs vs := by
            rw [hpending, List.append_assoc]
            conv => rhs; rw [← List.take_append_drop (pre_p.filterMap AbsProj.pendingProjLoansSlotData?).length vs]
            exact ((BI.sep_congr_right .rfl).trans
              (absPendingProjInputs_append' (ps₀ := pre_p) (ps₁ := .pendingProjBorrows ℓ τ_in R_reg :: suf_p)
                (List.length_take_of_le (by rw [hlen_p]; omega))).symm)
    ihave Hres_vs := Hinterp_fn $$ %allIns %nestedIns %Φ_p %Ψ_pipe %ls_in %(⟨hallIn_len', hls_in⟩)
      [Hwp_new] [Hinputs] [Hpmut] [Hpending_in] [Hchild_in] Hch_sh Hpm Hres_in [HexIn_old] HexShr_old Hbag Hraw_in Hpsh [Hpsi]
    · dsimp only [Ψ_pipe, LeanDev.ITree.Iris.wpMWithFail]; iexact Hwp_new
    · rw [← hlm_A, ← hnl_A]; iexact Hinputs
    · iapply hpmut_eq.1; iexact Hpmut
    · iapply hppin_eq.1; iexact Hpending_in
    · rw [← hnin_A, ← hppl_A]; iexact Hchild_in
    · rw [hallIn_A]; iexact HexIn_old
    · iapply hpshIn_eq.1; iexact Hpsi
    imod Hres_vs with ⟨%pipeOutVals, %ls_out, ⟨%hout_len, %hls_out⟩,
      HΨ_pipe, Hkp_old, Hpm_old, Hpp_old, Hres_old, Hrem_old, Hch_so, Hbag_out, Hps_old, HexOut_old, HexShr_out⟩
    irevert HΨ_pipe; dsimp only [Ψ_pipe, LeanDev.ITree.Iris.wpMWithFail]
    rw [LeanDev.ITree.Iris.wpWithFail_ret]; iintro HΨ_pipe
    have hle_allOut_old : A_pipe.allOutSlotData.length ≤ pipeOutVals.length := by rw [hout_len]; omega
    let pipeOutCore := pipeOutVals.take A_pipe.allOutSlotData.length
    have hout_len_pipe : pipeOutCore.length = A_pipe.allOutSlotData.length :=
      List.length_take_of_le hle_allOut_old
    let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
    have holdOut_eq : oldOutTable = A_pipe.allOutSlotData.zip pipeOutCore :=
      zip_eq_zip_take_right A_pipe.allOutSlotData pipeOutVals
    let dv_pending := match giveBackDataTy? R_reg τ_in with
      | some dty => lookupSlotDataVal oldOutTable (.pending ℓ R_reg, dty)
      | none => .lit .unit
    let extraOut := pipeResolvedOutTable R_reg dv_pending v_gb τ_in
    let newOutVals := A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
      pipeOutVals.drop A_pipe.allOutSlotData.length
    have hnout_A : A_pipe.numOutSlots = A_pipe.numBorrowsMut + A_pipe.projBorrowsData.length := by
      rw [show A_pipe.numBorrowsMut = A_pipe.numBorrowsMutI from rfl]; exact RegionAbs.numOutSlots_eq A_pipe
    have hallOut_old_len : A_pipe.allOutSlotData.length = A_pipe.numOutSlots + A_pipe.pendingProjBorrowsData.length := by
      rw [RegionAbs.allOutSlotData, List.length_append, RegionAbs.outSlotData_length,
        show A_pipe.numBorrowsMutI = A_pipe.numBorrowsMut from rfl, ← hnout_A]
    have hpp_len : (pipeOutCore.drop A_pipe.numOutSlots).length =
        (pre_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length +
        (if (giveBackDataTy? R_reg τ_in).isSome then 1 else 0) +
        (suf_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length := by
      rw [List.length_drop, hout_len_pipe, hallOut_old_len]
      simp only [RegionAbs.pendingProjBorrowsData, hpending, List.filterMap_append, List.filterMap_cons,
        AbsProj.pendingProjBorrowsSlotData?]
      cases giveBackDataTy? R_reg τ_in <;> simp <;> omega
    let ppVals := pipeOutCore.drop A_pipe.numOutSlots
    let preLen_pp := (pre_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length
    let pp_pre := ppVals.take preLen_pp
    let pp_rest := ppVals.drop preLen_pp
    have hpp_pre_len : pp_pre.length = preLen_pp := List.length_take_of_le (by rw [hpp_len]; omega)
    have hpp_eq_split : pipeOutCore.drop A_pipe.numOutSlots = pp_pre ++ pp_rest := by
      dsimp only [pp_pre, pp_rest, ppVals]; rw [List.take_append_drop]
    irevert Hpp_old
    rw [hpending, List.append_assoc, List.singleton_append, hpp_eq_split]
    iintro Hpp_old
    icases (absPendingProjOutputs_append' (ps₀ := pre_p) (ps₁ := .pendingProjBorrows ℓ τ_in R_reg :: suf_p)
      hpp_pre_len).mp $$ Hpp_old with ⟨Hpp_pre, Hpp_mid_suf⟩
    ihave Hpp_proj_upd : iprop(|={M}=>
        absPendingProjOutputs γt M ctx (appliedTable ++ (A_pipe.allInSlotData ctx.edgeChildTys).zip allIns) suf_p
          (match giveBackDataTy? R_reg τ_in with | some _ => pp_rest.drop 1 | none => pp_rest) ∗
        ProjResShr γt R_reg shr_full τ_in v_full ∗ projResOpt γt R_reg v_full τ_in dv_pending) $$ [Hpp_mid_suf HresLoan]
    · cases hg : giveBackDataTy? R_reg τ_in with
      | none =>
        irevert Hpp_mid_suf
        dsimp only [absPendingProjOutputs]
        rw [hg]
        iintro ⟨Hatom_sh, Hpp_suf⟩
        irevert Hatom_sh; dsimp only [pendingProjBorrowShrAtom]; iintro Hatom_sh
        ihave Hsh_res_m := Hatom_sh $$ %v_full %shr_full %dv_loan HresLoan
        imod Hsh_res_m with Hsh_full
        imodintro
        isplitl [Hpp_suf]; · iexact Hpp_suf
        isplitl [Hsh_full]; · iexact Hsh_full
        · dsimp only [projResOpt, dv_pending]; rw [hg]; ipureintro; trivial
      | some dty =>
        have hpp_rest_nonempty : 0 < pp_rest.length := by
          dsimp only [pp_rest, preLen_pp]; rw [List.length_drop, hpp_len, hg]; simp; omega
        obtain ⟨dv_hd, pp_tl, hpp_rest_eq⟩ : ∃ hd tl, pp_rest = hd :: tl :=
          List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpp_rest_nonempty)
        have hdv_eq : dv_pending = dv_hd := by
          dsimp only [dv_pending]; rw [hg]; dsimp only
          have hidx_pp : A_pipe.numOutSlots + preLen_pp < A_pipe.allOutSlotData.length := by
            rw [hallOut_old_len]; simp [RegionAbs.pendingProjBorrowsData, hpending, List.filterMap_append,
              AbsProj.pendingProjBorrowsSlotData?, hg, preLen_pp]
          have hslot_pp : A_pipe.allOutSlotData[A_pipe.numOutSlots + preLen_pp] = (.pending ℓ R_reg, dty) := by
            have hpre_eq : (A_pipe.outSlotData ++ pre_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length =
                A_pipe.numOutSlots + preLen_pp := by
              rw [List.length_append, RegionAbs.outSlotData_length, hnout_A]
            have hdata : A_pipe.allOutSlotData =
                (A_pipe.outSlotData ++ pre_p.filterMap AbsProj.pendingProjBorrowsSlotData?) ++
                [(.pending ℓ R_reg, dty)] ++ suf_p.filterMap AbsProj.pendingProjBorrowsSlotData? := by
              simp [RegionAbs.allOutSlotData, RegionAbs.pendingProjBorrowsData, hpending, List.filterMap_append,
                AbsProj.pendingProjBorrowsSlotData?, hg, List.append_assoc]
            simp [← hpre_eq, hdata]
          have hlk := lookupSlotDataVal_zip_get hnd_out hout_len_pipe.symm (A_pipe.numOutSlots + preLen_pp) hidx_pp
          rw [hslot_pp] at hlk
          rw [holdOut_eq, hlk]
          have hget_pp : pp_rest[0] = pipeOutCore[A_pipe.numOutSlots + preLen_pp]'(hout_len_pipe.symm ▸ hidx_pp) := by
            simp [pp_rest, ppVals]
          simp only [hpp_rest_eq, List.getElem_cons_zero] at hget_pp; exact hget_pp.symm
        irevert Hpp_mid_suf
        rw [hpp_rest_eq]
        dsimp only [absPendingProjOutputs]
        rw [hg]
        iintro ⟨Hatom_mut, Hpp_suf⟩
        irevert Hatom_mut; dsimp only [pendingProjBorrowAtom]; iintro Hatom_mut
        ihave Hsh_res_m : iprop(|={M}=>
            ProjResShr γt R_reg shr_full τ_in v_full ∗
            ProjResMut γt R_reg τ_in v_full dv_hd) $$ [Hatom_mut HresLoan]
        · iapply Hatom_mut $$ %v_full %shr_full
          iapply ((universalNestedCtxWF_splitLoanCtx hctxWF).hresLoan_indep ℓ v_full shr_full dv_loan); iexact HresLoan
        imod Hsh_res_m with ⟨Hsh_full, Hmut_full⟩
        imodintro
        rw [List.drop_succ_cons, List.drop_zero]
        isplitl [Hpp_suf]; · iexact Hpp_suf
        isplitl [Hsh_full]; · iexact Hsh_full
        · dsimp only [projResOpt]; rw [hg, hdv_eq]; iexact Hmut_full
    imod Hpp_proj_upd with ⟨Hpp_suf, Hproj_res⟩
    icases Hproj_res with ⟨Hsh_full, Hopt_full⟩
    ihave Hpipe_out := wand2_to_sep (projRes_to_pipeOutputs (ctx := ctx) hsplit hm houter_m
      huniq_b_gb huniq_s_gb huniq_l_gb)
    ihave Hpipe_sep : (ProjResShr γt R_reg shr_full τ_in v_full ∗ projResOpt γt R_reg v_full τ_in dv_pending) $$ [Hsh_full Hopt_full]
    · iframe Hsh_full Hopt_full
    icases Hpipe_out $$ Hpipe_sep with ⟨Hbm_pipe, Hpm_pipe, Hps_pipe, Hnl_pipe, ⟨%ls_bor, ⟨%hnd_bor, %hcov_bor⟩, Hbag_bor⟩⟩
    ihave Hpp_pipe : absPendingProjOutputs (GF := GF) γt M ctx
        (appliedTable ++ (A_pipe.allInSlotData ctx.edgeChildTys).zip allIns) pipe_projs
        ((pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal extraOut)) $$ [Hnl_pipe]
    · iapply (outerNestedLoanPipeOutputs_to_absPendingProjOutputs hsplit houter_m hsub_keys) $$ Hfrags Hnl_pipe
    have hdisj_extra_old : ∀ q ∈ extraOut,
        ∀ a ∈ (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          A_pipe.projBorrowsData ++ (pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?),
        q.1.1 ≠ a.1 := by
      intro q hq a ha he
      have ha_cases : (∃ ℓ_b dty, a = (.loan ℓ_b, dty) ∧ (ℓ_b, dty) ∈ A_pipe.borrowsMutData) ∨
          (∃ σ R', a.1 = .symProj σ R' ∧ a ∈ A_pipe.projBorrowsData) ∨
          (∃ ℓ' τ' R', a.1 = .pending ℓ' R' ∧ AbsProj.pendingProjBorrows ℓ' τ' R' ∈ pre_p ++ suf_p) := by
        rcases List.mem_append.mp ha with ha1 | ha_pend
        · rcases List.mem_append.mp ha1 with ha_bm | ha_pb
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha_bm; exact .inl ⟨p.1, p.2, rfl, hp⟩
          · obtain ⟨p, _, hp_eq⟩ := List.mem_filterMap.mp ha_pb
            cases p with
            | projBorrows σ τ' R' =>
              simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hp_eq
              obtain ⟨dty, _, rfl⟩ := hp_eq
              exact .inr (.inl ⟨σ, R', rfl, ha_pb⟩)
            | _ => simp [AbsProj.projBorrowsSlotData?] at hp_eq
        · obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_filterMap.mp ha_pend
          cases p with
          | pendingProjBorrows ℓ' τ' R' =>
            simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hp_eq
            obtain ⟨dty, _, rfl⟩ := hp_eq
            exact .inr (.inr ⟨ℓ', τ', R', rfl, hp_mem⟩)
          | _ => simp [AbsProj.pendingProjBorrowsSlotData?] at hp_eq
      rcases pipeResolvedOutTable_keys_props hsplit q hq with
          ⟨ℓ_b, _, hq1, hc_gb⟩ | ⟨σ, _, _, hq1, hp_mem⟩ | ⟨ℓ_r, ρ', τ', hq1, _, hp_mem⟩
      · have hℓ_b : q.1.1 = .loan ℓ_b := congrArg Prod.fst hq1
        rcases ha_cases with ⟨ℓ', _, rfl, hbm_a⟩ | ⟨σ', R', hka, _⟩ | ⟨ℓ', τ', R', hka, _⟩
        · cases (hℓ_b.symm.trans he)
          have h1 := countBorrowMut_pos_of_mem_borrowsMutData hbm_a
          have := huniq_b_disj ℓ_b; omega
        · cases (hℓ_b.symm.trans (he.trans hka))
        · cases (hℓ_b.symm.trans (he.trans hka))
      · have hσ : q.1.1 = .symProj σ R_reg := congrArg Prod.fst hq1
        rcases ha_cases with ⟨ℓ', _, rfl, _⟩ | ⟨σ', R', hka, hpb_a⟩ | ⟨ℓ', τ', R', hka, _⟩
        · cases (hσ.symm.trans he)
        · have heq : SlotKey.symProj σ R_reg = SlotKey.symProj σ' R' := hσ.symm.trans (he.trans hka)
          cases heq
          exact hnoDupPipeProj σ _ R_reg hp_mem (List.mem_map.mpr ⟨a, hpb_a, hka⟩)
        · cases (hσ.symm.trans (he.trans hka))
      · have hℓ_r : q.1.1 = .pending ℓ_r R_reg := congrArg Prod.fst hq1
        rcases ha_cases with ⟨ℓ', _, rfl, _⟩ | ⟨σ', R', hka, _⟩ | ⟨ℓ', τ_a, R_a, hka, hmem_p⟩
        · cases (hℓ_r.symm.trans he)
        · cases (hℓ_r.symm.trans (he.trans hka))
        · have heq : SlotKey.pending ℓ_r R_reg = SlotKey.pending ℓ' R_a := hℓ_r.symm.trans (he.trans hka)
          cases heq
          exact hnoOtherPend_pipe (.pendingProjBorrows ℓ_r τ_a R_reg) hmem_p
            ⟨rfl, ℓ_r, .refMut ρ' τ', R_reg, hp_mem, by simp [AbsProj.containsLoan]⟩
    have hdisj_old_new : ∀ q ∈ oldOutTable,
        ∀ a ∈ ((pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          (pipe_projs.filterMap AbsProj.projBorrowsSlotData? ++
           pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?)),
        q.1.1 ≠ a.1 := by
      intro q hq a ha he
      have hqa : q.1 ∈ A_pipe.allOutSlotData := (List.of_mem_zip hq).1
      rcases List.mem_append.mp ha with ha1 | ha_proj
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha1
        rw [List.mem_flatMap] at hp; obtain ⟨w, hw, hwm⟩ := hp
        have hc_gb := pipeVals_borrows_count_pos' hsplit hw p.1 p.2 hwm
        rcases mem_allOutSlotData_cases hqa with ⟨ℓ', hka, hbm_a⟩ | ⟨σ', R', hka, _⟩ | ⟨ℓ', R', hka, _⟩
        · cases (he.symm.trans hka)
          have h1 := countBorrowMut_pos_of_mem_borrowsMutData hbm_a
          have := huniq_b_disj p.1; omega
        · cases (he.symm.trans hka)
        · cases (he.symm.trans hka)
      · rcases List.mem_append.mp ha_proj with ha2 | ha3
        · rw [List.mem_filterMap] at ha2; obtain ⟨r, hr, hrq⟩ := ha2
          rcases hpipe_p_simple r hr with ⟨σ, τ_s, rfl⟩ | ⟨ℓ_r, τ_r, rfl⟩
          · simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hrq
            obtain ⟨dty_r, _, rfl⟩ := hrq
            rcases mem_allOutSlotData_cases hqa with ⟨ℓ', hka, _⟩ | ⟨σ', R', hka, hpb_a⟩ | ⟨ℓ', R', hka, _⟩
            · cases (he.symm.trans hka)
            · cases (he.symm.trans hka)
              exact hnoDupPipeProj σ τ_s R_reg hr (List.mem_map.mpr ⟨q.1, hpb_a, hka⟩)
            · cases (he.symm.trans hka)
          · simp [AbsProj.projBorrowsSlotData?] at hrq
        · rw [List.mem_filterMap] at ha3; obtain ⟨r, hr, hrq⟩ := ha3
          rcases hpipeP r hr with ⟨σ, τ_s, rfl, _⟩ | ⟨ℓ_r, τ_r, rfl, hsp_r⟩
          · simp [AbsProj.pendingProjBorrowsSlotData?] at hrq
          · obtain ⟨_, _, _, _, hcnt_r, _⟩ := hsp_r hsplit
            simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hrq
            obtain ⟨dty_r, _, rfl⟩ := hrq
            rcases mem_allOutSlotData_cases hqa with ⟨ℓ', hka, _⟩ | ⟨σ', R', hka, _⟩ | ⟨ℓ', R', hka, hpend_a⟩
            · cases (he.symm.trans hka)
            · cases (he.symm.trans hka)
            · cases (he.symm.trans hka)
              dsimp only [RegionAbs.pendingProjBorrowsData] at hpend_a
              obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_filterMap.mp hpend_a
              cases p with
              | pendingProjBorrows ℓ_a τ_a R_a =>
                simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hp_eq
                obtain ⟨_, _, hEq_k⟩ := hp_eq
                have hℓa : ℓ_a = ℓ_r := (SlotKey.pending.inj ((Prod.mk.inj hEq_k).1.trans he)).1
                rw [hℓa, hpending] at hp_mem
                simp only [List.mem_append, List.mem_singleton] at hp_mem
                rcases hp_mem with (hp_pre | heq_p) | hp_suf
                · exact hnoOtherPend_pipe (.pendingProjBorrows ℓ_r τ_a R_a) (List.mem_append_left _ hp_pre)
                    ⟨rfl, ℓ_r, τ_r, R_reg, hr, by simp [AbsProj.containsLoan]⟩
                · obtain ⟨rfl, _, _⟩ := AbsProj.pendingProjBorrows.inj heq_p
                  have hcnt_pos : ∀ (u : Val) (ℓ' : Loan), u.containsLoanMut ℓ' = Bool.true → 1 ≤ u.countLoanMut ℓ' := by
                    intro u ℓ' hu; induction u with
                    | loanMut ℓ'' _ => simp only [Val.containsLoanMut, beq_iff_eq] at hu; subst hu; simp [Val.countLoanMut]
                    | pair a b iha ihb =>
                      simp only [Val.containsLoanMut, Bool.or_eq_true] at hu
                      simp only [Val.countLoanMut]
                      rcases hu with ha | hb
                      · have := iha ha; omega
                      · have := ihb hb; omega
                    | left w _ ih | right w _ ih | borrowMut _ w ih | loanShr _ w ih =>
                      simp only [Val.containsLoanMut] at hu; exact ih hu
                    | _ => simp [Val.containsLoanMut] at hu
                  have hc := hcnt_pos v_gb _ hcnt_r; omega
                · exact hnoOtherPend_pipe (.pendingProjBorrows ℓ_r τ_a R_a) (List.mem_append_right _ hp_suf)
                    ⟨rfl, ℓ_r, τ_r, R_reg, hr, by simp [AbsProj.containsLoan]⟩
              | _ => simp [AbsProj.pendingProjBorrowsSlotData?] at hp_eq
    have hlookup_old : ∀ {slots : List (SlotKey × DataTy)},
        (∀ a ∈ slots, a ∈ (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          A_pipe.projBorrowsData ++ (pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?)) →
        slots.map (lookupSlotDataVal (extraOut ++ oldOutTable)) = slots.map (lookupSlotDataVal oldOutTable) := by
      intro slots hs; apply List.map_congr_left; intro a ha
      exact lookupSlotDataVal_append_left_of_not_mem fun q hq => hdisj_extra_old q hq a (hs a ha)
    have hlookup_new : ∀ {slots : List (SlotKey × DataTy)},
        (∀ a ∈ slots, a ∈ ((pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          (pipe_projs.filterMap AbsProj.projBorrowsSlotData? ++
           pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?))) →
        slots.map (lookupSlotDataVal (extraOut ++ oldOutTable)) = slots.map (lookupSlotDataVal extraOut) := by
      intro slots hs; apply List.map_congr_left; intro a ha
      exact lookupSlotDataVal_append_eq_left_of_not_mem_right fun q hq => hdisj_old_new q hq a (hs a ha)
    have hmap_old_eq : A_pipe.allOutSlotData.map (lookupSlotDataVal oldOutTable) = pipeOutCore := by
      rw [holdOut_eq]
      apply List.ext_getElem (by simp [hout_len_pipe])
      intro i hi₁ _
      rw [List.getElem_map, lookupSlotDataVal_zip_get hnd_out hout_len_pipe.symm i (by simpa using hi₁)]
    have hbm_old_vals : (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map
        (lookupSlotDataVal oldOutTable) = pipeOutCore.take A_pipe.numBorrowsMut := by
      have hsub : A_pipe.allOutSlotData = A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          (A_pipe.projBorrowsData ++ A_pipe.pendingProjBorrowsData) := by
        simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, List.append_assoc]
      have hlen_bm : (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).length = A_pipe.numBorrowsMut := by
        simp [RegionAbs.borrowsMutData, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI,
          List.length_map, List.length_flatMap]
      have := hmap_old_eq; rw [hsub, List.map_append] at this
      have hle_bm : A_pipe.numBorrowsMut ≤ pipeOutCore.length := by
        rw [hout_len_pipe, hallOut_old_len, hnout_A]; omega
      rw [← List.take_append_drop A_pipe.numBorrowsMut pipeOutCore] at this
      exact (List.append_inj this (by rw [List.length_map, hlen_bm, List.length_take_of_le hle_bm])).1
    have hbm_pipe_take : pipeOutVals.take A_pipe.numBorrowsMut = pipeOutCore.take A_pipe.numBorrowsMut := by
      dsimp only [pipeOutCore]
      rw [List.take_take, Nat.min_eq_left (by rw [hallOut_old_len, hnout_A]; omega)]
    have hpb_old_vals : ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal oldOutTable) =
        (pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length := by
      have hsub : A_pipe.allOutSlotData = A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          A_pipe.projBorrowsData ++ A_pipe.pendingProjBorrowsData := by
        simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData]
      have hlen_bm : (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).length = A_pipe.numBorrowsMut := by
        simp [RegionAbs.borrowsMutData, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI,
          List.length_map, List.length_flatMap]
      have h1 := hmap_old_eq; rw [hsub, List.map_append, List.map_append] at h1
      rw [← hpbData_old]
      have hle_bm : A_pipe.numBorrowsMut ≤ pipeOutCore.length := by
        rw [hout_len_pipe, hallOut_old_len, hnout_A]; omega
      have hle_pb : A_pipe.projBorrowsData.length ≤ (pipeOutCore.drop A_pipe.numBorrowsMut).length := by
        rw [List.length_drop, hout_len_pipe, hallOut_old_len, hnout_A]; omega
      have h1_assoc : (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal oldOutTable) ++
          (A_pipe.projBorrowsData.map (lookupSlotDataVal oldOutTable) ++
            A_pipe.pendingProjBorrowsData.map (lookupSlotDataVal oldOutTable)) =
          pipeOutCore.take A_pipe.numBorrowsMut ++ pipeOutCore.drop A_pipe.numBorrowsMut := by
        simpa [List.append_assoc] using h1.trans (List.take_append_drop A_pipe.numBorrowsMut pipeOutCore).symm
      have ha1 := (List.append_inj h1_assoc (by rw [List.length_map, hlen_bm, List.length_take_of_le hle_bm])).2
      rw [← List.take_append_drop A_pipe.projBorrowsData.length (pipeOutCore.drop A_pipe.numBorrowsMut)] at ha1
      exact (List.append_inj ha1 (by rw [List.length_map, List.length_take_of_le hle_pb])).1
    have hpend_old_vals : ((pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal oldOutTable) =
        pp_pre ++ (match giveBackDataTy? R_reg τ_in with | some _ => pp_rest.drop 1 | none => pp_rest) := by
      have hsub : A_pipe.allOutSlotData = A_pipe.outSlotData ++
          (pre_p.filterMap AbsProj.pendingProjBorrowsSlotData? ++
            ([.pendingProjBorrows ℓ τ_in R_reg].filterMap AbsProj.pendingProjBorrowsSlotData? ++
              suf_p.filterMap AbsProj.pendingProjBorrowsSlotData?)) := by
        simp [RegionAbs.allOutSlotData, RegionAbs.pendingProjBorrowsData, hpending, List.filterMap_cons,
          List.filterMap_append, List.append_assoc, AbsProj.pendingProjBorrowsSlotData?]
        cases Option.map (fun dty => (SlotKey.pending ℓ R_reg, dty)) (giveBackDataTy? R_reg τ_in) <;> rfl
      have h1 := hmap_old_eq; rw [hsub] at h1
      have hlen_out : A_pipe.outSlotData.length = A_pipe.numOutSlots := by
        rw [RegionAbs.outSlotData_length]; exact hnout_A.symm
      have hle_out : A_pipe.numOutSlots ≤ pipeOutCore.length := by rw [hout_len_pipe, hallOut_old_len]; omega
      have hdrop_pp : pipeOutCore.drop A_pipe.numOutSlots = ppVals := rfl
      rw [← List.take_append_drop A_pipe.numOutSlots pipeOutCore, hdrop_pp, List.map_append] at h1
      have ha1 := (List.append_inj h1 (by rw [List.length_map, hlen_out, List.length_take_of_le hle_out])).2
      rw [← List.take_append_drop preLen_pp ppVals, List.map_append, List.map_append] at ha1
      have ha2 := List.append_inj ha1 (by
        rw [List.length_map, List.length_take_of_le (by dsimp only [preLen_pp]; rw [hpp_len]; omega)])
      rw [List.filterMap_append, List.map_append, ha2.1]
      congr 1
      cases hg : giveBackDataTy? R_reg τ_in with
      | none => simp [AbsProj.pendingProjBorrowsSlotData?, hg] at ha2 ⊢; exact ha2.2
      | some dty =>
        have hhd : ∃ dv_hd pp_tl, pp_rest = dv_hd :: pp_tl := by
          have hlen_pos : 0 < pp_rest.length := by
            dsimp only [pp_rest, preLen_pp]; rw [List.length_drop, hpp_len, hg]; simp; omega
          exact List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen_pos)
        obtain ⟨dv_hd, pp_tl, hpp_eq⟩ := hhd
        simp [AbsProj.pendingProjBorrowsSlotData?, hg] at ha2 ⊢
        have ha2r : lookupSlotDataVal oldOutTable (.pending ℓ R_reg, dty) ::
            (suf_p.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal oldOutTable) = dv_hd :: pp_tl :=
          ha2.2.trans hpp_eq
        exact (List.cons.inj ha2r).2.trans (by simp [hpp_eq])
    have hnb_A' : A_pipe'.numBorrowsMut = A_pipe.numBorrowsMut + (pipe_vals.flatMap activeBorrowMutTys).length := by
      rw [← regionAbsBorrowMutTys_length A_pipe', ← regionAbsBorrowMutTys_length A_pipe, hbm_A, List.length_append]
    have hnout_A' : A_pipe'.numOutSlots = A_pipe'.numBorrowsMut + A_pipe'.projBorrowsData.length := by
      rw [show A_pipe'.numBorrowsMut = A_pipe'.numBorrowsMutI from rfl]; exact RegionAbs.numOutSlots_eq A_pipe'
    have hallOut_A'_eq : A_pipe'.allOutSlotData =
        (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          (pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))) ++
        ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData? ++ pipe_projs.filterMap AbsProj.projBorrowsSlotData?) ++
        ((pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData? ++
          pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?) := by
      dsimp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData]
      rw [hbmData_A, List.map_append, hpbData_A]
      simp [RegionAbs.pendingProjBorrowsData, A_pipe', List.filterMap_append]
    have hnewOut_len : newOutVals.length = A_pipe'.allOutSlotData.length + (ctx.childTys A_pipe'.absId).length := by
      rw [List.length_append, List.length_map, List.length_drop, hout_len]; dsimp only [A_pipe']; omega
    have hnewOut_split :
        (newOutVals.take A_pipe'.allOutSlotData.length).take A_pipe'.numBorrowsMut =
          pipeOutCore.take A_pipe.numBorrowsMut ++
          ((pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal extraOut) ∧
        ((newOutVals.take A_pipe'.allOutSlotData.length).take A_pipe'.numOutSlots).drop A_pipe'.numBorrowsMut =
          (pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length ++
          (pipe_projs.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal extraOut) ∧
        (newOutVals.take A_pipe'.allOutSlotData.length).drop A_pipe'.numOutSlots =
          (pp_pre ++ (match giveBackDataTy? R_reg τ_in with | some _ => pp_rest.drop 1 | none => pp_rest)) ++
          (pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal extraOut) := by
      have hlen_take_all : newOutVals.take A_pipe'.allOutSlotData.length =
          A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) :=
        List.take_left' (by simp)
      have hbm_new_len : (pipe_vals.flatMap Val.activeBorrowsMutData).length = (pipe_vals.flatMap activeBorrowMutTys).length := by
        simp only [List.length_flatMap]; congr 1; apply List.map_congr_left; intro w hw
        exact ((hpipeV w hw).2.2.2.2.2.2.2.2).symm
      have hnew_expand : A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) =
          (((A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal oldOutTable)) ++
            ((pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal extraOut)) ++
          ((((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal oldOutTable)) ++
            (pipe_projs.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal extraOut)) ++
          ((((pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal oldOutTable)) ++
            (pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal extraOut)) := by
        rw [hallOut_A'_eq, List.map_append, List.map_append, List.map_append, List.map_append, List.map_append]
        congr 1
        · congr 1
          · congr 1
            · exact hlookup_old fun a ha => by simp [ha]
            · exact hlookup_new fun a ha => by simp [ha]
          · congr 1
            · exact hlookup_old fun a ha => by
                simp only [List.mem_append, hpbData_old]; exact .inl (.inr ha)
            · exact hlookup_new fun a ha => by simp [ha]
        · congr 1
          · exact hlookup_old fun a ha => List.mem_append_right _ ha
          · exact hlookup_new fun a ha => by simp [ha]
      rw [hlen_take_all, hnew_expand, hbm_old_vals, hpb_old_vals, hpend_old_vals]
      have hlen1 : (pipeOutCore.take A_pipe.numBorrowsMut ++
          ((pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal extraOut)).length =
          A_pipe'.numBorrowsMut := by
        rw [List.length_append, List.length_take_of_le (by rw [hout_len_pipe, hallOut_old_len, hnout_A]; omega),
          List.length_map, List.length_map, hbm_new_len, hnb_A']
      have hlen2_le : ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).length ≤
          (pipeOutCore.drop A_pipe.numBorrowsMut).length := by
        rw [List.length_drop, hout_len_pipe, hallOut_old_len, hnout_A, ← hpbData_old]; omega
      have hlen2 : ((pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length ++
          (pipe_projs.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal extraOut)).length =
          A_pipe'.projBorrowsData.length := by
        rw [hpbData_A, List.length_append, List.length_append, List.length_map, hpbData_old,
          List.length_take_of_le (hpbData_old ▸ hlen2_le)]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.append_assoc, ← hlen1, List.take_left]
      · rw [hnout_A', ← hlen1, ← hlen2, ← List.length_append, List.take_left, List.drop_left]
      · rw [hnout_A', ← hlen1, ← hlen2, ← List.length_append, List.drop_left]
    have hpend_out_congr : ∀ ps hvs,
        absPendingProjOutputs (GF := GF) γt M ctx (appliedTable ++ (A_pipe'.allInSlotData ctx.edgeChildTys).zip allIns) ps hvs =
        absPendingProjOutputs γt M ctx (appliedTable ++ (A_pipe.allInSlotData ctx.edgeChildTys).zip allIns) ps hvs := by
      intro ps hvs; rw [hallIn_A]
    icases (shrTokBag_merge_splitPending hls_out.1 hnd_bor hls_out.2 hcov_bor) $$ Hbag_out Hbag_bor with
      ⟨%ls_out', %hls_out', Hbag_out'⟩
    imod HΨ_pipe
    imodintro; iexists newOutVals, ls_out'
    isplitl []; · ipureintro; exact ⟨hnewOut_len, hls_out'⟩
    iframe HΨ_pipe Hch_so Hbag_out' HexShr_out
    isplitl [Hkp_old Hbm_pipe]
    · rw [hbm_A, hnewOut_split.1, ← hbm_pipe_take]
      have hnb_le : A_pipe.numBorrowsMut ≤ pipeOutVals.length := by
        rw [hout_len, hallOut_old_len, hnout_A]; omega
      have hlen_bm_old : (regionAbsBorrowMutTys A_pipe).length = (pipeOutVals.take A_pipe.numBorrowsMut).length := by
        rw [List.length_take_of_le hnb_le, regionAbsBorrowMutTys_length A_pipe]
      iapply (absMutBorrowOutputsNested_append hlen_bm_old).2
      isplitl [Hkp_old]
      · iexact Hkp_old
      · iexact Hbm_pipe
    isplitl [Hpm_old Hpm_pipe]
    · rw [hnewOut_split.2.1]
      have hlen_pm_le : A_pipe.projBorrowsData.length ≤ pipeOutCore.length - A_pipe.numBorrowsMut := by
        rw [hout_len_pipe, hallOut_old_len, hnout_A]; omega
      have hlen_pm_old : ((pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length).length =
          ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).length := by
        rw [← hpbData_old, List.length_take_of_le (by rw [List.length_drop]; exact hlen_pm_le)]
      have hdrop_take_pm : (pipeOutCore.take A_pipe.numOutSlots).drop A_pipe.numBorrowsMut =
          (pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length := by
        rw [hnout_A, ← List.take_drop]
      have hpm_old' : absProjMutOutputs (GF := GF) γt S_sym (pre_p ++ .pendingProjBorrows ℓ τ_in R_reg :: suf_p)
            ((pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length) ⊢
          absProjMutOutputs γt S_sym (pre_p ++ suf_p)
            ((pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length) := by
        let vs := (pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length
        let n_pre := (pre_p.filterMap AbsProj.projBorrowsSlotData?).length
        have htake_le : n_pre ≤ vs.length := by rw [hlen_pm_old, List.filterMap_append, List.length_append]; exact Nat.le_add_right _ _
        change absProjMutOutputs γt S_sym (pre_p ++ .pendingProjBorrows ℓ τ_in R_reg :: suf_p) vs ⊢
          absProjMutOutputs γt S_sym (pre_p ++ suf_p) vs
        rw [← List.take_append_drop n_pre vs]
        iintro H
        icases (absProjMutOutputs_append (List.length_take_of_le htake_le)).mp $$ H with ⟨H1, H2⟩
        irevert H2; dsimp only [absProjMutOutputs]; iintro H2
        iapply (absProjMutOutputs_append (List.length_take_of_le htake_le)).mpr
        iframe H1 H2
      have hlen_pm_pre : ((pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length).length =
          ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).length := hlen_pm_old
      iapply (absProjMutOutputs_append hlen_pm_pre).2
      isplitl [Hpm_old]
      · irevert Hpm_old; rw [hdrop_take_pm]; iintro Hpm_old
        iapply hpm_old'; iexact Hpm_old
      · iexact Hpm_pipe
    isplitl [Hpp_pre Hpp_suf Hpp_pipe]
    · rw [hpend_out_congr, hnewOut_split.2.2]
      dsimp only [A_pipe']
      have hlen_pp_out : (pp_pre ++ (match giveBackDataTy? R_reg τ_in with | some _ => pp_rest.drop 1 | none => pp_rest)).length =
          ((pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?).length := by
        have hppVals_len : ppVals.length = (pre_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length +
            (if (giveBackDataTy? R_reg τ_in).isSome then 1 else 0) +
            (suf_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length := hpp_len
        rw [List.length_append, hpp_pre_len, List.filterMap_append, List.length_append]
        dsimp only [pp_rest, preLen_pp]
        cases hg : giveBackDataTy? R_reg τ_in <;> simp [hg, List.length_drop, hppVals_len] <;> omega
      iapply (absPendingProjOutputs_append' hlen_pp_out).2
      isplitl [Hpp_pre Hpp_suf]
      · iapply (absPendingProjOutputs_append' hpp_pre_len).2
        isplitl [Hpp_pre]; · iexact Hpp_pre
        · iexact Hpp_suf
      · iexact Hpp_pipe
    isplitl [Hres_old]
    · rw [← hlm_A, ← hnl_A]; iexact Hres_old
    isplitl [Hrem_old]
    · have hdrop_new : newOutVals.drop A_pipe'.allOutSlotData.length = pipeOutVals.drop A_pipe.allOutSlotData.length :=
        List.drop_left' (by simp)
      rw [hdrop_new]; iexact Hrem_old
    isplitl [Hps_old Hps_pipe]
    · iapply hpshOut_split
      isplitl [Hps_old]
      · irevert Hps_old; rw [← List.singleton_append, ← List.append_assoc, ← hpending]; iintro Hps_old; iexact Hps_old
      · iexact Hps_pipe
    · have hdrop_new : newOutVals.drop A_pipe'.allOutSlotData.length = pipeOutVals.drop A_pipe.allOutSlotData.length :=
        List.drop_left' (by simp)
      rw [hdrop_new]; iexact HexOut_old

/-! ### Chunk 3: `reorg_splitPendingMutBorrow_sound` -/

private theorem OwnAbsListNested.replace_two_abs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut fracsOut' : AbsId → FracMap}
    {extraOutsOf extraInOf extraOutsOf' extraInOf' : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf extraShrOutsOf' extraShrInOf' : AbsId → List (AbsId × IProp GF)}
    {abs : List RegionAbs} {A₁ A₂ A₁' A₂' : RegionAbs}
    (hnd : (abs.map RegionAbs.absId).Nodup) (h₁ : A₁ ∈ abs) (h₂ : A₂ ∈ abs)
    (hne : A₁.absId ≠ A₂.absId) (hid₁ : A₁'.absId = A₁.absId) (hid₂ : A₂'.absId = A₂.absId)
    (hrest_fo : ∀ B ∈ abs, B.absId ≠ A₁.absId → B.absId ≠ A₂.absId →
      fracsOut' B.absId = fracsOut B.absId)
    (hrest_eo : ∀ B ∈ abs, B.absId ≠ A₁.absId → B.absId ≠ A₂.absId →
      extraOutsOf' B.absId = extraOutsOf B.absId)
    (hrest_ei : ∀ B ∈ abs, B.absId ≠ A₁.absId → B.absId ≠ A₂.absId →
      extraInOf' B.absId = extraInOf B.absId)
    (hrest_eso : ∀ B ∈ abs, B.absId ≠ A₁.absId → B.absId ≠ A₂.absId →
      extraShrOutsOf' B.absId = extraShrOutsOf B.absId)
    (hrest_esi : ∀ B ∈ abs, B.absId ≠ A₁.absId → B.absId ≠ A₂.absId →
      extraShrInOf' B.absId = extraShrInOf B.absId) :
    let abs₁ := abs.map (fun B => if B.absId == A₁.absId then A₁' else B)
    let abs₂ := abs₁.map (fun B => if B.absId == A₂.absId then A₂' else B)
    OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A₁.absId) (fracsOut' A₁.absId) A₁'
        (extraOutsOf' A₁.absId) (extraInOf' A₁.absId)
        (extraShrOutsOf' A₁.absId) (extraShrInOf' A₁.absId) -∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A₂.absId) (fracsOut' A₂.absId) A₂'
        (extraOutsOf' A₂.absId) (extraInOf' A₂.absId)
        (extraShrOutsOf' A₂.absId) (extraShrInOf' A₂.absId) -∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut
        ((abs.filter fun B => B.absId != A₁.absId).filter fun B => B.absId != A₂.absId)
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf -∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut' abs₂
        extraOutsOf' extraInOf' extraShrOutsOf' extraShrInOf' := by
  intro abs₁ abs₂
  have hnd₁ : (abs₁.map RegionAbs.absId).Nodup := by
    have hmap : abs₁.map RegionAbs.absId = abs.map RegionAbs.absId := by
      dsimp only [abs₁]; rw [List.map_map]; congr 1; funext B
      dsimp only [Function.comp]
      by_cases hb : B.absId = A₁.absId <;> simp [hb, hid₁]
    rw [hmap]; exact hnd
  have hnd₂ : (abs₂.map RegionAbs.absId).Nodup := by
    have hmap : abs₂.map RegionAbs.absId = abs₁.map RegionAbs.absId := by
      dsimp only [abs₂]; rw [List.map_map]; congr 1; funext B
      dsimp only [Function.comp]
      by_cases hb : B.absId = A₂.absId <;> simp [hb, hid₂]
    rw [hmap]; exact hnd₁
  have hA₁'_mem : A₁' ∈ abs₁ := by
    refine List.mem_map.mpr ⟨A₁, h₁, by simp⟩
  have hA₁'_mem₂ : A₁' ∈ abs₂ := by
    refine List.mem_map.mpr ⟨A₁', hA₁'_mem, by simp [hid₁, beq_false_of_ne hne]⟩
  have hA₂'_mem₂ : A₂' ∈ abs₂ := by
    refine List.mem_map.mpr ⟨A₂, List.mem_map.mpr ⟨A₂, h₂, by simp [beq_false_of_ne hne.symm]⟩, by simp⟩
  have hfilt₂ : (abs₂.filter fun B => B.absId != A₂'.absId).filter (fun B => B.absId != A₁.absId) =
      (abs.filter fun B => B.absId != A₁.absId).filter fun B => B.absId != A₂.absId := by
    have hcomm : ∀ (p q : RegionAbs → Bool) (xs : List RegionAbs),
        (xs.filter p).filter q = (xs.filter q).filter p := fun p q xs => by
      simp only [List.filter_filter]
      exact List.filter_congr fun a _ => Bool.and_comm (q a) (p a)
    rw [hid₂, hcomm]
    dsimp only [abs₂, abs₁]
    have hgo : ∀ xs : List RegionAbs,
        (((xs.map fun B => if B.absId == A₁.absId then A₁' else B).map fun B =>
          if B.absId == A₂.absId then A₂' else B).filter fun B => B.absId != A₁.absId).filter
          (fun B => B.absId != A₂.absId) =
        (xs.filter fun B => B.absId != A₁.absId).filter fun B => B.absId != A₂.absId := by
      intro xs; induction xs with
      | nil => rfl
      | cons B Bs ih =>
        let B'' := if (if B.absId == A₁.absId then A₁' else B).absId == A₂.absId then A₂' else
          if B.absId == A₁.absId then A₁' else B
        have hBid : B''.absId = B.absId := by
          dsimp only [B'']
          by_cases h1 : B.absId = A₁.absId
          · simp only [beq_iff_eq.mpr h1, ↓reduceIte, hid₁, beq_false_of_ne hne, Bool.false_eq_true]
            exact h1.symm
          · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : B.absId = A₂.absId
            · simp only [beq_iff_eq.mpr h2, ↓reduceIte, hid₂]
              exact h2.symm
            · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
        rw [List.map_cons, List.map_cons]
        have hf₁ : ∀ X : RegionAbs, ∀ xs : List RegionAbs,
            ((X :: xs).filter (fun B => B.absId != A₁.absId)).filter (fun B => B.absId != A₂.absId) =
            if (X.absId != A₁.absId) && (X.absId != A₂.absId) then
              X :: (xs.filter (fun B => B.absId != A₁.absId)).filter (fun B => B.absId != A₂.absId)
            else (xs.filter (fun B => B.absId != A₁.absId)).filter (fun B => B.absId != A₂.absId) := by
          intro X xs; rw [List.filter_cons]
          by_cases hx1 : (X.absId != A₁.absId) = true
          · by_cases hx2 : (X.absId != A₂.absId) = true <;> simp [hx1, hx2]
          · simp [hx1]
        have hLHS := hf₁ B'' ((Bs.map (fun B => if B.absId == A₁.absId then A₁' else B)).map
            (fun B => if B.absId == A₂.absId then A₂' else B))
        have hRHS := hf₁ B Bs
        by_cases h1 : B.absId = A₁.absId
        · have hB0 : ((B.absId != A₁.absId) && (B.absId != A₂.absId)) = false := by simp [h1]
          have hB1 : ((B''.absId != A₁.absId) && (B''.absId != A₂.absId)) = false := by rw [hBid]; exact hB0
          rw [hB1] at hLHS; rw [hB0] at hRHS
          simp only [Bool.false_eq_true, ↓reduceIte] at hLHS hRHS
          exact hLHS.trans (ih.trans hRHS.symm)
        · by_cases h2 : B.absId = A₂.absId
          · have hB0 : ((B.absId != A₁.absId) && (B.absId != A₂.absId)) = false := by simp [h2]
            have hB1 : ((B''.absId != A₁.absId) && (B''.absId != A₂.absId)) = false := by rw [hBid]; exact hB0
            rw [hB1] at hLHS; rw [hB0] at hRHS
            simp only [Bool.false_eq_true, ↓reduceIte] at hLHS hRHS
            exact hLHS.trans (ih.trans hRHS.symm)
          · have hB''eq : B'' = B := by dsimp only [B'']; simp [beq_false_of_ne h1, beq_false_of_ne h2]
            have hB0 : ((B.absId != A₁.absId) && (B.absId != A₂.absId)) = true := by
              simp [bne_iff_ne, h1, h2]
            have hB1 : ((B''.absId != A₁.absId) && (B''.absId != A₂.absId)) = true := by rw [hBid]; exact hB0
            rw [hB1] at hLHS; rw [hB0] at hRHS
            simp only [↓reduceIte] at hLHS hRHS
            exact hLHS.trans (by rw [hB''eq]; exact (congrArg (B :: ·) ih).trans hRHS.symm)
    exact hgo abs
  have hrest_congr : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut
      ((abs.filter fun B => B.absId != A₁.absId).filter fun B => B.absId != A₂.absId)
      extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut'
        ((abs₂.filter fun B => B.absId != A₂'.absId).filter fun B => B.absId != A₁.absId)
        extraOutsOf' extraInOf' extraShrOutsOf' extraShrInOf' := by
    rw [hfilt₂]
    dsimp only [OwnAbsListNested]
    iapply BI.BigSepL.bigSepL_mono
    intro i B hB
    have hBm : B ∈ (abs.filter fun B => B.absId != A₁.absId).filter fun B => B.absId != A₂.absId :=
      List.mem_of_getElem? hB
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hBm
    rw [hrest_fo B hBm.1.1 hBm.1.2 hBm.2, hrest_eo B hBm.1.1 hBm.1.2 hBm.2,
      hrest_ei B hBm.1.1 hBm.1.2 hBm.2, hrest_eso B hBm.1.1 hBm.1.2 hBm.2,
      hrest_esi B hBm.1.1 hBm.1.2 hBm.2]
  iintro HA₁ HA₂ Hrest
  have hrest₁ : (abs₂.filter fun B => B.absId != A₂'.absId).map RegionAbs.absId |>.Nodup := by
    have : (abs₂.filter fun B => B.absId != A₂'.absId).Sublist abs₂ := List.filter_sublist
    exact (this.map RegionAbs.absId).nodup hnd₂
  have hA₁'_in_filt : A₁' ∈ abs₂.filter fun B => B.absId != A₂'.absId :=
    List.mem_filter.mpr ⟨hA₁'_mem₂, bne_iff_ne.mpr (by rw [hid₁, hid₂]; exact hne)⟩
  ihave Hrest_mid : OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut'
      (abs₂.filter fun B => B.absId != A₂'.absId)
      extraOutsOf' extraInOf' extraShrOutsOf' extraShrInOf' $$ [HA₁ Hrest]
  · iapply (OwnAbsListNested.focus_abs_n hrest₁ hA₁'_in_filt).2
    rw [hid₁]
    isplitl [HA₁]; · iexact HA₁
    · iapply hrest_congr; iexact Hrest
  iapply (OwnAbsListNested.focus_abs_n hnd₂ hA₂'_mem₂).2
  rw [hid₂]; iframe HA₂ Hrest_mid

private theorem stateValSymBs_update_env_diff' {Ω Ω' : State} {h : Hole} {u w : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') :
    (stateValSymBs Ω' ++ valAllSymBs u).Perm (stateValSymBs Ω ++ valAllSymBs w) := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false_local hna hlook hupd
  have hv_perm : (valAllSymBs v_r' ++ valAllSymBs u).Perm (valAllSymBs v_r ++ valAllSymBs w) :=
    valAllSymBs_update_perm hvl hvu
  dsimp only [stateValSymBs, State.set]
  have hcount : ∀ σ,
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).count σ =
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w).count σ := by
    intro σ
    have hc := List.perm_iff_count.mp hv_perm σ
    simp only [List.count_append] at hc ⊢
    omega
  have h1 : (stateEnvSymBs (Iris.Std.insert Ω.env id v_r') ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).Perm
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u) :=
    (stateEnvSymBs_insert_delete.append_right _).append_right _
  have h2 : (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).Perm
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w) :=
    List.perm_iff_count.mpr hcount
  have h3 : (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w).Perm
      (stateEnvSymBs Ω.env ++ Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w) :=
    ((stateEnvSymBs_delete hget).symm.append_right _).append_right _
  exact (h1.trans h2).trans h3

private theorem ownIdEntry_mk_some_loc' {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap} {id : LLBCSharp.Ident} {v : Val}
    {v_llbc : LLBC.Val} {hv : DataVal} {loc : LLBC.Iris.RtLoc}
    (hloc : some loc = idRtLoc? uMap bMap id)
    (hρ : v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv) :
    (loc ↦llbc[γt] v_llbc) -∗ OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym -∗
      OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v := by
  cases id with
  | var x =>
    dsimp only [idRtLoc?] at hloc
    cases hb : bMap x with
    | none => simp [hb] at hloc
    | some bi =>
      simp [hb] at hloc; subst hloc
      dsimp only [OwnIdEntry, OwnVarEntry, LLBC.Iris.pointsToVar]
      iintro Hpt Hvf; iexists bi, v_llbc, hv
      isplitl []; · ipureintro; exact ⟨hb, hρ⟩
      iframe Hpt Hvf
  | unnamed u =>
    dsimp only [idRtLoc?] at hloc
    cases hu : uMap u with
    | none => simp [hu] at hloc
    | some u_pl =>
      simp [hu] at hloc; subst hloc
      dsimp only [OwnIdEntry, OwnAnonEntry, LLBC.Iris.pointsToAnon]
      rw [hu]; dsimp only
      iintro Hpt Hvf; iexists v_llbc, hv
      isplitl []; · ipureintro; exact hρ
      iframe Hpt Hvf

private theorem val_containsLoanShr_update_self_eq' {u u₀ w u' : Val} {vh : ValHole}
    (hlook : u.lookup vh = some u₀) (hupd : u.update vh w = some u')
    (hu₀ : ∀ ℓ', u₀.containsLoanShr ℓ' = Bool.false)
    (hw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ', u'.containsLoanShr ℓ' = u.containsLoanShr ℓ' := by
  induction u generalizing vh u' with
  | pair _ _ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      · obtain ⟨_, h0, rfl⟩ := hupd; intro ℓ'; simp [Val.containsLoanShr, ih₀ hlook h0 ℓ']
      · obtain ⟨_, h1, rfl⟩ := hupd; intro ℓ'; simp [Val.containsLoanShr, ih₁ hlook h1 ℓ']
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨_, h0, rfl⟩ := hupd; intro ℓ'; simpa [Val.containsLoanShr] using ih hlook h0 ℓ'
  | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨_, h0, rfl⟩ := hupd; intro ℓ'; simp [Val.containsLoanShr, ih hlook h0 ℓ']
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

private theorem ownAbsEntryNested_getBack_some {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      ⌜(ρ.getBack A.absId).isSome = Bool.true⌝ ∗
        OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hv_back, %hq_req, %happlied_no, %hexIn_mem⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
    isplitl []
    · ipureintro; simp [hv_back]
    · isplitl []; · iexact Hag
      iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
      isplitl []; · ipureintro; exact ⟨hv_back, hq_req, happlied_no, hexIn_mem⟩
      iframe Hraw Hpsh Hpmh Hres Hinterp
  · iintro ⟨#Hag, %v_back, %hv_back, %hrest⟩
    isplitl []
    · ipureintro; simp [hv_back]
    · iframe Hag; iexists v_back; ipureintro; exact ⟨hv_back, hrest⟩

private theorem countLoanMut_le_nestedCountLoanMut (ℓ : Loan) :
    ∀ v : Val, v.countLoanMut ℓ ≤ nestedCountLoanMut ℓ v
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .symB _ _ | .ignored _
  | .borrowShr _ _ | .borrowRes _ _ => by simp [Val.countLoanMut, nestedCountLoanMut]
  | .loanMut ℓ' _ => by
    simp only [Val.countLoanMut, nestedCountLoanMut]
    split <;> exact Nat.le_refl _
  | .borrowMut _ w | .left w _ | .right w _ | .loanShr _ w => by
    simp only [Val.countLoanMut, nestedCountLoanMut]
    exact countLoanMut_le_nestedCountLoanMut ℓ w
  | .pair v₀ v₁ => by
    simp only [Val.countLoanMut, nestedCountLoanMut]
    exact Nat.add_le_add (countLoanMut_le_nestedCountLoanMut ℓ v₀) (countLoanMut_le_nestedCountLoanMut ℓ v₁)

private theorem findAbs?_eq_some_of_mem_nodup :
    ∀ {xs : List RegionAbs} {C : RegionAbs},
      (xs.map RegionAbs.absId).Nodup → C ∈ xs → xs.find? (fun B => B.absId == C.absId) = some C
  | [], _, _, h => by cases h
  | X :: xs, C, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : X.absId ≠ C.absId := fun he => hnd.1 (he ▸ List.mem_map_of_mem htl)
      simp [beq_false_of_ne hne]
      exact findAbs?_eq_some_of_mem_nodup hnd.2 htl

theorem reorg_splitPendingMutBorrow_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} {Ω Ω₁ Ω₂ : State} {ρ : SemEnv Eff}
    {h_loan h_borrow : Hole} {pipeId absId : AbsId} {idx : Nat} {A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {pre_p suf_p : List AbsProj} {R : Type} {Φ_fail : LeanDev.ITree.Iris.FailPost GF}
    {k : ContITree Eff R} {Φ : R → IProp GF}
    (hwf : NestedReorgWF Ω ρ)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hia_loan : h_loan.insideAbs = Bool.true)
    (hroot : h_loan.root = .abs absId idx)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true)
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hnoOtherPend : ∀ B ∈ Ω₂.abs, ∀ p ∈ (if B.absId == pipeId then pre_p ++ suf_p else B.projs),
      ¬ (p.isPendingProjBorrows = Bool.true ∧
         (p.containsLoan ℓ = Bool.true ∨
          ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧
            p.containsLoan ℓ' = Bool.true)))
    (hsplitOK : SplitPendingArgOK R_reg v_gb τ_in = Bool.true)
    (hwaitsPipe : absId ∈ A_pipe.waitsOn)
    (hnoDupPipeProj : ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 →
      (SlotKey.symProj σ R) ∉ A_pipe.projBorrowsData.map Prod.fst)
    (hctxWF : UniversalNestedCtxWF ctx)
    (hshrTy : Ω.SharedLoansTyped) :
    let Ω_fin := ((Ω₂.updateAbs pipeId
      (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
      pipeId (A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb));
    ⊢ OwnStateNestedFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (applyReorgSplitPendingMutITree Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ' ctx',
        ⌜NestedReorgWF Ω_fin ρ' ∧ UniversalNestedCtxWF ctx'⌝ ∗
        OwnStateNestedFrameAt γt M bMap qTargets L_ext S_ext ctx' Ω_fin ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ) := by
  intro Ω_fin
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hia_loan; cases hia_loan
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have hns_bor : h_borrow.insideSharedValue = Bool.false := insideSharedValue_of_insideBorrowedValue_false hnotInBor
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_bor
  obtain ⟨id_b, v_rb, v_rb₁, hr_b, hget_b, hvl_b, hvu_b, rfl⟩ :=
    id_lookup_update_of_insideAbs_false_local hnotInAbs hbor hupd₁
  obtain ⟨absId₀, idx₀, A_outer, v_rl, v_rl', hr_l, hfind_A₁, hidx, hvl_l, hvu_l, rfl⟩ :=
    abs_lookup_update_of_insideAbs_true_local hia_loan hlook₁ hupd₂
  rw [hroot] at hr_l; cases hr_l
  have hfind_outer : Ω.findAbs? absId = some A_outer := by simpa [State.set, State.findAbs?] using hfind_A₁
  have hA_outer_mem : A_outer ∈ Ω.abs := List.mem_of_find?_eq_some hfind_outer
  have hA_outer_id : A_outer.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind_outer
  let A_outer' : RegionAbs := { A_outer with vals := A_outer.vals.set idx v_rl' }
  have hfind_outer' : ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl')).findAbs? absId = some A_outer' := by
    dsimp only [State.updateAbsVals, State.set, State.findAbs?] at hfind_outer ⊢
    have hgo : ∀ xs : List RegionAbs, xs.find? (fun A => A.absId == absId) = some A_outer →
        (xs.map fun A => if A.absId == absId then
          { A with vals := A_outer.vals.set idx v_rl' } else A).find? (fun A => A.absId == absId) = some A_outer' := by
      intro xs hx; induction xs with
      | nil => cases hx
      | cons B Bs ih =>
        rw [List.find?_cons] at hx
        rw [List.map_cons, List.find?_cons]
        by_cases hB : B.absId = absId
        · have hB' : (B.absId == absId) = true := beq_iff_eq.mpr hB
          simp only [hB', ↓reduceIte] at hx ⊢
          cases hx
          simp [A_outer', hA_outer_id]
        · have hB' : (B.absId == absId) = false := beq_false_of_ne hB
          simp only [hB', Bool.false_eq_true, ↓reduceIte] at hx ⊢
          exact ih hx
    exact hgo Ω.abs hfind_outer
  have hfind_pipe_Ω : Ω.findAbs? pipeId = some A_pipe := by
    have hAp_mem₂ : A_pipe ∈ ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl')).abs :=
      List.mem_of_find?_eq_some hpipe
    have hAp_id : A_pipe.absId = pipeId := by simpa [State.findAbs?] using List.find?_some hpipe
    have hne_id : absId ≠ pipeId := fun he => by
      subst he
      dsimp only [State.updateAbsVals, State.set] at hAp_mem₂
      obtain ⟨B, hBm, hBe⟩ := List.mem_map.mp hAp_mem₂
      by_cases hB : B.absId = absId
      · simp only [beq_iff_eq.mpr hB, ↓reduceIte] at hBe
        have hBe_waits : A_pipe.waitsOn = B.waitsOn := by rw [← hBe]
        have hBe_id : A_pipe.absId = B.absId := by rw [← hBe]
        exact hwf.waitsIrrefl B hBm (by rw [← hBe_id, hAp_id, ← hBe_waits]; exact hwaitsPipe)
      · simp only [beq_false_of_ne hB, Bool.false_eq_true, ↓reduceIte] at hBe
        subst hBe; exact hB hAp_id
    dsimp only [State.findAbs?, State.updateAbsVals, State.set] at hpipe ⊢
    have hgo : ∀ xs : List RegionAbs,
        (xs.map fun A => if A.absId == absId then
          { A with vals := A_outer.vals.set idx v_rl' } else A).find? (fun A => A.absId == pipeId) = some A_pipe →
        xs.find? (fun A => A.absId == pipeId) = some A_pipe := by
      intro xs hx; induction xs with
      | nil => cases hx
      | cons B Bs ih =>
        rw [List.map_cons, List.find?_cons] at hx
        rw [List.find?_cons]
        by_cases hB : B.absId = absId
        · have hB' : (B.absId == absId) = true := beq_iff_eq.mpr hB
          have hneP : ((if (B.absId == absId) = true then { B with vals := A_outer.vals.set idx v_rl' } else B).absId == pipeId) = false := by
            simp [hB, beq_false_of_ne hne_id]
          rw [hneP] at hx
          rw [beq_false_of_ne (hB ▸ hne_id)]
          exact ih hx
        · have hB' : (B.absId == absId) = false := beq_false_of_ne hB
          simp only [hB', Bool.false_eq_true, ↓reduceIte] at hx
          cases hp : (B.absId == pipeId) with
          | true => rw [hp] at hx; exact hx
          | false => rw [hp] at hx; exact ih hx
    exact hgo Ω.abs hpipe
  have hAp_mem : A_pipe ∈ Ω.abs := List.mem_of_find?_eq_some hfind_pipe_Ω
  have hAp_id : A_pipe.absId = pipeId := by simpa [State.findAbs?] using List.find?_some hfind_pipe_Ω
  have habs_ne_pipe : absId ≠ pipeId := fun he => hwf.waitsIrrefl A_pipe hAp_mem (by rw [hAp_id, ← he]; exact hwaitsPipe)
  obtain ⟨m_v, hf_v⟩ := holeToITreeState_ne_none_borrowMut (E := Eff) hnotInAbs hbor
  let v_outer := (splitPendingByTy R_reg v_gb τ_in).1
  let pipe_vals := (splitPendingByTy R_reg v_gb τ_in).2.1
  let pipe_projs := (splitPendingByTy R_reg v_gb τ_in).2.2
  let A_pipe' : RegionAbs := { A_pipe with
    vals := A_pipe.vals ++ pipe_vals,
    projs := pre_p ++ suf_p ++ pipe_projs,
    noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb }
  iintro Hframe Hwp
  irevert Hframe; dsimp only [OwnStateNestedFrameAt]
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt, Hst⟩
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst_open⟩
  irevert Hst_open; dsimp only [OwnStateNestedOpen]
  iintro ⟨%⟨⟨habs_nodup, hsb_nd, hsb_dom, hproj_dom, hls_nodup, hpool_mem, hpool_res, hshr_env,
      hshr_abs, hq, hS, hval, hagree, hL_ext, hS_ext, hdag⟩, hedges⟩,
     Henv, Habs, Hpool, Hsb⟩
  have hedges_wf : HandoffEdgesWF Ω edges := handoffEdgesRetiredWF_none_iff.mp hedges
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget_b).1 $$ Henv with ⟨Hid_b, Hrest⟩
  icases OwnIdEntry.symB_shrSpineOK $$ Hid_b with ⟨%hok_rb, Hid_b⟩
  icases OwnIdEntry.open_raw $$ Hid_b with ⟨%v_b_llbc, %hv_rb, %loc_b?, ⟨%hloc_b, _, %hρ_b, %hno_b⟩, Hpt_b, Hvf_b, _⟩
  cases loc_b? with
  | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_b rfl) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  | some loc_b =>
    ihave Hpt_b₀ : (loc_b ↦llbc[γt] v_b_llbc) $$ [Hpt_b]
    · dsimp only [optPointsToLoc]; iexact Hpt_b
    have hρ_rb : ρ.vars.lookup? (identKey id_b) = some hv_rb := by
      refine hρ_b ?_
      cases hv_eq : v_rb <;> simp [Val.isBot]
      rcases Hole.ValHole.cases_head (holeToValHole h_borrow) with he | ⟨δ, _, he⟩ <;> rw [hv_eq, he] at hvl_b
      · cases hvl_b
      · rw [Val.lookup_prepend] at hvl_b; cases δ <;> cases hvl_b
    icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf_b with
      ⟨%u_b_llbc, %dv_v, %f_bor, %f_ctx_b, %fl_bor, %fl_ctx_b, ⟨%hll_b, %hhv_b, %hf_b, %hfl_b⟩, Hvf_bor, Hclose_vf_b⟩
    ihave Hvf_bor_u : (∃ v_tpl, ⌜u_b_llbc = .borrowMut (L ℓ) v_tpl⌝ ∗
        OwnValLoanFrac γt L S ρ.vars f_bor fl_bor v_gb v_tpl dv_v S_sym) $$ [Hvf_bor]
    · dsimp only [OwnValLoanFrac]; iexact Hvf_bor
    icases Hvf_bor_u with ⟨%v_tpl, %hu_b_eq, Hvf_v⟩; subst hu_b_eq
    icases holeToITreeState_borrowMut_keep hr_b hbor hf_v hρ_rb hhv_b $$ Hvf_v with ⟨%hfv_ret, Hvf_v⟩
    have hsb_perm₁ : (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_gb).Perm (stateValSymBs Ω) := by
      have h1 := stateValSymBs_update_env_diff' hnotInAbs hbor hupd₁
      simpa [valAllSymBs] using h1
    have hsb_perm_fin : (stateValSymBs Ω_fin).Perm (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_outer) := by
      have hpipeV_sb : (pipe_vals.flatMap valAllSymBs) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro w hw
        rcases splitPendingByTy_pipeVals_props hsplitOK w hw with ⟨_, _, _, hsb_nil, _⟩
        exact hsb_nil
      have hvals_perm : (A_outer'.vals.flatMap valAllSymBs).Perm (valAllSymBs v_outer ++ A_outer.vals.flatMap valAllSymBs) := by
        have h1 := list_split_getElem hidx
        have h2 := list_set_split_getElem hidx (y := v_rl')
        dsimp only [A_outer']
        rw [h2]; conv => rhs; rw [h1]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hperm_v := valAllSymBs_update_loanMut hvl_l hvu_l
        have h1' := (hperm_v.append_left ((A_outer.vals.take idx).flatMap valAllSymBs)).append_right
          ((A_outer.vals.drop (idx + 1)).flatMap valAllSymBs)
        refine h1'.trans (List.perm_iff_count.mpr fun σ => by
          dsimp only [v_outer]; simp only [List.count_append]; omega)
      have hΩ₂_perm : (stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl'))).Perm
          (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_outer) := by
        dsimp only [stateValSymBs, State.updateAbsVals, State.set]
        rw [List.append_assoc]
        refine List.Perm.append_left _ ?_
        have hflat_eq : ∀ xs : List RegionAbs, (xs.map RegionAbs.absId).Nodup → A_outer ∈ xs →
            ((xs.map fun B => if (B.absId == absId) = Bool.true then { B with vals := A_outer.vals.set idx v_rl' } else B).flatMap
              (fun B => B.vals.flatMap valAllSymBs)).Perm
            (xs.flatMap (fun B => B.vals.flatMap valAllSymBs) ++ valAllSymBs v_outer) := by
          intro xs hnd hm; induction xs with
          | nil => cases hm
          | cons X xs ih =>
            rw [List.map_cons, List.nodup_cons] at hnd
            rcases List.mem_cons.mp hm with rfl | hxm
            · simp only [hA_outer_id, beq_self_eq_true, ↓reduceIte, List.map_cons, List.flatMap_cons]
              have hrest_eq : (xs.map fun B => if (B.absId == absId) = Bool.true then { B with vals := A_outer.vals.set idx v_rl' } else B) = xs := by
                refine (List.map_congr_left fun B hB => ?_).trans (List.map_id _)
                have hne : B.absId ≠ absId := fun he => hnd.1 (by rw [hA_outer_id, ← he]; exact List.mem_map_of_mem hB)
                simp [beq_false_of_ne hne]
              rw [hrest_eq]
              exact (hvals_perm.append_right _).trans
                (List.perm_iff_count.mpr fun σ => by simp only [List.count_append]; omega)
            · have hne : X.absId ≠ absId := fun he => hnd.1 (by rw [he, ← hA_outer_id]; exact List.mem_map_of_mem hxm)
              simp only [List.map_cons, List.flatMap_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
              simpa [List.append_assoc] using (ih hnd.2 hxm).append_left _
        exact hflat_eq Ω.abs habs_nodup hA_outer_mem
      have hΩfin_eq : stateValSymBs Ω_fin = stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl')) := by
        have hfm_congr : ∀ {α β : Type} (l : List α) (f g : α → List β), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
          intro α β l f g h; induction l with | nil => rfl | cons x xs ih => simp [h x (.head _), ih fun y hy => h y (.tail _ hy)]
        dsimp only [Ω_fin, stateValSymBs, State.updateAbsNoPureShr, State.updateAbs]
        congr 1; rw [List.flatMap_map, List.flatMap_map]
        refine hfm_congr _ _ _ fun B hB => ?_
        have hnps_vals : ∀ C : RegionAbs,
            (if (C.absId == pipeId) = Bool.true then
              { C with noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb } else C).vals = C.vals :=
          fun C => by split <;> rfl
        rw [hnps_vals]
        by_cases h : B.absId = pipeId
        · have hBA := abs_eq_of_nodup (by simpa [State.AllUniqueAbs] using hwf.allUniqueAbs) (by
            dsimp only [State.updateAbsVals, State.set] at hB
            obtain ⟨B₀, hB₀, hBeq⟩ := List.mem_map.mp hB
            by_cases h1 : B₀.absId = absId
            · simp only [beq_iff_eq.mpr h1, ↓reduceIte] at hBeq
              exfalso; apply habs_ne_pipe; rw [← h, ← hBeq]; simp [h1]
            · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hBeq; rw [← hBeq]; exact hB₀) hAp_mem (h.trans hAp_id.symm)
          rw [hBA, hAp_id]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [List.flatMap_append, hpipeV_sb, List.append_nil]
        · simp [beq_false_of_ne h]
      rw [hΩfin_eq]
      exact hΩ₂_perm
    have hsb_nd_fin : (stateValSymBs Ω_fin).Nodup := by
      have hnd_split : (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_gb).Nodup :=
        hsb_perm₁.nodup_iff.mpr hsb_nd
      have hsub : (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_outer).Sublist
          (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_gb) :=
        (List.Sublist.refl _).append valAllSymBs_splitPending_sublist
      exact hsb_perm_fin.nodup_iff.mpr (hsub.nodup hnd_split)
    have hsb_dom_fin : ∀ σ ∈ stateValSymBs Ω_fin, (S_sym σ).isSome = Bool.true := fun σ hm =>
      hsb_dom σ (hsb_perm₁.subset ((List.Sublist.refl _ |>.append valAllSymBs_splitPending_sublist).subset (hsb_perm_fin.subset hm)))
    have hshr_prem : ∀ ℓ_s, v_gb.containsBorrowShrRes ℓ_s = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          v_gb.badBorrowShrResTy ℓ_s τ_ref = 0 ∧
          S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ.vars w_shr u_pl hv_s S_sym := by
      intro ℓ_s hc
      have hc_rb : v_rb.containsBorrowShrRes ℓ_s = Bool.true :=
        val_containsBorrowShrRes_of_lookup_sp hvl_b (by simpa [Val.containsBorrowShrRes] using hc)
      have hcl_shr : Ω.containsLoanShr ℓ_s := hwf.envBorrowsHaveLoan id_b v_rb ℓ_s hget_b hc_rb
      obtain ⟨w_shr, hfind_w⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ_s) hcl_shr
      obtain ⟨u_pl, hv_s, hS_l, hno_pl, hmatch_w⟩ := hval ℓ_s w_shr hfind_w
      obtain ⟨τ_ref, hz_loan, hz_bor⟩ := hshrTy ℓ_s
      have hfind_spec := (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ_s)).mp hfind_w
      have hfs_lookup : ∀ {z w : Val}, z.findSharedLoan? ℓ_s = some w →
          ∃ vh, z.lookup vh = some (.loanShr ℓ_s w) := by
        intro z; induction z with
        | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
        | sym _ _ | symB _ _ | ignored _ => intro w h; cases h
        | left a _ ih =>
          intro w h; obtain ⟨vh, hlk⟩ := ih h
          exact ⟨Hole.ValHole.prepend .left vh, by rw [Val.lookup_prepend]; exact hlk⟩
        | right a _ ih =>
          intro w h; obtain ⟨vh, hlk⟩ := ih h
          exact ⟨Hole.ValHole.prepend .right vh, by rw [Val.lookup_prepend]; exact hlk⟩
        | borrowMut _ a ih =>
          intro w h; obtain ⟨vh, hlk⟩ := ih h
          exact ⟨Hole.ValHole.prepend .borrowMut vh, by rw [Val.lookup_prepend]; exact hlk⟩
        | pair a b iha ihb =>
          intro w h; simp only [Val.findSharedLoan?] at h
          cases ha : a.findSharedLoan? ℓ_s with
          | some wa =>
            rw [ha] at h; cases h
            obtain ⟨vh, hlk⟩ := iha ha
            exact ⟨Hole.ValHole.prepend .fst vh, by rw [Val.lookup_prepend]; exact hlk⟩
          | none =>
            rw [ha] at h
            obtain ⟨vh, hlk⟩ := ihb h
            exact ⟨Hole.ValHole.prepend .snd vh, by rw [Val.lookup_prepend]; exact hlk⟩
        | loanShr ℓ' a ih =>
          intro w h; dsimp only [Val.findSharedLoan?] at h
          by_cases he : ℓ' = ℓ_s
          · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
            exact ⟨.here, rfl⟩
          · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨vh, hlk⟩ := ih h
            exact ⟨Hole.ValHole.prepend .loanShr vh, by rw [Val.lookup_prepend]; exact hlk⟩
      have habs_append : ∀ (h : Hole) (vh : ValHole), (h.append vh).absId? = h.absId? := by
        intro h vh; induction vh with
        | here => rfl
        | step vh' _ ih => exact ih
      have hloan_hole : ∃ h_s, h_s.UniqueAbsIn Ω ∧ Ω.lookup h_s = some (.loanShr ℓ_s w_shr) := by
        rcases hfind_spec with ⟨id_s, z_s, hid_s, hz_s⟩ | ⟨B, hB, z_s, hz_mem, hz_s⟩
        · obtain ⟨vh_s, hlk_s⟩ := hfs_lookup hz_s
          refine ⟨(Hole.ofRoot (.id id_s)).append vh_s, ?_, ?_⟩
          · simp [Hole.UniqueAbsIn, habs_append, Hole.ofRoot, Hole.absId?]
          · rw [State.lookup_append (by simpa [Hole.ofRoot, State.lookup] using hid_s)]; exact hlk_s
        · obtain ⟨idx_B, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hz_mem
          obtain ⟨vh_s, hlk_s⟩ := hfs_lookup hz_s
          have hfindB : Ω.findAbs? B.absId = some B := findAbs?_eq_some_of_mem_nodup habs_nodup hB
          refine ⟨(Hole.abs B.absId idx_B).append vh_s, ?_, ?_⟩
          · have huniq_B := (by simpa [State.AllUniqueAbs] using hwf.allUniqueAbs : Ω.AllUniqueAbs).uniqueAbsAt B.absId
            simpa [Hole.UniqueAbsIn, habs_append, Hole.absId?] using huniq_B
          · rw [State.lookup_append]; · exact hlk_s
            · simp [State.lookup, hfindB, hidx_lt]
      obtain ⟨h_s, huniq_s, hlk_s⟩ := hloan_hole
      have heq_w : EqUpToRegions w_shr.ty τ_ref :=
        eqUpToRegions_of_isZeroOf_badLoanShrTy hz_loan huniq_s hlk_s
      have hclean := lookup_badLoanShrClean_zero hwf.loanShrClean hlk_s huniq_s
      simp only [Val.badLoanShrClean] at hclean
      have hcan_w : w_shr.canTakeImmBor = Bool.true :=
        Val.badInShared_eq_zero_iff_canTakeImmBor.mp (Nat.eq_zero_of_add_eq_zero_right hclean)
      have hbad_zero : v_gb.badBorrowShrResTy ℓ_s τ_ref = 0 :=
        Classical.byContradiction fun hnz =>
          IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ_s τ_ref)
            hbor (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
            (by simpa [Val.badBorrowShrResTy] using Nat.one_le_iff_ne_zero.mpr hnz) hz_bor
      exact ⟨w_shr, τ_ref, u_pl, hv_s, hcan_w, heq_w, hbad_zero, hS_l, hno_pl, hmatch_w⟩
    icases (symRawShrBagOf_perm hsb_perm₁.symm).mp $$ Hsb with Hsb_mid
    icases (symRawShrBagOf_append (stateValSymBs (Ω.set id_b v_rb₁)) (valAllSymBs v_gb)).mp $$ Hsb_mid with ⟨Hsb1, Hsb_gb⟩
    icases (ownValLoanFrac_splitPending_match hsplitOK hshr_prem) $$ Hvf_v Hsb_gb with
      ⟨%shr_full, ⟨%hfl_bor_emp, %hm_gb⟩, Hsb_out, Hshr_ℓ⟩
    ihave Hsb' : symRawShrBagOf γt S_sym (stateValSymBs Ω_fin) $$ [Hsb1 Hsb_out]
    · iapply (symRawShrBagOf_perm hsb_perm_fin).mpr
      iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb1 Hsb_out
    have hfl_b_ctx : loanFracsEnv id_b = FracMap.empty.add fl_ctx_b := by rw [hfl_b, hfl_bor_emp]
    ihave Hbot := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) (ρ := ρ.vars)
      (.refMut 0 v_gb.ty) dv_v
    icases Hclose_vf_b $$ %(.bot (.refMut 0 v_gb.ty)) %(.bot (toLLBCTy (.refMut 0 v_gb.ty))) %dv_v
        %FracMap.empty %FracMap.empty %v_rb₁ %hvu_b Hbot with
      ⟨%v_b_llbc', %hv_rb', ⟨%hvu_b_llbc, %hvu_b_hv⟩, Hvf_b'⟩
    have hhv_rb'_eq : hv_rb' = hv_rb := by
      rw [dataValUpdate?_self hv_rb (holeToValHole h_borrow) hhv_b] at hvu_b_hv; cases hvu_b_hv; rfl
    subst hv_rb'
    have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
      rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_bor
    have hsz_bot : (toLLBCTy (.refMut 0 v_gb.ty)).sizeof = 1 := by rw [sizeof_toLLBCTy]; rfl
    ihave Hmove : LLBC.Iris.LUpd γt M iprop((loc_b ↦llbc[γt] v_b_llbc') ∗ ((L ℓ) ↦mut[γt] v_tpl)) $$ [Hpt_b₀]
    · iapply (LLBC.Iris.reorg_detachMutBorrow hll_b hvu_b_llbc hsz_bot hns_b) $$ Hpt_b₀
    imod Hmove with ⟨Hpt_b', Hmut_ℓ⟩
    icases OwnAbsListNested.focus_abs_n habs_nodup hA_outer_mem $$ Habs with ⟨HA_outer, Habs_rest₁⟩
    have hnd_rest₁ : ((Ω.abs.filter fun B => B.absId != A_outer.absId).map RegionAbs.absId).Nodup :=
      ((List.filter_sublist).map RegionAbs.absId).nodup habs_nodup
    have hAp_mem_rest₁ : A_pipe ∈ Ω.abs.filter fun B => B.absId != A_outer.absId :=
      List.mem_filter.mpr ⟨hAp_mem, bne_iff_ne.mpr (by rw [hAp_id, hA_outer_id]; exact habs_ne_pipe.symm)⟩
    icases OwnAbsListNested.focus_abs_n hnd_rest₁ hAp_mem_rest₁ $$ Habs_rest₁ with ⟨HA_pipe, Habs_rest₂⟩
    icases ownAbsEntryNested_getBack_some $$ HA_outer with ⟨%hback_outer_some, HA_outer⟩
    rw [hA_outer_id] at hback_outer_some
    icases ownAbsEntryNested_getBack_some $$ HA_pipe with ⟨%hback_pipe_some, HA_pipe⟩
    rw [hAp_id] at hback_pipe_some
    obtain ⟨backOuter, hback_outer⟩ := Option.isSome_iff_exists.mp hback_outer_some
    obtain ⟨backPipe, hback_pipe⟩ := Option.isSome_iff_exists.mp hback_pipe_some
    let backOuter' : BackClosure Eff := fun remVals =>
      let remTable := (A_outer'.allInSlotData Ω.edgeChildTysOf).zip remVals
      let dv_loan := outerMergeLoansVal remTable v_outer dv_v
      let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
      backOuter ((A_outer.allInSlotData Ω.edgeChildTysOf).map (lookupSlotDataVal fullTable) ++
        remVals.drop (A_outer'.allInSlotData Ω.edgeChildTysOf).length)
    let backPipe' : BackClosure Eff := fun pipeInVals =>
      LeanDev.ITree.ITree.bind (backPipe pipeInVals) fun pipeOutVals =>
        let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
        let dv_pending := match giveBackDataTy? R_reg τ_in with
          | some dty => lookupSlotDataVal oldOutTable (.pending ℓ R_reg, dty)
          | none => .lit .unit
        let extraOut := pipeResolvedOutTable R_reg dv_pending v_gb τ_in
        .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
          pipeOutVals.drop A_pipe.allOutSlotData.length)
    let ρ' := (ρ.setBack absId backOuter').setBack pipeId backPipe'
    have hwp_eq : LeanDev.ITree.Iris.wpMWithFail M Φ_fail
          (applyReorgSplitPendingMutITree Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k ρ) Φ =
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ := by
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      exact wpWithFail_applyReorgSplitPendingMutITree LeanDev.ITree.Iris.HasMagicSpecs.mspecs M Φ_fail
        k ρ hf_v hfv_ret hroot hbor hfind_pipe_Ω hfind_outer hupd₁ hupd₂ hfind_outer' hback_outer hback_pipe Φ
    have hvars_ρ : ∀ x, ρ'.vars.lookup? x = ρ.vars.lookup? x := fun _ => rfl
    have hwaits_bool : (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true := by
      rw [hroot]; exact List.contains_iff_mem.mpr hwaitsPipe
    have hwf' := nestedReorgWF_preserves_splitPendingMutBorrow hwf hloan hia_loan hbor hnotInBor hnotInAbs hborTy hvalid
      hupd₁ hupd₂ hroot hfind_outer hpipe habs_ne_pipe hpending huniqLoan huniqPipe hnoOtherPend hsplitOK
      hwaits_bool hnoDupPipeProj hvars_ρ
    have hchild_outer_waits : ∀ c ∈ A_outer.waitsOn, Ω.edgeChildTysOf c A_outer.absId = ctx.edgeChildTys c A_outer.absId := by
      intro c hc
      obtain ⟨C, hC_mem, hC_id⟩ := hwf.waitsTargetsExist A_outer hA_outer_mem c hc
      have hfind_c : Ω.findAbs? c = some C := by
        rw [← hC_id]; exact findAbs?_eq_some_of_mem_nodup habs_nodup hC_mem
      dsimp only [State.edgeChildTysOf]; rw [hfind_c]
      exact ((hdag C hC_mem).2.2.1 A_outer.absId).symm.trans (congrArg (fun p => ctx.edgeChildTys p A_outer.absId) hC_id)
    have hchild_outer_eq : A_outer.allInSlotData Ω.edgeChildTysOf = A_outer.allInSlotData ctx.edgeChildTys ∧
        A_outer'.allInSlotData Ω.edgeChildTysOf = A_outer'.allInSlotData ctx.edgeChildTys := by
      have hfm : ∀ {α β : Type} {l : List α} {f g : α → List β},
          (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
        intro α β l f g h; induction l with
        | nil => rfl
        | cons x xs ih => simp [h x (.head _), ih fun y hy => h y (.tail _ hy)]
      have hco : A_outer.childOutSlotData Ω.edgeChildTysOf = A_outer.childOutSlotData ctx.edgeChildTys := by
        dsimp only [RegionAbs.childOutSlotData]
        exact hfm fun c hc => by rw [hchild_outer_waits c hc]
      have hco' : A_outer'.childOutSlotData Ω.edgeChildTysOf = A_outer'.childOutSlotData ctx.edgeChildTys := hco
      exact ⟨by dsimp only [RegionAbs.allInSlotData]; rw [hco],
             by dsimp only [RegionAbs.allInSlotData]; rw [hco']⟩
    have hnd_in_outer : (A_outer.allInSlotData ctx.edgeChildTys).Nodup :=
      allInSlotData_nodup ctx.edgeChildTys (hwf.inSlotNodup A_outer hA_outer_mem)
        (hwf.pendingInSlotNodup A_outer hA_outer_mem) (hwf.waitsNodup A_outer hA_outer_mem)
    have hA_outer'_mem : A_outer' ∈ Ω_fin.abs := by
      dsimp only [Ω_fin, State.updateAbsNoPureShr, State.updateAbs]
      have hmem₂ : A_outer' ∈ ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl')).abs :=
        List.mem_of_find?_eq_some hfind_outer'
      have hid_o' : A_outer'.absId = absId := hA_outer_id
      exact List.mem_map.mpr ⟨A_outer', List.mem_map.mpr ⟨A_outer', hmem₂, by simp [hid_o', beq_false_of_ne habs_ne_pipe]⟩,
        by simp [hid_o', beq_false_of_ne habs_ne_pipe]⟩
    have hA_pipe'_mem : A_pipe' ∈ Ω_fin.abs := by
      dsimp only [Ω_fin, State.updateAbsNoPureShr, State.updateAbs]
      refine List.mem_map.mpr ⟨{ A_pipe with vals := A_pipe.vals ++ pipe_vals, projs := pre_p ++ suf_p ++ pipe_projs },
        List.mem_map.mpr ⟨A_pipe, List.mem_of_find?_eq_some hpipe, by
          dsimp only [pipe_vals, pipe_projs]; simp [hAp_id]⟩, ?_⟩
      dsimp only [A_pipe', pipe_vals, pipe_projs]
      simp [hAp_id]
    have hnd_in_outer' : (A_outer'.allInSlotData ctx.edgeChildTys).Nodup :=
      allInSlotData_nodup ctx.edgeChildTys (hwf'.inSlotNodup A_outer' hA_outer'_mem)
        (hwf'.pendingInSlotNodup A_outer' hA_outer'_mem) (hwf'.waitsNodup A_outer' hA_outer'_mem)
    have hnd_in_pipe : (A_pipe.allInSlotData ctx.edgeChildTys).Nodup :=
      allInSlotData_nodup ctx.edgeChildTys (hwf.inSlotNodup A_pipe hAp_mem)
        (hwf.pendingInSlotNodup A_pipe hAp_mem) (hwf.waitsNodup A_pipe hAp_mem)
    have hnd_out_pipe : A_pipe.allOutSlotData.Nodup :=
      allOutSlotData_nodup (hwf.outSlotNodup A_pipe hAp_mem) (hwf.pendingOutSlotNodup A_pipe hAp_mem)
    have hnd_out_pipe' : A_pipe'.allOutSlotData.Nodup :=
      allOutSlotData_nodup (hwf'.outSlotNodup A_pipe' hA_pipe'_mem) (hwf'.pendingOutSlotNodup A_pipe' hA_pipe'_mem)
    have hno_ℓ' : (SlotKey.loan ℓ, eraseTyData τ_in) ∉ A_outer'.allInSlotData ctx.edgeChildTys := by
      intro hm_ℓ
      dsimp only [RegionAbs.allInSlotData] at hm_ℓ
      rcases List.mem_append.mp hm_ℓ with hm1 | hm2
      · rcases List.mem_append.mp hm1 with hm_in | hm_pl
        · dsimp only [RegionAbs.inSlotData] at hm_in
          rcases List.mem_append.mp hm_in with hm_l | hm_p
          · rw [loansMutData_eq_map' A_outer'] at hm_l
            obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm_l
            have hp1 : p.1 = ℓ := SlotKey.loan.inj (Prod.mk.inj hpe).1
            have hle_rl : 1 ≤ nestedCountLoanMut ℓ v_rl := by
              have h1 := val_lookup_cnt_le' (cnt := nestedCountLoanMut ℓ)
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_l
              simpa [nestedCountLoanMut] using h1
            have hle_gb_rb : nestedCountLoanMut ℓ v_gb ≤ nestedCountLoanMut ℓ v_rb := by
              have h1 := val_lookup_cnt_le' (cnt := nestedCountLoanMut ℓ)
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_b
              simpa [nestedCountLoanMut] using h1
            have hle_outer_gb : ∀ {v : Val} {τ : Ty},
                nestedCountLoanMut ℓ (splitPendingByTy R_reg v τ).1 ≤ nestedCountLoanMut ℓ v := by
              intro v τ; induction v generalizing τ with
              | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowRes _ _ | ignored _ =>
                cases τ <;> simp [splitPendingByTy, nestedCountLoanMut]
              | borrowShr _ _ =>
                cases τ with
                | ref _ _ => dsimp only [splitPendingByTy]; split <;> simp [nestedCountLoanMut]
                | _ => simp [splitPendingByTy, nestedCountLoanMut]
              | loanMut _ _ =>
                cases τ with
                | refMut _ _ =>
                  dsimp only [splitPendingByTy]; split <;> (dsimp only; simp [nestedCountLoanMut])
                | _ => simp [splitPendingByTy, nestedCountLoanMut]
              | symB _ _ => dsimp only [splitPendingByTy]; split <;> simp [nestedCountLoanMut]
              | left w _ ih | right w _ ih => cases τ <;> simp [splitPendingByTy, nestedCountLoanMut]; exact ih
              | loanShr _ w ih => cases τ <;> simp [splitPendingByTy, nestedCountLoanMut]
              | pair v₀ v₁ ih₀ ih₁ =>
                cases τ with
                | pair _ _ => simp only [splitPendingByTy, nestedCountLoanMut]; exact Nat.add_le_add ih₀ ih₁
                | _ => simp [splitPendingByTy]
              | borrowMut _ w ih =>
                cases τ with
                | refMut _ _ => dsimp only [splitPendingByTy]; split <;> simp [nestedCountLoanMut] <;> exact ih
                | _ => simp [splitPendingByTy]
            have hadd := valHole_additive_gen' (cnt := nestedCountLoanMut ℓ)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => Nat.add_comm _ _) (fun _ _ => rfl) hvl_l hvu_l
            have hamo_l := hwf.uniqueLoanMut ℓ
            have hsum_wf := hamo_l.2.2.1
            have hdisj_l := hamo_l.2.2.2
            have hle_abs : (A_outer.vals.map (nestedCountLoanMut ℓ)).sum ≤ absSumCnt (nestedCountLoanMut ℓ) Ω.abs :=
              absSumCnt_mem_le' hA_outer_mem
            have hsplit_sum : (A_outer.vals.map (nestedCountLoanMut ℓ)).sum =
                ((A_outer.vals.take idx).map (nestedCountLoanMut ℓ)).sum + nestedCountLoanMut ℓ v_rl +
                ((A_outer.vals.drop (idx + 1)).map (nestedCountLoanMut ℓ)).sum := by
              conv => lhs; rw [list_split_getElem hidx]
              simp [List.map_append, List.sum_append, Nat.add_assoc]
            have hset_sum : (A_outer'.vals.map (nestedCountLoanMut ℓ)).sum =
                ((A_outer.vals.take idx).map (nestedCountLoanMut ℓ)).sum + nestedCountLoanMut ℓ v_rl' +
                ((A_outer.vals.drop (idx + 1)).map (nestedCountLoanMut ℓ)).sum := by
              dsimp only [A_outer']; rw [list_set_split_getElem hidx]; simp [List.map_append, List.sum_append, Nat.add_assoc]
            have hrb0 : nestedCountLoanMut ℓ v_rb = 0 := by
              by_cases hrb : nestedCountLoanMut ℓ v_rb = 0
              · exact hrb
              · exfalso; exact hdisj_l ⟨⟨id_b, v_rb, hget_b, by omega⟩, by omega⟩
            have hgb0 : nestedCountLoanMut ℓ v_gb = 0 := by omega
            have houter0 : nestedCountLoanMut ℓ v_outer = 0 := Nat.le_zero.mp (Nat.le_trans hle_outer_gb (Nat.le_of_eq hgb0))
            have hcnt0 : (A_outer'.vals.map (nestedCountLoanMut ℓ)).sum = 0 := by
              have h0 : nestedCountLoanMut ℓ (.loanMut ℓ τ_in) = 1 := by simp [nestedCountLoanMut]
              rw [h0, houter0] at hadd
              have h1 : nestedCountLoanMut ℓ v_rl' = 0 := by omega
              rw [hset_sum, h1]; omega
            obtain ⟨p', hp', hpe'⟩ := List.mem_map.mp hp
            have hp'1 : p'.1 = ℓ := (Prod.mk.inj hpe').1.trans hp1
            obtain ⟨u, hu, hup⟩ := List.mem_flatMap.mp hp'
            have hu_pos : 1 ≤ nestedCountLoanMut ℓ u := by
              clear hcnt0 hle_rl hle_gb_rb hle_outer_gb hadd hamo_l hsum_wf hdisj_l hle_abs hsplit_sum hset_sum hrb0 hgb0 houter0 hu
              induction u with
              | loanMut ℓ' _ =>
                simp only [activeLoanMutTys, List.mem_singleton] at hup
                subst hup; dsimp only at hp'1; simp [nestedCountLoanMut, hp'1]
              | pair a b iha ihb =>
                simp only [activeLoanMutTys, List.mem_append] at hup
                simp only [nestedCountLoanMut]
                rcases hup with ha | hb
                · have := iha ha; omega
                · have := ihb hb; omega
              | left w _ ih | right w _ ih | borrowMut _ w ih | loanShr _ w ih =>
                simp only [activeLoanMutTys] at hup; exact ih hup
              | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
              | sym _ _ | symB _ _ | ignored _ => simp [activeLoanMutTys] at hup
            have hu_le : nestedCountLoanMut ℓ u ≤ (A_outer'.vals.map (nestedCountLoanMut ℓ)).sum := by
              clear hup hcnt0
              have hgo : ∀ xs : List Val, u ∈ xs → nestedCountLoanMut ℓ u ≤ (xs.map (nestedCountLoanMut ℓ)).sum := by
                intro xs hmem; induction xs with
                | nil => cases hmem
                | cons x xs ih =>
                  simp only [List.map_cons, List.sum_cons]
                  rcases List.mem_cons.mp hmem with rfl | htl
                  · omega
                  · have := ih htl; omega
              exact hgo A_outer'.vals hu
            omega
          · obtain ⟨q, _, hqe⟩ := List.mem_filterMap.mp hm_p
            cases q <;> simp [AbsProj.projLoansSlotData?] at hqe
        · obtain ⟨_, _, hEq⟩ := mem_pendingProjLoansData_slotKey hm_pl; cases hEq
      · obtain ⟨_, _, hEq⟩ := mem_childOutSlotData_slotKey hm2; cases hEq
    have hno_ℓ_gb : v_gb.countLoanMut ℓ = 0 := by
      have hamo_ℓ := hwf.uniqueLoanMut ℓ
      have hdisj_ℓ := hamo_ℓ.2.2.2
      have hle_rl : 1 ≤ nestedCountLoanMut ℓ v_rl := by
        have h1 := val_lookup_cnt_le' (cnt := nestedCountLoanMut ℓ)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_l
        simpa [nestedCountLoanMut] using h1
      have hle_abs : (A_outer.vals.map (nestedCountLoanMut ℓ)).sum ≤ absSumCnt (nestedCountLoanMut ℓ) Ω.abs :=
        absSumCnt_mem_le' hA_outer_mem
      have hsplit_sum : (A_outer.vals.map (nestedCountLoanMut ℓ)).sum =
          ((A_outer.vals.take idx).map (nestedCountLoanMut ℓ)).sum + nestedCountLoanMut ℓ v_rl +
          ((A_outer.vals.drop (idx + 1)).map (nestedCountLoanMut ℓ)).sum := by
        conv => lhs; rw [list_split_getElem hidx]
        simp [List.map_append, List.sum_append, Nat.add_assoc]
      have hrb0 : nestedCountLoanMut ℓ v_rb = 0 := by
        by_cases hrb : nestedCountLoanMut ℓ v_rb = 0
        · exact hrb
        · exfalso; exact hdisj_ℓ ⟨⟨id_b, v_rb, hget_b, by omega⟩, by omega⟩
      have hle_gb_rb : nestedCountLoanMut ℓ v_gb ≤ nestedCountLoanMut ℓ v_rb := by
        have h1 := val_lookup_cnt_le' (cnt := nestedCountLoanMut ℓ)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_b
        simpa [nestedCountLoanMut] using h1
      have hle_c := countLoanMut_le_nestedCountLoanMut ℓ v_gb
      omega
    have huniq_l_gb : ∀ ℓ_r, v_gb.countLoanMut ℓ_r ≤ 1 := fun ℓ_r =>
      Nat.le_trans (countLoanMut_le_nestedCountLoanMut ℓ_r v_gb) (Nat.le_trans (by
        have := val_lookup_cnt_le' (cnt := nestedCountLoanMut ℓ_r)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_b
        simpa [nestedCountLoanMut] using this) ((hwf.uniqueLoanMut ℓ_r).1 id_b v_rb hget_b))
    let keys := outerNestedLoanIds R_reg v_gb τ_in
    have hnd_keys : keys.Nodup := outerNestedLoanIds_nodup huniq_l_gb
    ihave Halloc : LLBC.Iris.LUpd (GF := GF) γt M (iprop(∃ γOf : Loan → GName,
        [∗list] ℓ₁ ∈ keys, Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val))) $$ []
    · iapply (LLBC.Iris.LUpd_bupd (P := iprop(emp)) (by
        iintro Hth _
        imod (allocSplitLoanGhostMaps hnd_keys) with ⟨%γOf, Hauths⟩
        imodintro
        isplitl [Hth]
        · iexact Hth
        · iexists γOf; iexact Hauths))
      ipureintro; trivial
    imod Halloc with ⟨%γOf, Hauths⟩
    let ctx' := splitLoanCtx ctx keys γOf
    have hno_l_all : ∀ B ∈ Ω.abs, ∀ p ∈ regionAbsLoanMutTys B, isNestedMutSlot p.2 = Bool.true → p.1 ∉ keys := by
      intro B hB p hp _ hmem_k
      have hc_gb : 1 ≤ v_gb.countLoanMut p.1 := outerNestedLoanIds_mem_count_pos hmem_k
      have hc_rb : 1 ≤ nestedCountLoanMut p.1 v_rb := by
        have h1 := val_lookup_cnt_le' (cnt := nestedCountLoanMut p.1)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_b
        have h2 := countLoanMut_le_nestedCountLoanMut p.1 v_gb
        simp only [nestedCountLoanMut] at h1; omega
      have hdisj_p := (hwf.uniqueLoanMut p.1).2.2.2
      have hzero_abs : absSumCnt (nestedCountLoanMut p.1) Ω.abs = 0 := by
        by_cases h0 : absSumCnt (nestedCountLoanMut p.1) Ω.abs = 0
        · exact h0
        · exfalso; exact hdisj_p ⟨⟨id_b, v_rb, hget_b, hc_rb⟩, by omega⟩
      have hle_B : (B.vals.map (nestedCountLoanMut p.1)).sum ≤ absSumCnt (nestedCountLoanMut p.1) Ω.abs :=
        absSumCnt_mem_le' hB
      have hB_pos : 1 ≤ (B.vals.map (nestedCountLoanMut p.1)).sum := by
        obtain ⟨u, hu, hup⟩ := List.mem_flatMap.mp hp
        have hu_pos : 1 ≤ nestedCountLoanMut p.1 u := by
          clear hzero_abs hle_B hc_gb hc_rb hdisj_p hmem_k hu
          revert hup
          induction u with
          | loanMut ℓ' _ =>
            intro hup; simp only [activeLoanMutTys, List.mem_singleton] at hup
            subst hup; simp [nestedCountLoanMut]
          | pair a b iha ihb =>
            intro hup; simp only [activeLoanMutTys, List.mem_append] at hup
            simp only [nestedCountLoanMut]
            rcases hup with ha | hb
            · have := iha ha; omega
            · have := ihb hb; omega
          | left w _ ih | right w _ ih | borrowMut _ w ih | loanShr _ w ih =>
            intro hup; simp only [activeLoanMutTys] at hup; exact ih hup
          | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
          | sym _ _ | symB _ _ | ignored _ => intro hup; simp [activeLoanMutTys] at hup
        have hle_u : nestedCountLoanMut p.1 u ≤ (B.vals.map (nestedCountLoanMut p.1)).sum := by
          clear hzero_abs hle_B hup hu_pos
          generalize B.vals = vs at hu ⊢
          induction vs with
          | nil => cases hu
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hu with rfl | htl
            · omega
            · have := ih htl; omega
        omega
      omega
    have hnoOtherPend_nonPipe : ∀ B ∈ Ω.abs, B.absId ≠ pipeId →
        ∀ p ∈ B.projs, ¬ (p.isPendingProjBorrows = Bool.true ∧
          ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ pipe_projs ∧ p.containsLoan ℓ' = Bool.true) := by
      intro B hB hne p hp hbad
      have hif : ∀ (C : RegionAbs), C.absId ≠ pipeId →
          (if C.absId == pipeId then pre_p ++ suf_p else C.projs) = C.projs := fun C hC => by
        simp [beq_false_of_ne hC]
      by_cases h1 : B.absId = absId
      · have hBA := abs_eq_of_nodup habs_nodup hB hA_outer_mem (h1.trans hA_outer_id.symm)
        rw [hBA] at hp hne
        have hAo' : A_outer' ∈ ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl')).abs :=
          List.mem_map.mpr ⟨A_outer, hA_outer_mem, by dsimp only [A_outer']; simp [hA_outer_id]⟩
        exact hnoOtherPend A_outer' hAo' p (by rw [hif A_outer' (by simpa [A_outer'] using hne)]; exact hp)
          ⟨hbad.1, .inr hbad.2⟩
      · have hB₂ : B ∈ ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl')).abs :=
          List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne h1]⟩
        exact hnoOtherPend B hB₂ p (by rw [hif B hne]; exact hp) ⟨hbad.1, .inr hbad.2⟩
    have hnoOtherPend_pipe : ∀ p ∈ pre_p ++ suf_p,
        ¬ (p.isPendingProjBorrows = Bool.true ∧
          ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ pipe_projs ∧ p.containsLoan ℓ' = Bool.true) := by
      intro p hp hbad
      have hAp_mem₂ : A_pipe ∈ ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl')).abs :=
        List.mem_of_find?_eq_some hpipe
      have hif : (if A_pipe.absId == pipeId then pre_p ++ suf_p else A_pipe.projs) = pre_p ++ suf_p := by
        simp [hAp_id]
      exact hnoOtherPend A_pipe hAp_mem₂ p (by rw [hif]; exact hp) ⟨hbad.1, .inr hbad.2⟩
    have hno_p_outer : ∀ B ∈ Ω.abs, B.absId ≠ pipeId →
        ∀ ℓ_r τ_r R_r, .pendingProjBorrows ℓ_r τ_r R_r ∈ B.projs → ℓ_r ∉ keys := by
      intro B hB hne ℓ_r τ_r R_r hp hk
      obtain ⟨τ', hpp⟩ := mem_pipeProjs_pending_of_mem_ids hk
      exact hnoOtherPend_nonPipe B hB hne (.pendingProjBorrows ℓ_r τ_r R_r) hp
        ⟨rfl, ℓ_r, τ', R_reg, hpp, by simp [AbsProj.containsLoan]⟩
    have hno_p_pipe : ∀ ℓ_r τ_r R_r, .pendingProjBorrows ℓ_r τ_r R_r ∈ A_pipe.projs → ℓ_r ∉ keys := by
      intro ℓ_r τ_r R_r hp hk
      obtain ⟨τ', hpp⟩ := mem_pipeProjs_pending_of_mem_ids hk
      rw [hpending, List.append_assoc] at hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hpre | (heq | hsuf)
      · exact hnoOtherPend_pipe (.pendingProjBorrows ℓ_r τ_r R_r) (List.mem_append_left _ hpre)
          ⟨rfl, ℓ_r, τ', R_reg, hpp, by simp [AbsProj.containsLoan]⟩
      · obtain ⟨rfl, _, _⟩ := AbsProj.pendingProjBorrows.inj heq
        have hc := outerNestedLoanIds_mem_count_pos hk
        omega
      · exact hnoOtherPend_pipe (.pendingProjBorrows ℓ_r τ_r R_r) (List.mem_append_right _ hsuf)
          ⟨rfl, ℓ_r, τ', R_reg, hpp, by simp [AbsProj.containsLoan]⟩
    ihave HA_outer_tr : OwnAbsEntryNested γt M L S S_sym ρ ctx' (fracsReq A_outer.absId) (fracsOut A_outer.absId)
        A_outer (edgesExtraOuts edges A_outer.absId) (edgesExtraIns edges A_outer.absId)
        (edgesExtraShrOuts edges A_outer.absId) (edgesExtraShrIns edges A_outer.absId) $$ [HA_outer]
    · iapply (OwnAbsEntryNested.splitLoanCtx_transfer (hno_l_all A_outer hA_outer_mem)
        (hno_p_outer A_outer hA_outer_mem (hA_outer_id ▸ habs_ne_pipe))) $$ HA_outer
    ihave HA_pipe_tr : OwnAbsEntryNested γt M L S S_sym ρ ctx' (fracsReq A_pipe.absId) (fracsOut A_pipe.absId)
        A_pipe (edgesExtraOuts edges A_pipe.absId) (edgesExtraIns edges A_pipe.absId)
        (edgesExtraShrOuts edges A_pipe.absId) (edgesExtraShrIns edges A_pipe.absId) $$ [HA_pipe]
    · iapply (OwnAbsEntryNested.splitLoanCtx_transfer (hno_l_all A_pipe hAp_mem) hno_p_pipe) $$ HA_pipe
    ihave Habs_rest₂_tr : OwnAbsListNested γt M L S S_sym ρ ctx' fracsReq fracsOut
        ((Ω.abs.filter fun B => B.absId != A_outer.absId).filter fun B => B.absId != A_pipe.absId)
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs_rest₂]
    · iapply (OwnAbsListNested.splitLoanCtx_transfer
        (fun B hB => hno_l_all B (List.mem_filter.mp (List.mem_filter.mp hB).1).1)
        (fun B hB => by
          have hBf := List.mem_filter.mp hB
          have hBm := (List.mem_filter.mp hBf.1).1
          have hne : B.absId ≠ pipeId := hAp_id ▸ bne_iff_ne.mp hBf.2
          exact hno_p_outer B hBm hne)) $$ Habs_rest₂
    let P : List DataVal → IProp GF := fun _ =>
      iprop(∃ v_full,
        ⌜OuterLoansMatch R_reg L S_sym v_gb τ_in v_tpl v_full shr_full⌝ ∗
        ([∗list] q ∈ outerNestedLoanVals R_reg v_gb τ_in v_full,
          splitLoanGhostElem (γOf q.1) q.2.2) ∗
        ∃ dv_loan, ctx'.resLoan ℓ v_full shr_full dv_loan)
    let edge : HandoffEdge GF := ⟨absId, pipeId, P, iprop(emp)⟩
    let edges' := edges ++ [edge]
    have hback_outer' : ∃ oldB, ρ.getBack A_outer.absId = some oldB ∧
        ρ'.getBack A_outer.absId = some (fun remVals =>
          let remTable := (A_outer'.allInSlotData ctx.edgeChildTys).zip remVals
          let dv_loan := outerMergeLoansVal remTable v_outer dv_v
          let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
          oldB ((A_outer.allInSlotData ctx.edgeChildTys).map (lookupSlotDataVal fullTable) ++
            remVals.drop (A_outer'.allInSlotData ctx.edgeChildTys).length)) := by
      refine ⟨backOuter, hA_outer_id ▸ hback_outer, ?_⟩
      rw [hA_outer_id]; simp [ρ', SemEnv.getBack_setBack, habs_ne_pipe, backOuter',
        hchild_outer_eq.1, hchild_outer_eq.2]
    have hback_pipe' : ∃ oldB, ρ.getBack A_pipe.absId = some oldB ∧
        ρ'.getBack A_pipe.absId = some (fun pipeInVals =>
          LeanDev.ITree.ITree.bind (oldB pipeInVals) fun pipeOutVals =>
            let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
            let dv_pending := match giveBackDataTy? R_reg τ_in with
              | some dty => lookupSlotDataVal oldOutTable (.pending ℓ R_reg, dty)
              | none => .lit .unit
            let extraOut := pipeResolvedOutTable R_reg dv_pending v_gb τ_in
            .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
              pipeOutVals.drop A_pipe.allOutSlotData.length)) := by
      refine ⟨backPipe, hAp_id ▸ hback_pipe, ?_⟩
      rw [hAp_id]; simp [ρ', SemEnv.getBack_setBack, backPipe']
    ihave HA_outer' := splitPendingOuter hsplitOK hborTy hm_gb hidx hvl_l hvu_l
      (hwf.absNoNestedRef A_outer hA_outer_mem v_rl (List.mem_of_getElem? hidx))
      hnd_in_outer hnd_in_outer' hno_ℓ' hctxWF (fun _ h => h) hback_outer' $$ HA_outer_tr Hmut_ℓ Hshr_ℓ Hauths
    have huniq_b_gb : ∀ ℓ_b, v_gb.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b =>
      Nat.le_trans (by
        have := val_lookup_cnt_le' (cnt := Val.countBorrowMut ℓ_b)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => by dsimp only [Val.countBorrowMut]; omega) (fun _ _ => rfl) hvl_b
        simp only [Val.countBorrowMut] at this; omega) ((hwf.uniqueBorrowMut ℓ_b).1 id_b v_rb hget_b)
    have huniq_s_gb : ∀ σ, nestedCountSym σ v_gb ≤ 1 := fun σ =>
      Nat.le_trans (by
        have := val_lookup_cnt_le' (cnt := nestedCountSym σ)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_b
        simp only [nestedCountSym] at this; exact this) ((hwf.uniqueSym σ).1 id_b v_rb hget_b)
    have huniq_b_disj : ∀ ℓ_b, (A_pipe.vals.map (Val.countBorrowMut ℓ_b)).sum + v_gb.countBorrowMut ℓ_b ≤ 1 := by
      intro ℓ_b
      have hamo_b := hwf.uniqueBorrowMut ℓ_b
      have hrb_le := hamo_b.1 id_b v_rb hget_b
      have hle_gb : v_gb.countBorrowMut ℓ_b ≤ v_rb.countBorrowMut ℓ_b := by
        have := val_lookup_cnt_le' (cnt := Val.countBorrowMut ℓ_b)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => by dsimp only [Val.countBorrowMut]; omega) (fun _ _ => rfl) hvl_b
        simp only [Val.countBorrowMut] at this; omega
      have hle_abs : (A_pipe.vals.map (Val.countBorrowMut ℓ_b)).sum ≤ absSumCnt (Val.countBorrowMut ℓ_b) Ω.abs :=
        absSumCnt_mem_le' hAp_mem
      have hsum := hamo_b.2.2.1
      have hdisj_b := hamo_b.2.2.2
      by_cases h0 : v_gb.countBorrowMut ℓ_b = 0
      · omega
      · have h0abs : absSumCnt (Val.countBorrowMut ℓ_b) Ω.abs = 0 := by
          by_cases h0a : absSumCnt (Val.countBorrowMut ℓ_b) Ω.abs = 0
          · exact h0a
          · exfalso; exact hdisj_b ⟨⟨id_b, v_rb, hget_b, by omega⟩, by omega⟩
        omega
    ihave HA_pipe' := splitPendingPipe hpending hsplitOK hm_gb hctxWF (fun _ h => h)
      hnoDupPipeProj hnoOtherPend_pipe huniq_b_gb huniq_s_gb huniq_l_gb hno_ℓ_gb
      huniq_b_disj hnd_in_pipe hnd_out_pipe hnd_out_pipe' hwaitsPipe hback_pipe' $$ HA_pipe_tr
    have hrest_eo : ∀ B ∈ Ω.abs, B.absId ≠ A_outer.absId → B.absId ≠ A_pipe.absId →
        edgesExtraOuts edges' B.absId = edgesExtraOuts edges B.absId := fun B _ hno _ =>
      edgesExtraOuts_append_singleton_ne_prod edges edge (by dsimp only [edge]; rw [← hA_outer_id]; exact hno)
    have hrest_ei : ∀ B ∈ Ω.abs, B.absId ≠ A_outer.absId → B.absId ≠ A_pipe.absId →
        edgesExtraIns edges' B.absId = edgesExtraIns edges B.absId := fun B _ _ hnp =>
      edgesExtraIns_append_singleton_ne_cons edges edge (by dsimp only [edge]; rw [← hAp_id]; exact hnp)
    have hrest_eso : ∀ B ∈ Ω.abs, B.absId ≠ A_outer.absId → B.absId ≠ A_pipe.absId →
        edgesExtraShrOuts edges' B.absId = edgesExtraShrOuts edges B.absId := fun B _ hno _ =>
      edgesExtraShrOuts_append_singleton_ne_prod edges edge (by dsimp only [edge]; rw [← hA_outer_id]; exact hno)
    have hrest_esi : ∀ B ∈ Ω.abs, B.absId ≠ A_outer.absId → B.absId ≠ A_pipe.absId →
        edgesExtraShrIns edges' B.absId = edgesExtraShrIns edges B.absId := fun B _ _ hnp =>
      edgesExtraShrIns_append_singleton_ne_cons edges edge (by dsimp only [edge]; rw [← hAp_id]; exact hnp)
    have houter_eo : edgesExtraOuts edges' A_outer.absId = edgesExtraOuts edges A_outer.absId ++ [(pipeId, P)] := by
      rw [hA_outer_id]; exact edgesExtraOuts_append_singleton_prod edges edge
    have houter_ei : edgesExtraIns edges' A_outer.absId = edgesExtraIns edges A_outer.absId := by
      rw [hA_outer_id]; exact edgesExtraIns_append_singleton_ne_cons edges edge habs_ne_pipe
    have houter_eso : edgesExtraShrOuts edges' A_outer.absId = edgesExtraShrOuts edges A_outer.absId ++ [(pipeId, iprop(emp))] := by
      rw [hA_outer_id]; exact edgesExtraShrOuts_append_singleton_prod edges edge
    have houter_esi : edgesExtraShrIns edges' A_outer.absId = edgesExtraShrIns edges A_outer.absId := by
      rw [hA_outer_id]; exact edgesExtraShrIns_append_singleton_ne_cons edges edge habs_ne_pipe
    have hpipe_eo : edgesExtraOuts edges' A_pipe.absId = edgesExtraOuts edges A_pipe.absId := by
      rw [hAp_id]; exact edgesExtraOuts_append_singleton_ne_prod edges edge habs_ne_pipe.symm
    have hpipe_ei : edgesExtraIns edges' A_pipe.absId = edgesExtraIns edges A_pipe.absId ++ [(absId, P)] := by
      rw [hAp_id]; exact edgesExtraIns_append_singleton_cons edges edge
    have hpipe_eso : edgesExtraShrOuts edges' A_pipe.absId = edgesExtraShrOuts edges A_pipe.absId := by
      rw [hAp_id]; exact edgesExtraShrOuts_append_singleton_ne_prod edges edge habs_ne_pipe.symm
    have hpipe_esi : edgesExtraShrIns edges' A_pipe.absId = edgesExtraShrIns edges A_pipe.absId ++ [(absId, iprop(emp))] := by
      rw [hAp_id]; exact edgesExtraShrIns_append_singleton_cons edges edge
    have hback_rest : ∀ B ∈ (Ω.abs.filter fun B => B.absId != A_outer.absId).filter fun B => B.absId != A_pipe.absId,
        ρ'.getBack B.absId = ρ.getBack B.absId := fun B hB => by
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hB
      have hno : B.absId ≠ absId := hA_outer_id ▸ hB.1.2
      have hnp : B.absId ≠ pipeId := hAp_id ▸ hB.2
      simp [ρ', SemEnv.getBack_setBack, hno, hnp]
    ihave Habs_rest₂' : OwnAbsListNested γt M L S S_sym ρ' ctx' fracsReq fracsOut
        ((Ω.abs.filter fun B => B.absId != A_outer.absId).filter fun B => B.absId != A_pipe.absId)
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs_rest₂_tr]
    · iapply (OwnAbsListNested.congr_env hback_rest) $$ Habs_rest₂_tr
    have hΩ_fin_abs_eq : Ω_fin.abs =
        ((Ω.abs.map fun B => if B.absId == A_outer.absId then A_outer' else B).map fun B =>
          if B.absId == A_pipe.absId then A_pipe' else B) := by
      dsimp only [Ω_fin, State.updateAbsNoPureShr, State.updateAbs, State.updateAbsVals, State.set]
      rw [hA_outer_id, hAp_id, List.map_map, List.map_map, List.map_map]
      apply List.map_congr_left; intro B hB
      dsimp only [Function.comp_def]
      by_cases hb1 : B.absId = absId
      · have hBA : B = A_outer := abs_eq_of_nodup habs_nodup hB hA_outer_mem (hb1.trans hA_outer_id.symm)
        rw [hBA]; simp [hA_outer_id, beq_false_of_ne habs_ne_pipe, A_outer']
      · by_cases hb2 : B.absId = pipeId
        · have hBP : B = A_pipe := abs_eq_of_nodup habs_nodup hB hAp_mem (hb2.trans hAp_id.symm)
          rw [hBP]; dsimp only [A_pipe', pipe_vals, pipe_projs]
          simp [hAp_id, beq_false_of_ne habs_ne_pipe.symm]
        · simp [hb1, hb2]
    let fracsEnv' : Ident → FracMap := fun id' => if id' == id_b then f_ctx_b else fracsEnv id'
    let fracsOut' : AbsId → FracMap := fun aid => if aid == pipeId then FracMap.add (fracsOut pipeId) f_bor else fracsOut aid
    have hrest_fo : ∀ B ∈ Ω.abs, B.absId ≠ A_outer.absId → B.absId ≠ A_pipe.absId →
        fracsOut' B.absId = fracsOut B.absId := fun B _ _ hnp => by
      dsimp only [fracsOut']; rw [beq_false_of_ne (hAp_id ▸ hnp)]; rfl
    ihave HA_outer'' : OwnAbsEntryNested γt M L S S_sym ρ' ctx' (fracsReq A_outer.absId) (fracsOut' A_outer.absId)
        A_outer' (edgesExtraOuts edges' A_outer.absId) (edgesExtraIns edges' A_outer.absId)
        (edgesExtraShrOuts edges' A_outer.absId) (edgesExtraShrIns edges' A_outer.absId) $$ [HA_outer']
    · have hfo_outer : fracsOut' A_outer.absId = fracsOut A_outer.absId := by
        dsimp only [fracsOut']; simp [hA_outer_id, beq_false_of_ne habs_ne_pipe]
      rw [hfo_outer, houter_eo, houter_ei, houter_eso, houter_esi]
      iexact HA_outer'
    ihave HA_pipe'' : OwnAbsEntryNested γt M L S S_sym ρ' ctx' (fracsReq A_pipe.absId) (fracsOut' A_pipe.absId)
        A_pipe' (edgesExtraOuts edges' A_pipe.absId) (edgesExtraIns edges' A_pipe.absId)
        (edgesExtraShrOuts edges' A_pipe.absId) (edgesExtraShrIns edges' A_pipe.absId) $$ [HA_pipe']
    · have hfo_pipe : fracsOut' A_pipe.absId = FracMap.add (fracsOut A_pipe.absId) f_bor := by
        dsimp only [fracsOut']; simp [hAp_id]
      rw [hfo_pipe, hpipe_eo, hpipe_ei, hpipe_eso, hpipe_esi]
      iexact HA_pipe'
    ihave Habs' : OwnAbsListNested γt M L S S_sym ρ' ctx' fracsReq fracsOut' Ω_fin.abs
        (edgesExtraOuts edges') (edgesExtraIns edges')
        (edgesExtraShrOuts edges') (edgesExtraShrIns edges') $$ [HA_outer'' HA_pipe'' Habs_rest₂']
    · rw [hΩ_fin_abs_eq]
      iapply (OwnAbsListNested.replace_two_abs (A₁' := A_outer') (A₂' := A_pipe') habs_nodup hA_outer_mem hAp_mem
        (by rw [hA_outer_id, hAp_id]; exact habs_ne_pipe) rfl rfl hrest_fo hrest_eo hrest_ei hrest_eso hrest_esi) $$
        HA_outer'' HA_pipe'' Habs_rest₂'
    ihave Hvf_b'' : OwnValLoanFrac γt L S ρ'.vars (fracsEnv' id_b) (loanFracsEnv id_b)
        v_rb₁ v_b_llbc' hv_rb S_sym $$ [Hvf_b']
    · have hfe_b : fracsEnv' id_b = FracMap.empty.add f_ctx_b := by
        dsimp only [fracsEnv']; simp [FracMap.empty_add]
      dsimp only [ρ', SemEnv.setBack]
      rw [hfe_b, hfl_b_ctx]; iexact Hvf_b'
    have hρ_rb' : ρ'.vars.lookup? (identKey id_b) = some hv_rb := hρ_rb
    ihave Hid_b' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv id_b v_rb₁ $$ [Hpt_b' Hvf_b'']
    · iapply (ownIdEntry_mk_some_loc' hloc_b (fun _ => hρ_rb')) $$ Hpt_b' Hvf_b''
    have hrest_mono : ([∗map] k ↦ w ∈ Iris.Std.delete Ω.env id_b,
        OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv k w) ⊢
        ([∗map] k ↦ w ∈ Iris.Std.delete Ω.env id_b,
        OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv k w) := by
      refine BI.BigSepM.bigSepM_mono (M := StateF) fun {k w} hget => ?_
      have hne_k : k ≠ id_b := fun he => by
        subst he
        rw [Iris.Std.LawfulPartialMap.get?_delete_eq (M := StateF) (m := Ω.env) rfl] at hget
        cases hget
      have hfk : fracsEnv' k = fracsEnv k := by dsimp only [fracsEnv']; simp [beq_false_of_ne hne_k]
      dsimp only [ρ', SemEnv.setBack]
      cases k with
      | var x => dsimp only [OwnIdEntry, OwnVarEntry]; rw [hfk]
      | unnamed u => dsimp only [OwnIdEntry, OwnAnonEntry]; rw [hfk]
    ihave Hrest' : ([∗map] k ↦ w ∈ Iris.Std.delete Ω.env id_b,
        OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv k w) $$ [Hrest]
    · iapply hrest_mono; iexact Hrest
    have hΩ_fin_env_eq : Ω_fin.env = (Ω.set id_b v_rb₁).env := rfl
    ihave Henv' : ([∗map] k ↦ w ∈ Ω_fin.env,
        OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv k w) $$ [Hid_b' Hrest']
    · rw [hΩ_fin_env_eq]; dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2; iframe Hid_b' Hrest'
    -- Pure invariants for `OwnStateNestedFrameAt`:
    have habs_nodup' : (Ω_fin.abs.map RegionAbs.absId).Nodup := hwf'.allUniqueAbs
    have hno_ls_gb : ∀ ℓ', v_gb.containsLoanShr ℓ' = Bool.false :=
      fun ℓ' => congrFun (SplitPendingArgOK.of_hasNoLoansOrBorrows hsplitOK) ℓ'
    have ⟨_, hno_ls_outer, hno_br_outer⟩ := splitPendingByTy_outer_props hsplitOK
    have hpipeV_props := splitPendingByTy_pipeVals_props hsplitOK
    have hpipeP_props := splitPendingByTy_pipeProjs_props (R := R_reg) (v := v_gb) (τ := τ_in)
    have hls_b_eq : ∀ ℓ', v_rb₁.containsLoanShr ℓ' = v_rb.containsLoanShr ℓ' :=
      val_containsLoanShr_update_self_eq' hvl_b hvu_b (fun ℓ' => by simp [Val.containsLoanShr, hno_ls_gb ℓ'])
        (fun _ => by simp [Val.containsLoanShr])
    have hls_rl_eq : ∀ ℓ', v_rl'.containsLoanShr ℓ' = v_rl.containsLoanShr ℓ' :=
      val_containsLoanShr_update_self_eq' hvl_l hvu_l (fun _ => by simp [Val.containsLoanShr]) hno_ls_outer
    have hbr_rl_eq : ∀ ℓ', v_rl'.containsBorrowShrRes ℓ' = v_rl.containsBorrowShrRes ℓ' :=
      val_containsBorrowShrRes_update_self_eq hvl_l hvu_l (fun _ => by simp [Val.containsBorrowShrRes]) hno_br_outer
    have hAbs_cases : ∀ B' ∈ Ω_fin.abs, ∃ B₀ ∈ Ω.abs, B'.absId = B₀.absId ∧
        (B' = B₀ ∨
          (B₀ = A_outer ∧ B' = A_outer' ∧ B'.absId = absId) ∨
          (B₀ = A_pipe ∧ B' = A_pipe' ∧ B'.absId = pipeId)) := by
      intro B' hB'; rw [hΩ_fin_abs_eq] at hB'
      obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.mp hB'
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB₁
      by_cases h1 : B₀.absId = A_outer.absId
      · have hBA := abs_eq_of_nodup habs_nodup hB₀ hA_outer_mem h1
        have hne_oa : A_outer'.absId ≠ A_pipe.absId := by rw [hA_outer_id, hAp_id]; exact habs_ne_pipe
        rw [hBA]
        simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne_oa, Bool.false_eq_true]
        exact ⟨A_outer, hA_outer_mem, rfl, .inr (.inl ⟨rfl, trivial, hA_outer_id⟩)⟩
      · by_cases h2 : B₀.absId = A_pipe.absId
        · have hBP := abs_eq_of_nodup habs_nodup hB₀ hAp_mem h2
          have hne_po : A_pipe.absId ≠ A_outer.absId := by rw [hAp_id, hA_outer_id]; exact habs_ne_pipe.symm
          rw [hBP]
          simp only [beq_false_of_ne hne_po, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          exact ⟨A_pipe, hAp_mem, rfl, .inr (.inr ⟨rfl, trivial, hAp_id⟩)⟩
        · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h2]
          exact ⟨B₀, hB₀, rfl, .inl rfl⟩
    have hls_A_outer' : ∀ ℓ', A_outer'.containsLoanShr ℓ' = A_outer.containsLoanShr ℓ' := fun ℓ' => by
      dsimp only [RegionAbs.containsLoanShr, A_outer']
      rw [list_set_split_getElem hidx]; conv => rhs; rw [list_split_getElem hidx]
      simp [List.any_append, hls_rl_eq ℓ']
    have hbr_A_outer' : ∀ ℓ', A_outer'.containsBorrowShrRes ℓ' = A_outer.containsBorrowShrRes ℓ' := fun ℓ' => by
      dsimp only [RegionAbs.containsBorrowShrRes, A_outer']
      rw [list_set_split_getElem hidx]; conv => rhs; rw [list_split_getElem hidx]
      simp [List.any_append, hbr_rl_eq ℓ']
    have hls_A_pipe' : ∀ ℓ', A_pipe'.containsLoanShr ℓ' = A_pipe.containsLoanShr ℓ' := fun ℓ' => by
      have hpa : pipe_vals.any (fun v => v.containsLoanShr ℓ') = Bool.false := by
        rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h; obtain ⟨w, hw, hc⟩ := h
        rcases hpipeV_props w hw with ⟨_, _, _, _, _, hls, _⟩
        rw [hls ℓ'] at hc; cases hc
      simp [RegionAbs.containsLoanShr, A_pipe', List.any_append, hpa]
    have hbr_A_pipe'_fwd : ∀ ℓ', A_pipe.containsBorrowShrRes ℓ' = Bool.true → A_pipe'.containsBorrowShrRes ℓ' = Bool.true :=
      fun ℓ' h => by
        dsimp only [RegionAbs.containsBorrowShrRes, A_pipe'] at h ⊢
        rw [List.any_append, h, Bool.true_or]
    have hcls_iff : ∀ ℓ', Ω_fin.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ' := fun ℓ' => by
      constructor
      · rintro (⟨id', u', hg', hcs⟩ | ⟨B', hB', hcs⟩)
        · dsimp only [State.get?] at hg'; rw [hΩ_fin_env_eq] at hg'; change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
          by_cases hid : id' = id_b
          · subst hid; rw [State.set_self] at hg'; cases hg'; rw [hls_b_eq] at hcs; exact .inl ⟨id', v_rb, hget_b, hcs⟩
          · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', u', hg', hcs⟩
        · obtain ⟨B₀, hB₀, _, hB_eq⟩ := hAbs_cases B' hB'
          rcases hB_eq with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact .inr ⟨B', hB₀, hcs⟩
          · exact .inr ⟨A_outer, hA_outer_mem, (hls_A_outer' ℓ') ▸ hcs⟩
          · exact .inr ⟨A_pipe, hAp_mem, (hls_A_pipe' ℓ') ▸ hcs⟩
      · rintro (⟨id', u', hg, hcs⟩ | ⟨B, hB, hcs⟩)
        · by_cases hid : id' = id_b
          · subst hid; rw [hget_b] at hg; cases hg
            exact .inl ⟨id', v_rb₁, by dsimp only [State.get?]; rw [hΩ_fin_env_eq]; exact State.set_self ..,
              (hls_b_eq ℓ').symm ▸ hcs⟩
          · exact .inl ⟨id', u', by rw [show Ω_fin.get? id' = (Ω.set id_b v_rb₁).get? id' from rfl, State.set_ne _ _ hid]; exact hg, hcs⟩
        · by_cases h1 : B.absId = absId
          · have hBA := abs_eq_of_nodup habs_nodup hB hA_outer_mem (h1.trans hA_outer_id.symm)
            rw [hBA] at hcs; exact .inr ⟨A_outer', hA_outer'_mem, (hls_A_outer' ℓ').symm ▸ hcs⟩
          · by_cases h2 : B.absId = pipeId
            · have hBP := abs_eq_of_nodup habs_nodup hB hAp_mem (h2.trans hAp_id.symm)
              rw [hBP] at hcs; exact .inr ⟨A_pipe', hA_pipe'_mem, (hls_A_pipe' ℓ').symm ▸ hcs⟩
            · have hBm : B ∈ Ω_fin.abs := by
                rw [hΩ_fin_abs_eq]; refine List.mem_map.mpr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hA_outer_id, beq_false_of_ne h1]⟩,
                  by simp [hAp_id, beq_false_of_ne h2]⟩
              exact .inr ⟨B, hBm, hcs⟩
    have hbr_fwd : ∀ ℓ', Ω.containsBorrowShrRes ℓ' → Ω_fin.containsBorrowShrRes ℓ' := by
      rintro ℓ' (⟨id', u', hg, hcb⟩ | ⟨B, hB, hcb⟩)
      · by_cases hid : id' = id_b
        · subst hid; rw [hget_b] at hg; cases hg
          by_cases hgb : v_gb.containsBorrowShrRes ℓ' = Bool.true
          · rw [splitPendingByTy_containsBorrowShrRes_iff hsplitOK ℓ', List.any_eq_true] at hgb
            obtain ⟨w, hw, htop⟩ := hgb
            have hcw : w.containsBorrowShrRes ℓ' = Bool.true := by
              rcases (hpipeV_props w hw).1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩
              · simp [Val.containsTopBorrowShrRes] at htop
              · simp only [Val.containsTopBorrowShrRes, Val.containsBorrowShrRes, beq_iff_eq] at htop ⊢
                exact htop.symm
            exact .inr ⟨A_pipe', hA_pipe'_mem, by
              dsimp only [RegionAbs.containsBorrowShrRes, A_pipe']
              exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hw, hcw⟩⟩
          · exact .inl ⟨id', v_rb₁, by dsimp only [State.get?]; rw [hΩ_fin_env_eq]; exact State.set_self ..,
              containsBorrowShrRes_of_val_lookup_update_false_sp hvl_b hvu_b
                (by simp [Val.containsBorrowShrRes, Bool.eq_false_iff.mpr hgb]) hcb⟩
        · exact .inl ⟨id', u', by rw [show Ω_fin.get? id' = (Ω.set id_b v_rb₁).get? id' from rfl, State.set_ne _ _ hid]; exact hg, hcb⟩
      · by_cases h1 : B.absId = absId
        · have hBA := abs_eq_of_nodup habs_nodup hB hA_outer_mem (h1.trans hA_outer_id.symm)
          rw [hBA] at hcb; exact .inr ⟨A_outer', hA_outer'_mem, (hbr_A_outer' ℓ').symm ▸ hcb⟩
        · by_cases h2 : B.absId = pipeId
          · have hBP := abs_eq_of_nodup habs_nodup hB hAp_mem (h2.trans hAp_id.symm)
            rw [hBP] at hcb; exact .inr ⟨A_pipe', hA_pipe'_mem, hbr_A_pipe'_fwd ℓ' hcb⟩
          · have hBm : B ∈ Ω_fin.abs := by
              rw [hΩ_fin_abs_eq]; refine List.mem_map.mpr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hA_outer_id, beq_false_of_ne h1]⟩,
                by simp [hAp_id, beq_false_of_ne h2]⟩
            exact .inr ⟨B, hBm, hcb⟩
    have hfold_env' : foldEnvFrac Ω_fin.env fracsEnv' =
        FracMap.add f_ctx_b (foldEnvFrac (Iris.Std.delete Ω.env id_b) fracsEnv) := by
      rw [hΩ_fin_env_eq]; dsimp only [State.set]
      exact foldEnvFrac_set_of_some (w := v_rb₁) fracsEnv f_ctx_b hget_b
    have hfold_l_env : foldEnvFrac Ω_fin.env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
      have hfeq : (fun id' => if (id' == id_b) = Bool.true then loanFracsEnv id_b else loanFracsEnv id') = loanFracsEnv :=
        funext fun id' => by by_cases h : id' = id_b <;> simp [h]
      have hstep := foldEnvFrac_set_of_some (w := v_rb₁) loanFracsEnv (loanFracsEnv id_b) hget_b
      rw [hfeq] at hstep; rw [hΩ_fin_env_eq]; dsimp only [State.set]; rw [hstep, ← foldEnvFrac_delete loanFracsEnv hget_b]
    have hfold_abs_id : Ω_fin.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
      rw [hΩ_fin_abs_eq, List.map_map, List.map_map]; apply List.map_congr_left; intro B _
      dsimp only [Function.comp_def]
      by_cases h1 : B.absId = absId <;> by_cases h2 : B.absId = pipeId <;>
        simp [h1, h2, hA_outer_id, hAp_id, beq_false_of_ne habs_ne_pipe, beq_false_of_ne habs_ne_pipe.symm, A_outer', A_pipe']
    have hfold_abs' : foldAbsFrac Ω_fin.abs fracsOut' =
        FracMap.add (foldAbsFrac Ω.abs fracsOut) f_bor := by
      rw [foldAbsFrac_congr_absId hfold_abs_id (fun _ _ => rfl)]
      rw [foldAbsFrac_removeAbs fracsOut' hAp_mem habs_nodup,
          foldAbsFrac_removeAbs fracsOut hAp_mem habs_nodup]
      have hfilt_eq : foldAbsFrac (Ω.abs.filter fun B => B.absId != A_pipe.absId) fracsOut' =
          foldAbsFrac (Ω.abs.filter fun B => B.absId != A_pipe.absId) fracsOut := by
        refine foldAbsFrac_congr fun B hB => ?_
        have hne : B.absId ≠ pipeId := hAp_id ▸ bne_iff_ne.mp (List.mem_filter.mp hB).2
        dsimp only [fracsOut']; simp [beq_false_of_ne hne]
      have hfp : fracsOut' A_pipe.absId = FracMap.add (fracsOut A_pipe.absId) f_bor := by
        dsimp only [fracsOut']; simp [hAp_id]
      rw [hfilt_eq, hfp, FracMap.add_assoc, FracMap.add_comm f_bor, ← FracMap.add_assoc]
    have hfold_total : FracMap.add (foldEnvFrac Ω_fin.env fracsEnv') (foldAbsFrac Ω_fin.abs fracsOut') =
        FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut) := by
      rw [hfold_env', hfold_abs', foldEnvFrac_delete fracsEnv hget_b, hf_b]
      rw [FracMap.add_comm (foldAbsFrac Ω.abs fracsOut) f_bor,
          ← FracMap.add_assoc (FracMap.add f_ctx_b _) f_bor _,
          FracMap.add_comm (FracMap.add f_ctx_b _) f_bor,
          ← FracMap.add_assoc f_bor f_ctx_b _]
    have hfind_shr : ∀ ℓ', Ω_fin.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' := fun ℓ' => by
      have hall₁ : ((Ω.set id_b v_rb₁)).AllUniqueAbs := by
        unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hwf.allUniqueAbs
      have hu₁ : (Ω.set id_b v_rb₁).UniqueLoanShr := fun ℓ'' =>
        (hwf.uniqueLoanShr ℓ'').of_hole_update_le (valHoleAdditive_countLoanShr ℓ'') hbor hupd₁
          (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (Nat.zero_le _)
      have hz₁ : (Ω.set id_b v_rb₁).LoanShrClean :=
        isZeroOf_badLoanShrClean_of_update_le hwf.loanShrClean hbor hupd₁
          (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (Or.inl hns_bor) (Nat.zero_le _)
      have hf₁ : (Ω.set id_b v_rb₁).findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' :=
        update_preserves_findSharedLoanVal?_of_find_eq hwf.allUniqueAbs hwf.uniqueLoanShr hns_bor hbor hupd₁ (Nat.zero_le _)
          (by dsimp only [Val.findSharedLoan?]
              exact (Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_ls_gb ℓ'))).symm)
      have hns_loan := insideSharedValue_false_of_lookup_badInShared_pos hz₁ hlook₁ (huniqLoan.of_update hupd₁) (by simp [Val.badInShared])
      have hf₂ : ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl')).findSharedLoanVal? ℓ' =
          (Ω.set id_b v_rb₁).findSharedLoanVal? ℓ' :=
        update_preserves_findSharedLoanVal?_of_find_eq hall₁ hu₁ hns_loan hlook₁ hupd₂
          (by rw [Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_ls_outer ℓ')]; exact Nat.zero_le _)
          (by rw [Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_ls_outer ℓ')),
              Val.findSharedLoan?_eq_none_iff.mpr rfl])
      have hall₂ : ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl')).AllUniqueAbs := by
        unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₂]; exact hall₁
      have hf₃ : Ω_fin.findSharedLoanVal? ℓ' =
          ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl')).findSharedLoanVal? ℓ' := by
        dsimp only [Ω_fin, State.findSharedLoanVal?, State.updateAbsNoPureShr, State.updateAbs]
        have hgo_nps : ∀ xs : List RegionAbs,
            (xs.map fun A => if (A.absId == pipeId) = true then
              { A with noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb } else A).findSome?
              (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ')) =
            xs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ')) := by
          intro xs; induction xs with
          | nil => rfl
          | cons B Bs ih => rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, ih]; congr 1; split <;> rfl
        have hgo : ∀ xs : List RegionAbs, (∀ B ∈ xs, B ∈ ((Ω.set id_b v_rb₁).updateAbsVals absId (A_outer.vals.set idx v_rl')).abs) →
            (xs.map fun A => if (A.absId == pipeId) = true then
              { A with vals := A_pipe.vals ++ pipe_vals, projs := pre_p ++ suf_p ++ pipe_projs } else A).findSome?
              (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ')) =
            xs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ')) := by
          intro xs hsub; induction xs with
          | nil => rfl
          | cons B Bs ih =>
            rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, ih fun C hC => hsub C (.tail _ hC)]
            congr 1
            by_cases hB : B.absId = pipeId
            · have hnone : (pipe_vals.findSome? (Val.findSharedLoan? ℓ')) = none := by
                rw [List.findSome?_eq_none_iff]; intro w hw
                rcases hpipeV_props w hw with ⟨_, _, _, _, _, hls, _⟩
                exact Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hls ℓ'))
              have hBA : B = A_pipe := abs_eq_of_nodup (by simpa [State.AllUniqueAbs] using hall₂)
                (hsub B (.head _)) (List.mem_of_find?_eq_some hpipe) (hB.trans hAp_id.symm)
              rw [hBA]
              simp [hAp_id, List.findSome?_append, hnone]
            · simp [beq_false_of_ne hB]
        exact congrArg (fun z => _ <|> z) ((hgo_nps _).trans (hgo _ fun _ h => h))
      exact hf₃.trans (hf₂.trans hf₁)
    have hproj_dom' : ∀ B ∈ Ω_fin.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
      intro B hB p hp hnp
      obtain ⟨B₀, hB₀, _, hB_eq⟩ := hAbs_cases B hB
      rcases hB_eq with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact hproj_dom B hB₀ p hp hnp
      · exact hproj_dom A_outer hA_outer_mem p hp hnp
      · dsimp only [A_pipe'] at hp; simp only [List.mem_append] at hp
        rcases hp with (hp | hp) | hp
        · exact hproj_dom A_pipe hAp_mem p (by rw [hpending]; simp [hp]) hnp
        · exact hproj_dom A_pipe hAp_mem p (by rw [hpending]; simp [hp]) hnp
        · rcases hpipeP_props p hp with ⟨σ, τ_s, rfl, _⟩ | ⟨_, _, rfl, _⟩
          · have hσ_gb : valHasSymBTy σ τ_s v_gb := valHasSymBTy_of_mem_pipeProjs hsplitOK hp
            have hσ_rb : valHasSymBTy σ τ_s v_rb := valHasSymBTy_of_lookup hvl_b (by simpa [valHasSymBTy] using hσ_gb)
            exact hok_rb σ τ_s hσ_rb
          · cases hnp
    have hL_ext' : ∀ ℓ' ℓ_pl, L_ext ℓ' = some ℓ_pl →
        Ω_fin.containsLoan ℓ' ∧ ¬ Ω_fin.containsLoanShr ℓ' ∧ ¬ Ω_fin.containsLoanMut ℓ' ∧ L ℓ' = ℓ_pl := by
      intro ℓ' ℓ_pl hLe
      obtain ⟨hcl, hns, hnm, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
      have hne_ℓ : ℓ' ≠ ℓ := fun heq => hnm (by
        rw [heq]
        have hcm_rl := containsLoanMut_of_lookup (ℓ' := ℓ) hvl_l (by simp [Val.containsLoanMut])
        exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨v_rl, List.mem_of_getElem? hidx, hcm_rl⟩⟩)
      refine ⟨?_, fun hc => hns ((hcls_iff ℓ').mp hc), fun hc => hnm ?_, hLeq⟩
      · by_cases hgb_cl : v_gb.containsLoan ℓ' = Bool.true
        · rcases containsLoan_splitPendingByTy hsplitOK hgb_cl with ho_cl | ⟨w, hw, hw_cl⟩
          · have hrl'_cl : v_rl'.containsLoan ℓ' = Bool.true := Val.containsLoan_of_lookup (Val.lookup_of_update hvu_l) ho_cl
            refine .inr ⟨A_outer', hA_outer'_mem, ?_⟩
            dsimp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan]
            rw [Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨v_rl', by dsimp only [A_outer']; rw [list_set_split_getElem hidx]; simp, hrl'_cl⟩
          · refine .inr ⟨A_pipe', hA_pipe'_mem, ?_⟩
            dsimp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan]
            rw [Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨w, by dsimp only [A_pipe']; exact List.mem_append.mpr (.inr hw), hw_cl⟩
        · have hgb_cl_f : v_gb.containsLoan ℓ' = Bool.false := Bool.eq_false_iff.mpr hgb_cl
          have hstep₁ : Ω.containsLoan ℓ' → (Ω.set id_b v_rb₁).containsLoan ℓ' := by
            rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
            · by_cases hid : id' = id_b
              · subst hid; rw [hget_b] at hg; cases hg
                exact .inl ⟨id', v_rb₁, State.set_self ..,
                  containsLoan_of_val_lookup_update_false hvl_b hvu_b (by simp [Val.containsLoan, hne_ℓ, hgb_cl_f]) hc⟩
              · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
            · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
          rcases hstep₁ hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
          · exact .inl ⟨id', u', hg, hc⟩
          · by_cases h1 : B.absId = absId
            · have hBA := abs_eq_of_nodup habs_nodup hB hA_outer_mem (h1.trans hA_outer_id.symm)
              rw [hBA] at hc; refine .inr ⟨A_outer', hA_outer'_mem, ?_⟩
              simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
                Bool.or_eq_true, List.any_eq_true] at hc ⊢
              rcases hc with ⟨z, hz, hcz⟩ | hkp
              · obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
                refine .inl ?_
                by_cases hj : j = idx
                · subst hj
                  have hzr : z = v_rl := by
                    have h₁ : A_outer.vals[j]? = some z := by rw [List.getElem?_eq_getElem hj_lt, hj_eq]
                    rw [hidx] at h₁; exact (Option.some.inj h₁).symm
                  subst hzr
                  exact ⟨v_rl', List.mem_iff_getElem.mpr ⟨j, by simpa [A_outer'] using hj_lt, by simp [A_outer']⟩,
                    containsLoan_of_val_lookup_update_false hvl_l hvu_l (by simp [Val.containsLoan, hne_ℓ]) hcz⟩
                · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa [A_outer'] using hj_lt,
                    by simp [A_outer', List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz⟩
              · exact .inr hkp
            · by_cases h2 : B.absId = pipeId
              · have hBP := abs_eq_of_nodup habs_nodup hB hAp_mem (h2.trans hAp_id.symm)
                rw [hBP] at hc; refine .inr ⟨A_pipe', hA_pipe'_mem, ?_⟩
                simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
                  Bool.or_eq_true, List.any_eq_true] at hc ⊢
                rcases hc with ⟨z, hz, hcz⟩ | hkp
                · exact .inl ⟨z, by simp [A_pipe', hz], hcz⟩
                · refine .inr ?_
                  dsimp only [A_pipe']
                  rw [hpending, List.append_assoc] at hkp
                  rcases hkp with ⟨p, hp, hcp⟩
                  rcases List.mem_append.mp hp with hp | hp
                  · exact ⟨p, List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hp))), hcp⟩
                  · rcases List.mem_append.mp hp with hp | hp
                    · simp only [List.mem_singleton] at hp; subst hp
                      simp [AbsProj.containsLoan, hne_ℓ] at hcp
                    · exact ⟨p, List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hp))), hcp⟩
              · have hBm : B ∈ Ω_fin.abs := by
                  rw [hΩ_fin_abs_eq]; refine List.mem_map.mpr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hA_outer_id, beq_false_of_ne h1]⟩,
                    by simp [hAp_id, beq_false_of_ne h2]⟩
                exact .inr ⟨B, hBm, hc⟩
      · rcases hc with ⟨id', u', hg', hcm⟩ | ⟨B', hB', hcm⟩
        · dsimp only [State.get?] at hg'; rw [hΩ_fin_env_eq] at hg'; change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
          by_cases hid : id' = id_b
          · subst hid; rw [State.set_self] at hg'; cases hg'
            rcases containsLoanMut_of_val_update' hvu_b hcm with hrb | hbot
            · exact .inl ⟨id', v_rb, hget_b, hrb⟩
            · simp [Val.containsLoanMut] at hbot
          · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', u', hg', hcm⟩
        · obtain ⟨B₀, hB₀, _, hB_eq⟩ := hAbs_cases B' hB'
          rcases hB_eq with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact .inr ⟨B', hB₀, hcm⟩
          · dsimp only [RegionAbs.containsLoanMut, A_outer'] at hcm
            rw [List.any_eq_true] at hcm; obtain ⟨z, hz, hzc⟩ := hcm
            rw [list_set_split_getElem hidx] at hz
            simp only [List.mem_append, List.mem_singleton] at hz
            rcases hz with (hz | rfl) | hz
            · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨z, list_split_getElem hidx ▸ by simp [hz], hzc⟩⟩
            · rcases containsLoanMut_of_val_update' hvu_l hzc with hrl | hout
              · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨v_rl, List.mem_of_getElem? hidx, hrl⟩⟩
              · have hgb_cm : v_gb.containsLoanMut ℓ' = Bool.true := containsLoanMut_splitPendingByTy_fst hout
                exact .inl ⟨id_b, v_rb, hget_b, containsLoanMut_of_lookup hvl_b (by simpa [Val.containsLoanMut] using hgb_cm)⟩
            · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨z, list_split_getElem hidx ▸ by simp [hz], hzc⟩⟩
          · dsimp only [RegionAbs.containsLoanMut, A_pipe'] at hcm
            rw [List.any_eq_true] at hcm; obtain ⟨z, hz, hzc⟩ := hcm
            simp only [List.mem_append] at hz
            rcases hz with hz | hz
            · exact .inr ⟨A_pipe, hAp_mem, List.any_eq_true.mpr ⟨z, hz, hzc⟩⟩
            · rcases (hpipeV_props z hz).1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> simp [Val.containsLoanMut] at hzc
    have hcontains_vals_sym : ∀ σ, Ω_fin.containsValsSym σ → Ω.containsValsSym σ := by
      intro σ hc
      rcases hc with ⟨id', u', hg', hcs⟩ | ⟨B', hB', hcs⟩
      · dsimp only [State.get?] at hg'; rw [hΩ_fin_env_eq] at hg'; change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
        by_cases hid : id' = id_b
        · subst hid; rw [State.set_self] at hg'; cases hg'
          rcases valContainsSym_of_update hvu_b hcs with hrb | hbot
          · exact .inl ⟨id', v_rb, hget_b, hrb⟩
          · simp [Val.containsSym] at hbot
        · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', u', hg', hcs⟩
      · obtain ⟨B₀, hB₀, _, hB_eq⟩ := hAbs_cases B' hB'
        rcases hB_eq with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact .inr ⟨B', hB₀, hcs⟩
        · dsimp only [RegionAbs.containsValsSym, A_outer'] at hcs
          rw [List.any_eq_true] at hcs; obtain ⟨z, hz, hzc⟩ := hcs
          rw [list_set_split_getElem hidx] at hz
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with (hz | rfl) | hz
          · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨z, list_split_getElem hidx ▸ by simp [hz], hzc⟩⟩
          · rcases valContainsSym_of_update hvu_l hzc with hrl | hout
            · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨v_rl, List.mem_of_getElem? hidx, hrl⟩⟩
            · have hgb_s : v_gb.containsSym σ = Bool.true := valContainsSym_splitPending_fst hout
              exact .inl ⟨id_b, v_rb, hget_b, valContainsSym_of_lookup hvl_b (by simpa [Val.containsSym] using hgb_s)⟩
          · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨z, list_split_getElem hidx ▸ by simp [hz], hzc⟩⟩
        · dsimp only [RegionAbs.containsValsSym, A_pipe'] at hcs
          rw [List.any_eq_true] at hcs; obtain ⟨z, hz, hzc⟩ := hcs
          simp only [List.mem_append] at hz
          rcases hz with hz | hz
          · exact .inr ⟨A_pipe, hAp_mem, List.any_eq_true.mpr ⟨z, hz, hzc⟩⟩
          · rcases (hpipeV_props z hz).1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> simp [Val.containsSym] at hzc
    have hExt' : ExtSymCtxPinNested S_sym_ext S_sym Ω_fin := by
      intro σ sr hS_eq
      obtain ⟨⟨A_s, hAs, τ_s, R_s, hpb_s⟩, hpl_s, hnv_s, hS_σ⟩ := hExt σ sr hS_eq
      refine ⟨?_, ?_, fun hc => hnv_s (hcontains_vals_sym σ hc), hS_σ⟩
      · by_cases h1 : A_s.absId = pipeId
        · have hBP := abs_eq_of_nodup habs_nodup hAs hAp_mem (h1.trans hAp_id.symm)
          rw [hBP] at hpb_s
          refine ⟨A_pipe', hA_pipe'_mem, τ_s, R_s, ?_⟩
          rw [hpending, List.append_assoc] at hpb_s
          simp only [List.mem_append, List.mem_cons] at hpb_s
          rcases hpb_s with hpre | (hEq | hsuf)
          · exact by simp [A_pipe', hpre]
          · nomatch hEq
          · exact by simp [A_pipe', hsuf]
        · by_cases h2 : A_s.absId = absId
          · have hBA := abs_eq_of_nodup habs_nodup hAs hA_outer_mem (h2.trans hA_outer_id.symm)
            rw [hBA] at hpb_s; exact ⟨A_outer', hA_outer'_mem, τ_s, R_s, hpb_s⟩
          · have hBm : A_s ∈ Ω_fin.abs := by
              rw [hΩ_fin_abs_eq]; refine List.mem_map.mpr ⟨A_s, List.mem_map.mpr ⟨A_s, hAs, by simp [hA_outer_id, beq_false_of_ne h2]⟩,
                by simp [hAp_id, beq_false_of_ne h1]⟩
            exact ⟨A_s, hBm, τ_s, R_s, hpb_s⟩
      · intro B hB p hp hpl
        obtain ⟨B₀, hB₀, _, hB_eq⟩ := hAbs_cases B hB
        rcases hB_eq with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact hpl_s B hB₀ p hp hpl
        · exact hpl_s A_outer hA_outer_mem p hp hpl
        · dsimp only [A_pipe'] at hp; simp only [List.mem_append] at hp
          rcases hp with (hp | hp) | hp
          · exact hpl_s A_pipe hAp_mem p (by rw [hpending]; simp [hp]) hpl
          · exact hpl_s A_pipe hAp_mem p (by rw [hpending]; simp [hp]) hpl
          · rcases hpipeP_props p hp with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> cases hpl
    have hedges' : HandoffEdgesWF Ω_fin edges' := by
      intro e he
      simp only [edges', List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · obtain ⟨⟨P₀, hP₀, hP₀_id⟩, ⟨C₀, hC₀, hC₀_id, hC₀_w⟩⟩ := hedges_wf e he
        have hP' : ∃ P', P' ∈ Ω_fin.abs ∧ P'.absId = e.prodId := by
          by_cases h1 : P₀.absId = absId
          · have hBA := abs_eq_of_nodup habs_nodup hP₀ hA_outer_mem (h1.trans hA_outer_id.symm)
            subst hBA; exact ⟨A_outer', hA_outer'_mem, hP₀_id⟩
          · by_cases h2 : P₀.absId = pipeId
            · have hBP := abs_eq_of_nodup habs_nodup hP₀ hAp_mem (h2.trans hAp_id.symm)
              subst hBP; exact ⟨A_pipe', hA_pipe'_mem, hP₀_id⟩
            · exact ⟨P₀, by rw [hΩ_fin_abs_eq]; exact List.mem_map.mpr ⟨P₀, List.mem_map.mpr ⟨P₀, hP₀, by simp [hA_outer_id, beq_false_of_ne h1]⟩,
                by simp [hAp_id, beq_false_of_ne h2]⟩, hP₀_id⟩
        have hC' : ∃ C', C' ∈ Ω_fin.abs ∧ C'.absId = e.consId ∧ e.prodId ∈ C'.waitsOn := by
          by_cases h1 : C₀.absId = absId
          · have hBA := abs_eq_of_nodup habs_nodup hC₀ hA_outer_mem (h1.trans hA_outer_id.symm)
            subst hBA; exact ⟨A_outer', hA_outer'_mem, hC₀_id, hC₀_w⟩
          · by_cases h2 : C₀.absId = pipeId
            · have hBP := abs_eq_of_nodup habs_nodup hC₀ hAp_mem (h2.trans hAp_id.symm)
              subst hBP; exact ⟨A_pipe', hA_pipe'_mem, hC₀_id, hC₀_w⟩
            · exact ⟨C₀, by rw [hΩ_fin_abs_eq]; exact List.mem_map.mpr ⟨C₀, List.mem_map.mpr ⟨C₀, hC₀, by simp [hA_outer_id, beq_false_of_ne h1]⟩,
                by simp [hAp_id, beq_false_of_ne h2]⟩, hC₀_id, hC₀_w⟩
        exact ⟨hP', hC'⟩
      · exact ⟨⟨A_outer', hA_outer'_mem, hA_outer_id⟩, ⟨A_pipe', hA_pipe'_mem, hAp_id, hwaitsPipe⟩⟩
    have hdag' : ∀ P ∈ Ω_fin.abs,
        (ctx'.consumers P.absId).Nodup ∧
        (∀ cid, cid ∈ ctx'.consumers P.absId ↔
          ∃ C ∈ Ω_fin.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
        (∀ cid, ctx'.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
        ctx'.consumers P.absId = P.consumers := by
      intro P hP
      obtain ⟨P₀, hP₀, hPid, hP_eq⟩ := hAbs_cases P hP
      obtain ⟨hnd_c, hmem_c, hed_c, hcon_c⟩ := hdag P₀ hP₀
      have hP_ed : ∀ cid, P.edgeOutTysFor cid = P₀.edgeOutTysFor cid := fun cid => by
        rcases hP_eq with rfl | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> rfl
      have hP_con : P.consumers = P₀.consumers := by
        rcases hP_eq with rfl | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> rfl
      have hctx'_c : ctx'.consumers = ctx.consumers := rfl
      have hctx'_e : ctx'.edgeChildTys = ctx.edgeChildTys := rfl
      rw [hctx'_c, hctx'_e, hPid]
      refine ⟨hnd_c, ?_, fun cid => by rw [hP_ed cid]; exact hed_c cid, by rw [hP_con]; exact hcon_c⟩
      intro cid
      constructor
      · intro hcid
        obtain ⟨C₀, hC₀, rfl, hcw⟩ := (hmem_c cid).mp hcid
        by_cases h1 : C₀.absId = absId
        · have hCA := abs_eq_of_nodup habs_nodup hC₀ hA_outer_mem (h1.trans hA_outer_id.symm)
          subst hCA
          exact ⟨A_outer', hA_outer'_mem, rfl, hcw⟩
        · by_cases h2 : C₀.absId = pipeId
          · have hCP := abs_eq_of_nodup habs_nodup hC₀ hAp_mem (h2.trans hAp_id.symm)
            subst hCP
            exact ⟨A_pipe', hA_pipe'_mem, rfl, hcw⟩
          · refine ⟨C₀, ?_, rfl, hcw⟩
            rw [hΩ_fin_abs_eq]
            exact List.mem_map.mpr ⟨C₀, List.mem_map.mpr ⟨C₀, hC₀,
              by simp [hA_outer_id, beq_false_of_ne h1]⟩, by simp [hAp_id, beq_false_of_ne h2]⟩
      · rintro ⟨C, hC, rfl, hcw⟩
        obtain ⟨C₀, hC₀, hCid, hC_eq⟩ := hAbs_cases C hC
        have hC_w : P₀.absId ∈ C₀.waitsOn := by
          rcases hC_eq with rfl | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> exact hcw
        rw [hCid]
        exact (hmem_c C₀.absId).mpr ⟨C₀, hC₀, rfl, hC_w⟩
    rw [hwp_eq]; iapply LLBC.Iris.LUpd_intro
    iexists ρ', ctx'; isplitl []; · ipureintro; exact ⟨hwf', universalNestedCtxWF_splitLoanCtx hctxWF⟩
    isplitr [Hwp]
    · iexists L, S, S_sym, uMap, fracsEnv', loanFracsEnv, fracsReq, fracsOut', f_pool, ls_pool
      isplitl []; · ipureintro; exact hExt'
      iapply OwnStateNested.iff_open.mpr
      iexists edges'
      dsimp only [OwnStateNestedOpen]
      isplitl []
      · ipureintro
        refine ⟨⟨habs_nodup', hsb_nd_fin, hsb_dom_fin, hproj_dom', hls_nodup, hpool_mem,
          fun ℓ' hc => hpool_res ℓ' ((hcls_iff ℓ').mp hc), ?_, ?_, ?_, ?_, ?_, ?_, hL_ext', hS_ext,
          hdag'⟩,
          handoffEdgesRetiredWF_none_iff.mpr hedges'⟩
        · intro ℓ' ⟨id', u', hg', hcs⟩; rw [hfold_total, hfold_l_env]
          dsimp only [State.get?] at hg'; rw [hΩ_fin_env_eq] at hg'; change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
          by_cases hid : id' = id_b
          · subst hid; rw [State.set_self] at hg'; cases hg'; rw [hls_b_eq] at hcs; exact hshr_env ℓ' ⟨id', v_rb, hget_b, hcs⟩
          · rw [State.set_ne _ _ hid] at hg'; exact hshr_env ℓ' ⟨id', u', hg', hcs⟩
        · intro ℓ' B hB hcs; rw [hfold_total]
          obtain ⟨B₀, hB₀, _, hB_eq⟩ := hAbs_cases B hB
          rcases hB_eq with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact hshr_abs ℓ' B hB₀ hcs
          · rw [hls_A_outer'] at hcs; exact hshr_abs ℓ' A_outer hA_outer_mem hcs
          · rw [hls_A_pipe'] at hcs; exact hshr_abs ℓ' A_pipe hAp_mem hcs
        · intro ℓ' q hqf
          obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ' q hqf
          exact ⟨hbr_fwd ℓ' hbr_q, fun hc' => hnoc ((hcls_iff ℓ').mp hc'), by rw [hfold_total]; exact hft⟩
        · intro ℓ' hs; rw [hfold_total] at hs; exact hS ℓ' hs
        · intro ℓ' v_shr hf'; rw [hfind_shr] at hf'
          obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ' v_shr hf'
          exact ⟨u_pl, hv_s, hSℓ, hno_ls, ValMatchesLLBCShr.congr_env (fun _ _ => rfl) hvm⟩
        · intro ℓ' u_pl hv_s hq' hS'
          obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq' hS'
          exact ⟨w, (hfind_shr ℓ').symm ▸ hfw, evalValData_congr_findSharedLoanVal?_sym
            (fun ℓ'' => hfind_shr ℓ'') (fun _ => rfl) hew⟩
      · iframe Henv' Habs' Hpool Hsb'
    · iexact Hwp

end SplitPendingFinalSoundness

end LeanDev.LLBCSharp.IrisWP
